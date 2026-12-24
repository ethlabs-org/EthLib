module

public import Lean.Data.Json

/-!
# The YAML of the reference tests

A reader for the part of YAML that the specification's test generator writes.

That part is block mappings and sequences, flow mappings and sequences, and quoted or plain scalars.

It gives each document as JSON.

An unquoted run of digits reads as a number, and `true`, `false` and `null` read as themselves.

Every other scalar reads as a string, so `0x00000001` keeps its digits.

A line that the generator wraps joins the line before it with one space.

Anchors, tags, block scalars and escapes in double quotes are not read.
-/

public section

namespace KnownAnswers.Yaml

open Lean (Json)

/-- One line of a document, after wrapped lines are joined: its indent and its content. -/
structure Line where
  indent : Nat
  content : List Char

/-- The bracket depth and the open quote at the end of a text, from its start.

A quote opens only where a value can start, so an apostrophe inside a plain word is text. -/
def openness : List Char → Int → Option Char → Bool → Int × Option Char
  | [], depth, quote, _ => (depth, quote)
  | c :: rest, depth, some q, _ =>
    openness rest depth (if c = q then none else some q) false
  | c :: rest, depth, none, atStart =>
    if (c = '\'' || c = '"') && atStart then openness rest depth (some c) false
    else if c = '{' || c = '[' then openness rest (depth + 1) none true
    else if c = '}' || c = ']' then openness rest (depth - 1) none false
    else if c = ' ' then openness rest depth none atStart
    else openness rest depth none (c = ',' || c = ':' || (c = '-' && atStart))

/-- Whether a flow collection or a quoted scalar of the text is still open. -/
def unfinished (text : List Char) : Bool :=
  let (depth, quote) := openness text 0 none true
  depth > 0 || quote.isSome

/-- The lines of a document, with each wrapped flow or quoted scalar joined to its start. -/
def lines (text : String) : List Line :=
  let physical := (text.splitOn "\n").filterMap fun raw =>
    let chars := raw.toList.filter (· ≠ '\r')
    -- Folding a wrapped line drops the spaces at its end.
    let content := ((chars.dropWhile (· = ' ')).reverse.dropWhile (· = ' ')).reverse
    -- A blank line, a comment and the markers of a document's start and end hold no content.
    if content.isEmpty || content.head? = some '#' || content = ['.', '.', '.']
        || content = ['-', '-', '-'] then none
    else some { indent := (chars.takeWhile (· = ' ')).length, content : Line }
  let joined := physical.foldl (init := ([] : List Line)) fun done line =>
    match done with
    | open_ :: earlier =>
      if unfinished open_.content then
        { open_ with content := open_.content ++ ' ' :: line.content } :: earlier
      else line :: done
    | [] => [line]
  joined.reverse

/-- A plain scalar as JSON: a number, a boolean, null, or else the text itself. -/
def plain (chars : List Char) : Json :=
  let text := String.ofList ((chars.reverse.dropWhile (· = ' ')).reverse.dropWhile (· = ' '))
  if text == "true" then .bool true
  else if text == "false" then .bool false
  else if text == "null" || text == "~" then .null
  else match text.toNat? with
    | some n => .num (Lean.JsonNumber.fromNat n)
    | none => .str text

/-- The text of a quoted scalar and what follows its closing quote. -/
def quoted (q : Char) : List Char → List Char → Except String (String × List Char)
  | [], _ => .error "a quoted scalar does not close"
  | c :: rest, done =>
    if c = q then
      match rest with
      | c' :: rest' =>
        -- A doubled single quote stands for one.
        if q = '\'' && c' = q then quoted q rest' (q :: done)
        else .ok (String.ofList done.reverse, rest)
      | [] => .ok (String.ofList done.reverse, [])
    else quoted q rest (c :: done)

def skipSpaces (chars : List Char) : List Char :=
  chars.dropWhile (· = ' ')

/-- One flow value and what follows it.

`fuel` bounds the depth, and each call uses one unit. -/
def flow : Nat → List Char → Except String (Json × List Char)
  | 0, _ => .error "the flow collection is too deep"
  | fuel + 1, chars =>
    match skipSpaces chars with
    | '{' :: rest => entries fuel rest []
    | '[' :: rest => items fuel rest []
    | '\'' :: rest => (quoted '\'' rest []).map fun (s, r) => (.str s, r)
    | '"' :: rest => (quoted '"' rest []).map fun (s, r) => (.str s, r)
    | other =>
      let word := other.takeWhile fun c => c ≠ ',' && c ≠ ']' && c ≠ '}'
      .ok (plain word, other.drop word.length)
where
  /-- The entries of a flow mapping, after its brace. -/
  entries : Nat → List Char → List (String × Json) → Except String (Json × List Char)
    | 0, _, _ => .error "the flow mapping is too long"
    | fuel + 1, chars, done =>
      match skipSpaces chars with
      | '}' :: rest => .ok (Json.mkObj done.reverse, rest)
      | ',' :: rest => entries fuel rest done
      | other => do
        let key := other.takeWhile (· ≠ ':')
        let ':' :: after := other.drop key.length | .error "a flow entry has no colon"
        let (value, rest) ← flow fuel after
        let name := String.ofList ((key.reverse.dropWhile (· = ' ')).reverse)
        entries fuel rest ((name, value) :: done)
  /-- The items of a flow sequence, after its bracket. -/
  items : Nat → List Char → List Json → Except String (Json × List Char)
    | 0, _, _ => .error "the flow sequence is too long"
    | fuel + 1, chars, done =>
      match skipSpaces chars with
      | ']' :: rest => .ok (.arr done.reverse.toArray, rest)
      | ',' :: rest => items fuel rest done
      | other => do
        let (value, rest) ← flow fuel other
        items fuel rest (value :: done)

/-- A whole flow value or scalar. -/
def inline (chars : List Char) : Except String Json := do
  match skipSpaces chars with
  | '{' :: _ | '[' :: _ | '\'' :: _ | '"' :: _ =>
    let (value, rest) ← flow (chars.length + 2) chars
    unless (skipSpaces rest).isEmpty do .error s!"text follows a value: {String.ofList rest}"
    return value
  -- A plain scalar outside a collection runs to the end of its line.
  | other => return plain other

/-- The key of a mapping entry and the text after its colon, or none for another line. -/
def entry? (content : List Char) : Option (String × List Char) :=
  match content with
  | '{' :: _ | '[' :: _ | '\'' :: _ | '"' :: _ => none
  | _ =>
    let key := content.takeWhile (· ≠ ':')
    match content.drop key.length with
    | ':' :: ' ' :: value => some (String.ofList key, skipSpaces value)
    | [':'] => some (String.ofList key, [])
    | _ => none

def isItem (content : List Char) : Bool :=
  match content with
  | ['-'] | '-' :: ' ' :: _ => true
  | _ => false

/-- The node that starts at the first line, and the lines after it. -/
def node : Nat → List Line → Except String (Json × List Line)
  | 0, _ => .error "the document is too deep"
  | _ + 1, [] => .ok (.null, [])
  | fuel + 1, first :: rest =>
    if isItem first.content then sequence fuel first.indent (first :: rest) []
    else if (entry? first.content).isSome then mapping fuel first.indent (first :: rest) []
    else (inline first.content).map (·, rest)
where
  /-- The items of a block sequence at one indent. -/
  sequence : Nat → Nat → List Line → List Json → Except String (Json × List Line)
    | 0, _, _, _ => .error "the sequence is too long"
    | fuel + 1, indent, all, done =>
      match all with
      | line :: rest =>
        if line.indent = indent && isItem line.content then do
          let item := skipSpaces (line.content.drop 1)
          -- The rest of the line is a node two columns to the right, and may continue below.
          let (value, after) ←
            if item.isEmpty then node fuel rest
            else node fuel ({ indent := indent + 2, content := item } :: rest)
          sequence fuel indent after (value :: done)
        else .ok (.arr done.reverse.toArray, all)
      | [] => .ok (.arr done.reverse.toArray, [])
  /-- The entries of a block mapping at one indent. -/
  mapping : Nat → Nat → List Line → List (String × Json) → Except String (Json × List Line)
    | 0, _, _, _ => .error "the mapping is too long"
    | fuel + 1, indent, all, done =>
      match all with
      | line :: rest =>
        match entry? line.content with
        | some (key, value) =>
          if line.indent ≠ indent then .ok (Json.mkObj done.reverse, all)
          else do
            let (value, after) ←
              if !value.isEmpty then (inline value).map (·, rest)
              else match rest with
                -- A sequence may stand at the indent of its key.
                | next :: _ =>
                  if next.indent > indent || (next.indent = indent && isItem next.content) then
                    node fuel rest
                  else .ok (.null, rest)
                | [] => .ok (.null, [])
            mapping fuel indent after ((key, value) :: done)
        | none => .ok (Json.mkObj done.reverse, all)
      | [] => .ok (Json.mkObj done.reverse, [])

/-- A document as JSON, or why it does not read. -/
def parse (text : String) : Except String Json := do
  let all := lines text
  -- Each line uses at most a few units of fuel, and each level of nesting one more.
  let (value, rest) ← node (4 * all.length + 16) all
  unless rest.isEmpty do
    .error s!"the document does not read past: {String.ofList (rest.head?.elim [] (·.content))}"
  return value

end KnownAnswers.Yaml
