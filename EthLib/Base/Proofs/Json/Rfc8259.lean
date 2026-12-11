module

public import EthLib.Base.Proofs.Models.Rfc8259
public import EthLib.Base.Proofs.Json.Escape
import EthLib.Base.Proofs.List

/-!
# Proofs: the JSON reader reads the grammar of RFC 8259

The reader returns a value for a text exactly when the model of [RFC 8259][rfc] derives the text.

The model then derives the text with that value, and with no other.

So the reader returns a value for each text of the model, and for no other text.

The model has no lone surrogate escape, which the grammar of §7 admits.

[rfc]: https://www.rfc-editor.org/rfc/rfc8259#section-2
-/

@[expose] public section

namespace EthLib.Base.Json

open EthLib.Base.Models

variable {text : String}

/-! ## The value of the model that the reader returns -/

mutual

/-- A value of the reader as a value of the model. -/
def Value.toModel (value : Value) : Rfc8259.Json :=
  match value with
  | .null => .null
  | .bool b => .bool b
  | .num n => .number n.mantissa n.exponent
  | .str s => .string s.toList
  | .arr items => .array (toModelItems items)
  | .obj members => .object (toModelMembers members)
termination_by structural value

/-- The items of an array as values of the model, in order. -/
def toModelItems (items : List Value) : List Rfc8259.Json :=
  match items with
  | [] => []
  | item :: rest => item.toModel :: toModelItems rest
termination_by structural items

/-- The members of an object as members of the model, in order. -/
def toModelMembers (members : List (String × Value)) : List (List Char × Rfc8259.Json) :=
  match members with
  | [] => []
  | (name, value) :: rest => (name.toList, value.toModel) :: toModelMembers rest
termination_by structural members

end

mutual

/-- Two values of the reader that are one value of the model are equal. -/
theorem Value.toModel_inj : ∀ {a b : Value}, a.toModel = b.toModel → a = b
  | .null, b, h => by cases b <;> simp [Value.toModel] at h ⊢
  | .bool _, b, h => by cases b <;> simp_all [Value.toModel]
  | .num ⟨mantissa, exponent⟩, b, h => by
    cases b with
    | num other => obtain ⟨_, _⟩ := other; simp_all [Value.toModel]
    | _ => simp [Value.toModel] at h
  | .str _, b, h => by
    cases b <;> simp only [Value.toModel, reduceCtorEq, Rfc8259.Json.string.injEq] at h
    rw [String.toList_inj.mp h]
  | .arr items, b, h => by
    cases b <;> simp only [Value.toModel, reduceCtorEq, Rfc8259.Json.array.injEq] at h
    rw [toModelItems_inj h]
  | .obj members, b, h => by
    cases b <;> simp only [Value.toModel, reduceCtorEq, Rfc8259.Json.object.injEq] at h
    rw [toModelMembers_inj h]

/-- Two lists of items that are one list of values of the model are equal. -/
theorem toModelItems_inj : ∀ {a b : List Value}, toModelItems a = toModelItems b → a = b
  | [], b, h => by cases b <;> simp [toModelItems] at h ⊢
  | item :: rest, b, h => by
    cases b <;> simp only [toModelItems, reduceCtorEq, List.cons.injEq] at h
    rw [Value.toModel_inj h.1, toModelItems_inj h.2]

/-- Two lists of members that are one list of members of the model are equal. -/
theorem toModelMembers_inj : ∀ {a b : List (String × Value)},
    toModelMembers a = toModelMembers b → a = b
  | [], b, h => by
    cases b with
    | nil => rfl
    | cons member _ => obtain ⟨_, _⟩ := member; simp [toModelMembers] at h
  | (name, value) :: rest, b, h => by
    cases b with
    | nil => simp [toModelMembers] at h
    | cons member others =>
      obtain ⟨other, second⟩ := member
      simp only [toModelMembers, List.cons.injEq, Prod.mk.injEq] at h
      rw [String.toList_inj.mp h.1.1, Value.toModel_inj h.1.2, toModelMembers_inj h.2]

end

/-! ## Whitespace -/

/-- A list is whitespace of the model exactly when the reader calls each character whitespace. -/
theorem ws_iff {cs : List Char} : Rfc8259.Ws cs ↔ ∀ c ∈ cs, whitespace c = true := by
  simp [Rfc8259.Ws, whitespace, or_assoc]

/-- The whitespace that starts a list is whitespace of the model. -/
theorem ws_takeWhile (cs : List Char) : Rfc8259.Ws (cs.takeWhile whitespace) :=
  ws_iff.mpr fun _ mem => List.of_mem_takeWhile mem

/-- Dropping whitespace drops whitespace of the model that comes first. -/
theorem dropWhile_ws_append {ws : List Char} (space : Rfc8259.Ws ws) (cs : List Char) :
    (ws ++ cs).dropWhile whitespace = cs.dropWhile whitespace :=
  List.dropWhile_append_of_pos (ws_iff.mp space)

/-- Whitespace of the model, then whitespace of the model, is whitespace of the model. -/
private theorem ws_append {a b : List Char} (first : Rfc8259.Ws a) (second : Rfc8259.Ws b) :
    Rfc8259.Ws (a ++ b) :=
  fun c mem => (List.mem_append.mp mem).elim (first c) (second c)

/-- No character is whitespace of the model. -/
private theorem ws_nil : Rfc8259.Ws [] := fun _ mem => nomatch mem

/-- The whitespace skipped at a position is whitespace of the model, before what is left. -/
private theorem exists_ws_skipWhitespace (p : text.Pos) :
    ∃ ws, Rfc8259.Ws ws ∧ after p = ws ++ after (skipWhitespace p) :=
  ⟨(after p).takeWhile whitespace, ws_takeWhile _,
    by rw [after_skipWhitespace, List.takeWhile_append_dropWhile]⟩

/-! ## Strings -/

/-- A character is a hex digit of the reader exactly when it is one of the model. -/
private theorem hex_iff {c : Char} {n : Nat} :
    (∃ v : UInt8, hexValue? c = some v ∧ v.toNat = n) ↔ Rfc8259.Hex c n := by
  have e0 : ('0' : Char).val.toNat = 48 := rfl
  have e9 : ('9' : Char).val.toNat = 57 := rfl
  have ea : ('a' : Char).val.toNat = 97 := rfl
  have ef : ('f' : Char).val.toNat = 102 := rfl
  have eA : ('A' : Char).val.toNat = 65 := rfl
  have eF : ('F' : Char).val.toNat = 70 := rfl
  unfold hexValue? Rfc8259.Hex
  simp only [Char.le_def, Char.toNat, UInt32.le_iff_toNat_le, e0, e9, ea, ef, eA, eF, true_and]
  split
  · simp only [Option.some.injEq, exists_eq_left', Nat.toUInt8_eq, UInt8.toNat_ofNat']
    omega
  · split
    · simp only [Option.some.injEq, exists_eq_left', Nat.toUInt8_eq, UInt8.toNat_ofNat']
      omega
    · split
      · simp only [Option.some.injEq, exists_eq_left', Nat.toUInt8_eq, UInt8.toNat_ofNat']
        omega
      · simp only [reduceCtorEq, false_and, exists_false, false_iff]
        omega

/-- Four characters are hex digits of the reader exactly when they are hex digits of the model. -/
private theorem hexDigits_iff {a b c d : Char} {n : Nat} :
    HexDigits a b c d n ↔ Rfc8259.Hex4 a b c d n := by
  constructor
  · rintro ⟨va, vb, vc, vd, ha, hb, hc, hd, rfl⟩
    exact ⟨_, _, _, _, hex_iff.mp ⟨va, ha, rfl⟩, hex_iff.mp ⟨vb, hb, rfl⟩,
      hex_iff.mp ⟨vc, hc, rfl⟩, hex_iff.mp ⟨vd, hd, rfl⟩, rfl⟩
  · rintro ⟨_, _, _, _, ma, mb, mc, md, rfl⟩
    obtain ⟨va, ha, rfl⟩ := hex_iff.mpr ma
    obtain ⟨vb, hb, rfl⟩ := hex_iff.mpr mb
    obtain ⟨vc, hc, rfl⟩ := hex_iff.mpr mc
    obtain ⟨vd, hd, rfl⟩ := hex_iff.mpr md
    exact ⟨va, vb, vc, vd, ha, hb, hc, hd, rfl⟩

/-- The characters of a string stand for the same characters in the reader's proofs and the model.

Both leave out a lone surrogate escape. -/
theorem unescapes_iff_chars {cs ds : List Char} : Unescapes cs ds ↔ Rfc8259.Chars cs ds := by
  constructor
  · intro un
    induction un with
    | nil => exact .nil
    | unescaped low quote backslash _ ih => exact .unescaped low quote backslash ih
    | short mem _ ih => exact .short mem ih
    | unicode digits scalar _ ih => exact .unicode (hexDigits_iff.mp digits) scalar ih
    | pair high low h1 h2 h3 h4 _ ih =>
      exact .pair (hexDigits_iff.mp high) (hexDigits_iff.mp low) h1 h2 h3 h4 ih
  · intro chars
    induction chars with
    | nil => exact .nil
    | unescaped low quote backslash _ ih => exact .unescaped low quote backslash ih
    | short mem _ ih => exact .short mem ih
    | unicode digits scalar _ ih => exact .unicode (hexDigits_iff.mpr digits) scalar ih
    | pair high low h1 h2 h3 h4 _ ih =>
      exact .pair (hexDigits_iff.mpr high) (hexDigits_iff.mpr low) h1 h2 h3 h4 ih

/-! ## Numbers -/

/-- A character is a digit of the reader exactly when it is one of the model. -/
private theorem digit_iff {c : Char} : digit c = true ↔ Rfc8259.Digit c := by
  simp [digit, Rfc8259.Digit]

/-- The reader gives digits the value that the model gives them. -/
private theorem foldl_digitStep {ds : List Char} (digits : ∀ c ∈ ds, digit c = true)
    (value : Nat) :
    ds.foldl digitStep value = ds.foldl (fun value c => 10 * value + (c.toNat - 0x30)) value := by
  induction ds generalizing value with
  | nil => rfl
  | cons c ds ih =>
    have low := digits c (by simp)
    simp only [digit, Bool.and_eq_true, decide_eq_true_eq] at low
    have low : '0'.toNat ≤ c.toNat := low.1
    rw [List.foldl_cons, List.foldl_cons, digitStep, Nat.add_sub_assoc low]
    exact ih (fun d mem => digits d (List.mem_cons_of_mem _ mem)) _

/-- The minus sign that may start a number, and the position after it. -/
private def minusSign (p : text.Pos) : Bool × text.Pos :=
  match expect p '-' with
  | some q => (true, q)
  | none => (false, p)

/-- The position after the letter of an exponent, if one comes next. -/
private def marker (p : text.Pos) : Option text.Pos :=
  match expect p 'e' with
  | some q => some q
  | none => expect p 'E'

/-- The sign that may start the digits of an exponent, and the position after it. -/
private def exponentSign (q : text.Pos) : Bool × text.Pos :=
  match expect q '-' with
  | some r => (true, r)
  | none => match expect q '+' with
    | some r => (false, r)
    | none => (false, q)

/-- What the number reader does from the exponent on. -/
private def exponentStage (negative : Bool) (mantissa fractionCount : Nat) (p : text.Pos) :
    Option (Number × text.Pos) := do
  let marker := marker p
  let (exponent, p) ← match marker with
    | some q =>
      let (minus, q) := exponentSign q
      let (value, count, q) := digits q 0 0
      if count = 0 then none else some ((if minus then -(value : Int) else value), q)
    | none => some (0, p)
  return (⟨if negative then -(mantissa : Int) else mantissa, exponent - fractionCount⟩, p)

/-- What the number reader does from the fraction on. -/
private def fractionStage (negative : Bool) (whole : Nat) (p : text.Pos) :
    Option (Number × text.Pos) := do
  let (mantissa, fractionCount, p) ← match expect p '.' with
    | some q =>
      let (value, count, q) := digits q whole 0
      if count = 0 then none else some (value, count, q)
    | none => some (whole, 0, p)
  exponentStage negative mantissa fractionCount p

/-- The number reader reads a sign and the integer part, then goes on from the fraction. -/
private theorem number_eq (p : text.Pos) : number p =
    (let (negative, p) := minusSign p
    let zero := (expect p '0').isSome
    let (whole, wholeCount, p) := digits p 0 0
    if wholeCount = 0 || (zero && wholeCount > 1) then none
    else fractionStage negative whole p) := by
  rfl

/-- A minus sign is read, or none comes next. -/
private theorem minusSign_cases (p : text.Pos) :
    (∃ q, minusSign p = (true, q) ∧ after p = '-' :: after q) ∨
      (minusSign p = (false, p) ∧ (after p).head? ≠ some '-') := by
  unfold minusSign
  rcases expect_cases p '-' with ⟨q, read, eq⟩ | ⟨read, head⟩
  · exact .inl ⟨q, by rw [read], eq⟩
  · exact .inr ⟨by rw [read], head⟩

/-- The letter of an exponent is read, in either case, or none comes next. -/
private theorem marker_cases (p : text.Pos) :
    (∃ letter q, (letter = 'e' ∨ letter = 'E') ∧ marker p = some q ∧
        after p = letter :: after q) ∨
      (marker p = none ∧ (after p).head? ≠ some 'e' ∧ (after p).head? ≠ some 'E') := by
  unfold marker
  rcases expect_cases p 'e' with ⟨q, read, eq⟩ | ⟨read, head⟩
  · exact .inl ⟨'e', q, .inl rfl, by rw [read], eq⟩
  · rcases expect_cases p 'E' with ⟨q, upper, eq⟩ | ⟨upper, headUpper⟩
    · exact .inl ⟨'E', q, .inr rfl, by rw [read, upper], eq⟩
    · exact .inr ⟨by rw [read, upper], head, headUpper⟩

/-- A minus sign or a plus sign is read, or neither comes next. -/
private theorem exponentSign_cases (p : text.Pos) :
    (∃ q, exponentSign p = (true, q) ∧ after p = '-' :: after q) ∨
      (∃ q, exponentSign p = (false, q) ∧ after p = '+' :: after q) ∨
      (exponentSign p = (false, p) ∧ (after p).head? ≠ some '-' ∧ (after p).head? ≠ some '+') := by
  unfold exponentSign
  rcases expect_cases p '-' with ⟨q, read, eq⟩ | ⟨read, head⟩
  · exact .inl ⟨q, by rw [read], eq⟩
  · rcases expect_cases p '+' with ⟨q, plus, eq⟩ | ⟨plus, headPlus⟩
    · exact .inr (.inl ⟨q, by rw [read, plus], eq⟩)
    · exact .inr (.inr ⟨by rw [read, plus], head, headPlus⟩)

/-- The run of digits at a position is one digit or more of the model when it is not empty. -/
private theorem digits_takeWhile {cs : List Char} (some : (cs.takeWhile digit).length ≠ 0) :
    Rfc8259.Digits (cs.takeWhile digit) :=
  ⟨fun empty => some (by rw [empty]; rfl), fun _ mem => digit_iff.mp (List.of_mem_takeWhile mem)⟩

/-- The value that the reader gives a run of digits is its value in the model. -/
private theorem foldl_digitStep_takeWhile (cs : List Char) :
    (cs.takeWhile digit).foldl digitStep 0 = Rfc8259.decimal (cs.takeWhile digit) :=
  foldl_digitStep (fun _ mem => List.of_mem_takeWhile mem) 0

/-- What the reader returns from the exponent on is an exponent of the model. -/
private theorem exponentStage_eq_some {negative : Bool} {mantissa fractionCount : Nat}
    {p q : text.Pos} {n : Number}
    (h : exponentStage negative mantissa fractionCount p = some (n, q)) :
    ∃ e x, Rfc8259.Exp e x ∧ after p = e ++ after q ∧
      n = ⟨if negative then -(mantissa : Int) else mantissa, x - fractionCount⟩ := by
  unfold exponentStage at h
  rcases marker_cases p with ⟨letter, q1, isLetter, marked, eq1⟩ | ⟨marked, -, -⟩
  · obtain ⟨minus, q2, sign, signed⟩ : ∃ minus q2, exponentSign q1 = (minus, q2) ∧
        ((minus = true ∧ after q1 = '-' :: after q2) ∨
          (minus = false ∧ after q1 = '+' :: after q2) ∨ (minus = false ∧ q2 = q1)) := by
      rcases exponentSign_cases q1 with ⟨q2, sign, eq⟩ | ⟨q2, sign, eq⟩ | ⟨sign, -, -⟩
      · exact ⟨true, q2, sign, .inl ⟨rfl, eq⟩⟩
      · exact ⟨false, q2, sign, .inr (.inl ⟨rfl, eq⟩)⟩
      · exact ⟨false, q1, sign, .inr (.inr ⟨rfl, rfl⟩)⟩
    obtain ⟨q3, read, eq3⟩ := digits_eq q2 0 0
    simp only [marked, sign, read, Nat.zero_add] at h
    split at h
    · cases h
    · rename_i some
      simp only [bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have run := List.takeWhile_append_dropWhile (p := digit) (l := after q2)
      rw [← eq3] at run
      rw [foldl_digitStep_takeWhile]
      rcases signed with ⟨rfl, eq2⟩ | ⟨rfl, eq2⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, _, .minus isLetter (digits_takeWhile some),
          by simp [eq1, eq2, run], by simp⟩
      · exact ⟨_, _, .plus isLetter (digits_takeWhile some),
          by simp [eq1, eq2, run], by simp⟩
      · exact ⟨_, _, .unsigned isLetter (digits_takeWhile some),
          by simp [eq1, run], by simp⟩
  · simp only [marked, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], 0, .none, by simp, by simp⟩

/-- What the reader returns from the fraction on is a fraction and an exponent of the model. -/
private theorem fractionStage_eq_some {negative : Bool} {whole : Nat} {p q : text.Pos}
    {n : Number} (h : fractionStage negative whole p = some (n, q)) :
    ∃ f fd e x, Rfc8259.Frac f fd ∧ Rfc8259.Exp e x ∧ after p = f ++ e ++ after q ∧
      (∀ c ∈ fd, digit c = true) ∧
      n = ⟨if negative then -((fd.foldl digitStep whole : Nat) : Int)
        else (fd.foldl digitStep whole : Nat), x - fd.length⟩ := by
  unfold fractionStage at h
  rcases expect_cases p '.' with ⟨q1, read, eq1⟩ | ⟨read, -⟩
  · obtain ⟨q2, readDigits, eq2⟩ := digits_eq q1 whole 0
    simp only [read, readDigits, Nat.zero_add] at h
    split at h
    · cases h
    · rename_i some
      simp only [bind, Option.bind] at h
      obtain ⟨e, x, exp, eq3, rfl⟩ := exponentStage_eq_some h
      have run := List.takeWhile_append_dropWhile (p := digit) (l := after q1)
      rw [← eq2, eq3] at run
      exact ⟨_, _, e, x, .some (digits_takeWhile some), exp, by simp [eq1, run],
        fun _ mem => List.of_mem_takeWhile mem, rfl⟩
  · simp only [read, bind, Option.bind] at h
    obtain ⟨e, x, exp, eq3, rfl⟩ := exponentStage_eq_some h
    exact ⟨[], [], e, x, .none, exp, by simpa using eq3, by simp, by simp⟩

/-- The mantissa that the reader builds is the value of the digits in the model. -/
private theorem foldl_digitStep_append {whole fd : List Char}
    (wholeDigits : ∀ c ∈ whole, digit c = true) (fdDigits : ∀ c ∈ fd, digit c = true) :
    fd.foldl digitStep (whole.foldl digitStep 0) = Rfc8259.decimal (whole ++ fd) := by
  rw [foldl_digitStep fdDigits, foldl_digitStep wholeDigits, Rfc8259.decimal, List.foldl_append]

/-- A number that the reader returns is a number of the model, with its mantissa and exponent. -/
theorem exists_number_of_number_eq_some {p q : text.Pos} {n : Number}
    (h : number p = some (n, q)) :
    ∃ cs, after p = cs ++ after q ∧ Rfc8259.Number cs n.mantissa n.exponent := by
  rw [number_eq] at h
  obtain ⟨negative, p1, sign, eq1⟩ : ∃ negative p1, minusSign p = (negative, p1) ∧
      after p = (if negative then ['-'] else []) ++ after p1 := by
    rcases minusSign_cases p with ⟨q, sign, eq⟩ | ⟨sign, -⟩
    · exact ⟨true, q, sign, by simpa using eq⟩
    · exact ⟨false, p, sign, by simp⟩
  obtain ⟨p2, read, eq2⟩ := digits_eq p1 0 0
  simp only [sign, read, Nat.zero_add] at h
  split at h
  · cases h
  · rename_i ok
    obtain ⟨f, fd, e, x, frac, exp, eq3, fdDigits, rfl⟩ := fractionStage_eq_some h
    have run := List.takeWhile_append_dropWhile (p := digit) (l := after p1)
    rw [← eq2, eq3, List.append_assoc] at run
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, not_and] at ok
    -- The digits read are an integer part: a leading zero is the number zero alone.
    have int : Rfc8259.IntPart ((after p1).takeWhile digit) := by
      by_cases zero : ((after p1).takeWhile digit).head? = some '0'
      · left
        obtain ⟨rest, eq⟩ := List.head?_eq_some_iff.mp zero
        obtain ⟨_, found, -⟩ := expect_of_after (c := '0') (by rw [← run, eq]; rfl)
        have short := ok.2 (by rw [found]; rfl)
        rw [eq] at short ⊢
        simp only [List.length_cons] at short
        rw [List.length_eq_zero_iff.mp (by omega : rest.length = 0)]
      · exact .inr ⟨digits_takeWhile ok.1, zero⟩
    have value := foldl_digitStep_append (whole := (after p1).takeWhile digit)
      (fun _ mem => List.of_mem_takeWhile mem) fdDigits
    cases negative
    · refine ⟨(after p1).takeWhile digit ++ f ++ e, by simp [eq1, run], ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, value]
      exact .positive int frac exp
    · refine ⟨'-' :: (after p1).takeWhile digit ++ f ++ e, by simp [eq1, run], ?_⟩
      simp only [↓reduceIte, value]
      exact .negative int frac exp

/-! ## The reader returns values of the model -/

/-- A value that the reader returns is a value of the model after whitespace. -/
private def ValueSound (text : String) (fuel : Nat) : Prop :=
  ∀ {p q : text.Pos} {v : Value}, value fuel p = some (v, q) →
    ∃ ws cs, Rfc8259.Ws ws ∧ after p = ws ++ cs ++ after q ∧ Rfc8259.Value cs v.toModel

/-- The items that the reader returns for the rest of an array are values of the model.

They come after whitespace and before the closing bracket, and there is none only in `[]`. -/
private def ArraySound (text : String) (fuel : Nat) : Prop :=
  ∀ {p q : text.Pos} {acc items : List Value} {empty : Bool},
    array fuel p acc empty = some (items, q) →
    ∃ ws cs closing rest, Rfc8259.Ws ws ∧ Rfc8259.Structural ']' closing ∧
      after p = ws ++ cs ++ closing ++ after q ∧ items = acc.reverse ++ rest ∧
      ((rest = [] ∧ cs = [] ∧ empty = true) ∨ Rfc8259.Values cs (toModelItems rest))

/-- The members that the reader returns for the rest of an object are members of the model.

They come before the closing brace, and there is none only in `{}`. -/
private def ObjectSound (text : String) (fuel : Nat) : Prop :=
  ∀ {p q : text.Pos} {acc members : List (String × Value)} {empty : Bool},
    object fuel p acc empty = some (members, q) →
    ∃ cs closing rest, Rfc8259.Structural '}' closing ∧
      after p = cs ++ closing ++ after q ∧ members = acc.reverse ++ rest ∧
      ((rest = [] ∧ cs = [] ∧ empty = true) ∨ Rfc8259.Members cs (toModelMembers rest))

/-- One more unit of fuel keeps what the reader of an array returns in the model. -/
private theorem arraySound_succ {n : Nat} (values : ValueSound text n)
    (arrays : ArraySound text n) : ArraySound text (n + 1) := by
  intro p q acc items empty h
  rw [array] at h
  split at h
  · cases h
  · rename_i notEnd
    split at h
    · -- A closing bracket here ends an array without a value.
      rename_i bracket
      split at h
      · rename_i isEmpty
        obtain ⟨rfl, rfl⟩ : acc.reverse = items ∧ p.next notEnd = q := by simpa using h
        refine ⟨[], [], [']'], [], ws_nil, ⟨[], [], ws_nil, ws_nil, rfl⟩, ?_, by simp,
          .inl ⟨rfl, rfl, isEmpty⟩⟩
        rw [after_eq_get_cons notEnd, bracket]
        rfl
      · cases h
    · -- Otherwise a value comes first, then whitespace.
      obtain ⟨⟨item, q1⟩, read, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      obtain ⟨ws, cs1, space, eq1, first⟩ := values read
      obtain ⟨w1, space1, eq2⟩ := exists_ws_skipWhitespace q1
      split at h
      · cases h
      · rename_i notEnd2
        split at h
        · -- A closing bracket ends the array after its last value.
          rename_i bracket
          obtain ⟨rfl, rfl⟩ : (item :: acc).reverse = items ∧ _ = q := by simpa using h
          refine ⟨ws, cs1, w1 ++ [']'], [item], space, ⟨w1, [], space1, ws_nil, rfl⟩, ?_,
            by simp, .inr (.one first)⟩
          rw [eq1, eq2, after_eq_get_cons notEnd2, bracket]
          simp
        · split at h
          · -- A comma, then the other values.
            rename_i comma
            obtain ⟨w2, space2, eq3⟩ :=
              exists_ws_skipWhitespace ((skipWhitespace q1).next notEnd2)
            obtain ⟨ws2, cs2, closing, rest, space3, close, eq4, rfl, more⟩ := arrays h
            rcases more with ⟨-, -, absurd⟩ | more
            · cases absurd
            · refine ⟨ws, cs1 ++ (w1 ++ ',' :: (w2 ++ ws2)) ++ cs2, closing, item :: rest, space,
                close, ?_, by simp,
                .inr (.cons first ⟨w1, w2 ++ ws2, space1, ws_append space2 space3, rfl⟩ more)⟩
              rw [eq1, eq2, after_eq_get_cons notEnd2, comma, eq3, eq4]
              simp
          · cases h

/-- One more unit of fuel keeps what the reader of an object returns in the model. -/
private theorem objectSound_succ {n : Nat} (values : ValueSound text n)
    (objects : ObjectSound text n) : ObjectSound text (n + 1) := by
  intro p q acc members empty h
  rw [object] at h
  split at h
  · cases h
  · rename_i notEnd
    dsimp only at h
    split at h
    · -- A closing brace here ends an object without a member.
      rename_i brace
      split at h
      · rename_i isEmpty
        obtain ⟨rfl, rfl⟩ : acc.reverse = members ∧ p.next notEnd = q := by simpa using h
        refine ⟨[], ['}'], [], ⟨[], [], ws_nil, ws_nil, rfl⟩, ?_, by simp,
          .inl ⟨rfl, rfl, isEmpty⟩⟩
        rw [after_eq_get_cons notEnd, brace]
        rfl
      · cases h
    · split at h
      · -- Otherwise a member comes first: a string, a colon and a value, then whitespace.
        rename_i quote
        obtain ⟨⟨key, q1⟩, readKey, h⟩ := Option.bind_eq_some_iff.mp h
        dsimp only at h
        obtain ⟨ks, name, eq1, chars, rfl⟩ := exists_unescapes_of_string_eq_some n readKey
        obtain ⟨w1, space1, eq2⟩ := exists_ws_skipWhitespace q1
        obtain ⟨q2, eq3, h⟩ := expect_bind h
        obtain ⟨⟨item, q3⟩, readValue, h⟩ := Option.bind_eq_some_iff.mp h
        dsimp only at h
        obtain ⟨w2, cs1, space2, eq4, first⟩ := values readValue
        obtain ⟨w3, space3, eq5⟩ := exists_ws_skipWhitespace q3
        have member := unescapes_iff_chars.mp chars
        have colon : Rfc8259.Structural ':' (w1 ++ ':' :: w2) := ⟨w1, w2, space1, space2, rfl⟩
        split at h
        · cases h
        · rename_i notEnd2
          split at h
          · -- A closing brace ends the object after its last member.
            rename_i brace
            obtain ⟨rfl, rfl⟩ :
                (("" ++ String.ofList name, item) :: acc).reverse = members ∧ _ = q := by
              simpa using h
            refine ⟨'"' :: ks ++ '"' :: (w1 ++ ':' :: w2) ++ cs1, w3 ++ ['}'],
              [("" ++ String.ofList name, item)], ⟨w3, [], space3, ws_nil, rfl⟩, ?_, by simp,
              .inr ?_⟩
            · rw [after_eq_get_cons notEnd, quote, eq1, eq2, eq3, eq4, eq5,
                after_eq_get_cons notEnd2, brace]
              simp
            · simpa [toModelMembers] using Rfc8259.Members.one member colon first
          · split at h
            · -- A comma, then the other members.
              rename_i comma
              obtain ⟨w4, space4, eq6⟩ :=
                exists_ws_skipWhitespace ((skipWhitespace q3).next notEnd2)
              obtain ⟨cs2, closing, rest, close, eq7, rfl, more⟩ := objects h
              rcases more with ⟨-, -, absurd⟩ | more
              · cases absurd
              · refine ⟨'"' :: ks ++ '"' :: (w1 ++ ':' :: w2) ++ cs1 ++ (w3 ++ ',' :: w4) ++ cs2,
                  closing, ("" ++ String.ofList name, item) :: rest, close, ?_, by simp,
                  .inr ?_⟩
                · rw [after_eq_get_cons notEnd, quote, eq1, eq2, eq3, eq4, eq5,
                    after_eq_get_cons notEnd2, comma, eq6, eq7]
                  simp
                · simpa [toModelMembers] using
                    Rfc8259.Members.cons member colon first ⟨w3, w4, space3, space4, rfl⟩ more
            · cases h
      · cases h

/-- One more unit of fuel keeps what the reader of a value returns in the model. -/
private theorem valueSound_succ {n : Nat} (arrays : ArraySound text n)
    (objects : ObjectSound text n) : ValueSound text (n + 1) := by
  intro p q v h
  rw [value] at h
  obtain ⟨w0, space0, eq0⟩ := exists_ws_skipWhitespace p
  dsimp only at h
  split at h
  · cases h
  · rename_i notEnd
    have start := after_eq_get_cons notEnd
    obtain ⟨w1, space1, eq1⟩ := exists_ws_skipWhitespace ((skipWhitespace p).next notEnd)
    split at h
    · -- A string.
      rename_i quote
      obtain ⟨⟨content, q1⟩, readString, h⟩ := Option.bind_eq_some_iff.mp h
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨ks, chars, eq2, un, rfl⟩ := exists_unescapes_of_string_eq_some n readString
      refine ⟨w0, '"' :: ks ++ ['"'], space0, by rw [eq0, start, quote, eq2]; simp, ?_⟩
      simpa [Value.toModel] using Rfc8259.Value.string (unescapes_iff_chars.mp un)
    · split at h
      · -- An object.
        rename_i brace
        obtain ⟨⟨members, q1⟩, readObject, h⟩ := Option.bind_eq_some_iff.mp h
        simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨cs, closing, rest, close, eq2, rfl, more⟩ := objects readObject
        have opening : Rfc8259.Structural '{' ('{' :: w1) := ⟨[], w1, ws_nil, space1, rfl⟩
        rcases more with ⟨rfl, rfl, -⟩ | more
        · refine ⟨w0, '{' :: w1 ++ closing, space0, by rw [eq0, start, brace, eq1, eq2]; simp, ?_⟩
          simpa [Value.toModel, toModelMembers] using Rfc8259.Value.emptyObject opening close
        · refine ⟨w0, '{' :: w1 ++ cs ++ closing, space0,
            by rw [eq0, start, brace, eq1, eq2]; simp, ?_⟩
          simpa [Value.toModel] using Rfc8259.Value.object opening more close
      · split at h
        · -- An array.
          rename_i bracket
          obtain ⟨⟨items, q1⟩, readArray, h⟩ := Option.bind_eq_some_iff.mp h
          simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨w2, cs, closing, rest, space2, close, eq2, rfl, more⟩ := arrays readArray
          have opening : Rfc8259.Structural '[' ('[' :: (w1 ++ w2)) :=
            ⟨[], w1 ++ w2, ws_nil, ws_append space1 space2, rfl⟩
          rcases more with ⟨rfl, rfl, -⟩ | more
          · refine ⟨w0, '[' :: (w1 ++ w2) ++ closing, space0,
              by rw [eq0, start, bracket, eq1, eq2]; simp, ?_⟩
            simpa [Value.toModel, toModelItems] using Rfc8259.Value.emptyArray opening close
          · refine ⟨w0, '[' :: (w1 ++ w2) ++ cs ++ closing, space0,
              by rw [eq0, start, bracket, eq1, eq2]; simp, ?_⟩
            simpa [Value.toModel] using Rfc8259.Value.array opening more close
        · split at h
          · -- The literal name of true.
            rename_i letter
            obtain ⟨q1, e1, h⟩ := expect_bind h
            obtain ⟨q2, e2, h⟩ := expect_bind h
            obtain ⟨q3, e3, h⟩ := expect_bind h
            obtain ⟨rfl, rfl⟩ : Value.bool true = v ∧ q3 = q := by simpa using h
            exact ⟨w0, _, space0, by rw [eq0, start, letter, e1, e2, e3]; simp, .trueName⟩
          · split at h
            · -- The literal name of false.
              rename_i letter
              obtain ⟨q1, e1, h⟩ := expect_bind h
              obtain ⟨q2, e2, h⟩ := expect_bind h
              obtain ⟨q3, e3, h⟩ := expect_bind h
              obtain ⟨q4, e4, h⟩ := expect_bind h
              obtain ⟨rfl, rfl⟩ : Value.bool false = v ∧ q4 = q := by simpa using h
              exact ⟨w0, _, space0, by rw [eq0, start, letter, e1, e2, e3, e4]; simp, .falseName⟩
            · split at h
              · -- The literal name of null.
                rename_i letter
                obtain ⟨q1, e1, h⟩ := expect_bind h
                obtain ⟨q2, e2, h⟩ := expect_bind h
                obtain ⟨q3, e3, h⟩ := expect_bind h
                obtain ⟨rfl, rfl⟩ : Value.null = v ∧ q3 = q := by simpa using h
                exact ⟨w0, _, space0, by rw [eq0, start, letter, e1, e2, e3]; simp, .nullName⟩
              · -- Otherwise a number.
                obtain ⟨⟨num, q1⟩, readNumber, h⟩ := Option.bind_eq_some_iff.mp h
                simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨cs, eq2, isNumber⟩ := exists_number_of_number_eq_some readNumber
                exact ⟨w0, cs, space0, by rw [eq0, eq2]; simp, .number isNumber⟩

/-- At any fuel, what the three readers return is in the model. -/
private theorem sound (text : String) :
    ∀ fuel, ValueSound text fuel ∧ ArraySound text fuel ∧ ObjectSound text fuel
  | 0 => ⟨fun h => by simp [value] at h, fun h => by simp [array] at h,
      fun h => by simp [object] at h⟩
  | n + 1 =>
    have ⟨values, arrays, objects⟩ := sound text n
    ⟨valueSound_succ arrays objects, arraySound_succ values arrays,
      objectSound_succ values objects⟩

/-- When the reader returns a value for a text, the model derives the text with that value. -/
theorem jsonText_of_read {text : String} {v : Value} (h : read text = some v) :
    Rfc8259.JsonText text.toList v.toModel := by
  unfold read at h
  obtain ⟨⟨document, rest⟩, readValue, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · rename_i atEnd
    obtain rfl : document = v := by simpa using h
    obtain ⟨ws, cs, space, eq, isValue⟩ := (sound text _).1 readValue
    obtain ⟨trailing, space2, eq2⟩ := exists_ws_skipWhitespace rest
    rw [atEnd, after_eq_nil_iff.mpr rfl, List.append_nil] at eq2
    exact ⟨ws, cs, trailing, space, isValue, space2, by rw [← after_startPos, eq, eq2]⟩
  · cases h

/-! ## The reader reads the numbers of the model -/

/-- A run that passes a test, then a character that fails it, splits at that character. -/
private theorem takeWhile_dropWhile_append {f : Char → Bool} {run tail : List Char}
    (all : ∀ c ∈ run, f c = true) (stop : ∀ c ∈ tail.head?, f c = false) :
    (run ++ tail).takeWhile f = run ∧ (run ++ tail).dropWhile f = tail := by
  rw [List.takeWhile_append_of_pos all, List.dropWhile_append_of_pos all]
  rcases tail with _ | ⟨c, tail⟩
  · simp
  · have fails : ¬f c = true := by simpa using stop c rfl
    simp [List.takeWhile_cons_of_neg fails, List.dropWhile_cons_of_neg fails]

/-- The next character continues no number: no digit, no decimal point and no exponent letter.

The end of the text continues none either. -/
def EndsNumber (rest : List Char) : Prop :=
  ∀ c ∈ rest.head?, digit c = false ∧ c ≠ '.' ∧ c ≠ 'e' ∧ c ≠ 'E'

/-- The characters that may follow a value: whitespace, a comma, or a closing bracket or brace.

Nothing may follow it at all. -/
private def Follows (rest : List Char) : Prop :=
  ∀ c ∈ rest.head?, whitespace c = true ∨ c = ',' ∨ c = ']' ∨ c = '}'

/-- A character that may follow a value continues no number. -/
private theorem Follows.endsNumber {rest : List Char} (follows : Follows rest) :
    EndsNumber rest := by
  intro c mem
  have cases := follows c mem
  simp only [whitespace, Bool.or_eq_true, decide_eq_true_eq] at cases
  rcases cases with ((((rfl | rfl) | rfl) | rfl) | rfl | rfl | rfl) <;> decide

/-- An exponent of the model starts with no digit and no decimal point. -/
private theorem head_exp {e tail : List Char} {x : Int} (exp : Rfc8259.Exp e x)
    (stop : EndsNumber tail) :
    ∀ c ∈ (e ++ tail).head?, digit c = false ∧ c ≠ '.' := by
  cases exp with
  | none => exact fun c mem => ⟨(stop c mem).1, (stop c mem).2.1⟩
  | unsigned letter _ | plus letter _ | minus letter _ =>
    intro c mem
    obtain rfl : _ = c := by simpa using mem
    rcases letter with rfl | rfl <;> decide

/-- A fraction of the model starts with no digit. -/
private theorem head_frac {f fd tail : List Char} (frac : Rfc8259.Frac f fd)
    (stop : ∀ c ∈ tail.head?, digit c = false ∧ c ≠ '.') :
    ∀ c ∈ (f ++ tail).head?, digit c = false := by
  cases frac with
  | none => exact fun c mem => (stop c mem).1
  | some _ =>
    intro c mem
    obtain rfl : _ = c := by simpa using mem
    decide

/-- The sign of an exponent is read as the model writes it. -/
private theorem exponentSign_of_after {q : text.Pos} {minus : Bool} {sign rest : List Char}
    (signed : (minus = true ∧ sign = ['-']) ∨ (minus = false ∧ sign = ['+']) ∨
      (minus = false ∧ sign = [] ∧ rest.head? ≠ some '-' ∧ rest.head? ≠ some '+'))
    (eq : after q = sign ++ rest) :
    ∃ q2, exponentSign q = (minus, q2) ∧ after q2 = rest := by
  rcases exponentSign_cases q with ⟨q2, read, eq2⟩ | ⟨q2, read, eq2⟩ | ⟨read, head, headPlus⟩
  all_goals first | rw [eq] at eq2 | rw [eq] at head headPlus
  all_goals rcases signed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, noMinus, noPlus⟩ <;> simp_all

/-- From the exponent on, the reader reads an exponent of the model that ends the number. -/
private theorem exponentStage_of_exp {negative : Bool} {mantissa fractionCount : Nat}
    {p : text.Pos} {e tail : List Char} {x : Int} (exp : Rfc8259.Exp e x)
    (eq : after p = e ++ tail)
    (stop : EndsNumber tail) :
    ∃ q, exponentStage negative mantissa fractionCount p =
        some (⟨if negative then -(mantissa : Int) else mantissa, x - fractionCount⟩, q) ∧
      after q = tail := by
  -- The three exponents with digits differ by their sign alone.
  have withDigits : ∀ {letter : Char} {sign ds : List Char} (minus : Bool),
      (letter = 'e' ∨ letter = 'E') → Rfc8259.Digits ds →
      ((minus = true ∧ sign = ['-']) ∨ (minus = false ∧ sign = ['+']) ∨
        (minus = false ∧ sign = [])) →
      after p = letter :: (sign ++ (ds ++ tail)) →
      ∃ q, exponentStage negative mantissa fractionCount p =
          some (⟨if negative then -(mantissa : Int) else mantissa,
            (if minus then -(Rfc8259.decimal ds : Int) else Rfc8259.decimal ds) -
              fractionCount⟩, q) ∧
        after q = tail := by
    intro letter sign ds minus isLetter digits signed eq
    have allDigits : ∀ c ∈ ds, digit c = true := fun c mem => digit_iff.mpr (digits.2 c mem)
    obtain ⟨d, more, rfl⟩ := List.exists_cons_of_ne_nil digits.1
    have first := allDigits d (by simp)
    -- The letter is read.
    obtain ⟨q1, marked, eq1⟩ :
        ∃ q1, marker p = some q1 ∧ after q1 = sign ++ (d :: more ++ tail) := by
      rcases marker_cases p with ⟨other, q1, -, marked, eq1⟩ | ⟨-, lower, upper⟩
      · rw [eq1, List.cons.injEq] at eq
        exact ⟨q1, marked, eq.2⟩
      · rcases isLetter with rfl | rfl <;> simp [eq] at lower upper
    -- The sign is read.
    obtain ⟨q2, sign, eq2⟩ := exponentSign_of_after (minus := minus) (rest := d :: more ++ tail)
      (by
        rcases signed with one | one | ⟨isFalse, empty⟩
        · exact .inl one
        · exact .inr (.inl one)
        · refine .inr (.inr ⟨isFalse, empty, ?_, ?_⟩) <;>
            (simp only [List.cons_append, List.head?_cons, ne_eq, Option.some.injEq]
             rintro rfl
             revert first
             decide)) eq1
    -- The digits are read up to the character that ends the number.
    obtain ⟨q3, read, eq3⟩ := digits_eq q2 0 0
    obtain ⟨taken, dropped⟩ := takeWhile_dropWhile_append allDigits (fun c mem => (stop c mem).1)
    rw [eq2, taken, foldl_digitStep allDigits] at read
    rw [eq2, dropped] at eq3
    refine ⟨q3, ?_, eq3⟩
    unfold exponentStage
    have some : ¬(0 + (d :: more).length = 0) := by simp
    simp only [marked, sign, read, some, ↓reduceIte]
    rfl
  cases exp with
  | none =>
    have marked : marker p = none := by
      rcases marker_cases p with ⟨letter, q, isLetter, -, eq1⟩ | ⟨marked, -, -⟩
      · have := stop letter (by rw [List.nil_append] at eq; rw [← eq, eq1]; rfl)
        rcases isLetter with rfl | rfl <;> simp at this
      · exact marked
    exact ⟨p, by simp only [exponentStage, marked]; rfl, by simpa using eq⟩
  | unsigned letter digits =>
    simpa using withDigits (sign := []) false letter digits (.inr (.inr ⟨rfl, rfl⟩))
      (by simpa using eq)
  | plus letter digits =>
    simpa using withDigits (sign := ['+']) false letter digits (.inr (.inl ⟨rfl, rfl⟩))
      (by simpa using eq)
  | minus letter digits =>
    simpa using withDigits (sign := ['-']) true letter digits (.inl ⟨rfl, rfl⟩) (by simpa using eq)

/-- From the fraction on, the reader reads a fraction and an exponent of the model. -/
private theorem fractionStage_of_frac {negative : Bool} {whole : Nat} {p : text.Pos}
    {f fd e tail : List Char} {x : Int} (frac : Rfc8259.Frac f fd) (exp : Rfc8259.Exp e x)
    (eq : after p = f ++ (e ++ tail))
    (stop : EndsNumber tail) :
    ∃ q, fractionStage negative whole p =
        some (⟨if negative then -((fd.foldl digitStep whole : Nat) : Int)
          else (fd.foldl digitStep whole : Nat), x - fd.length⟩, q) ∧
      after q = tail := by
  have next := head_exp exp stop
  unfold fractionStage
  cases frac with
  | none =>
    have read : expect p '.' = none := expect_eq_none fun head => by
      rw [eq, List.nil_append] at head
      exact (next '.' head).2 rfl
    obtain ⟨q, rest, eq3⟩ := exponentStage_of_exp (negative := negative) (mantissa := whole)
      (fractionCount := 0) exp (by simpa using eq) stop
    exact ⟨q, by simp only [read]; exact rest, eq3⟩
  | some digits =>
    have allDigits : ∀ c ∈ fd, digit c = true := fun c mem => digit_iff.mpr (digits.2 c mem)
    obtain ⟨q1, read, eq1⟩ :=
      expect_of_after (by simpa using eq : after p = '.' :: (fd ++ (e ++ tail)))
    obtain ⟨q2, readDigits, eq2⟩ := digits_eq q1 whole 0
    obtain ⟨taken, dropped⟩ := takeWhile_dropWhile_append allDigits (fun c mem => (next c mem).1)
    rw [eq1, taken] at readDigits
    rw [eq1, dropped] at eq2
    obtain ⟨q, rest, eq3⟩ := exponentStage_of_exp (negative := negative)
      (mantissa := fd.foldl digitStep whole) (fractionCount := fd.length) exp eq2 stop
    have some : fd.length ≠ 0 := fun empty => digits.1 (List.length_eq_zero_iff.mp empty)
    exact ⟨q, by simp only [read, readDigits, Nat.zero_add, some, ↓reduceIte]; exact rest, eq3⟩

/-- The digits of an integer part of the model are digits of the reader. -/
private theorem digit_of_intPart {ds : List Char} (int : Rfc8259.IntPart ds) :
    ∀ c ∈ ds, digit c = true := by
  rcases int with rfl | ⟨digits, -⟩
  · simp [digit]
  · exact fun c mem => digit_iff.mpr (digits.2 c mem)

/-- The reader reads a number of the model when the next character continues no number. -/
theorem number_eq_some_of_number {p : text.Pos} {cs rest : List Char} {mantissa exponent : Int}
    (number : Rfc8259.Number cs mantissa exponent) (eq : after p = cs ++ rest)
    -- Assume the character after the number is no digit, decimal point or exponent letter.
    (stop : EndsNumber rest) :
    ∃ q, Json.number p = some (⟨mantissa, exponent⟩, q) ∧ after q = rest := by
  -- Both cases of the sign read one way.
  obtain ⟨negative, whole, f, fd, e, x, int, frac, exp, rfl, rfl, rfl⟩ :
      ∃ (negative : Bool) (whole f fd e : List Char) (x : Int),
      Rfc8259.IntPart whole ∧ Rfc8259.Frac f fd ∧ Rfc8259.Exp e x ∧
      cs = (if negative then ['-'] else []) ++ (whole ++ (f ++ e)) ∧
      mantissa = (if negative then -(Rfc8259.decimal (whole ++ fd) : Int)
        else Rfc8259.decimal (whole ++ fd)) ∧ exponent = x - fd.length := by
    cases number with
    | positive int frac exp => exact ⟨false, _, _, _, _, _, int, frac, exp, by simp, rfl, rfl⟩
    | negative int frac exp => exact ⟨true, _, _, _, _, _, int, frac, exp, by simp, rfl, rfl⟩
  have wholeDigits := digit_of_intPart int
  have fdDigits : ∀ c ∈ fd, digit c = true := by
    cases frac with
    | none => simp
    | some digits => exact fun c mem => digit_iff.mpr (digits.2 c mem)
  obtain ⟨d, more, rfl⟩ : ∃ d more, whole = d :: more := by
    rcases int with rfl | ⟨digits, -⟩
    · exact ⟨_, _, rfl⟩
    · exact List.exists_cons_of_ne_nil digits.1
  have first := wholeDigits d (by simp)
  -- The sign is read.
  obtain ⟨p1, sign, eq1⟩ : ∃ p1, minusSign p = (negative, p1) ∧
      after p1 = d :: more ++ (f ++ (e ++ rest)) := by
    rcases minusSign_cases p with ⟨q, sign, eq2⟩ | ⟨sign, head⟩
    · cases negative
      · rw [eq] at eq2
        simp only [Bool.false_eq_true, ite_false, List.nil_append, List.cons_append,
          List.cons.injEq] at eq2
        have minus : digit '-' = true := by simpa [eq2.1] using first
        exact absurd minus (by decide)
      · rw [eq] at eq2
        exact ⟨q, sign, by simpa using eq2.symm⟩
    · cases negative
      · exact ⟨p, sign, by simpa using eq⟩
      · simp [eq] at head
  -- The digits of the integer part are read up to the fraction, the exponent or the end.
  obtain ⟨p2, read, eq2⟩ := digits_eq p1 0 0
  obtain ⟨taken, dropped⟩ := takeWhile_dropWhile_append (tail := f ++ (e ++ rest)) wholeDigits
    (head_frac frac (head_exp exp stop))
  rw [eq1, taken] at read
  rw [eq1, dropped] at eq2
  -- A leading zero is the number zero alone.
  have lead : ((expect p1 '0').isSome && decide ((d :: more).length > 1)) = false := by
    rcases int with one | ⟨-, head⟩
    · obtain ⟨-, rfl⟩ := List.cons.inj one
      simp
    · rw [expect_eq_none (by rw [eq1]; simpa using head)]
      rfl
  obtain ⟨q, stage, eq3⟩ := fractionStage_of_frac (negative := negative)
    (whole := (d :: more).foldl digitStep 0) frac exp eq2 stop
  refine ⟨q, ?_, eq3⟩
  rw [number_eq]
  have some : decide ((d :: more).length = 0) = false := by simp
  simp only [sign, read, Nat.zero_add, lead, some, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
    stage, foldl_digitStep_append wholeDigits fdDigits]

/-! ## The reader reads the texts of the model -/

/-- Dropping whitespace twice drops no more than dropping it once. -/
private theorem dropWhile_dropWhile_ws (cs : List Char) :
    (cs.dropWhile whitespace).dropWhile whitespace = cs.dropWhile whitespace := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases space : whitespace c = true
    · simp [space, ih]
    · simp [space]

/-- Whitespace of the model, a character that is none, then any characters: dropping stops there. -/
private theorem dropWhile_structural {c : Char} {before tail : List Char}
    (space : Rfc8259.Ws before) (mark : whitespace c = false) :
    (before ++ c :: tail).dropWhile whitespace = c :: tail := by
  rw [dropWhile_ws_append space, List.dropWhile_cons_of_neg (by simp [mark])]

/-- A separator or a closing character of the model, with its whitespace, may follow a value. -/
private theorem follows_structural {c : Char} {before tail : List Char}
    (space : Rfc8259.Ws before) (mark : c = ',' ∨ c = ']' ∨ c = '}') :
    Follows (before ++ c :: tail) := by
  intro head mem
  cases before with
  | nil =>
    obtain rfl : c = head := by simpa using mem
    exact .inr mark
  | cons first _ =>
    obtain rfl : first = head := by simpa using mem
    exact .inl (ws_iff.mp space _ (by simp))

/-- A number of the model starts with a minus sign or a digit. -/
private theorem head_number {cs : List Char} {mantissa exponent : Int}
    (number : Rfc8259.Number cs mantissa exponent) :
    ∃ c tail, cs = c :: tail ∧ (c = '-' ∨ digit c = true) := by
  cases number with
  | positive int _ _ =>
    rcases int with rfl | ⟨some, -⟩
    · exact ⟨'0', _, rfl, .inr (by decide)⟩
    · obtain ⟨d, more, eq⟩ := List.exists_cons_of_ne_nil some.1
      subst eq
      exact ⟨d, _, rfl, .inr (digit_iff.mpr (some.2 d (by simp)))⟩
  | negative _ _ _ => exact ⟨'-', _, rfl, .inl rfl⟩

/-- A minus sign or a digit is no whitespace and starts no other value, and it closes no array. -/
private theorem starts_number {c : Char} (start : c = '-' ∨ digit c = true) :
    whitespace c = false ∧ c ≠ '"' ∧ c ≠ '{' ∧ c ≠ '[' ∧ c ≠ 't' ∧ c ≠ 'f' ∧ c ≠ 'n' ∧
      c ≠ ']' := by
  rcases start with rfl | isDigit
  · decide
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · cases space : whitespace c with
      | false => rfl
      | true =>
        simp only [whitespace, Bool.or_eq_true, decide_eq_true_eq] at space
        rcases space with ((rfl | rfl) | rfl) | rfl <;> exact absurd isDigit (by decide)
    all_goals
      rintro rfl
      exact absurd isDigit (by decide)

/-- After whitespace, a value of the model starts with a character that closes no array. -/
private theorem head_value {cs : List Char} {m : Rfc8259.Json} (isValue : Rfc8259.Value cs m)
    (tail : List Char) :
    ∃ c rest, (cs ++ tail).dropWhile whitespace = c :: rest ∧ c ≠ ']' := by
  cases isValue with
  | nullName | trueName | falseName => exact ⟨_, _, rfl, by decide⟩
  | number isNumber =>
    obtain ⟨c, more, rfl, start⟩ := head_number isNumber
    exact ⟨c, _, List.dropWhile_cons_of_neg (by simp [(starts_number start).1]),
      (starts_number start).2.2.2.2.2.2.2⟩
  | string _ => exact ⟨'"', _, rfl, by decide⟩
  | emptyArray begin _ | array begin _ _ | emptyObject begin _ | object begin _ _ =>
    obtain ⟨before, after, space, -, rfl⟩ := begin
    exact ⟨_, _, by simp only [List.append_assoc, List.cons_append]
                    exact dropWhile_structural space (by decide), by decide⟩

/-- The members of an object of the model start with a quotation mark. -/
private theorem head_members {cs : List Char} {ms : List (List Char × Rfc8259.Json)}
    (members : Rfc8259.Members cs ms) : ∃ tail, cs = '"' :: tail := by
  cases members with
  | one _ _ _ | cons _ _ _ _ _ => exact ⟨_, rfl⟩

/-- The characters after the next position are one fewer. -/
private theorem length_after_next {p : text.Pos} (notEnd : p ≠ text.endPos) :
    (after p).length = (after (p.next notEnd)).length + 1 := by
  rw [after_eq_get_cons notEnd, List.length_cons]

/-- Skipping whitespace leaves no more characters. -/
private theorem length_after_skipWhitespace_le (p : text.Pos) :
    (after (skipWhitespace p)).length ≤ (after p).length := by
  rw [after_skipWhitespace]
  exact (List.dropWhile_sublist _).length_le

/-- A value that is read leaves fewer characters. -/
private theorem length_after_lt_of_value {fuel : Nat} {p q : text.Pos} {v : Value}
    (h : value fuel p = some (v, q)) : (after q).length < (after p).length := by
  obtain ⟨ws, cs, -, eq, isValue⟩ := (sound text fuel).1 h
  obtain ⟨c, rest, head, -⟩ := head_value isValue []
  have some : cs ≠ [] := by
    rintro rfl
    simp at head
  rw [eq]
  have := List.length_pos_iff.mpr some
  simp only [List.length_append]
  omega

/-- The reader reads each value of the model, up to whitespace before it.

It needs a character after the value that may follow one, and fuel above twice what is left. -/
private def ValueComplete (text : String) (fuel : Nat) : Prop :=
  ∀ {p : text.Pos} {cs rest : List Char} {m : Rfc8259.Json}, Rfc8259.Value cs m →
    (after p).dropWhile whitespace = (cs ++ rest).dropWhile whitespace → Follows rest →
    2 * (after p).length < fuel →
    ∃ v q trailing, value fuel p = some (v, q) ∧ v.toModel = m ∧ Rfc8259.Ws trailing ∧
      after q = trailing ++ rest

/-- The reader of an array reads the values of the model up to the closing bracket. -/
private def ArrayComplete (text : String) (fuel : Nat) : Prop :=
  ∀ {p : text.Pos} {cs closing rest : List Char} {ms : List Rfc8259.Json} {acc : List Value}
    {empty : Bool}, Rfc8259.Values cs ms → Rfc8259.Structural ']' closing →
    after p = (cs ++ (closing ++ rest)).dropWhile whitespace → 2 * (after p).length + 1 < fuel →
    ∃ items q trailing, array fuel p acc empty = some (acc.reverse ++ items, q) ∧
      toModelItems items = ms ∧ Rfc8259.Ws trailing ∧ after q = trailing ++ rest

/-- The reader of an object reads the members of the model up to the closing brace. -/
private def ObjectComplete (text : String) (fuel : Nat) : Prop :=
  ∀ {p : text.Pos} {cs closing rest : List Char} {ms : List (List Char × Rfc8259.Json)}
    {acc : List (String × Value)} {empty : Bool}, Rfc8259.Members cs ms →
    Rfc8259.Structural '}' closing → after p = cs ++ (closing ++ rest) →
    2 * (after p).length + 1 < fuel →
    ∃ members q trailing, object fuel p acc empty = some (acc.reverse ++ members, q) ∧
      toModelMembers members = ms ∧ Rfc8259.Ws trailing ∧ after q = trailing ++ rest

/-- One more unit of fuel lets the reader of an array read values of the model. -/
private theorem arrayComplete_succ {n : Nat} (values : ValueComplete text n)
    (arrays : ArrayComplete text n) : ArrayComplete text (n + 1) := by
  intro p cs closing rest ms acc empty inner finish eq fuel
  obtain ⟨before, trailing, spaceBefore, spaceTrailing, rfl⟩ := finish
  -- The first value is read, and it starts with no closing bracket.
  have first : ∀ {cs1 tail : List Char} {m : Rfc8259.Json}, Rfc8259.Value cs1 m →
      after p = (cs1 ++ tail).dropWhile whitespace → Follows tail →
      ∃ (notEnd : p ≠ text.endPos) (v : Value) (q : text.Pos) (space : List Char),
        p.get notEnd ≠ ']' ∧ value n p = some (v, q) ∧ v.toModel = m ∧ Rfc8259.Ws space ∧
          after q = space ++ tail := by
    intro cs1 tail m isValue eq1 follows
    obtain ⟨c, more, head, open_⟩ := head_value isValue tail
    obtain ⟨notEnd, letter, -⟩ := after_eq_cons (eq1.trans head)
    obtain ⟨v, q, space, read, model, isSpace, eq2⟩ := values isValue
      (by rw [eq1, dropWhile_dropWhile_ws]) follows (by omega)
    exact ⟨notEnd, v, q, space, letter ▸ open_, read, model, isSpace, eq2⟩
  cases inner with
  | one isValue =>
    obtain ⟨notEnd, v, q1, space, open_, read, model, isSpace, eq1⟩ := first isValue eq
      (by simpa using follows_structural (tail := trailing ++ rest) spaceBefore (.inr (.inl rfl)))
    have eq2 : after (skipWhitespace q1) = ']' :: (trailing ++ rest) := by
      rw [after_skipWhitespace, eq1, dropWhile_ws_append isSpace, List.append_assoc,
        List.cons_append, dropWhile_structural spaceBefore (by decide)]
    obtain ⟨notEnd2, bracket, eq3⟩ := after_eq_cons eq2
    refine ⟨[v], _, trailing, ?_, by simp [toModelItems, model], spaceTrailing, eq3⟩
    rw [array]
    simp [notEnd, open_, read, notEnd2, bracket, bind, Option.bind]
  | cons isValue comma others =>
    obtain ⟨before2, after2, spaceBefore2, spaceAfter2, rfl⟩ := comma
    simp only [List.append_assoc, List.cons_append] at eq
    obtain ⟨notEnd, v, q1, space, open_, read, model, isSpace, eq1⟩ := first isValue eq
      (follows_structural spaceBefore2 (.inl rfl))
    have eq2 := after_skipWhitespace q1
    rw [eq1, dropWhile_ws_append isSpace, dropWhile_structural spaceBefore2 (by decide)] at eq2
    obtain ⟨notEnd2, isComma, eq3⟩ := after_eq_cons eq2
    have eq4 := after_skipWhitespace ((skipWhitespace q1).next notEnd2)
    rw [eq3, dropWhile_ws_append spaceAfter2] at eq4
    have shorter := length_after_lt_of_value read
    have skipped := length_after_skipWhitespace_le q1
    have stepped := length_after_next notEnd2
    have skippedAgain := length_after_skipWhitespace_le ((skipWhitespace q1).next notEnd2)
    obtain ⟨items, q, space2, readRest, modelRest, isSpace2, eq5⟩ := arrays (acc := v :: acc)
      (empty := false) others ⟨before, trailing, spaceBefore, spaceTrailing, rfl⟩
      (by simpa using eq4) (by omega)
    refine ⟨v :: items, q, space2, ?_, by simp [toModelItems, model, modelRest], isSpace2, eq5⟩
    rw [array]
    simp [notEnd, open_, read, notEnd2, isComma, readRest, bind, Option.bind]

/-- One more unit of fuel lets the reader of an object read members of the model. -/
private theorem objectComplete_succ {n : Nat} (values : ValueComplete text n)
    (objects : ObjectComplete text n) : ObjectComplete text (n + 1) := by
  intro p cs closing rest ms acc empty inner finish eq fuel
  obtain ⟨before, trailing, spaceBefore, spaceTrailing, rfl⟩ := finish
  -- A member is read: its name, the colon and its value.
  have member : ∀ {ks name colon cs1 tail : List Char} {m : Rfc8259.Json},
      Rfc8259.Chars ks name → Rfc8259.Structural ':' colon → Rfc8259.Value cs1 m →
      after p = '"' :: (ks ++ '"' :: (colon ++ (cs1 ++ tail))) → Follows tail →
      ∃ (notEnd : p ≠ text.endPos) (q1 q2 q3 : text.Pos) (v : Value) (space : List Char),
        p.get notEnd = '"' ∧ string n (p.next notEnd) "" = some ("" ++ String.ofList name, q1) ∧
          expect (skipWhitespace q1) ':' = some q2 ∧ value n q2 = some (v, q3) ∧ v.toModel = m ∧
          Rfc8259.Ws space ∧ after q3 = space ++ tail := by
    intro ks name colon cs1 tail m key separator isValue eq1 follows
    obtain ⟨beforeColon, afterColon, spaceBeforeColon, spaceAfterColon, rfl⟩ := separator
    obtain ⟨notEnd, quote, eq2⟩ := after_eq_cons eq1
    have length := congrArg List.length eq1
    simp only [List.length_cons, List.length_append] at length
    obtain ⟨q1, eq3, readKey⟩ := string_of_unescapes (unescapes_iff_chars.mpr key) (fuel := n)
      (acc := "") (by omega) eq2
    have eq4 := after_skipWhitespace q1
    rw [eq3, List.append_assoc, List.cons_append,
      dropWhile_structural spaceBeforeColon (by decide)] at eq4
    obtain ⟨q2, readColon, eq5⟩ := expect_of_after eq4
    have length2 := congrArg List.length eq5
    simp only [List.length_append] at length2
    obtain ⟨v, q3, space, read, model, isSpace, eq6⟩ := values isValue
      (by rw [eq5, dropWhile_ws_append spaceAfterColon]) follows (by omega)
    exact ⟨notEnd, q1, q2, q3, v, space, quote, readKey, readColon, read, model, isSpace, eq6⟩
  cases inner with
  | @one ks name colon cs1 m key separator isValue =>
    have followsClose : Follows (before ++ '}' :: (trailing ++ rest)) :=
      follows_structural spaceBefore (.inr (.inr rfl))
    obtain ⟨notEnd, q1, q2, q3, v, space, quote, readKey, readColon, read, model, isSpace, eq1⟩ :=
      member key separator isValue (by simpa using eq) followsClose
    have eq2 := after_skipWhitespace q3
    rw [eq1, dropWhile_ws_append isSpace, dropWhile_structural spaceBefore (by decide)] at eq2
    obtain ⟨notEnd2, brace, eq3⟩ := after_eq_cons eq2
    refine ⟨[("" ++ String.ofList name, v)], _, trailing, ?_, by simp [toModelMembers, model],
      spaceTrailing, eq3⟩
    rw [object]
    simp [notEnd, quote, readKey, readColon, read, notEnd2, brace, bind, Option.bind]
  | @cons ks name colon cs1 separator restText m members key nameSeparator isValue comma others =>
    obtain ⟨before2, after2, spaceBefore2, spaceAfter2, rfl⟩ := comma
    obtain ⟨more, rfl⟩ := head_members others
    obtain ⟨notEnd, q1, q2, q3, v, space, quote, readKey, readColon, read, model, isSpace, eq1⟩ :=
      member
        (tail := before2 ++ ',' :: (after2 ++ ('"' :: more ++ (before ++ '}' :: trailing ++ rest))))
        key nameSeparator isValue (by simpa using eq)
        (follows_structural spaceBefore2 (.inl rfl))
    have eq2 := after_skipWhitespace q3
    rw [eq1, dropWhile_ws_append isSpace, dropWhile_structural spaceBefore2 (by decide)] at eq2
    obtain ⟨notEnd2, isComma, eq3⟩ := after_eq_cons eq2
    have eq4 := after_skipWhitespace ((skipWhitespace q3).next notEnd2)
    rw [eq3, dropWhile_ws_append spaceAfter2, List.cons_append,
      List.dropWhile_cons_of_neg (by decide)] at eq4
    have shorter := length_after_lt_of_value read
    have length := congrArg List.length eq
    have length2 := congrArg List.length eq4
    simp only [List.length_cons, List.length_append] at length length2
    obtain ⟨rest2, q, space2, readRest, modelRest, isSpace2, eq5⟩ := objects
      (acc := ("" ++ String.ofList name, v) :: acc) (empty := false) others
      ⟨before, trailing, spaceBefore, spaceTrailing, rfl⟩ (by simpa using eq4) (by omega)
    refine ⟨("" ++ String.ofList name, v) :: rest2, q, space2, ?_,
      by simp [toModelMembers, model, modelRest], isSpace2, eq5⟩
    rw [object]
    simpa [notEnd, quote, readKey, readColon, read, notEnd2, isComma, bind, Option.bind] using
      readRest

/-- One more unit of fuel lets the reader of a value read values of the model. -/
private theorem valueComplete_succ {n : Nat} (arrays : ArrayComplete text n)
    (objects : ObjectComplete text n) : ValueComplete text (n + 1) := by
  intro p cs rest m isValue eq follows fuel
  rw [← after_skipWhitespace] at eq
  have skipped := length_after_skipWhitespace_le p
  rw [value]
  cases isValue with
  | nullName =>
    obtain ⟨notEnd, letter, eq0⟩ := after_eq_cons eq
    obtain ⟨q1, read1, eq1⟩ := expect_of_after eq0
    obtain ⟨q2, read2, eq2⟩ := expect_of_after eq1
    obtain ⟨q3, read3, eq3⟩ := expect_of_after eq2
    exact ⟨.null, q3, [], by simp [notEnd, letter, read1, read2, read3, bind, Option.bind], rfl,
      ws_nil, eq3⟩
  | trueName =>
    obtain ⟨notEnd, letter, eq0⟩ := after_eq_cons eq
    obtain ⟨q1, read1, eq1⟩ := expect_of_after eq0
    obtain ⟨q2, read2, eq2⟩ := expect_of_after eq1
    obtain ⟨q3, read3, eq3⟩ := expect_of_after eq2
    exact ⟨.bool true, q3, [], by simp [notEnd, letter, read1, read2, read3, bind, Option.bind],
      rfl, ws_nil, eq3⟩
  | falseName =>
    obtain ⟨notEnd, letter, eq0⟩ := after_eq_cons eq
    obtain ⟨q1, read1, eq1⟩ := expect_of_after eq0
    obtain ⟨q2, read2, eq2⟩ := expect_of_after eq1
    obtain ⟨q3, read3, eq3⟩ := expect_of_after eq2
    obtain ⟨q4, read4, eq4⟩ := expect_of_after eq3
    exact ⟨.bool false, q4, [],
      by simp [notEnd, letter, read1, read2, read3, read4, bind, Option.bind], rfl, ws_nil, eq4⟩
  | @number _ mantissa exponent isNumber =>
    obtain ⟨c, more, rfl, start⟩ := head_number isNumber
    obtain ⟨space, quote, brace, bracket, t, f, n', -⟩ := starts_number start
    rw [List.cons_append, List.dropWhile_cons_of_neg (by simp [space])] at eq
    obtain ⟨notEnd, letter, -⟩ := after_eq_cons eq
    obtain ⟨q, read, eq1⟩ :=
      number_eq_some_of_number isNumber (by simpa using eq) follows.endsNumber
    exact ⟨.num ⟨mantissa, exponent⟩, q, [],
      by simp [notEnd, letter, quote, brace, bracket, t, f, n', read, bind, Option.bind], rfl,
      ws_nil, eq1⟩
  | @string ks chars inner =>
    rw [List.cons_append, List.cons_append, List.dropWhile_cons_of_neg (by decide)] at eq
    obtain ⟨notEnd, letter, eq0⟩ := after_eq_cons eq
    have length := congrArg List.length eq
    simp only [List.length_cons, List.length_append] at length
    obtain ⟨q, eq1, read⟩ := string_of_unescapes (unescapes_iff_chars.mpr inner) (fuel := n)
      (acc := "") (X := rest) (by omega) (by simpa using eq0)
    exact ⟨.str ("" ++ String.ofList chars), q, [],
      by simp [notEnd, letter, read, bind, Option.bind], by simp [Value.toModel], ws_nil, eq1⟩
  | emptyArray begin finish =>
    obtain ⟨before, afterOpen, spaceBefore, spaceAfterOpen, rfl⟩ := begin
    obtain ⟨beforeClose, trailing, spaceBeforeClose, spaceTrailing, rfl⟩ := finish
    simp only [List.append_assoc, List.cons_append] at eq
    rw [dropWhile_structural spaceBefore (by decide)] at eq
    obtain ⟨notEnd, letter, eq0⟩ := after_eq_cons eq
    have eq1 := after_skipWhitespace ((skipWhitespace p).next notEnd)
    rw [eq0, dropWhile_ws_append spaceAfterOpen,
      dropWhile_structural spaceBeforeClose (by decide)] at eq1
    obtain ⟨notEnd2, bracket, eq2⟩ := after_eq_cons eq1
    have stepped := length_after_next notEnd
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact ⟨.arr [], _, trailing,
      by simp [notEnd, letter, array, notEnd2, bracket, bind, Option.bind],
      by simp [Value.toModel, toModelItems], spaceTrailing, eq2⟩
  | array begin inner finish =>
    obtain ⟨before, afterOpen, spaceBefore, spaceAfterOpen, rfl⟩ := begin
    simp only [List.append_assoc, List.cons_append] at eq
    rw [dropWhile_structural spaceBefore (by decide)] at eq
    obtain ⟨notEnd, letter, eq0⟩ := after_eq_cons eq
    have eq1 := after_skipWhitespace ((skipWhitespace p).next notEnd)
    rw [eq0, dropWhile_ws_append spaceAfterOpen] at eq1
    have stepped := length_after_next notEnd
    have skippedAgain := length_after_skipWhitespace_le ((skipWhitespace p).next notEnd)
    obtain ⟨items, q, space, read, model, isSpace, eq2⟩ := arrays (acc := []) (empty := true)
      inner finish eq1 (by omega)
    exact ⟨.arr items, q, space, by simp [notEnd, letter, read, bind, Option.bind],
      by simp [Value.toModel, model], isSpace, eq2⟩
  | emptyObject begin finish =>
    obtain ⟨before, afterOpen, spaceBefore, spaceAfterOpen, rfl⟩ := begin
    obtain ⟨beforeClose, trailing, spaceBeforeClose, spaceTrailing, rfl⟩ := finish
    simp only [List.append_assoc, List.cons_append] at eq
    rw [dropWhile_structural spaceBefore (by decide)] at eq
    obtain ⟨notEnd, letter, eq0⟩ := after_eq_cons eq
    have eq1 := after_skipWhitespace ((skipWhitespace p).next notEnd)
    rw [eq0, dropWhile_ws_append spaceAfterOpen,
      dropWhile_structural spaceBeforeClose (by decide)] at eq1
    obtain ⟨notEnd2, brace, eq2⟩ := after_eq_cons eq1
    have stepped := length_after_next notEnd
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact ⟨.obj [], _, trailing,
      by simp [notEnd, letter, object, notEnd2, brace, bind, Option.bind],
      by simp [Value.toModel, toModelMembers], spaceTrailing, eq2⟩
  | object begin inner finish =>
    obtain ⟨before, afterOpen, spaceBefore, spaceAfterOpen, rfl⟩ := begin
    obtain ⟨more, rfl⟩ := head_members inner
    simp only [List.append_assoc, List.cons_append] at eq
    rw [dropWhile_structural spaceBefore (by decide)] at eq
    obtain ⟨notEnd, letter, eq0⟩ := after_eq_cons eq
    have eq1 := after_skipWhitespace ((skipWhitespace p).next notEnd)
    rw [eq0, dropWhile_ws_append spaceAfterOpen, List.dropWhile_cons_of_neg (by decide)] at eq1
    have stepped := length_after_next notEnd
    have skippedAgain := length_after_skipWhitespace_le ((skipWhitespace p).next notEnd)
    obtain ⟨members, q, space, read, model, isSpace, eq2⟩ := objects (acc := []) (empty := true)
      inner finish (by simpa using eq1) (by omega)
    exact ⟨.obj members, q, space, by simp [notEnd, letter, read, bind, Option.bind],
      by simp [Value.toModel, model], isSpace, eq2⟩

/-- At any fuel, the three readers read what the model derives. -/
private theorem complete (text : String) :
    ∀ fuel, ValueComplete text fuel ∧ ArrayComplete text fuel ∧ ObjectComplete text fuel
  | 0 => ⟨fun _ _ _ fuel => by omega, fun _ _ _ fuel => by omega, fun _ _ _ fuel => by omega⟩
  | n + 1 =>
    have ⟨values, arrays, objects⟩ := complete text n
    ⟨valueComplete_succ arrays objects, arrayComplete_succ values arrays,
      objectComplete_succ values objects⟩

/-- The reader returns a value for each text of the model: the value that the model derives. -/
theorem exists_read_of_jsonText {text : String} {m : Rfc8259.Json}
    (derives : Rfc8259.JsonText text.toList m) : ∃ v, read text = some v ∧ v.toModel = m := by
  obtain ⟨before, body, trailing, spaceBefore, isValue, spaceTrailing, eq⟩ := derives
  -- Whitespace alone follows the value, and the fuel is above twice the length of the text.
  have follows : Follows trailing := fun c mem =>
    .inl (ws_iff.mp spaceTrailing c (List.mem_of_mem_head? mem))
  obtain ⟨found, q, space, readValue, model, isSpace, eq1⟩ :=
    (complete text (2 * text.length + 1)).1 isValue
    (p := text.startPos) (rest := trailing)
    (by rw [after_startPos, eq, List.append_assoc, dropWhile_ws_append spaceBefore]) follows
    (by rw [after_startPos, String.length_toList]; omega)
  have atEnd : skipWhitespace q = text.endPos := by
    rw [← after_eq_nil_iff, after_skipWhitespace, eq1]
    simpa using dropWhile_ws_append (ws_append isSpace spaceTrailing) []
  exact ⟨found, by simp [read, readValue, atEnd, bind, Option.bind], model⟩

/-- The model derives a text with at most one value. -/
theorem jsonText_unique {cs : List Char} {m1 m2 : Rfc8259.Json}
    (first : Rfc8259.JsonText cs m1) (second : Rfc8259.JsonText cs m2) : m1 = m2 := by
  obtain ⟨v1, read1, rfl⟩ :=
    exists_read_of_jsonText (text := String.ofList cs) (by simpa using first)
  obtain ⟨v2, read2, rfl⟩ :=
    exists_read_of_jsonText (text := String.ofList cs) (by simpa using second)
  rw [read1, Option.some.injEq] at read2
  rw [read2]

/-- The reader returns a value for a text exactly when the model derives the text with it. -/
theorem read_eq_some_iff {text : String} {v : Value} :
    read text = some v ↔ Rfc8259.JsonText text.toList v.toModel := by
  refine ⟨jsonText_of_read, fun derives => ?_⟩
  obtain ⟨found, found_eq, model⟩ := exists_read_of_jsonText derives
  rw [found_eq, Value.toModel_inj model]

end EthLib.Base.Json
