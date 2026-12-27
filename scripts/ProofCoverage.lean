import Lean
import CheckTheoremAttributes

/-!
# Proof coverage of the consensus rules

Grades each pair of a consensus rule and a beacon fork in three tiers.

- Executable: the rule exists at that fork, so every pair is in this tier.
- Touched: the statement of a theorem in a property module mentions the rule at that fork.
- Characterized: a theorem that holds at that fork states the main contract of the rule.
  `coverage/characterizes.txt` makes this claim.

The report reads statements only, never proofs.

- `lake exe proof-coverage` prints the counts at each fork, and lists the unread theorems.
- `lake exe proof-coverage --check` fails when a pair differs from the baseline.
- `lake exe proof-coverage --update` writes the baseline.

It exits with one of these codes.

- 1: a pair differs from the baseline, or a claim is wrong.
- 2: an argument or a file is malformed.
- 3: it finds no rule or no fork type.
- 4: any other error.
-/

open Lean Meta

namespace ProofCoverage

/-- The fork type of EthLib. -/
def forkType : Name := `EthLib.Base.Fork

/-- The forks at which the beacon chain changes, one column of the report each. -/
def columns : List String :=
  ["phase0", "altair", "bellatrix", "shapella", "dencun", "pectra", "fusaka", "glamsterdam",
    "hegota", "pq"]

/-- What the report reads, and the files it reads or writes.

The fixtures of `scripts/test_proof_coverage.sh` replace the default source directory and scope.
-/
structure Config where
  /-- The directory that holds the source tree of the scope. -/
  src : System.FilePath := "."
  /-- The modules under this name hold the rules and the property theorems. -/
  scope : Name := `EthLib.Consensus
  /-- Each line names a rule, then a theorem that states its main contract. -/
  claims : System.FilePath := "coverage/characterizes.txt"
  /-- Each line names a tier, a fork and a rule. -/
  baseline : System.FilePath := "scripts/proof_coverage_baseline.txt"
  check : Bool := false
  update : Bool := false

/-- Read the flags, and reject an unknown or incomplete one. -/
def parse : Config → List String → Except String Config
  | c, [] => if c.check && c.update then .error "choose either --check or --update" else .ok c
  | c, "--check" :: rest => parse { c with check := true } rest
  | c, "--update" :: rest => parse { c with update := true } rest
  | c, "--src" :: v :: rest => parse { c with src := v } rest
  | c, "--scope" :: v :: rest => parse { c with scope := v.toName } rest
  | c, "--claims" :: v :: rest => parse { c with claims := v } rest
  | c, "--baseline" :: v :: rest => parse { c with baseline := v } rest
  | _, a :: _ => .error s!"unknown or incomplete argument {a}"

/-- The usage line. -/
def usage : String :=
  "usage: lake exe proof-coverage [--check | --update] [--src DIR] [--scope NAME] " ++
    "[--claims FILE] [--baseline FILE]"

/-- A module of property theorems sits under a `Proofs` directory. -/
def isPropertyModule (scope m : Name) : Bool :=
  scope.isPrefixOf m && m.components.contains `Proofs && !m.components.contains `Exports

/-- Every module under the scope, read from the source files, so an unbuilt one fails to import. -/
def modules (c : Config) : IO (Array Name) := do
  let dir := c.scope.components.foldl (fun p n => p / n.toString) c.src
  let mut out := if ← (dir.addExtension "lean").pathExists then #[c.scope] else #[]
  for path in ← dir.walkDir do
    if path.extension == some "lean" then
      let rel := (path.withExtension "").components.drop c.src.components.length
      out := out.push (rel.foldl (fun n p => n.str p) .anonymous)
  return out.qsort (·.toString < ·.toString)

/-- A declaration that a person wrote has a source range, unlike those the elaborator adds. -/
def isWritten (env : Environment) (n : Name) : Bool :=
  !isPrivateName n && (CheckTheorems.ranges? env n).isSome

/-- A rule is a definition of a specification module that a person wrote.

An instance or a field of a structure is no rule. -/
def isRule (env : Environment) (scope n : Name) : Bool :=
  (env.find? n).any (· matches .defnInfo _) && isWritten env n &&
    (CheckTheorems.moduleOf? env n).any (CheckTheorems.isSpecModule scope) &&
    !isInstanceCore env n && !env.isProjectionFn n

/-- A theorem of a property module that a person wrote.

The report imports statements without proofs, so each theorem reads as an axiom.

`lake exe check-decls` rejects every real axiom. -/
def isPropertyTheorem (env : Environment) (scope n : Name) : Bool :=
  (env.find? n).any (· matches .thmInfo _ | .axiomInfo _) && isWritten env n &&
    (CheckTheorems.moduleOf? env n).any (isPropertyModule scope)

/-- The position of a fork in its type, if `e` is one of its constructors. -/
def forkIndex? (env : Environment) (e : Expr) : Option Nat := do
  let .const n _ := e | none
  let .ctorInfo info ← env.find? n | none
  guard (info.induct == forkType)
  return info.cidx

/-- A bound on a fork expression, as the forks it allows.

The bound is `x ≤ v`, `x < v`, `v ≤ x`, `v < x`, `v = x` or `x = v`, with `v` a fork constructor.

The expression `x` is a fork variable, or a fork that a value holds, such as `t.fork`. -/
def bound? (env : Environment) (t : Expr) : Option (Expr × (Nat → Bool)) :=
  match t.getAppFnArgs with
  | (``LE.le, #[ty, _, a, b]) => if ty.isConstOf forkType then le a b else none
  | (``LT.lt, #[ty, _, a, b]) => if ty.isConstOf forkType then lt a b else none
  | (``GE.ge, #[ty, _, a, b]) => if ty.isConstOf forkType then le b a else none
  | (``GT.gt, #[ty, _, a, b]) => if ty.isConstOf forkType then lt b a else none
  | (``Eq, #[ty, a, b]) => if ty.isConstOf forkType then eq a b else none
  -- On a linear order the negation of a bound is the complementary bound.
  | (``Not, #[p]) =>
    match p.getAppFnArgs with
    | (``LE.le, #[ty, _, a, b]) => if ty.isConstOf forkType then lt b a else none
    | (``LT.lt, #[ty, _, a, b]) => if ty.isConstOf forkType then le b a else none
    | (``GE.ge, #[ty, _, a, b]) => if ty.isConstOf forkType then lt a b else none
    | (``GT.gt, #[ty, _, a, b]) => if ty.isConstOf forkType then le a b else none
    | _ => none
  | _ => none
where
  le (a b : Expr) : Option (Expr × (Nat → Bool)) :=
    match forkIndex? env a, forkIndex? env b with
    | none, some i => some (a, (· ≤ i))
    | some i, none => some (b, (i ≤ ·))
    | _, _ => none
  lt (a b : Expr) : Option (Expr × (Nat → Bool)) :=
    match forkIndex? env a, forkIndex? env b with
    | none, some i => some (a, (· < i))
    | some i, none => some (b, (i < ·))
    | _, _ => none
  eq (a b : Expr) : Option (Expr × (Nat → Bool)) :=
    match forkIndex? env a, forkIndex? env b with
    | none, some i => some (a, (· == i))
    | some i, none => some (b, (· == i))
    | _, _ => none

/-- The bounds of a hypothesis on the forks: one bound, or a conjunction of bounds. -/
partial def bounds? (env : Environment) (t : Expr) : Option (List (Expr × (Nat → Bool))) :=
  match t.getAppFnArgs with
  | (``And, #[a, b]) => do return (← bounds? env a) ++ (← bounds? env b)
  | _ => (bound? env t).map ([·])

/-- The leaves of a conjunction, or the hypothesis itself if it is no conjunction. -/
partial def conjuncts (t : Expr) : List Expr :=
  match t.getAppFnArgs with
  | (``And, #[a, b]) => conjuncts a ++ conjuncts b
  | _ => [t]

/-- The bounds among the conjuncts of a hypothesis, each read on its own.

A conjunct that is no bound, such as `0 < n`, adds none and does not hide the others. -/
partial def conjunctBounds (env : Environment) (t : Expr) : List (Expr × (Nat → Bool)) :=
  match t.getAppFnArgs with
  | (``And, #[a, b]) => conjunctBounds env a ++ conjunctBounds env b
  | _ => (bound? env t).toList

mutual

/-- The expression with each copy of the guard `c`, or of its negation, replaced by `True`.

The guard has no loose variable of its own.

A copy under `d` binders has its loose variables lifted by `d`. -/
partial def eraseGuard (c : Expr) (e : Expr) (depth : Nat := 0) : Expr :=
  let here := c.liftLooseBVars 0 depth
  if e == here || e == mkApp (mkConst ``Not) here then mkConst ``True
  else
    match e with
    | .app f a => .app (eraseGuard c f depth) (eraseGuard c a depth)
    | .lam n t b i => .lam n (eraseGuard c t depth) (eraseGuard c b (depth + 1)) i
    | .forallE n t b i => .forallE n (eraseGuard c t depth) (eraseGuard c b (depth + 1)) i
    | .letE n t v b nd =>
      .letE n (eraseGuard c t depth) (eraseGuard c v depth) (eraseGuard c b (depth + 1)) nd
    | .mdata m b => .mdata m (eraseGuard c b depth)
    | .proj n i b => .proj n i (eraseGuard c b depth)
    | _ => e

/-- The forks that a statement names, as positions in the fork type.

A fork that bounds a comparison is a threshold, as the `.pq` of `if .pq ≤ f x then a else b` is.

The statement holds on both sides of it, so it names no fork there.

An instance that takes such a fork, as the decision of the comparison does, names none either. -/
partial def namedForks (env : Environment) (e : Expr) : List Nat :=
  let operand (x : Expr) : List Nat := if (forkIndex? env x).isSome then [] else namedForks env x
  -- A branch takes the proof of the guard or of its negation.
  --
  -- A helper may take that proposition as an implicit argument.
  --
  -- Each copy of the guard is a guard too.
  let branch (c x : Expr) : List Nat :=
    let guarded := eraseGuard c x
    match guarded with
    | .lam _ _ body _ => namedForks env body
    | _ => namedForks env guarded
  match e.getAppFnArgs with
  -- The guard of a conditional picks a branch, so its forks are thresholds.
  | (``ite, #[_, c, _, a, b]) => guardForks env c ++ namedForks env a ++ namedForks env b
  -- A branch of `dite` takes the proof of the guard, whose type is the guard.
  | (``dite, #[_, c, _, a, b]) => guardForks env c ++ branch c a ++ branch c b
  | (``LE.le, #[ty, _, a, b]) | (``LT.lt, #[ty, _, a, b])
  | (``GE.ge, #[ty, _, a, b]) | (``GT.gt, #[ty, _, a, b]) =>
    if ty.isConstOf forkType then operand a ++ operand b
    else namedForks env ty ++ namedForks env a ++ namedForks env b
  | _ =>
    if let some i := forkIndex? env e then [i] else
    match e with
    | .app .. =>
      let fn := e.getAppFn
      let isInstance := fn.isConst && isInstanceCore env fn.constName!
      namedForks env fn ++ e.getAppArgs.toList.flatMap fun a =>
        if isInstance then operand a else namedForks env a
    | .lam _ t b _ | .forallE _ t b _ => namedForks env t ++ namedForks env b
    | .letE _ t v b _ => namedForks env t ++ namedForks env v ++ namedForks env b
    | .mdata _ b | .proj _ _ b => namedForks env b
    | _ => []

/-- The forks that the guard of a conditional names.

Each comparison of forks in the guard, an equality included, bounds a threshold and names no fork.

The decision of the guard is an instance and names none either. -/
partial def guardForks (env : Environment) (c : Expr) : List Nat :=
  let operand (x : Expr) : List Nat := if (forkIndex? env x).isSome then [] else namedForks env x
  match c.getAppFnArgs with
  | (``Eq, #[ty, a, b]) | (``Ne, #[ty, a, b]) =>
    if ty.isConstOf forkType then operand a ++ operand b
    else namedForks env ty ++ namedForks env a ++ namedForks env b
  | (``And, #[p, q]) | (``Or, #[p, q]) => guardForks env p ++ guardForks env q
  | (``Not, #[p]) => guardForks env p
  | _ => namedForks env c

end

/-- Whether a hypothesis says that a fork is not a given fork, alone or in a conjunction.

The hypothesis is `x ≠ .v` or `¬ x = .v`, with `.v` a fork constructor.

A negated bound is no disequality: it is the complementary bound. -/
partial def isForkDisequality (env : Environment) (t : Expr) : Bool :=
  let named (ty a b : Expr) :=
    ty.isConstOf forkType && ((forkIndex? env a).isSome || (forkIndex? env b).isSome)
  match t.getAppFnArgs with
  | (``Ne, #[ty, a, b]) => named ty a b
  | (``Not, #[p]) =>
    match p.getAppFnArgs with
    | (``Eq, #[ty, a, b]) => named ty a b
    | _ => false
  | (``And, #[a, b]) => isForkDisequality env a || isForkDisequality env b
  | _ => false

/-- The beacon forks at which a statement holds, as positions in the fork type.

A statement with fork variables holds where some variable may be, as its bounds allow.

A statement with no fork variable holds at the forks it names, or at every fork if it names none.

A fork that only bounds a comparison is no fork that the statement names.

A hypothesis that bounds a fork that a value holds, such as `.pectra ≤ t.fork`, is a premise.

So is its negation, `¬ t.fork < .pectra`, which is the complementary bound.

The statement then holds where some such fork may be, as its bounds allow.

A bound counts when a conjunct of another proposition holds it, as in `t.fork < .pq ∧ 0 < n`.

A hypothesis on the forks alone that is no bound, nor a conjunction of bounds, gives `none`.

So does a disequality on a fork that a value holds, such as `t.fork ≠ .pq`.

Each leaf of a conjunction counts on its own.

An unsupported leaf on the forks alone makes the statement unread.

A leaf on other values is ignored. -/
def window (env : Environment) (cols : List Nat) (type : Expr) : MetaM (Option (List Nat)) :=
  forallTelescope type fun xs _ => do
    let mut vars : Array FVarId := #[]
    for x in xs do
      if (← inferType x).isConstOf forkType then vars := vars.push x.fvarId!
    -- A disequality on a fork that a value holds is no bound, as for a fork variable.
    --
    -- It leaves the forks unread whether or not the statement also has a fork variable.
    for x in xs do
      let t ← inferType x
      if (← isProp t) && isForkDisequality env t then return none
    if vars.isEmpty then
      let named := namedForks env type
      let atNamed := if named.isEmpty then cols else cols.filter named.contains
      -- The premises that bound a fork of a value, each with the bounds of its expression.
      let mut premises : Array (Expr × (Nat → Bool)) := #[]
      for x in xs do
        let t ← inferType x
        if (← isProp t) then premises := premises ++ (conjunctBounds env t).toArray
      if premises.isEmpty then return some atNamed
      return some <| atNamed.filter fun c =>
        premises.any fun (key, _) =>
          premises.all fun (other, allows) => other != key || allows c
    let mut bounds : Array (FVarId × (Nat → Bool)) := #[]
    for x in xs do
      let t ← inferType x
      unless t.hasAnyFVar vars.contains && (← isProp t) do continue
      -- Each leaf of a conjunction is read on its own.
      for leaf in conjuncts t do
        -- A leaf on the forks alone mentions a fork variable and no other local.
        let forkOnly := leaf.hasAnyFVar vars.contains && !leaf.hasAnyFVar (!vars.contains ·)
        match bound? env leaf with
        | some (.fvar v, allows) => if vars.contains v then bounds := bounds.push (v, allows)
        | some _ => if forkOnly then return none
        -- A leaf that is no bound and mentions other values constrains no fork of ours.
        | none => if forkOnly then return none
    return some <| cols.filter fun c =>
      vars.any fun v => bounds.all fun (u, allows) => u != v || allows c

/-- The three tiers above executable, by name. -/
inductive Tier where
  | touched
  | characterized
  deriving BEq, Hashable, Ord

/-- The name of a tier in the baseline. -/
def Tier.name : Tier → String
  | .touched => "touched"
  | .characterized => "characterized"

/-- One line of the baseline: a tier, a fork and a rule. -/
abbrev Entry := Tier × String × Name

/-- The text of a baseline line. -/
def Entry.text (e : Entry) : String := s!"{e.1.name} {e.2.1} {e.2.2}"

/-- Lines of a file without their comments and blank lines, with their line numbers. -/
def contentLines (path : System.FilePath) : IO (Array (Nat × List String)) := do
  let lines ← IO.FS.lines path
  return lines.zipIdx.filterMap fun (line, i) =>
    let words := ((line.splitOn "#").headD "").splitToList Char.isWhitespace |>.filter (· != "")
    if words.isEmpty then none else some (i + 1, words)

/-- The claims, each a rule and a theorem; a malformed or repeated line is an error. -/
def readClaims (path : System.FilePath) : IO (Array (Name × Name)) := do
  let mut out := #[]
  for (i, words) in ← contentLines path do
    let [r, t] := words | throw <| IO.userError s!"{path}:{i}: expected a rule and a theorem"
    let claim := (r.toName, t.toName)
    if out.contains claim then throw <| IO.userError s!"{path}:{i}: duplicate claim"
    out := out.push claim
  return out

/-- The baseline lines; a malformed one is an error. -/
def readBaseline (path : System.FilePath) : IO (Array Entry) := do
  let mut out := #[]
  for (i, words) in ← contentLines path do
    let entry ← match words with
      | ["touched", f, r] => pure (Tier.touched, f, r.toName)
      | ["characterized", f, r] => pure (Tier.characterized, f, r.toName)
      | _ => throw <| IO.userError s!"{path}:{i}: expected a tier, a fork and a rule"
    unless columns.contains entry.2.1 do
      throw <| IO.userError s!"{path}:{i}: {entry.2.1} is not a beacon fork"
    out := out.push entry
  return out

/-- The header of the baseline that `--update` writes. -/
def header : String :=
  "# Written by `lake exe proof-coverage --update`; CONTRIBUTING.md says when to update it.\n" ++
  "# Each line is a tier, a beacon fork and a consensus rule, for each pair above executable.\n"

/-- Runs the report. -/
unsafe def run (args : List String) : IO UInt32 := do
  let c ← match parse {} args with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"proof-coverage: {e}\n{usage}"
      return 2
  let claims ← try readClaims c.claims catch e =>
    IO.eprintln s!"proof-coverage: {e}"
    return 2
  let mods ← modules c
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (mods.map fun m => { module := m }) {} (loadExts := true)
    (level := .server)
  let some (.inductInfo fork) := env.find? forkType | do
    IO.eprintln s!"proof-coverage: no inductive type {forkType} in the loaded modules"
    return 3
  -- Each column is the position of its fork in the fork type.
  let cols := columns.filterMap fun f => fork.ctors.idxOf? (forkType.str f)
  unless cols.length == columns.length do
    IO.eprintln s!"proof-coverage: {forkType} lacks a beacon fork of {columns}"
    return 3
  let colName (i : Nat) : String := (fork.ctors[i]?.map (·.getString!)).getD "?"
  let decls := env.constants.map₁.foldl (fun acc n info => (n, info) :: acc) []
  let rules := decls.filter (isRule env c.scope ·.1)
  if rules.isEmpty then
    IO.eprintln s!"proof-coverage: no rule under {c.scope} in the loaded modules"
    return 3
  let theorems := decls.filter (isPropertyTheorem env c.scope ·.1)
  let ctx : Core.Context := { fileName := "<proof-coverage>", fileMap := default }
  let act : MetaM _ := do
    let mut ruleWindows : NameMap (List Nat) := {}
    let mut unread : Array Name := #[]
    for (n, info) in rules do
      match ← window env cols info.type with
      | some w => ruleWindows := ruleWindows.insert n w
      | none => unread := unread.push n
    let mut thmWindows : NameMap (List Nat) := {}
    for (n, info) in theorems do
      match ← window env cols info.type with
      | some w => thmWindows := thmWindows.insert n w
      | none => unread := unread.push n
    return (ruleWindows, thmWindows, unread)
  let ((ruleWindows, thmWindows, unread), _) ← act.run' {} |>.toIO ctx { env }
  -- A pair is touched when some theorem mentions the rule and holds at the fork.
  let mut tiers : Std.HashMap (Name × Nat) Tier := {}
  for (n, info) in theorems do
    let some w := thmWindows.find? n | continue
    for r in info.type.getUsedConstants do
      let some rw := ruleWindows.find? r | continue
      for col in w.filter rw.contains do tiers := tiers.insert (r, col) .touched
  -- A claim must name a rule, a property theorem, and a statement that mentions the rule.
  let mut wrong := 0
  for (r, t) in claims do
    let problem :=
      if !ruleWindows.contains r then some s!"{r} is not a rule of {c.scope}"
      else if !thmWindows.contains t then
        some s!"{t} is not a theorem of a property module with a readable fork window"
      else if !((env.find? t).any (·.type.getUsedConstants.contains r)) then
        some s!"the statement of {t} does not mention {r}"
      else none
    if let some p := problem then
      IO.eprintln s!"proof-coverage: wrong claim: {p}"
      wrong := wrong + 1
      continue
    for col in (thmWindows.getD t []).filter (ruleWindows.getD r []).contains do
      tiers := tiers.insert (r, col) .characterized
  -- The lines are sorted by rule, then by fork.
  let ruleNames := (ruleWindows.toList.map (·.1)).toArray.qsort (·.toString < ·.toString)
  let entries : Array Entry := ruleNames.flatMap fun r =>
    (cols.filterMap fun col => (tiers[(r, col)]?).map fun t => (t, colName col, r)).toArray
  IO.println s!"proof-coverage: {ruleNames.size} rules, {thmWindows.size} property theorems"
  for col in cols do
    let rulesAt := ruleNames.filter fun r => (ruleWindows.getD r []).contains col
    let reached (t : Tier) := entries.filter fun e => e.2.1 == colName col && compare e.1 t != .lt
    IO.println s!"{colName col}: {rulesAt.size} rules, {(reached .touched).size} touched, \
      {(reached .characterized).size} characterized"
  if c.update then
    IO.FS.writeFile c.baseline (header ++ String.join (entries.toList.map (·.text ++ "\n")))
    IO.println s!"proof-coverage: wrote {entries.size} lines to {c.baseline}"
  else if c.check then
    let old ← try readBaseline c.baseline catch e =>
      IO.eprintln s!"proof-coverage: {e}"
      return 2
    let now : Std.HashSet Entry := .ofArray entries
    let before : Std.HashSet Entry := .ofArray old
    let gone := old.filter (!now.contains ·)
    let added := entries.filter (!before.contains ·)
    for e in gone do IO.println s!"- {e.text}"
    for e in added do IO.println s!"+ {e.text}"
    unless gone.isEmpty && added.isEmpty do
      IO.eprintln s!"proof-coverage: the coverage differs from {c.baseline}"
      IO.eprintln "If the change is intended, run `lake exe proof-coverage --update`."
      return 1
  else
    for n in unread.qsort (·.toString < ·.toString) do
      IO.println s!"unread fork hypotheses, at no fork: {n}"
  return if wrong == 0 then 0 else 1

end ProofCoverage

/-- Runs the report, and exits with 4 on an error, such as a module that is not built. -/
unsafe def main (args : List String) : IO UInt32 := do
  try
    ProofCoverage.run args
  catch e =>
    IO.eprintln s!"proof-coverage: {e}"
    return 4
