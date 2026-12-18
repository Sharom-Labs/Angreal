module

public meta import Angreal.Transport
public import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Tactic.NormNum.OfScientific
public meta import Mathlib.Tactic.Ring.Basic
public meta import Lean.Meta.Tactic.TryThis
public meta import Lean.Meta.Tactic.ExposeNames

public meta section

namespace Angreal
open Lean Meta Elab Tactic Qq Mathlib.Tactic Mathlib.Tactic.Ring

private def monomial {u : Level} {α : Q(Type u)} {s : Q(CommSemiring $α)}
    {e : Q($α)} (product : Common.ExProd RatCoeff s e) (powers : Powers := #[]) : MetaM Term := do
  match e, product with
  | _, .const coefficient => return ⟨coefficient.value, powers.qsort (fun a b => a.1 < b.1)⟩
  | _, .mul (.atom index) (.const exponent) rest =>
    let degree := exponent.value.num.toNat
    unless degree > 0 && degree < 2^53 && exponent.value.den == 1 do
      throwError "angreal: polynomial exponent is out of range"
    monomial rest (powers.push (index, degree))
  | _, .mul _ _ _ => throwError "angreal: expected a polynomial with constant exponents"

private def polynomial {u : Level} {α : Q(Type u)} {s : Q(CommSemiring $α)}
    {e : Q($α)} (sum : Common.ExSum RatCoeff s e) : MetaM Polynomial := do
  match e, sum with
  | _, .zero => return #[]
  | _, .add product rest => return (← polynomial rest).push (← monomial product)

private def normalize {u : Level} {α : Q(Type u)} {s : Q(CommSemiring $α)}
    (cache : Common.Cache s) (expression : Q($α)) : AtomM Polynomial := do
  let ⟨_, sum, _⟩ ← Common.eval rcℕ (ringCompute cache) cache expression
  polynomial sum

private structure Equation where
  left : Expr
  right : Expr
  proof : Expr

private def collect (carrier : Expr) (selected : Option (Array (TSyntax `term))) : TacticM (Array Equation) := do
  let mut equations := #[]
  if let some terms := selected then
    for term in terms do
      let proof ← Elab.Term.elabTerm term none
      Elab.Term.synthesizeSyntheticMVarsNoPostponing
      let some (type, lhs, rhs) := (← whnf (← inferType proof)).eq?
        | throwErrorAt term "angreal: expected an equality hypothesis"
      unless ← isDefEq type carrier do
        throwErrorAt term "angreal: hypothesis and goal must have the same ring type"
      equations := equations.push ⟨lhs, rhs, ← instantiateMVars proof⟩
  else
    for declaration in ← getLCtx do
      unless declaration.isImplementationDetail do
        if let some (type, lhs, rhs) := (← whnf declaration.type).eq? then
          if ← isDefEq type carrier then
            equations := equations.push ⟨lhs, rhs, declaration.toExpr⟩
  return equations

/-- The first cofactors supply existential witnesses. The rest justify
    the residual equality using the selected equations. -/
private inductive Claim where
  | equality | divides | coprime

private def Claim.witnesses : Claim → Nat
  | .equality => 0
  | .divides => 1
  | .coprime => 2

private def classify (target : Expr) : MetaM (Claim × Expr × Expr × Expr) := do
  match_expr target with
  | Dvd.dvd α _ a b => return (.divides, α, a, b)
  | IsCoprime α _ a b => return (.coprime, α, a, b)
  | _ =>
    if let some (α, a, b) := (← whnf target).eq? then return (.equality, α, a, b)
    throwError "angreal: expected equality, divisibility or IsCoprime in a commutative ring"

private def request (claim : Claim) (lhs rhs : Expr) (equations : Array Equation) :
    MetaM (Array Expr × Json) := do
  let ⟨u, α, lhs⟩ ← inferTypeQ' lhs
  let rhs : Q($α) := rhs
  let _ring ← synthInstanceQ q(CommRing $α)
  let semiring : Q(CommSemiring $α) ← synthInstanceQ q(CommSemiring $α)
  let cache ← Common.mkCache semiring
  let action : AtomM (Array Expr × Json) := do
    let (goal, generators) ← match claim with
      | .equality => pure (← normalize cache q($lhs - $rhs), #[])
      | .divides => pure (← normalize cache rhs, #[← normalize cache lhs])
      | .coprime => pure (← normalize cache q((1 : $α)), #[← normalize cache lhs, ← normalize cache rhs])
    let hypotheses ← equations.mapM fun equation => do
      let lhs : Q($α) := equation.left
      let rhs : Q($α) := equation.right
      normalize cache q($lhs - $rhs)
    let atoms := (← getThe AtomM.State).atoms
    return (atoms, inputJson atoms.size (generators ++ hypotheses) goal)
  AtomM.run .reducible action

private def signedInteger (value : Int) : MacroM (TSyntax `term) := do
  let numerator := Syntax.mkNumLit (toString value.natAbs)
  if value < 0 then `(-$numerator) else `($numerator)

private def coefficientSyntax (value : Rat) : MacroM (TSyntax `term) := do
  let numerator ← signedInteger value.num
  if value.den == 1 then return numerator
  let denominator := Syntax.mkNumLit (toString value.den)
  `(($numerator / $denominator))

private def polynomialSyntax (atoms : Array (TSyntax `term)) (value : Polynomial) :
    MacroM (Option (TSyntax `term)) := do
  let mut sum := none
  for term in value do
    let mut product ← if term.coefficient == 1 && !term.powers.isEmpty then pure none
      else some <$> coefficientSyntax term.coefficient
    for (index, exponent) in term.powers do
      let atom := atoms[index]!
      let factor ← if exponent == 1 then pure atom
        else `(($atom) ^ $(Syntax.mkNumLit (toString exponent)))
      product ← match product with
        | none => pure (some factor)
        | some previous => some <$> `($previous * $factor)
    let some finished := product | unreachable!
    sum ← match sum with
      | none => pure (some finished)
      | some previous => some <$> `($previous + $finished)
  return sum

private def combination (atoms proofs : Array (TSyntax `term))
    (cofactors : Array Polynomial) : MacroM (TSyntax `tactic) := do
  let mut sum := none
  for (proof, cofactor) in proofs.zip cofactors do
    let some scalar ← polynomialSyntax atoms cofactor | continue
    let term ← if (cofactor[0]?).any (fun c => cofactor.size == 1 && c.coefficient == 1 && c.powers.isEmpty) then
      pure proof
    else `(($scalar) * $(proof))
    sum ← match sum with
      | none => pure (some term)
      | some previous => some <$> `($previous + $term)
  match sum with
  | none => `(tactic| linear_combination)
  | some term => `(tactic| linear_combination $term:term)

private def proofSyntax (claim : Claim) (atoms proofs : Array (TSyntax `term))
    (cofactors : Array Polynomial) : MacroM (TSyntax `tactic) := do
  let residual ← combination atoms proofs (cofactors.extract claim.witnesses cofactors.size)
  let witness (i : Nat) : MacroM (TSyntax `term) := do
    if let some term ← polynomialSyntax atoms cofactors[i]! then pure term else `(0)
  match claim with
  | .equality => pure residual
  | .divides => `(tactic| (refine ⟨$(← witness 0), ?_⟩; $residual))
  | .coprime => `(tactic| (refine ⟨$(← witness 0), $(← witness 1), ?_⟩; symm; $residual))

/-- Suggestions are printed under fixed options, whatever the user has set: no
`⋯` for proofs or large terms, and named metavariables, so that the printed line
is the one that elaborates. -/
private def suggestionOptions : Options :=
  ({} : Options)
    |>.setBool `pp.proofs true
    |>.setBool `pp.deepTerms true
    |>.set `pp.maxSteps (1000000 : Nat)
    |>.setBool `pp.mvars true

private def delabForSuggestion (expression : Expr) : MetaM (TSyntax `term) :=
  withOptions (fun _ => suggestionOptions) do return ⟨← PrettyPrinter.delab expression⟩

/-- Replay a certificate on `goal` and return the checked `linear_combination`
line, wrapped in `expose_names` when it prints a name that only exposure makes
accessible. Throws if Lean rejects it. -/
private def replay (claim : Claim) (goal : MVarId) (atoms : Array Expr) (equations : Array Equation)
    (value : Json) : TacticM (TSyntax `tactic) := do
  let cofactors ← match parseCertificate atoms.size (claim.witnesses + equations.size) value with
    | .ok value => pure value
    | .error error => throwError "angreal: invalid certificate: {error}"
  let original ← getLCtx
  let namedGoal ← goal.exposeNames
  -- Only names the certificate prints need `expose_names`; anonymous instance
  -- binders such as `[CommRing R]` are renamed too, but never printed.
  let mut renamed : Array Name := #[]
  for declaration in (← namedGoal.getDecl).lctx do
    if (original.get! declaration.fvarId).userName != declaration.userName then
      renamed := renamed.push declaration.userName
  replaceMainGoal [namedGoal]
  withMainContext do
    let atomTerms ← atoms.mapM fun atom => delabForSuggestion atom
    let proofs ← equations.mapM fun equation => delabForSuggestion equation.proof
    let certificate ← liftMacroM (proofSyntax claim atomTerms proofs cofactors)
    try
      -- `linear_combination` elaborates its argument with the ambient
      -- `errToSorry`, which `withoutRecover` does not clear.
      Term.withoutErrToSorry <| withoutRecover <| evalTactic certificate
      unless ← namedGoal.isAssigned do throwError "certificate did not close the goal"
      -- An elaboration error leaves a synthetic `sorry`, or a hole that the
      -- end of the declaration turns into one.
      let proof ← instantiateMVars (.mvar namedGoal)
      let mut known ← getMVars (← namedGoal.getType)
      for equation in equations do
        known := known ++ (← getMVars equation.proof)
      if proof.hasSyntheticSorry || (← getMVars proof).any (!known.contains ·) then
        throwError "certificate elaborated with errors"
      -- An assigned goal can still refer to unsolved subgoals.
      unless (← getGoals).isEmpty do throwError "certificate left goals unsolved"
    catch error =>
      throwError "angreal: Lean rejected the oracle certificate\n{error.toMessageData}"
    let needsExposedNames := (certificate.raw.find? fun node =>
      node.isIdent && renamed.any (·.isPrefixOf node.getId)).isSome
    if needsExposedNames then `(tactic| (expose_names; $certificate)) else pure certificate

/-- Ask the configured local oracle for an ideal-membership certificate,
then check and suggest an equality, divisibility or Bézout proof. -/
syntax (name := angreal) "angreal" (" only " "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| angreal%$token $[only [$terms,*]]?) => focus <| withMainContext do
    let goal ← getMainGoal
    let (claim, carrier, lhs, rhs) ← classify (← instantiateMVars (← goal.getType))
    let equations ← collect carrier (terms.map (·.getElems))
    let (atoms, input) ← request claim lhs rhs equations
    let count := claim.witnesses + equations.size
    let candidate ← requestCertificate input atoms.size count
    -- A cached certificate may fail for this carrier but replay elsewhere.
    -- Retry without reading the cache; only a checked fresh result replaces it.
    let (candidate, suggestion) ← try
        pure (candidate, ← replay claim goal atoms equations candidate.value)
      catch error =>
        unless candidate.cached do throw error
        let fresh ← requestCertificate input atoms.size count (readCached := false)
        pure (fresh, ← replay claim goal atoms equations fresh.value)
    cacheAccepted candidate
    Lean.Meta.Tactic.TryThis.addSuggestion token suggestion (origSpan? := (← getRef))

end Angreal
