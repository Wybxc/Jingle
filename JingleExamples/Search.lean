import Jingle

/-! A client tactic that supplies the left conjunct from an ordered list.
Its rule connects the split context to the remaining goal. -/
namespace JingleExamples
open Jingle BI ProofMode

section Implementation
open scoped Jingle.Internal

theorem supplyLeft [MoBI A] {p : Bool} {Γ Δ H P Q T : A}
    [shape : FromSep T P Q] [useH : FromAssumption p .in H P]
    (part : Γ ⊣⊢ Δ ∗ □?p H) (right : Δ ⊢ Q) : Γ ⊢ T :=
  part.mp.trans <| sep_comm.mp.trans <|
    (sep_mono useH.from_assumption right).trans shape.from_sep

open Lean Meta Elab Tactic Qq

/-- `isupply [HQ HP]` tries HQ first, then HP. The first matching
hypothesis discharges the left conjunct. Keep reusable hypotheses. -/
elab "isupply " "[" names:ident+ "]" : tactic => do
  ProofModeM.runTactic `isupply fun mvar {prop, hyps, goal, ..} => do
    let left ← mkFreshExprMVarQ prop
    let right ← mkFreshExprMVarQ prop
    let some _ ← ProofModeM.trySynthInstanceQ q(FromSep $goal $left $right)
      | throwIPMError "expected a separating goal"
    let result ← ProofModeM.firstMatch? names.toList fun name => do
      let id ← hyps.findWithInfo name
      let ⟨_, rest, _, H, p, _, part⟩ := hyps.remove false id
      -- Deliberately create the subgoal before checking the candidate.
      -- A miss must remove this subgoal along with any assignments.
      let pending ← addBIGoal rest right
      let some _ ← ProofModeM.trySynthInstanceQ q(FromAssumption $p .in $H $left)
        | return none
      mvar.assign q(supplyLeft (T := $goal) (P := $left) $part $pending)
      return some ()
    unless result.isSome do throwIPMError "no candidate supplies {left}"

end Implementation

theorem retry [BI A] (P Q : A) : P ∗ Q ⊢ Q ∗ P := by
  iintro ⟨HP, HQ⟩
  fail_if_success isupply [HP]
  isupply [HP HQ]
  fail_if_success iexact HQ
  iexact HP

theorem reuse [BI A] [Persistence A] (P : A) : □ P ⊢ P ∗ P := by
  iintro #HP
  isupply [HP]
  iexact HP

end JingleExamples
