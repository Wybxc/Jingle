/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars König, Mario Carneiro, Michael Sammler
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

import Jingle.ProofMode.Context
public import Jingle.ProofMode.Tactics.Basic
public meta import Jingle.ProofMode.Search

namespace Jingle.ProofMode
open scoped Jingle.Internal
public section
open BI Jingle.Std

theorem assumption [MoBI PROP] {p : Bool} {P P' A Q : PROP} [inst : FromAssumption p .in A Q]
    [TCOr (Affine P') (Absorbing Q)] (h : P ⊣⊢ P' ∗ □?p A) : P ⊢ Q := calc
  P ⊢ P' ∗ □?p A := h.mp
  _ ⊢ P' ∗ Q     := sep_mono_right inst.from_assumption
  _ ⊢ Q          := sep_elim_right

public meta section
open Lean Elab Tactic Meta Qq

/--
  `iassumption` solves the goal with a matching hypothesis from the
  intuitionistic or spatial context.
-/
elab "iassumption" : tactic => do
  ProofModeM.runTactic `iassumption fun mvar { hyps, goal, .. } => do

  if goal.isMVar then
    throwIPMError "goal is a mvar, use iaccu instead"

  -- A reusable match can leave a linear copy behind. Try spatial
  -- hypotheses first and commit only when the residual context is legal.
  let ids := hyps.spatialIVarIds .bottomToTop ++ hyps.intuitionisticIVarIds .bottomToTop
  let result ← ProofModeM.firstMatch? ids fun id => do
    let ⟨rest, _, _, ty, p, _, part⟩ := hyps.remove true id
    let some _ ← ProofModeM.trySynthInstanceQ q(FromAssumption $p .in $ty $goal)
      | return none
    let .some _ ← trySynthInstanceQ q(TCOr (Affine $rest) (Absorbing $goal))
      | return none
    mvar.assign q(assumption (Q := $goal) $part)
    return some ()
  unless result.isSome do
    throwIPMError "no matching assumption with a discardable remainder"

macro_rules | `(tactic| itrivial) => `(tactic| (try iassumption) <;> done)

end

end

end ProofMode

end Jingle
