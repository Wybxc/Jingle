/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars König, Mario Carneiro, Michael Sammler
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public import Jingle.ProofMode.Tactics.Assumption

namespace Jingle.ProofMode
open scoped Jingle.Internal

public meta section
open Lean Elab Tactic Meta Qq BI Jingle.Std

/--
  `iexact H` solves the goal by matching it with the hypothesis `H`.
-/
elab "iexact " colGt hyp:ident : tactic => do
  ProofModeM.runTactic `iexact fun mvar { hyps, goal, .. } => do
  let ivar ← hyps.findWithInfo hyp
  let ⟨e', _, _, out, p, _, pf⟩ := hyps.remove true ivar

  let some _ ← ProofModeM.trySynthInstanceQ q(FromAssumption $p .in $out $goal)
    | throwIPMError "cannot unify {out} and {goal}"
  let .some _ ← trySynthInstanceQ q(TCOr (Affine $e') (Absorbing $goal))
    | throwIPMError "context is not affine or goal is not absorbing"

  mvar.assign q(assumption (Q := $goal) $pf)

end

end ProofMode

end Jingle
