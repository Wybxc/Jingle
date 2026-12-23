/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars König, Mario Carneiro, Michael Sammler
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public import Jingle.ProofMode.Tactics.Basic

namespace Jingle.ProofMode
open scoped Jingle.Internal

public section
open BI

theorem exfalso [MoBI PROP] {P Q : PROP} (h : P ⊢ False) : P ⊢ Q := h.trans false_elim

public meta section
open Lean Elab.Tactic Meta Qq

/--
  `iexfalso` changes the goal to `False`.
-/
elab "iexfalso" : tactic => do
  ProofModeM.runTactic `iexfalso fun mvar { hyps, goal, .. } => do
    let m ← addBIGoal hyps q(iprop(False))
    mvar.assign q(exfalso (Q := $goal) $m)

end

end

end ProofMode

end Jingle
