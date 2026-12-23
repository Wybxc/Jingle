/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Sammler
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

import Jingle.ProofMode.Context
public import Jingle.ProofMode.Classes
public import Jingle.ProofMode.Tactics.Basic

namespace Jingle.ProofMode
open scoped Jingle.Internal

public meta section
open BI Lean Elab Tactic Meta Qq Jingle.Std

/--
Try to solve the provided goal using `itrivial`.
-/
def iTrivial {prop : Q(Type u)} {bi : Q(MoBI $prop)} {e} (hyps : Hyps bi e)
  (goal : Q($prop)) : ProofModeM (Option Q($e ⊢ $goal)) := do
  let m ← mkBIGoal hyps goal
  try
    let gs ← withSuppressedMessages <| evalTacticAt (← `(tactic | itrivial)) m.mvarId!
    -- itrivial succeed
    if gs.length == 0 then return some m
  catch _ =>
    -- itrivial failed, so we fail
    return none
  -- itrivial succeed, but did not fully solve the goal. This should not happen.
  throwIPMError "itrivial should not make partial progress"

end

end ProofMode

end Jingle
