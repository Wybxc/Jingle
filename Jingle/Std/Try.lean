/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

@[expose] public section

namespace Jingle.ProofMode

def try? [Monad m] [MonadExcept ε m] (x : m α) : m (Option α) :=
  try pure (some (← x)) catch _ => pure none

end Jingle.ProofMode
