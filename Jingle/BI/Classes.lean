/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars König, Mario Carneiro
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public import Jingle.BI.Persistence

@[expose] public section

namespace Jingle.BI

/-- Require that the proposition `P` is persistent. -/

class Persistent [BI PROP] [Persistence PROP] (P : PROP) where
  persistent : P ⊢ <pers> P
export Persistent (persistent)

/-- Require that the proposition `P` is affine. -/

class Affine [BI PROP] (P : PROP) where
  affine : P ⊢ emp
export Affine (affine)

/-- Require that the proposition `P` is absorbing. -/

class Absorbing [BI PROP] (P : PROP) where
  absorbing : <absorb> P ⊢ P
export Absorbing (absorbing)

/-- Require that the proposition `P` is intuitionistic. -/
class Intuitionistic [BI PROP] [Persistence PROP] (P : PROP) where
  intuitionistic : P ⊢ □ P
export Intuitionistic (intuitionistic)

end Jingle.BI
