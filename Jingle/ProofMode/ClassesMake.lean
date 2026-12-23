/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Sammler, Yunsong Yang
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public import Jingle.ProofMode.Context

@[expose] public section

namespace Jingle.ProofMode
open scoped Jingle.Internal
open Jingle.BI

/-- Aliases for `Affine` and `Absorbing`, but the instances are severely
restricted. They only inspect the top-level symbol or check if the whole BI
is affine. -/

class QuickAffine {PROP} [BI PROP] (P : PROP) where
  quick_affine : Affine P
export QuickAffine (quick_affine)

class QuickAbsorbing {PROP} [BI PROP] (P : PROP) where
  quick_absorbing : Absorbing P
export QuickAbsorbing (quick_absorbing)

/-- The class `MakeSep P Q PQ` is used to compute `PQ := P ∗ Q`. -/
@[ipm_class]
class MakeSep {PROP} [BI PROP] (P Q : PROP) (PQ : outParam PROP) where
  make_sep : P ∗ Q ⊣⊢ PQ
export MakeSep (make_sep)

/-- The class `MakeAnd P Q PQ` is used to compute `PQ := P ∧ Q`. -/
@[ipm_class]
class MakeAnd {PROP} [BI PROP] (P Q : PROP) (PQ : outParam PROP) where
  make_and : P ∧ Q ⊣⊢ PQ
export MakeAnd (make_and)

/-- The class `MakeOr P Q PQ` is used to compute `PQ := P ∨ Q`. -/
@[ipm_class]
class MakeOr {PROP} [BI PROP] (P Q : PROP) (PQ : outParam PROP) where
  make_or : P ∨ Q ⊣⊢ PQ
export MakeOr (make_or)

/-- The class `MakeAffinely P Q` is used to compute `Q := <affine> P`. -/
@[ipm_class]
class MakeAffinely {PROP} [BI PROP] (P : PROP) (Q : outParam PROP) where
  make_affinely : <affine> P ⊣⊢ Q
export MakeAffinely (make_affinely)

/-- The class `MakeIntuitionistically P Q` is used to compute `Q := □ P`. -/
@[ipm_class]
class MakeIntuitionistically {PROP} [MoBI PROP] (P : PROP) (Q : outParam PROP) where
  make_intuitionistically : □ P ⊣⊢ Q
export MakeIntuitionistically (make_intuitionistically)

/-- The class `MakeAbsorbingly P Q` is used to compute `Q := <absorb> P`. -/
@[ipm_class]
class MakeAbsorbingly {PROP} [BI PROP] (P : PROP) (Q : outParam PROP) where
  make_absorbingly : <absorb> P ⊣⊢ Q
export MakeAbsorbingly (make_absorbingly)

/-- The class `MakePersistently P Q` is used to compute `Q := <pers> P`. -/
@[ipm_class]
class MakePersistently {PROP} [MoBI PROP] (P : PROP) (Q : outParam PROP) where
  make_persistently : <pers> P ⊣⊢ Q
export MakePersistently (make_persistently)

/-- The class `MakeBUpd P Q` is used to compute `Q := |==> P`. -/
@[ipm_class]
class MakeBUpd {PROP} [BI PROP] [BasicUpdate PROP] (P : PROP) (Q : outParam PROP) where
  make_bupd : (|==> P) ⊣⊢ Q
export MakeBUpd (make_bupd)

/-- The class `MakeFUpd E1 E2 P Q` is used to compute `Q := |={E1, E2}=> P`. -/
@[ipm_class]
class MakeFUpd {PROP} [BI PROP] [MaskedUpdate PROP] (E1 E2 : CoPset)
    (P : PROP) (Q : outParam PROP) where
  make_fupd : (|={E1,E2}=> P) ⊣⊢ Q
export MakeFUpd (make_fupd)

end ProofMode

end Jingle
