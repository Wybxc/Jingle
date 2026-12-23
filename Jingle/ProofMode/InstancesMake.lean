/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Sammler, Yunsong Yang
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public import Jingle.ProofMode.Context
public import Jingle.ProofMode.ClassesMake

@[expose] public section

namespace Jingle.ProofMode
open scoped Jingle.Internal
open Jingle.BI

/- For classes that are not IPM classes (like QuickAffine and QuickAbsorbing), the BIAffine
  instances must have a higher priority than the instances that match on the proposition
  since if the proposition P is a meta variable, instances that try to match on it will generate an
  IsDefEqStuck exception, which aborts the typeclass search completely. -/

/-! ### QuickAffine -/

instance (priority := default + 10) quickAffine_biAffine [MoBI PROP]
    (P : PROP) [BIAffine PROP] :
    QuickAffine P where
  quick_affine := inferInstance

instance quickAffine_False [MoBI PROP] :
    QuickAffine (PROP:=PROP) iprop(False) where
  quick_affine := inferInstance

instance quickAffine_emp [MoBI PROP] :
    QuickAffine (PROP:=PROP) iprop(emp) where
  quick_affine := inferInstance

instance quickAffine_affinely [MoBI PROP] (P : PROP) :
    QuickAffine iprop(<affine> P) where
  quick_affine := inferInstance

instance quickAffine_intuitionistically [MoBI PROP] (P : PROP) :
    QuickAffine iprop(□ P) where
  quick_affine := inferInstance

/-! ### QuickAbsorbing -/

instance (priority := default + 10) quickAbsorbing_biAffine [MoBI PROP]
    (P : PROP) [BIAffine PROP] :
    QuickAbsorbing P where
  quick_absorbing := inferInstance

instance quickAbsorbing_pure [MoBI PROP] (P : Prop) :
    QuickAbsorbing (PROP:=PROP) iprop(⌜P⌝) where
  quick_absorbing := inferInstance

instance quickAbsorbing_absorbingly [MoBI PROP] (P : PROP) :
    QuickAbsorbing iprop(<absorb> P) where
  quick_absorbing := inferInstance

instance quickAbsorbing_persistently [MoBI PROP] (P : PROP) :
    QuickAbsorbing iprop(<pers> P) where
  quick_absorbing := inferInstance

/-! ### MakeSep -/

instance makeSep_emp_left [MoBI PROP] (P : PROP) : MakeSep iprop(emp) P P where
  make_sep := emp_sep

instance makeSep_emp_right [MoBI PROP] (P : PROP) : MakeSep P iprop(emp) P where
  make_sep := sep_emp

@[ipm_backtrack]
instance makeSep_true_left [MoBI PROP] (P : PROP) [h : QuickAbsorbing P] :
    MakeSep iprop(True) P P where
  make_sep := have := h.1; true_sep

@[ipm_backtrack]
instance makeSep_true_right [MoBI PROP] (P : PROP) [h : QuickAbsorbing P] :
    MakeSep P iprop(True) P where
  make_sep := have := h.1; sep_true

instance (priority := low) makeSep_default [MoBI PROP] (P Q : PROP) :
    MakeSep P Q iprop(P ∗ Q) where
  make_sep := .rfl

/-! ### MakeAnd -/

instance makeAnd_true_left [MoBI PROP] (P : PROP) : MakeAnd iprop(True) P P where
  make_and := true_and

instance makeAnd_true_right [MoBI PROP] (P : PROP) : MakeAnd P iprop(True) P where
  make_and := and_true

@[ipm_backtrack]
instance makeAnd_emp_left [MoBI PROP] (P : PROP) [h : QuickAffine P] :
    MakeAnd iprop(emp) P P where
  make_and := have := h.1; emp_and

@[ipm_backtrack]
instance makeAnd_emp_right [MoBI PROP] (P : PROP) [h : QuickAffine P] :
    MakeAnd P iprop(emp) P where
  make_and := have := h.1; and_emp

instance makeAnd_false_left [MoBI PROP] (P : PROP) : MakeAnd iprop(False) P iprop(False) where
  make_and := false_and

instance makeAnd_false_right [MoBI PROP] (P : PROP) : MakeAnd P iprop(False) iprop(False) where
  make_and := and_false

instance (priority := low) makeAnd_default [MoBI PROP] (P Q : PROP) : MakeAnd P Q iprop(P ∧ Q) where
  make_and := .rfl

/-! ### MakeOr -/

instance makeOr_true_left [MoBI PROP] (P : PROP) : MakeOr iprop(True) P iprop(True) where
  make_or := true_or

instance makeOr_true_right [MoBI PROP] (P : PROP) : MakeOr P iprop(True) iprop(True) where
  make_or := or_true

@[ipm_backtrack]
instance makeOr_emp_left [MoBI PROP] (P : PROP) [h : QuickAffine P] :
    MakeOr iprop(emp) P iprop(emp) where
  make_or := have := h.1; emp_or

@[ipm_backtrack]
instance makeOr_emp_right [MoBI PROP] (P : PROP) [h : QuickAffine P] :
    MakeOr P iprop(emp) iprop(emp) where
  make_or := have := h.1; or_emp

instance makeOr_false_left [MoBI PROP] (P : PROP) : MakeOr iprop(False) P P where
  make_or := false_or

instance makeOr_false_right [MoBI PROP] (P : PROP) : MakeOr P iprop(False) P where
  make_or := or_false

instance (priority := low) makeOr_default [MoBI PROP] (P Q : PROP) :
    MakeOr P Q iprop(P ∨ Q) where
  make_or := .rfl

/-! ### MakeAffinely -/

@[ipm_backtrack]
instance (priority := high) makeAffinely_affine [MoBI PROP] (P : PROP) [Affine P] :
    MakeAffinely P P where
  make_affinely := affine_affinely P

instance makeAffinely_True [MoBI PROP] :
    MakeAffinely (PROP := PROP) iprop(True) iprop(emp) where
  make_affinely := affinely_true

instance (priority := low) makeAffinely_default [MoBI PROP] (P : PROP) :
    MakeAffinely P iprop(<affine> P) where
  make_affinely := .rfl

/-! ### MakeAbsorbingly -/

@[ipm_backtrack]
instance (priority := high) makeAbsorbingly_absorbing [MoBI PROP] (P : PROP) [Absorbing P] :
    MakeAbsorbingly P P where
  make_absorbingly := absorbing_absorbingly

instance makeAbsorbingly_emp [MoBI PROP] :
    MakeAbsorbingly (PROP := PROP) iprop(emp) iprop(True) where
  make_absorbingly := absorbingly_emp

instance (priority := low) makeAbsorbingly_default [MoBI PROP] (P : PROP) :
    MakeAbsorbingly P iprop(<absorb> P) where
  make_absorbingly := .rfl

/-! ### MakePersistently -/

instance (priority := high) makePersistently_emp [MoBI PROP] :
    MakePersistently (PROP := PROP) iprop(emp) iprop(True) where
  make_persistently := persistently_emp

instance (priority := high) makePersistently_True [MoBI PROP] :
    MakePersistently (PROP := PROP) iprop(True) iprop(True) where
  make_persistently := persistently_true

instance (priority := low) makePersistently_default [MoBI PROP] (P : PROP) :
    MakePersistently P iprop(<pers> P) where
  make_persistently := .rfl

/-! ### MakeIntuitionistically -/

instance (priority := high) makeIntuitionistically_emp [MoBI PROP] :
    MakeIntuitionistically (PROP := PROP) iprop(emp) iprop(emp) where
  make_intuitionistically := intuitionistically_emp

@[ipm_backtrack]
instance (priority := high) makeIntuitionistically_True_affine [MoBI PROP] [BIAffine PROP] :
    MakeIntuitionistically (PROP := PROP) iprop(True) iprop(True) where
  make_intuitionistically := intuitionistically_true.trans true_emp.symm

instance makeIntuitionistically_True [MoBI PROP] :
    MakeIntuitionistically (PROP := PROP) iprop(True) iprop(emp) where
  make_intuitionistically := intuitionistically_true

instance (priority := low) makeIntuitionistically_default [MoBI PROP] (P : PROP) :
    MakeIntuitionistically P iprop(□ P) where
  make_intuitionistically := .rfl

/-! ### MakeBUpd -/

instance makeBUpd_True [MoBI PROP] [BasicUpdate PROP] :
    MakeBUpd (PROP:=PROP) iprop(True) iprop(True) where
  make_bupd := ⟨true_intro, BasicUpdate.intro⟩

instance (priority := low) makeBUpd_default [MoBI PROP] [BasicUpdate PROP] (P : PROP) :
    MakeBUpd P iprop(|==> P) where
  make_bupd := .rfl

/-! ### MakeFUpd -/

instance makeFUpd_True [MoBI PROP] [MaskedUpdate PROP] E :
    MakeFUpd (PROP:=PROP) E E iprop(True) iprop(True) where
  make_fupd := ⟨true_intro, fupd_intro⟩

instance (priority := low) makeFUpd_default [MoBI PROP] [MaskedUpdate PROP] E1 E2 (P : PROP) :
    MakeFUpd E1 E2 P iprop(|={E1, E2}=> P) where
  make_fupd := .rfl

end ProofMode

end Jingle
