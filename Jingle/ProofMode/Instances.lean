/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars König, Mario Carneiro, Michael Sammler, Alvin Tang
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public import Jingle.ProofMode.Context
public import Jingle.ProofMode.Classes
public import Jingle.ProofMode.ClassesMake
public import Jingle.ProofMode.ModalityInstances
public import Jingle.ProofMode.Expr
public import Jingle.Std.TC
public import Jingle.ProofMode.Tactics
public import Jingle.ProofMode.Display

@[expose] public section

namespace Jingle.ProofMode
open scoped Jingle.Internal
open Jingle.BI Jingle.Std

/-! ### AsEmpValid -/

instance (priority := default + 10) asEmpValidEmpValid
    [bi : MoBI PROP] d (P : PROP) io ioP : AsEmpValid0 d io PROP bi (⊢ P) ioP P where
  as_emp_valid_0 := ⟨by simp⟩

instance asEmpValid_entails [bi : MoBI PROP] d io ioP (P Q : PROP) :
    AsEmpValid0 d io PROP bi (P ⊢ Q) ioP iprop(P -∗ Q) where
  as_emp_valid_0 := ⟨fun _ => entails_wand, fun _ => wand_entails⟩

instance asEmpValid_bientails [bi : MoBI PROP] d io ioP (P Q : PROP) :
    AsEmpValid0 d io PROP bi (P ⊣⊢ Q) ioP iprop(P ∗-∗ Q) where
  as_emp_valid_0 := ⟨fun _ => equiv_wandIff, fun _ => wandIff_equiv⟩

instance asEmpValid_equiv [bi : MoBI PROP] [Extensional PROP] d io ioP (P Q : PROP) :
    AsEmpValid0 d io PROP bi (P = Q) ioP iprop(P ∗-∗ Q) where
  as_emp_valid_0 := ⟨fun _ h => h ▸ wandIff_refl, fun _ h => equiv_iff.2 (wandIff_equiv h)⟩

instance asEmpValid_forall {α} [bi : MoBI PROP] [Quantifiers PROP] (Φ : α → Prop) (P : α → PROP) d io
    [hP : ∀ x, AsEmpValid d (Φ x) io PROP bi iprop(P x)] :
    AsEmpValid d (∀ x, Φ x) io PROP bi iprop(∀ x, P x) where
  as_emp_valid := ⟨fun hd h => forall_intro fun x => (hP x).1.1 hd (h x),
                   fun hd h x => (hP x).1.2 hd <| h.trans <| forall_elim x⟩

/-! ### FromImp -/

instance fromImp_imp [MoBI PROP] (P1 P2 : PROP) : FromImp iprop(P1 → P2) P1 P2 := ⟨.rfl⟩

/-! ### FromWand -/

instance fromWand_wand [MoBI PROP] (P1 P2 : PROP) io :
    FromWand iprop(P1 -∗ P2) io P1 P2 :=
  ⟨.rfl⟩

/-! ### FromWandM -/

instance fromWand_wandM [MoBI PROP] (mP1 : Option PROP) (P2 : PROP) :
    FromWand iprop(mP1 -∗? P2) io (mP1.getD emp) P2 where
  from_wand := wandM_sound.mpr

/-! ### IntoWand -/

/-
These three instances change `IntoWand'` goals to `IntoWand` at priority `100`.
The `WandMode` parameter of `IntoWand` makes the two classes one, so the args
instances match such goals directly and `(priority := low)` orders them last.
-/

instance intoWand_wand (p q : Bool) [MoBI PROP]
    (P Q P' : PROP) [h : FromAssumption q m.argIO P P'] :
    IntoWand p q iprop(P' -∗ Q) m P Q where
  into_wand := (intuitionisticallyIf_mono <| wand_mono_left h.1).trans intuitionisticallyIf_elim

instance intoWand_impl_false_true [MoBI PROP] (P Q P' : PROP) (m : WandMode) [Absorbing P']
    [h : FromAssumption true m.argIO P P'] : IntoWand false true iprop(P' → Q) m P Q where
  into_wand := by
    calc
      _ ⊢ <pers> P' → Q           := imp_mono_left persistently_elim
      _ ⊢ <affine> <pers> P' -∗ Q := persistent_impl_wand_affinely.mp
      _ ⊢ □ P -∗ Q                := wand_mono_left <| affinely_intro <| Persistent.persistent.trans <| persistently_mono h.from_assumption

instance intoWand_impl_true_false [MoBI PROP] (P Q P' P'' : PROP) (m : WandMode)
    [h1 : MakeAffinely P P'] [h2 : FromAssumption false m.argIO P'' P'] :
    IntoWand true false iprop(P → Q) m P'' Q where
  into_wand := by
    apply wand_intro
    calc
      _ ⊢ □ (P → Q) ∗ P'         := sep_mono_right h2.from_assumption
      _ ⊢ □ (P → Q) ∗ <affine> P := sep_mono_right h1.make_affinely.mpr
      _ ⊢ □ (P → Q) ∧ <affine> P := sep_and
      _ ⊢ (P → Q) ∧ <affine> P   := and_mono_left intuitionistically_elim
      _ ⊢ (P → Q) ∧ P            := and_mono_right affinely_elim
      _ ⊢ Q                      := imp_elim_left

instance intoWand_impl_true_true [MoBI PROP] (P Q P' : PROP) (m : WandMode)
    [h : FromAssumption true m.argIO P P'] : IntoWand true true iprop(P' → Q) m P Q where
  into_wand := by
    apply wand_intro
    calc
      _ ⊢ □ (P' → Q) ∧ □ P := sep_and
      _ ⊢ (P' → Q) ∧ □ P   := and_mono_left intuitionistically_elim
      _ ⊢ (P' → Q) ∧ P'    := and_mono_right h.from_assumption
      _ ⊢ Q                := imp_elim_left

instance intoWand_impl_false_false [MoBI PROP] (P Q P' P'' : PROP) (m : WandMode)
    [Absorbing P] [inst : TCOr (BIAffine PROP) (Persistent P)] [h1 : MakeAffinely P P']
    [h2 : FromAssumption false m.argIO P'' P'] : IntoWand false false iprop(P → Q) m P'' Q where
  into_wand := by
    apply wand_intro
    match inst with
    | TCOr.l => calc
      _ ⊢ (P → Q) ∗ P'                   := sep_mono_right <| h2.from_assumption
      _ ⊢ (P → Q) ∗ <affine> P           := sep_mono_right <| h1.make_affinely.mpr
      _ ⊢ (<affine> P -∗ Q) ∗ <affine> P := sep_mono_left <| imp_wand_1.trans <| wand_mono_left affinely_elim
      _ ⊢ Q                              := wand_elim_left
    | TCOr.r => calc
      _ ⊢ (P → Q) ∗ P'                   := sep_mono_right <| h2.from_assumption
      _ ⊢ (P → Q) ∗ <affine> P           := sep_mono_right <| h1.make_affinely.mpr
      _ ⊢ (<affine> P -∗ Q) ∗ <affine> P := sep_mono_left persistent_impl_wand_affinely.mp
      _ ⊢ Q                              := wand_elim_left

@[ipm_backtrack]
instance intoWand_and_left (p q : Bool) [MoBI PROP] (R1 R2 P' Q' : PROP)
    [h : IntoWand p q R1 m P' Q'] : IntoWand p q iprop(R1 ∧ R2) m P' Q' where
  into_wand := (intuitionisticallyIf_mono and_elim_l).trans h.1

@[ipm_backtrack]
instance intoWand_and_right (p q : Bool) [MoBI PROP] (R1 R2 P' Q' : PROP)
    [h : IntoWand p q R2 m P' Q'] : IntoWand p q iprop(R1 ∧ R2) m P' Q' where
  into_wand := (intuitionisticallyIf_mono and_elim_r).trans h.1

instance intoWand_wandIff (p q : Bool) [MoBI PROP] (R1 R2 P' Q' : PROP)
    [h : IntoWand p q iprop((R1 -∗ R2) ∧ (R2 -∗ R1)) m P' Q'] :
    IntoWand p q iprop(R1 ∗-∗ R2) m P' Q' := h

instance intoWand_wandM (p q : Bool) [MoBI PROP] (mP' : Option PROP) (P Q : PROP)
    [h : FromAssumption q m.argIO P (mP'.getD emp)] :
    IntoWand p q iprop(mP' -∗? Q) m P Q where
  into_wand := calc
    _ ⊢ □?p (mP'.getD iprop(emp) -∗ Q) := intuitionisticallyIf_mono wandM_sound.mp
    _ ⊢ □?p (□?q P -∗ Q)               := intuitionisticallyIf_mono <| wand_mono_left h.1
    _ ⊢ □?q P -∗ Q                     := intuitionisticallyIf_elim

@[ipm_backtrack]
instance (priority := default + 20) intoWand_forall_prop_true (p : Bool) [MoBI PROP] [Quantifiers PROP]
    (m : WandMode) (φ : Prop) (P : PROP) :
    IntoWand p true iprop(∀ _ : φ, P) m iprop(⌜φ⌝) P where
  into_wand := by
    refine wand_intro (pure_elim φ ?_ fun hφ => ?_)
    · exact (sep_mono_right intuitionistically_elim).trans sep_elim_right
    · calc
        _ ⊢ □?p ∀ a, P := sep_elim_left
        _ ⊢ ∀ a, P     := intuitionisticallyIf_elim
        _ ⊢ P          := forall_elim hφ

@[ipm_backtrack]
instance (priority := default + 10) intoWand_forall_prop_false (p : Bool) [MoBI PROP] [Quantifiers PROP]
    (m : WandMode) (φ : Prop) (Pφ P' P : PROP)
    [h1 : MakeAffinely iprop(⌜φ⌝) Pφ] [h2 : FromAssumption false m.argIO P' Pφ] :
    IntoWand p false iprop(∀ _ : φ, P) m P' P where
  into_wand := by
    have h := h2.from_assumption.trans h1.make_affinely.mpr
    refine wand_intro (pure_elim φ ?_ fun hφ => ?_)
    · exact (sep_mono_right (h.trans affinely_elim)).trans sep_elim_right
    · calc
        _ ⊢ (□?p ∀ a, P) ∗ <affine> ⌜φ⌝ := sep_mono_right h
        _ ⊢ □?p ∀ a, P                  := sep_elim_left
        _ ⊢ ∀ a, P                      := intuitionisticallyIf_elim
        _ ⊢ P                           := forall_elim hφ

-- The set_option is ok since this is an instance for an IPM class and thus can create mvars.
set_option synthInstance.checkSynthOrder false in

instance intoWand_forall (p q : Bool) [MoBI PROP] [Quantifiers PROP] (Φ : α → PROP) (P Q : PROP) (x : α)
    [h : IntoWand p q (Φ x) m P Q] : IntoWand p q iprop(∀ x, Φ x) m P Q where
  into_wand := (intuitionisticallyIf_mono <| BI.forall_elim x).trans h.1

instance intoWand_affinely (p q : Bool) [MoBI PROP]
    (R P Q : PROP) [h : IntoWand p q R m P Q] :
    IntoWand p q iprop(<affine> R) m iprop(<affine> P) iprop(<affine> Q) where
  into_wand := by
    refine wand_intro ?_
    calc
      _ ⊢ <affine> □?p R ∗ <affine> □?q P :=
          (sep_congr intuitionisticallyIf_affinely intuitionisticallyIf_affinely).mp
      _ ⊢ <affine> (□?p R ∗ □?q P)        := affinely_sep_mpr
      _ ⊢ <affine> Q                      := affinely_mono <| wand_elim h.into_wand

instance (priority := low) intoWand_affinely_args (q : Bool) [MoBI PROP]
    (s : WandMode.Side) (R P Q : PROP) [h : IntoWand true q R (.matching s) P Q] :
    IntoWand true q R (.matching s) iprop(<affine> P) iprop(<affine> Q) where
  into_wand := by
    refine wand_intro ?_
    calc
      _ ⊢ <affine> (□?q P -∗ Q) ∗ □?q <affine> P :=
          sep_mono_left <| (affine_affinely _).mpr.trans <| affinely_mono h.into_wand
      _ ⊢ <affine> (□?q P -∗ Q) ∗ <affine> □?q P :=
          sep_mono_right <| (intuitionisticallyIf_affinely (p := q)).mp
      _ ⊢ <affine> ((□?q P -∗ Q) ∗ □?q P) := affinely_sep_mpr
      _ ⊢ <affine> Q := affinely_mono wand_elim_left

instance intoWand_intuitionistically (p q : Bool) [MoBI PROP] (R P Q : PROP)
    [h : IntoWand true q R m P Q] : IntoWand p q iprop(□ R) m P Q where
  into_wand := (intuitionisticallyIf_mono h.1).trans intuitionisticallyIf_elim

instance intoWand_persistently_true (q : Bool) [MoBI PROP] (R P Q : PROP)
    [h : IntoWand true q R m P Q] : IntoWand true q iprop(<pers> R) m P Q where
  into_wand := intuitionistically_persistently.1.trans h.1

instance intoWand_persistently_false (q : Bool) [MoBI PROP] (R P Q : PROP) [Absorbing R]
    [h : IntoWand false q R m P Q] : IntoWand false q iprop(<pers> R) m P Q where
  into_wand := persistently_elim.trans h.1

/-! ### FromForall -/

instance fromForall_forall [MoBI PROP] [Quantifiers PROP] (Φ : α → PROP) :
  FromForall (Jingle.all Φ) Φ := ⟨forall_intro⟩

instance fromForall_pure [BI PROP] (Φ : α → Prop) :
    FromForall (PROP := PROP) iprop(⌜∀ a, Φ a⌝) (fun a => iprop(⌜Φ a⌝)) where
  from_forall h := by
    by_cases all : ∀ a, Φ a
    · exact pure_intro all
    · obtain ⟨a, bad⟩ := Classical.not_forall.mp all
      exact (h a).trans (pure_mono fun ha => (bad ha).elim)

instance fromForall_pure_not [BI PROP] (Φ : Prop) :
    FromForall (PROP := PROP) iprop(⌜¬ Φ⌝) (fun _ : Φ => iprop(False)) where
  from_forall h := by
    by_cases yes : Φ
    · exact (h yes).trans false_elim
    · exact pure_intro yes

instance fromForall_imp_pure [MoBI PROP] (P Q : PROP) φ
    [IntoPure P φ] :
    FromForall iprop(P → Q) (fun _ : φ => Q) where
  from_forall h := imp_intro <| (and_mono_right into_pure).trans <| pure_elim_right h

instance fromForall_wand_pure [MoBI PROP] (P Q : PROP) φ
    [IntoPure P φ] [inst : TCOr (Affine P) (Absorbing Q)] :
    FromForall iprop(P -∗ Q) (fun _ : φ => Q) where
  from_forall next := wand_intro <|
    pure_elim _ ((sep_mono_right into_pure).trans sep_elim_right) fun h =>
      match inst with
      | .l (t := _) => sep_elim_left |>.trans (next h)
      | .r (u := _) => (sep_mono_left (next h)).trans sep_elim_left

instance fromForall_intuitionistically [MoBI PROP] [Quantifiers PROP] [BIAffine PROP] [BIPersistentlyForall PROP] {A} P (Φ : A → PROP)
    [FromForall P Φ] : FromForall iprop(□ P) (fun a => iprop(□ (Φ a))) where
  from_forall h := calc
    _ ⊢ ∀ a, <pers> Φ a := forall_intro fun a => (h a).trans persistently_of_intuitionistically
    _ ⊢ <pers> ∀ a, Φ a := persistently_forall.mpr
    _ ⊢ <pers> P        := persistently_mono (from_forall forall_elim)
    _ ⊢ □ P             := intuitionistically_iff_persistently.mpr

instance fromForall_persistently [MoBI PROP] [Quantifiers PROP] [BIPersistentlyForall PROP] {A} P (Φ : A → PROP)
    [FromForall P Φ] : FromForall iprop(<pers> P) (fun a => iprop(<pers> (Φ a))) where
  from_forall h := (forall_intro h).trans <| persistently_forall.2.trans <|
    persistently_mono (from_forall (P := P) forall_elim)

/-! ### IntoForall -/

instance intoForall_forall [MoBI PROP] [Quantifiers PROP] (Φ : α → PROP) :
    IntoForall iprop(∀ a, Φ a) Φ where
  into_forall := forall_elim

instance intoForall_affinely [MoBI PROP] (P : PROP) (Φ : α → PROP) [h : IntoForall P Φ] :
    IntoForall iprop(<affine> P) (fun a => iprop(<affine> (Φ a))) where
  into_forall a := affinely_mono (h.into_forall a)

instance intoForall_intuitionistically [MoBI PROP] (P : PROP) (Φ : α → PROP)
    [h : IntoForall P Φ] : IntoForall iprop(□ P) (fun a => iprop(□ (Φ a))) where
  into_forall a := intuitionistically_mono (h.into_forall a)

instance intoForall_persistently [MoBI PROP]
    (P : PROP) (Φ : α → PROP)
    [h : IntoForall P Φ] : IntoForall iprop(<pers> P) (fun a => iprop(<pers> (Φ a))) where
  into_forall a := persistently_mono (h.into_forall a)

@[ipm_backtrack]
instance intoForall_wand_pure [MoBI PROP] (P Q : PROP) Φ
    [h : FromPure a P .out Φ] : IntoForall iprop(P -∗ Q) (fun _ : Φ => Q) where
  into_forall hΦ := by
    calc
      _ ⊢ emp ∗ (P -∗ Q) := emp_sep.mpr
      _ ⊢ P ∗ (P -∗ Q)   := sep_mono_left ?_
      _ ⊢ Q              := wand_elim_right
    calc
      _ ⊢ <affine>?a emp := affinelyIf_emp.mpr
      _ ⊢ <affine>?a ⌜Φ⌝ := affinelyIf_mono <| pure_intro hΦ
      _ ⊢ P              := h.from_pure

@[ipm_backtrack]
instance intoForall_imp_pure [MoBI PROP] (a : Bool) (φ : Prop) (P Q : PROP)
    [h : FromPure a P .out φ] [or : TCOr (TCEq a false) (BIAffine PROP)] :
    IntoForall iprop(P → Q) (fun _ : φ => Q) where
  into_forall hφ := by
    refine (and_intro .rfl ?_).trans imp_elim_left
    refine entails_trans ?_ h.from_pure
    exact match a, or with
      | false, _ => pure_intro hφ
      | true, TCOr.r => (affine_affinely _).mpr.trans (affinely_mono <| pure_intro hφ)
      | true, TCOr.l (t := heq) => nomatch heq

instance (priority := default - 10) intoForall_wand [MoBI PROP] (P Q : PROP) :
    IntoForall iprop(P -∗ Q) (fun _ : (⊢ P) => Q) where
  into_forall h := calc
    _ ⊢ emp ∗ (P -∗ Q) := emp_sep.mpr
    _ ⊢ P ∗ (P -∗ Q)   := sep_mono_left h
    _ ⊢ Q              := wand_elim_right

instance (priority := default - 10) intoForall_imp [MoBI PROP] [BIAffine PROP] (P Q : PROP) :
    IntoForall iprop(P → Q) (fun _ : (⊢ P) => Q) where
  into_forall h :=
    (and_intro .rfl (affine.trans h)).trans imp_elim_left

/-! ### FromExists -/

instance (priority := default + 10) fromExists_exists [MoBI PROP] [Quantifiers PROP] (Φ : α → PROP) :
    FromExists iprop(∃ a, Φ a) Φ := ⟨exists_intro⟩

instance fromExists_pure (φ : α → Prop) [MoBI PROP] :
    FromExists (PROP := PROP) iprop(⌜∃ x, φ x⌝) (fun a => iprop(⌜φ a⌝)) where
  from_exists a := pure_mono fun h => ⟨a,h⟩

instance fromExists_affinely [MoBI PROP] (P : PROP) (Φ : α → PROP) [h : FromExists P Φ] :
    FromExists iprop(<affine> P) (fun a => iprop(<affine> (Φ a))) where
  from_exists a := affinely_mono (h.from_exists a)

instance fromExists_intuitionistically [MoBI PROP] (P : PROP)
    (Φ : α → PROP) [h : FromExists P Φ] :
    FromExists iprop(□ P) (fun a => iprop(□ (Φ a))) where
  from_exists a := intuitionistically_mono (h.from_exists a)

instance fromExists_absorbingly [MoBI PROP] (P : PROP)
    (Φ : α → PROP) [h : FromExists P Φ] :
    FromExists iprop(<absorb> P) (fun a => iprop(<absorb> (Φ a))) where
  from_exists a := absorbingly_mono (h.from_exists a)

instance fromExists_persistently [MoBI PROP] (P : PROP) (Φ : α → PROP) [h : FromExists P Φ] :
    FromExists iprop(<pers> P) (fun a => iprop(<pers> (Φ a))) where
  from_exists a := persistently_mono (h.from_exists a)

/-! ### IntoExists -/

instance intoExists_exists [MoBI PROP] [Quantifiers PROP] (Φ : α → PROP) : IntoExists (Jingle.someOf Φ) Φ := ⟨exists_elim⟩

instance intoExists_pure (φ : α → Prop) [MoBI PROP] :
    IntoExists (PROP := PROP) iprop(⌜∃ x, φ x⌝) (fun a => iprop(⌜φ a⌝)) where
  into_exists h := pure_elim' fun ⟨a, ha⟩ => (pure_intro ha).trans (h a)

instance intoExists_affinely [MoBI PROP] (P : PROP) (Φ : α → PROP) [h : IntoExists P Φ] :
    IntoExists iprop(<affine> P) (fun a => iprop(<affine> (Φ a))) where
  into_exists k := imp_elim_swap <| h.into_exists fun a => imp_intro_swap (k a)

instance intoExists_intuitionistically [MoBI PROP] [Quantifiers PROP] [BIPersistentlyExist PROP]
    (P : PROP) (Φ : α → PROP) [h : IntoExists P Φ] :
    IntoExists iprop(□ P) (fun a => iprop(□ (Φ a))) where
  into_exists k := (intuitionistically_mono (h.into_exists exists_intro)).trans <| intuitionistically_exists.1.trans (exists_elim k)

@[ipm_backtrack]
instance (priority := default - 10) intoExist_and_pure [MoBI PROP] (PQ P Q : PROP) (Φ : Prop)
    [IntoAnd false PQ P Q] [IntoPure P Φ] :
    IntoExists PQ (fun _ : Φ => Q) where
  into_exists k := calc
    _ ⊢ P ∧ Q   := into_and (p := false)
    _ ⊢ ⌜Φ⌝ ∧ Q := and_mono_left into_pure
    _ ⊢ _       := pure_elim_left k

instance intoExist_sep_pure [MoBI PROP] (P Q : PROP) (Φ : Prop)
    [IntoPure P Φ] [TCOr (Affine P) (Absorbing Q)] :
    IntoExists iprop(P ∗ Q) (fun _ : Φ => Q) where
  into_exists k :=
    (pure_elim _ ((sep_mono_left into_pure).trans sep_elim_left) (fun h =>
              sep_elim_right.trans (k h)))

instance intoExists_absorbingly [MoBI PROP] (P : PROP) (Φ : α → PROP) [h : IntoExists P Φ] :
    IntoExists iprop(<absorb> P) (fun a => iprop(<absorb> (Φ a))) where
  into_exists k := wand_elim_swap <| h.into_exists fun a => wand_intro_left (k a)

instance intoExists_persistently [MoBI PROP] [Quantifiers PROP] [BIPersistentlyExist PROP]
    {P : PROP} (Φ : α → PROP) [h : IntoExists P Φ] :
    IntoExists iprop(<pers> P) (fun a => iprop(<pers> (Φ a))) where
  into_exists k := (persistently_mono (h.into_exists exists_intro)).trans <| persistently_exists.1.trans (exists_elim k)

/-! ### FromAnd -/

instance (priority := default - 10) fromAnd_and [MoBI PROP] (P1 P2 : PROP) :
    FromAnd iprop(P1 ∧ P2) P1 P2 := ⟨.rfl⟩

instance fromAnd_wandIff [MoBI PROP] (P1 P2 P1' P2' : PROP)
    [h : FromAnd iprop((P1 -∗ P2) ∧ (P2 -∗ P1)) P1' P2'] :
    FromAnd iprop(P1 ∗-∗ P2) P1' P2' := h

instance fromAnd_iff [MoBI PROP] (P1 P2 P1' P2' : PROP)
    [h : FromAnd iprop((P1 → P2) ∧ (P2 → P1)) P1' P2'] :
    FromAnd iprop(P1 ↔ P2) P1' P2' := h

@[ipm_backtrack]
instance (priority := default + 30) fromAnd_sep_persistent_left [MoBI PROP] (P1 P1' P2 : PROP)
    [Persistent P1] [h : IntoAbsorbingly P1' P1] : FromAnd iprop(P1 ∗ P2) P1' P2 where
  from_and := by
    calc
      _ ⊢ <absorb> P1 ∧ P2          := and_mono_left h.into_absorbingly
      _ ⊢ <affine> <absorb> P1 ∗ P2 := persistent_and_affinely_sep_left.mp
      _ ⊢ □ P1 ∗ P2                 := sep_mono_left ?_
      _ ⊢ P1 ∗ P2                   := sep_mono_left intuitionistically_elim
    exact affinely_mono <| (absorbingly_mono persistent).trans absorbingly_persistently.mp

@[ipm_backtrack]
instance (priority := default + 20) fromAnd_sep_persistent_right [MoBI PROP] (P1 P2 P2' : PROP)
    [Persistent P2] [h : IntoAbsorbingly P2' P2] : FromAnd iprop(P1 ∗ P2) P1 P2' where
  from_and := by
    calc
      _ ⊢ P1 ∧ <absorb> P2          := and_mono_right h.into_absorbingly
      _ ⊢ P1 ∗ <affine> <absorb> P2 := persistent_and_affinely_sep_right.mp
      _ ⊢ P1 ∗ □ P2                 := sep_mono_right ?_
      _ ⊢ P1 ∗ P2                   := sep_mono_right intuitionistically_elim
    exact affinely_mono <| (absorbingly_mono persistent).trans absorbingly_persistently.mp

instance (priority := default + 50) fromAnd_pure (φ ψ : Prop) [MoBI PROP] :
    FromAnd (PROP := PROP) iprop(⌜φ ∧ ψ⌝) iprop(⌜φ⌝) iprop(⌜ψ⌝) where
  from_and := pure_and.1

instance (priority := default + 50) fromAnd_pure_iff (φ ψ : Prop) [MoBI PROP] :
    FromAnd (PROP := PROP) iprop(⌜φ ↔ ψ⌝) iprop(⌜φ → ψ⌝) iprop(⌜ψ → φ⌝) where
  from_and := pure_and.mp.trans <| pure_mono fun h => ⟨h.left, h.right⟩

instance (priority := default + 40) fromAnd_persistently [MoBI PROP] (P Q1 Q2 : PROP)
    [h : FromAnd P Q1 Q2] : FromAnd iprop(<pers> P) iprop(<pers> Q1) iprop(<pers> Q2) where
  from_and := persistently_and.2.trans <| persistently_mono h.1

instance (priority := default + 10) fromAnd_persistently_sep [MoBI PROP] (P Q1 Q2 : PROP)
    [h : FromSep P Q1 Q2] : FromAnd iprop(<pers> P) iprop(<pers> Q1) iprop(<pers> Q2) where
  from_and := persistently_and.2.trans <| persistently_and_sep.trans <| persistently_mono h.1

/-! ### IntoAnd -/

instance (priority := default - 10) intoAnd_and (p : Bool) [MoBI PROP] (P Q : PROP) :
    IntoAnd p iprop(P ∧ Q) P Q := ⟨.rfl⟩

instance intoAnd_wandIff [MoBI PROP] p (P1 P2 P1' P2' : PROP)
    [h : IntoAnd p iprop((P1 -∗ P2) ∧ (P2 -∗ P1)) P1' P2'] :
    IntoAnd p iprop(P1 ∗-∗ P2) P1' P2' := h

instance intoAnd_iff [MoBI PROP] p (P1 P2 P1' P2' : PROP)
    [h : IntoAnd p iprop((P1 → P2) ∧ (P2 → P1)) P1' P2'] :
    IntoAnd p iprop(P1 ↔ P2) P1' P2' := h

@[ipm_backtrack]
instance intoAnd_and_affine_left [MoBI PROP] (P Q Q' : PROP) [Affine P]
    [h : FromAffinely Q' Q] : IntoAnd false iprop(P ∧ Q) P Q' where
  into_and := calc
    _ ⊢ <affine> P ∧ Q          := and_mono_left (affine_affinely _).mpr
    _ ⊢ <affine> (P ∧ Q)        := affinely_and_left.mp
    _ ⊢ <affine> P ∧ <affine> Q := affinely_and.mp
    _ ⊢ P ∧ Q'                  := and_mono (affine_affinely _).mp h.from_affinely

@[ipm_backtrack]
instance intoAnd_and_affine_right [MoBI PROP] (P P' Q : PROP) [Affine Q]
    [h : FromAffinely P' P] : IntoAnd false iprop(P ∧ Q) P' Q where
  into_and := calc
    _ ⊢ P ∧ <affine> Q          := and_mono_right (affine_affinely _).mpr
    _ ⊢ <affine> (P ∧ Q)        := affinely_and_right.mp
    _ ⊢ <affine> P ∧ <affine> Q := affinely_and.mp
    _ ⊢ P' ∧ Q                  := and_mono h.from_affinely (affine_affinely _).mp

@[ipm_backtrack]
instance intoAnd_sep [MoBI PROP] [BIPositive PROP] (P Q : PROP) :
    IntoAnd true iprop(P ∗ Q) P Q where
  into_and := calc
    _ ⊢ □ P ∗ □ Q := intuitionistically_sep.mp
    _ ⊢ □ P ∧ □ Q := and_sep_intuitionistically.mpr
    _ ⊢ □ (P ∧ Q) := intuitionistically_and.mpr

@[ipm_backtrack]
instance intoAnd_sep_affine (p : Bool) [MoBI PROP] (P Q : PROP)
    [TCOr (Affine P) (Absorbing Q)] [TCOr (Affine Q) (Absorbing P)] :
    IntoAnd p iprop(P ∗ Q) P Q where
  into_and := intuitionisticallyIf_mono sep_and

instance intoAnd_pure (p : Bool) (φ ψ : Prop) [MoBI PROP] :
    IntoAnd (PROP := PROP) p iprop(⌜φ ∧ ψ⌝) iprop(⌜φ⌝) iprop(⌜ψ⌝) where
  into_and := intuitionisticallyIf_mono pure_and.2

instance intoAnd_affinely (p : Bool) [MoBI PROP] (P Q1 Q2 : PROP) [h : IntoAnd p P Q1 Q2] :
    IntoAnd p iprop(<affine> P) iprop(<affine> Q1) iprop(<affine> Q2) where
  into_and := calc
    _ ⊢ <affine> □?p P                  := intuitionisticallyIf_affinely.mp
    _ ⊢ <affine> □?p (Q1 ∧ Q2)          := affinely_mono h.into_and
    _ ⊢ □?p <affine> (Q1 ∧ Q2)          := intuitionisticallyIf_affinely.mpr
    _ ⊢ □?p (<affine> Q1 ∧ <affine> Q2) := intuitionisticallyIf_mono affinely_and.mp

instance intoAnd_intuitionistically (p : Bool) [MoBI PROP] (P Q1 Q2 : PROP)
    [h : IntoAnd p P Q1 Q2] : IntoAnd p iprop(□ P) iprop(□ Q1) iprop(□ Q2) where
  into_and := calc
      _ ⊢ □ □?p P           := (intuitionisticallyIf_comm_iff (q := true)).mp
      _ ⊢ □ □?p (Q1 ∧ Q2)   := intuitionistically_mono h.into_and
      _ ⊢ □?p □ (Q1 ∧ Q2)   := (intuitionisticallyIf_comm_iff (q := true)).mpr
      _ ⊢ □?p (□ Q1 ∧ □ Q2) := intuitionisticallyIf_mono intuitionistically_and.mp

instance intoAnd_persistently (p : Bool) [MoBI PROP] (P Q1 Q2 : PROP) [h : IntoAnd p P Q1 Q2] :
    IntoAnd p iprop(<pers> P) iprop(<pers> Q1) iprop(<pers> Q2) where
  into_and := by
    refine entails_trans ?_ (intuitionisticallyIf_mono persistently_and.1)
    cases p
    · exact persistently_mono h.1
    · calc
        _ ⊢ □ P                := intuitionistically_persistently.1
        _ ⊢ □?true (Q1 ∧ Q2)   := h.1
        _ ⊢ □ <pers> (Q1 ∧ Q2) := intuitionistically_persistently.2

/-! ### FromSep -/

instance (priority := default - 10) fromSep_sep [MoBI PROP] (P1 P2 : PROP) :
    FromSep iprop(P1 ∗ P2) P1 P2 := ⟨.rfl⟩

instance (priority := default - 20) fromSep_and [MoBI PROP] (P1 P2 : PROP)
    [TCOr (Affine P1) (Absorbing P2)] [TCOr (Affine P2) (Absorbing P1)] :
    FromSep iprop(P1 ∧ P2) P1 P2 where
  from_sep := sep_and

instance (priority := default + 20) fromSep_pure (φ ψ : Prop) [MoBI PROP] :
    FromSep (PROP := PROP) iprop(⌜φ ∧ ψ⌝) iprop(⌜φ⌝) iprop(⌜ψ⌝) where
  from_sep := pure_sep.1

instance (priority := default + 20) fromSep_pure_iff (φ ψ : Prop) [MoBI PROP] :
    FromSep (PROP := PROP) iprop(⌜φ ↔ ψ⌝) iprop(⌜φ → ψ⌝) iprop(⌜ψ → φ⌝) where
  from_sep := pure_sep.mp.trans <| pure_mono fun h => ⟨h.left, h.right⟩

instance (priority := default + 10) fromSep_affinely [MoBI PROP] (P Q1 Q2 : PROP)
    [h : FromSep P Q1 Q2] : FromSep iprop(<affine> P) iprop(<affine> Q1) iprop(<affine> Q2) where
  from_sep := affinely_sep_mpr.trans (affinely_mono h.1)

instance (priority := default + 10) fromSep_intuitionistically [MoBI PROP] (P Q1 Q2 : PROP)
    [h : FromSep P Q1 Q2] : FromSep iprop(□ P) iprop(□ Q1) iprop(□ Q2) where
  from_sep := intuitionistically_sep_mpr.trans (intuitionistically_mono h.1)

instance (priority := default + 10) fromSep_absorbingly [MoBI PROP] (P Q1 Q2 : PROP)
    [h : FromSep P Q1 Q2] : FromSep iprop(<absorb> P) iprop(<absorb> Q1) iprop(<absorb> Q2) where
  from_sep := absorbingly_sep.2.trans (absorbingly_mono h.1)

instance (priority := default + 10) fromSep_persistently [MoBI PROP] (P Q1 Q2 : PROP)
    [h : FromSep P Q1 Q2] : FromSep iprop(<pers> P) iprop(<pers> Q1) iprop(<pers> Q2) where
  from_sep := persistently_sep_mpr.trans (persistently_mono h.1)

/-! ### AndIntoSep -/

@[ipm_class]
class inductive AndIntoSep {PROP} [MoBI PROP] : PROP → outParam PROP → PROP → outParam PROP → Prop
  | affine (P Q Q' : PROP) [Affine P] [h : FromAffinely Q' Q] : AndIntoSep P P Q Q'
  | affinely (P Q : PROP) : AndIntoSep P iprop(<affine> P) Q Q

attribute [instance (default + 10), ipm_backtrack] AndIntoSep.affine
attribute [instance, ipm_backtrack] AndIntoSep.affinely

/-! ### IntoSep -/

instance intoSep_sep [MoBI PROP] (P Q : PROP) : IntoSep iprop(P ∗ Q) P Q := ⟨.rfl⟩

set_option synthInstance.checkSynthOrder false in
@[ipm_backtrack]
instance intoSep_and_persistent_left [MoBI PROP] (P Q P' Q' : PROP) [Persistent P]
    [inst : AndIntoSep P P' Q Q'] : IntoSep iprop(P ∧ Q) P' Q' where
  into_sep :=
    match P', inst with
    | _, AndIntoSep.affine (h := h) .. =>
      calc
        _ ⊢ <affine> P ∧ Q          := and_mono_left (affine_affinely _).mpr
        _ ⊢ P ∧ <affine> Q          := affinely_and_left_right.mp
        _ ⊢ <affine> P ∗ <affine> Q := persistent_and_affinely_sep_left_mp
        _ ⊢ P ∗ Q'                  := sep_mono (affine_affinely _).mp h.from_affinely
    | _, AndIntoSep.affinely .. => persistent_and_affinely_sep_left_mp

set_option synthInstance.checkSynthOrder false in
@[ipm_backtrack]
instance intoSep_and_persistent_right [MoBI PROP] (P Q P' Q' : PROP) [Persistent Q]
    [inst : AndIntoSep Q Q' P P'] : IntoSep iprop(P ∧ Q) P' Q' where
  into_sep :=
    match P', inst with
    | P', AndIntoSep.affine (h := h) .. =>
      calc
        _ ⊢ P ∧ <affine> Q          := and_mono_right (affine_affinely _).mpr
        _ ⊢ <affine> P ∧ Q          := affinely_and_left_right.mpr
        _ ⊢ <affine> P ∗ <affine> Q := persistent_and_affinely_sep_right_mp
        _ ⊢ P' ∗ Q                  := sep_mono h.from_affinely (affine_affinely _).mp
    | _, AndIntoSep.affinely .. => persistent_and_affinely_sep_right_mp

instance intoSep_pure (φ ψ : Prop) [MoBI PROP] :
    IntoSep (PROP := PROP) iprop(⌜φ ∧ ψ⌝) iprop(⌜φ⌝) iprop(⌜ψ⌝) where
  into_sep := pure_and.2.trans persistent_and_sep_mp

@[ipm_backtrack]
instance (priority := high) intoSep_affinely [MoBI PROP] [BIPositive PROP] (P Q1 Q2 : PROP)
    [h : IntoSep P Q1 Q2] : IntoSep iprop(<affine> P) iprop(<affine> Q1) iprop(<affine> Q2) where
  into_sep := (affinely_mono h.1).trans affinely_sep.1

@[ipm_backtrack]
instance (priority := high) intoSep_intuitionistically [MoBI PROP] [BIPositive PROP]
    (P Q1 Q2 : PROP) [h : IntoSep P Q1 Q2] : IntoSep iprop(□ P) iprop(□ Q1) iprop(□ Q2) where
  into_sep := (intuitionistically_mono h.1).trans intuitionistically_sep.1

-- Rocq: This instance is kind of strange, it just gets rid of the affinely.

instance (priority := default - 10) intoSep_affinely_trim [MoBI PROP] (P Q1 Q2 : PROP)
    [h : IntoSep P Q1 Q2] : IntoSep iprop(<affine> P) Q1 Q2 where
  into_sep := affinely_elim.trans h.1

@[ipm_backtrack]
instance intoSep_persistently [MoBI PROP] [BIPositive PROP] (P Q1 Q2 : PROP)
    [h : IntoSep P Q1 Q2] : IntoSep iprop(<pers> P) iprop(<pers> Q1) iprop(<pers> Q2) where
  into_sep := (persistently_mono h.1).trans persistently_sep.1

@[ipm_backtrack]
instance intoSep_persistently_affine [MoBI PROP] (P Q1 Q2 : PROP) [h : IntoSep P Q1 Q2]
    [TCOr (Affine Q1) (Absorbing Q2)] [TCOr (Affine Q2) (Absorbing Q1)] :
    IntoSep iprop(<pers> P) iprop(<pers> Q1) iprop(<pers> Q2) where
  into_sep := calc
    _ ⊢ <pers> (Q1 ∧ Q2)      := persistently_mono <| h.into_sep.trans sep_and
    _ ⊢ <pers> Q1 ∧ <pers> Q2 := persistently_and.mp
    _ ⊢ <pers> Q1 ∗ <pers> Q2 := persistently_and_imp_sep

@[ipm_backtrack]
instance intoSep_intuitionistically_affine [MoBI PROP] (P Q1 Q2 : PROP) [h : IntoSep P Q1 Q2]
    [TCOr (Affine Q1) (Absorbing Q2)] [TCOr (Affine Q2) (Absorbing Q1)] :
    IntoSep iprop(□ P) iprop(□ Q1) iprop(□ Q2) where
  into_sep := calc
    _ ⊢ □ (Q1 ∧ Q2) := intuitionistically_mono <| h.into_sep.trans sep_and
    _ ⊢ □ Q1 ∧ □ Q2 := intuitionistically_and.mp
    _ ⊢ □ Q1 ∗ □ Q2 := and_sep_intuitionistically.mp

/-! ### FromOr -/

instance fromOr_or [MoBI PROP] (P1 P2 : PROP) : FromOr iprop(P1 ∨ P2) P1 P2 := ⟨.rfl⟩

instance fromOr_pure (φ ψ : Prop) [MoBI PROP] :
    FromOr (PROP := PROP) iprop(⌜φ ∨ ψ⌝) iprop(⌜φ⌝) iprop(⌜ψ⌝) where
  from_or := pure_or.1

instance fromOr_affinely [MoBI PROP] (P Q1 Q2 : PROP) [h : FromOr P Q1 Q2] :
    FromOr iprop(<affine> P) iprop(<affine> Q1) iprop(<affine> Q2) where
  from_or := affinely_or.2.trans (affinely_mono h.1)

instance fromOr_intuitionistically [MoBI PROP] (P Q1 Q2 : PROP) [h : FromOr P Q1 Q2] :
    FromOr iprop(□ P) iprop(□ Q1) iprop(□ Q2) where
  from_or := intuitionistically_or_mpr.trans (intuitionistically_mono h.1)

instance fromOr_absorbingly [MoBI PROP] (P Q1 Q2 : PROP) [h : FromOr P Q1 Q2] :
    FromOr iprop(<absorb> P) iprop(<absorb> Q1) iprop(<absorb> Q2) where
  from_or := absorbingly_or.2.trans (absorbingly_mono h.1)

instance fromOr_persistently [MoBI PROP] (P Q1 Q2 : PROP) [h : FromOr P Q1 Q2] :
    FromOr iprop(<pers> P) iprop(<pers> Q1) iprop(<pers> Q2) where
  from_or := persistently_or_mpr.trans (persistently_mono h.1)

/-! ### IntoOr -/

instance intoOr_or [MoBI PROP] (P Q : PROP) : IntoOr iprop(P ∨ Q) P Q := ⟨.rfl⟩

instance intoOr_pure (φ ψ : Prop) [MoBI PROP] :
    IntoOr (PROP := PROP) iprop(⌜φ ∨ ψ⌝) iprop(⌜φ⌝) iprop(⌜ψ⌝) where
  into_or := pure_or.2

instance intoOr_affinely [MoBI PROP] (P Q1 Q2 : PROP) [h : IntoOr P Q1 Q2] :
    IntoOr iprop(<affine> P) iprop(<affine> Q1) iprop(<affine> Q2) where
  into_or := (affinely_mono h.1).trans affinely_or.1

instance intoOr_intuitionistically [MoBI PROP] [Quantifiers PROP] [BIPersistentlyExist PROP]
    (P Q1 Q2 : PROP) [h : IntoOr P Q1 Q2] :
    IntoOr iprop(□ P) iprop(□ Q1) iprop(□ Q2) where
  into_or := (intuitionistically_mono h.1).trans intuitionistically_or.1

instance intoOr_absorbingly [MoBI PROP] (P Q1 Q2 : PROP) [h : IntoOr P Q1 Q2] :
    IntoOr iprop(<absorb> P) iprop(<absorb> Q1) iprop(<absorb> Q2) where
  into_or := (absorbingly_mono h.1).trans absorbingly_or.1

instance intoOr_persistently [MoBI PROP] [Quantifiers PROP] [BIPersistentlyExist PROP]
    (P Q1 Q2 : PROP) [h : IntoOr P Q1 Q2] :
    IntoOr iprop(<pers> P) iprop(<pers> Q1) iprop(<pers> Q2) where
  into_or := (persistently_mono h.1).trans persistently_or.1

/-! ### IntoPersistently -/

instance (priority := default + 20) intoPersistently_persistently (p : Bool) [MoBI PROP]
    (P Q : PROP) [h : IntoPersistently true P Q] : IntoPersistently p iprop(<pers> P) Q where
  into_persistently := persistentlyIf_persistently.1.trans h.1

instance (priority := default + 20) intoPersistently_affinely (p : Bool) [MoBI PROP]
    (P Q : PROP) [h : IntoPersistently p P Q] : IntoPersistently p iprop(<affine> P) Q where
  into_persistently := (persistentlyIf_mono affinely_elim).trans h.1

instance (priority := default + 20) intoPersistently_intuitionistically (p : Bool) [MoBI PROP]
    (P Q : PROP) [h : IntoPersistently true P Q] : IntoPersistently p iprop(□ P) Q where
  into_persistently := persistentlyIf_intutitionistically.trans h.1

instance (priority := default + 10) intoPersistently_self [MoBI PROP] (P : PROP) :
    IntoPersistently true P P := ⟨.rfl⟩

instance (priority := default - 10) intoPersistently_persistent [MoBI PROP] (P : PROP)
    [h : Persistent P] : IntoPersistently false P P where
  into_persistently := h.1

/-! ### FromAffinely -/

@[ipm_backtrack]
instance fromAffinely_affine [MoBI PROP] (P : PROP) [Affine P] : FromAffinely P P true where
  from_affinely := affinely_elim

instance (priority := default - 50) fromAffinely_default [MoBI PROP] (P : PROP) :
    FromAffinely iprop(<affine> P) P true := ⟨.rfl⟩

instance (priority := default - 10) fromAffinely_intuitionistically [MoBI PROP] (P : PROP) :
    FromAffinely iprop(□ P) iprop(<pers> P) true := ⟨.rfl⟩

instance fromAffinely_self [MoBI PROP] (P : PROP) : FromAffinely P P false := ⟨.rfl⟩

/-! ### IntoAbsorbingly -/

instance (priority := default + 30) intoAbsorbingly_true [MoBI PROP] :
    IntoAbsorbingly (PROP := PROP) iprop(True) emp where
  into_absorbingly := absorbingly_emp.2

@[ipm_backtrack]
instance (priority := default + 20) intoAbsorbingly_absorbing [MoBI PROP]
    (P : PROP) [Absorbing P] : IntoAbsorbingly P P where
  into_absorbingly := absorbing_absorbingly.2

instance (priority := default + 10) intoAbsorbingly_intuitionistically [MoBI PROP] (P : PROP) :
    IntoAbsorbingly iprop(<pers> P) iprop(□ P) where
  into_absorbingly := absorbingly_intuitionistically.2

instance (priority := default - 10) intoAbsorbingly_default [MoBI PROP] (P : PROP) :
    IntoAbsorbingly iprop(<absorb> P) P := ⟨.rfl⟩

/-! ### FromAssumption -/

instance (priority := default + 100) fromAssumption_exact (p : Bool) [MoBI PROP]
    ioP (P : PROP) : FromAssumption p ioP P P where
  from_assumption := intuitionisticallyIf_elim

instance (priority := default + 30) fromAssumption_persistently_right [MoBI PROP] ioP (P Q : PROP)
    [h : FromAssumption true ioP P Q] : FromAssumption true ioP P iprop(<pers> Q) where
  from_assumption := (persistent (P := iprop(□ P))).trans (persistently_mono h.1)

instance (priority := default + 30) fromAssumption_affinely_right [MoBI PROP] ioP (P Q : PROP)
    [h : FromAssumption true ioP P Q] : FromAssumption true ioP P iprop(<affine> Q) where
  from_assumption := affinely_idem.2.trans <| affinely_mono h.1

instance (priority := default + 30) fromAssumption_intuitionistically_right [MoBI PROP]
    ioP (P Q : PROP) [h : FromAssumption true ioP P Q] : FromAssumption true ioP P iprop(□ Q) where
  from_assumption := intuitionistically_idem.2.trans <| intuitionistically_mono h.1

instance (priority := default + 20) fromAssumption_absorbingly_right (p : Bool) [MoBI PROP]
    ioP (P Q : PROP) [h : FromAssumption p ioP P Q] : FromAssumption p ioP P iprop(<absorb> Q) where
  from_assumption := absorbingly_intro.trans <| absorbingly_mono h.1

instance (priority := default + 20) fromAssumption_intuitionistically_left (p : Bool) [MoBI PROP]
    (P Q : PROP) [h : FromAssumption true .in P Q] : FromAssumption p .in iprop(□ P) Q where
  from_assumption := intuitionisticallyIf_intutitionistically.1.trans h.1

instance (priority := default + 20) fromAssumption_intuitionistically_l_true
    (p : Bool) [MoBI PROP] (P Q : PROP) [h : FromAssumption p .in P Q] :
    FromAssumption p .in iprop(□ P) Q where
  from_assumption := calc
    _ ⊢ □ □?p P := (intuitionisticallyIf_comm_iff (q := true)).1
    _ ⊢ □?p P   := intuitionistically_elim
    _ ⊢ Q       := h.from_assumption

instance (priority := default + 30) fromAssumption_persistently_l_true [MoBI PROP] (P Q : PROP)
    [h : FromAssumption true .in P Q] : FromAssumption true .in iprop(<pers> P) Q where
  from_assumption := intuitionistically_persistently.1.trans h.1

instance (priority := default + 30) fromAssumption_persistently_l_false [MoBI PROP] [BIAffine PROP]
    (P Q : PROP) [h : FromAssumption true .in P Q] : FromAssumption false .in iprop(<pers> P) Q where
  from_assumption := intuitionistically_iff_persistently.2.trans h.1

instance (priority := default + 20) fromAssumption_affinely_left (p : Bool) [MoBI PROP]
    (P Q : PROP) [h : FromAssumption p .in P Q] : FromAssumption p .in iprop(<affine> P) Q where
  from_assumption := (intuitionisticallyIf_mono affinely_elim).trans h.1

set_option synthInstance.checkSynthOrder false in

instance (priority := default + 10) fromAssumption_forall (p : Bool) [MoBI PROP] [Quantifiers PROP]
    (Φ : α → PROP) (x : α) (Q : PROP) [h : FromAssumption p .in (Φ x) Q] :
    FromAssumption p .in iprop(∀ x, Φ x) Q where
  from_assumption := (intuitionisticallyIf_mono <| forall_elim x).trans h.1

-- TODO: Do these two instances exist in Rocq? Do we want to have them?
set_option synthInstance.checkSynthOrder false in
@[ipm_backtrack]
instance fromAssumption_and_left [MoBI PROP] (p : Bool) (P1 P2 Q : PROP)
    [h : FromAssumption p .in P1 Q] : FromAssumption p .in iprop(P1 ∧ P2) Q where
  from_assumption :=
    match p, h with
    | true, h => calc
        _ ⊢ □ P1 ∧ □ P2 := intuitionistically_and.mp
        _ ⊢ □ P1        := and_elim_l
        _ ⊢ Q           := h.from_assumption
    | false, h => and_elim_l.trans h.from_assumption

set_option synthInstance.checkSynthOrder false in
@[ipm_backtrack]
instance fromAssumption_and_right [MoBI PROP] (p : Bool) (P1 P2 Q : PROP)
    [h : FromAssumption p .in P2 Q] : FromAssumption p .in iprop(P1 ∧ P2) Q where
  from_assumption :=
    match p, h with
    | true, h => calc
        _ ⊢ □ P1 ∧ □ P2 := intuitionistically_and.mp
        _ ⊢ □ P2        := and_elim_r
        _ ⊢ Q           := h.1
    | false, h => and_elim_r.trans h.1

/-! ### IntoPure -/

instance intoPure_pure (φ : Prop) [MoBI PROP] : IntoPure (PROP := PROP) iprop(⌜φ⌝) φ := ⟨.rfl⟩

instance intoPure_pure_and (φ1 φ2 : Prop) [MoBI PROP] (P1 P2 : PROP)
    [h1 : IntoPure P1 φ1] [h2 : IntoPure P2 φ2] : IntoPure iprop(P1 ∧ P2) (φ1 ∧ φ2) where
  into_pure := (and_mono h1.1 h2.1).trans pure_and.1

instance intoPure_pure_or (φ1 φ2 : Prop) [MoBI PROP] (P1 P2 : PROP)
    [h1 : IntoPure P1 φ1] [h2 : IntoPure P2 φ2] : IntoPure iprop(P1 ∨ P2) (φ1 ∨ φ2) where
  into_pure := (or_mono h1.1 h2.1).trans pure_or.1

instance intoPure_pure_imp (φ1 φ2 : Prop) [MoBI PROP] (P1 P2 : PROP)
    [h1 : FromPure a P1 .out φ1] [or : TCOr (TCEq a false) (BIAffine PROP)]
    [h2 : IntoPure P2 φ2] : IntoPure iprop(P1 → P2) (φ1 → φ2) where
  into_pure := (imp_mono h1.1 h2.1).trans <| match a, or with
    | false, _ => pure_imp.2
    | true, TCOr.r => (imp_mono_left (affine_affinely _).2).trans pure_imp.2
    | true, TCOr.l (t:=heq) => nomatch heq

instance intoPure_exists [MoBI PROP] [Quantifiers PROP] (Φ : α → PROP) (φ : α → Prop)
    [h : ∀ x, IntoPure (Φ x) (φ x)] : IntoPure iprop(∃ x, Φ x) (∃ x, φ x) where
  into_pure := (exists_mono fun x => (h x).1).trans pure_exists.1

instance intoPure_pure_sep (φ1 φ2 : Prop) [MoBI PROP] (P1 P2 : PROP)
    [h1 : IntoPure P1 φ1] [h2 : IntoPure P2 φ2] : IntoPure iprop(P1 ∗ P2) (φ1 ∧ φ2) where
  into_pure := calc
    _ ⊢ ⌜φ1⌝ ∗ ⌜φ2⌝ := sep_mono h1.into_pure h2.into_pure
    _ ⊢ ⌜φ1⌝ ∧ ⌜φ2⌝ := sep_and
    _ ⊢ ⌜φ1 ∧ φ2⌝   := pure_and.mp

instance intoPure_affinely [MoBI PROP] (P : PROP) (φ : Prop)
    [h : IntoPure P φ] : IntoPure iprop(<affine> P) φ where
  into_pure := affinely_elim.trans h.1

instance intoPure_intuitionistically [MoBI PROP] (P : PROP) (φ : Prop)
    [h : IntoPure P φ] : IntoPure iprop(□ P) φ where
  into_pure := intuitionistically_elim.trans h.1

instance intoPure_absorbingly [MoBI PROP] (P : PROP) (φ : Prop)
    [h : IntoPure P φ] : IntoPure iprop(<absorb> P) φ where
  into_pure := (absorbingly_mono h.1).trans absorbingly_pure.1

instance intoPure_persistently [MoBI PROP] (P : PROP) (φ : Prop)
    [h : IntoPure P φ] : IntoPure iprop(<pers> P) φ where
  into_pure := (persistently_mono h.1).trans persistently_elim

/--
  The Rocq instance has `BiPureForall PROP` as a premise. This premise is not
  necessary in Lean, as `pure_forall` is provable classically for every BI,
  and thus `BiPureForall` is ignored in Lean.
-/

instance intoPure_forall {α} [MoBI PROP] [Quantifiers PROP] (Φ : α → PROP) (φ : α → Prop)
    [h : ∀ x, IntoPure (Φ x) (φ x)] : IntoPure iprop(∀ x, Φ x) (∀ x, φ x) where
  into_pure := (forall_mono fun x => (h x).into_pure).trans pure_forall.mpr

/--
  The Rocq instance has `BiPureForall PROP` as a premise. This premise is not
  necessary in Lean, as `(⌜φ1⌝ → ⌜φ2⌝) ⊢ ⌜φ1 → φ2⌝` is provable directly using
  `pure_imp` in Lean.
-/

instance intoPure_pure_wand [MoBI PROP] (a : Bool) (φ1 φ2 : Prop) (P1 P2 : PROP)
    [h1 : FromPure a P1 .out φ1] [h2 : IntoPure P2 φ2] :
    IntoPure iprop(P1 -∗ P2) (φ1 → φ2) where
  into_pure := by
    calc
      _ ⊢ <affine>?a ⌜φ1⌝ -∗ ⌜φ2⌝ := wand_mono h1.from_pure h2.into_pure
      _ ⊢ <affine> ⌜φ1⌝ -∗ ⌜φ2⌝   := wand_mono_left affinely_affinelyIf
      _ ⊢ ⌜φ1⌝ → ⌜φ2⌝             := imp_intro <| pure_elim_right fun hφ1 => ?_
      _ ⊢ ⌜φ1 → φ2⌝               := pure_imp.mpr
    calc
      _ ⊢ emp ∗ (<affine> ⌜φ1⌝ -∗ ⌜φ2⌝)           := emp_sep.mpr
      _ ⊢ <affine> ⌜φ1⌝ ∗ (<affine> ⌜φ1⌝ -∗ ⌜φ2⌝) :=
          sep_mono_left <| affinely_intro <| pure_intro hφ1
      _ ⊢ ⌜φ2⌝                                    := wand_elim_right

/-! ### FromPure -/

instance fromPure_emp [MoBI PROP] : FromPure (PROP := PROP) true emp ioφ True where
  from_pure := affinely_true.1

instance fromPure_pure [MoBI PROP] (φ : Prop) :
    FromPure (PROP := PROP) false iprop(⌜φ⌝) ioφ φ where
  from_pure := .rfl

instance fromPure_pure_and (a1 a2 : Bool) (φ1 φ2 : Prop) [MoBI PROP] (P1 P2 : PROP)
    [h1 : FromPure a1 P1 io φ1] [h2 : FromPure a2 P2 io φ2] :
    FromPure (a1 || a2) iprop(P1 ∧ P2) io (φ1 ∧ φ2) where
  from_pure := by
    calc
      _ ⊢ <affine>?(a1 || a2) (⌜φ1⌝ ∧ ⌜φ2⌝) := affinelyIf_mono pure_and.2
      _ ⊢ <affine>?(a1 || a2) ⌜φ1⌝ ∧ <affine>?(a1 || a2) ⌜φ2⌝ := affinelyIf_and.1
      _ ⊢ P1 ∧ P2 := and_mono ((affinelyIf_flag_mono ?_).trans h1.1)
                              ((affinelyIf_flag_mono ?_).trans h2.1) <;> simp_all

instance fromPure_pure_or (a1 a2 : Bool) (φ1 φ2 : Prop) [MoBI PROP] (P1 P2 : PROP)
    [h1 : FromPure a1 P1 io φ1] [h2 : FromPure a2 P2 io φ2] :
    FromPure (a1 || a2) iprop(P1 ∨ P2) io (φ1 ∨ φ2) where
  from_pure := by
    calc
      _ ⊢ <affine>?(a1 || a2) (⌜φ1⌝ ∨ ⌜φ2⌝) := affinelyIf_mono pure_or.2
      _ ⊢ <affine>?(a1 || a2) ⌜φ1⌝ ∨ <affine>?(a1 || a2) ⌜φ2⌝ := affinelyIf_or.1
      _ ⊢ P1 ∨ P2 := or_mono ((affinelyIf_flag_mono ?_).trans h1.1)
                             ((affinelyIf_flag_mono ?_).trans h2.1) <;> simp_all

instance fromPure_pure_imp (a : Bool) (φ1 φ2 : Prop) [MoBI PROP] (P1 P2 : PROP)
    [h1 : IntoPure P1 φ1] [h2 : FromPure a P2 io φ2] : FromPure a iprop(P1 → P2) io (φ1 → φ2) where
  from_pure := calc
    _ ⊢ <affine>?a (⌜φ1⌝ → ⌜φ2⌝) := affinelyIf_mono pure_imp.mp
    _ ⊢ ⌜φ1⌝ → <affine>?a ⌜φ2⌝   :=
        imp_intro <| affinelyIf_and_left.mp.trans (affinelyIf_mono imp_elim_left)
    _ ⊢ P1 → P2                  := imp_mono h1.into_pure h2.from_pure

instance fromPure_exists (a : Bool) [MoBI PROP] [Quantifiers PROP] (Φ : α → PROP) (φ : α → Prop)
    [h : ∀ x, FromPure a iprop(Φ x) io (φ x)] : FromPure a iprop(∃ x, Φ x) io (∃ x, φ x) where
  from_pure := calc
    _ ⊢ <affine>?a ∃ x, ⌜φ x⌝ := affinelyIf_mono pure_exists.mpr
    _ ⊢ ∃ x, <affine>?a ⌜φ x⌝ := affinelyIf_exists.mp
    _ ⊢ ∃ a, Φ a              := exists_mono fun x => (h x).from_pure

instance fromPure_forall (a : Bool) [MoBI PROP] [Quantifiers PROP] (Φ : α → PROP) (φ : α → Prop)
    [h : ∀ x, FromPure a iprop(Φ x) io (φ x)] : FromPure a iprop(∀ x, Φ x) io (∀ x, φ x) where
  from_pure := calc
    _ ⊢ <affine>?a ∀ x, ⌜φ x⌝ := affinelyIf_mono pure_forall.1
    _ ⊢ ∀ x, <affine>?a ⌜φ x⌝ := affinelyIf_forall
    _ ⊢ ∀ a, Φ a              := forall_mono fun x => (h x).1

instance fromPure_pure_sep_true (a1 a2 : Bool) (φ1 φ2 : Prop) [MoBI PROP] (P1 P2 : PROP)
    [h1 : FromPure a1 P1 io φ1] [h2 : FromPure a2 P2 io φ2] :
    FromPure (a1 && a2) iprop(P1 ∗ P2) io (φ1 ∧ φ2) where
  from_pure := by
    calc
      _ ⊢ <affine>?(a1 && a2) (⌜φ1⌝ ∧ ⌜φ2⌝) := affinelyIf_mono pure_and.2
      _ ⊢@{PROP} <affine>?a1 ⌜φ1⌝ ∗ <affine>?a2 ⌜φ2⌝ := ?_
      _ ⊢ P1 ∗ P2 := sep_mono h1.1 h2.1
    exact match a1, a2 with
      | false, false => persistent_and_sep_mp
      | false, true => persistent_and_affinely_sep_right.1
      | true, false => persistent_and_affinely_sep_left.1
      | true, true => affinely_and.1.trans persistent_and_sep_mp

instance fromPure_pure_wand (φ1 φ2 : Prop) [MoBI PROP] (P1 P2 : PROP)
    [h1 : IntoPure P1 φ1] [h2 : FromPure a P2 io φ2] [or : TCOr (TCEq a false) (Affine P1)] :
    FromPure a iprop(P1 -∗ P2) io (φ1 → φ2) where
  from_pure := match a, or, h2 with
    | false, _, h2 => pure_wand_mpr.trans (wand_mono h1.1 h2.1)
    | true, TCOr.r, h2 => by
      refine (wand_intro ?_).trans (wand_mono_right h2.1)
      calc
        _ ⊢ ⌜φ1 → φ2⌝ ∧ P1            := persistent_and_affinely_sep_left.2
        _ ⊢ ⌜φ1 → φ2⌝ ∧ <affine> P1   := and_mono_right (affine_affinely P1).2
        _ ⊢ <affine> (⌜φ1 → φ2⌝ ∧ P1) := affinely_and_right.1
        _ ⊢ <affine> ⌜φ2⌝             :=
            affinely_mono <| (and_mono pure_imp.1 h1.1).trans imp_elim_left
    | true, .l (t := h_teq), _ => nomatch h_teq

instance fromPure_persistently [MoBI PROP] (P : PROP) (a : Bool) (φ : Prop)
    [h : FromPure a P io φ] : FromPure false iprop(<pers> P) io φ where
  from_pure := calc
    _ ⊢ ⌜φ⌝      := affinelyIf_elim
    _ ⊢@{PROP} <pers> ⌜φ⌝ := persistently_pure.2
    _ ⊢ <pers> <affine> ⌜φ⌝ := persistently_affinely.2
    _ ⊢ <pers> P := persistently_mono <| affinely_affinelyIf.trans h.1

instance fromPure_affinely_true (a : Bool) [MoBI PROP] (P : PROP) (φ : Prop)
    [h : FromPure a P io φ] : FromPure true iprop(<affine> P) io φ where
  from_pure := affinely_idem.2.trans <| affinely_mono <| affinely_affinelyIf.trans h.1

instance fromPure_intuitionistically_true (a : Bool) [MoBI PROP] (P : PROP) (φ : Prop)
    [h : FromPure a P io φ] : FromPure true iprop(□ P) io φ where
  from_pure := calc
    _ ⊢ □ <affine> ⌜φ⌝            := intuitionistically_of_intuitionistic.2
    _ ⊢ □ <affine> <affine>?a ⌜φ⌝ :=
        intuitionistically_mono <| affinely_idem.2.trans <| affinely_mono <| affinely_affinelyIf
    _ ⊢ □ <affine>?a ⌜φ⌝          := intuitionistically_affinely.1
    _ ⊢ □ P                       := intuitionistically_mono h.1

instance fromPure_absorbingly (a : Bool) [MoBI PROP] (P : PROP) (φ : Prop)
    [h : FromPure a P io φ] : FromPure false iprop(<absorb> P) io φ where
  from_pure := absorbingly_affinely_intro_of_persistent.trans <|
    absorbingly_mono <| affinely_affinelyIf.trans h.1

/-! ### FromModal -/

instance (priority := default + 10) fromModal_affinely [MoBI PROP] io (P : PROP) :
  FromModal io modality_affinely True iprop(<affine> P) iprop(<affine> P) P where
  from_modal := by simp [modality_affinely]

instance (priority := default + 10) fromModal_persistently [MoBI PROP] io (P : PROP) :
  FromModal io modality_persistently True iprop(<pers> P) iprop(<pers> P) P where
  from_modal := by simp [modality_persistently]

instance (priority := default + 20) fromModal_intuitionistically [MoBI PROP] io (P : PROP) :
    FromModal io modality_intuitionistically True iprop(□ P) iprop(□ P) P where
  from_modal := by simp [modality_intuitionistically]

@[ipm_backtrack]
instance (priority := default + 30) fromModal_intuitionistically_affine_bi
    [MoBI PROP] [BIAffine PROP] (P : PROP) io :
    FromModal io modality_persistently True iprop(□ P) iprop(□ P) P where
  from_modal := by simp [modality_persistently]; apply intuitionistically_iff_persistently.2

instance fromModal_absorbingly [MoBI PROP] (P : PROP) io :
  FromModal io modality_id True iprop(<absorb> P) iprop(<absorb> P) P where
  from_modal := by simp [modality_id]; apply absorbingly_intro

/-! ### ElimModal -/

instance elimModal_wand [MoBI PROP] φ p p' io (P P' Q Q' R : PROP)
    [h : ElimModal φ p io p' P P' Q Q'] :
    ElimModal φ p io p' P P' iprop(R -∗ Q) iprop(R -∗ Q') where
  elim_modal hφ := by
    refine wand_intro ?_
    calc
      _ ⊢ □?p P ∗ (□?p' P' -∗ R -∗ Q') ∗ R := sep_assoc.1
      _ ⊢ □?p P ∗ (□?p' P' -∗ Q') :=
          sep_mono_right <| wand_elim <| wand_intro_left <| wand_intro_left <| sep_assoc.2.trans ?_
      _ ⊢ Q := h.1 hφ
    calc
      _ ⊢ (R ∗ □?p' P') ∗ (□?p' P' -∗ R -∗ Q') := sep_mono_left sep_comm.1
      _ ⊢ R ∗ □?p' P' ∗ (□?p' P' -∗ R -∗ Q')   := sep_assoc.1
      _ ⊢ Q'                                   := wand_elim_swap <| wand_elim_swap .rfl

instance elimModal_wandM [MoBI PROP] φ p p' io (P P' Q Q' : PROP) (mR : Option PROP)
    [h : ElimModal φ p io p' P P' Q Q'] :
    ElimModal φ p io p' P P' iprop(mR -∗? Q) iprop(mR -∗? Q') where
  elim_modal hφ := calc
    _ ⊢ □?p P ∗ (□?p' P' -∗ mR.getD iprop(emp) -∗ Q') :=
        sep_mono_right <| wand_mono_right wandM_sound.mp
    _ ⊢ mR.getD iprop(emp) -∗ Q                       :=
        (elimModal_wand φ p p' io P P' Q Q' (mR.getD emp)).elim_modal hφ
    _ ⊢ mR -∗? Q                                      := wandM_sound.mpr

instance elimModal_forall [MoBI PROP] [Quantifiers PROP] φ p p' io P P' (Φ Ψ : α → PROP)
    [h : ∀ x, ElimModal φ p io p' P P' (Φ x) (Ψ x)] :
    ElimModal φ p io p' P P' iprop(∀ x, Φ x) iprop(∀ x, Ψ x) where
  elim_modal hφ := forall_intro fun a =>
    (sep_mono_right (wand_mono_right (forall_elim a))).trans ((h a).1 hφ)

instance elimModal_absorbingly_here [MoBI PROP] p io (P Q : PROP) [Absorbing Q] :
    ElimModal True p io false iprop(<absorb> P) P Q Q where
  elim_modal _ := calc
    _ ⊢ <absorb> P ∗ (P -∗ Q)   := sep_mono_left intuitionisticallyIf_elim
    _ ⊢ <absorb> (P ∗ (P -∗ Q)) := absorbingly_sep_left.1
    _ ⊢ P ∗ (P -∗ Q)            := absorbing_absorbingly.1
    _ ⊢ Q                       := wand_elim_right

/-! ### AddModal -/

theorem addModal_wand_mp [MoBI PROP] {P P' Q R : PROP} [h : AddModal P P' Q] :
    P ∗ (P' -∗ R -∗ Q) ⊢ R -∗ Q := by
  have h1 : (P' -∗ R -∗ Q) ∗ R ⊢ P' -∗ Q := by
    apply wand_intro
    calc
      _ ⊢ (P' -∗ R -∗ Q) ∗ R ∗ P'   := sep_assoc.mp
      _ ⊢ (P' -∗ R -∗ Q) ∗ P' ∗ R   := sep_mono_right sep_comm.mp
      _ ⊢ ((P' -∗ R -∗ Q) ∗ P') ∗ R := sep_assoc.mpr
      _ ⊢ (R -∗ Q) ∗ R              := sep_mono_left wand_elim_left
      _ ⊢ Q                         := wand_elim_left
  apply wand_intro
  calc
    _ ⊢ P ∗ (P' -∗ R -∗ Q) ∗ R := sep_assoc.mp
    _ ⊢ P ∗ (P' -∗ Q)          := sep_mono_right h1
    _ ⊢ Q                      := h.add_modal

instance addModal_wand [MoBI PROP] (P P' Q R : PROP) [h : AddModal P P' Q] :
    AddModal P P' iprop(R -∗ Q) where
  add_modal := addModal_wand_mp

instance addModal_wandM [MoBI PROP] (P P' Q : PROP) (mR : Option PROP)
    [h : AddModal P P' Q] : AddModal P P' iprop(mR -∗? Q) where
  add_modal := by
    cases mR with
    | none => exact h.add_modal
    | some R => exact addModal_wand_mp

instance addModal_forall {A : Type} [MoBI PROP] [Quantifiers PROP] (P P' : PROP) (Φ : A → PROP)
    [h : ∀ x, AddModal P P' (Φ x)] : AddModal P P' iprop(∀ x, Φ x) where
  add_modal := by
    apply forall_intro
    intro a
    exact (sep_mono_right (wand_mono .rfl (forall_elim a))).trans (h a).add_modal

/-! ### CombineSepAs -/

instance (priority := default - 20) combineSepAs_default [MoBI PROP] (P Q : PROP) :
    CombineSepAs P Q iprop(P ∗ Q) where
  combine_sep_as := by rfl

instance combineSepAs_affinely [MoBI PROP] (Q1 Q2 P : PROP)
    [h : CombineSepAs Q1 Q2 P] :
    CombineSepAs iprop(<affine> Q1) iprop(<affine> Q2) iprop(<affine> P) where
  combine_sep_as := affinely_sep_mpr.trans (affinely_mono h.combine_sep_as)

instance combineSepAs_intuitionistically [MoBI PROP] (Q1 Q2 P : PROP)
    [h : CombineSepAs Q1 Q2 P] :
    CombineSepAs iprop(□ Q1) iprop(□ Q2) iprop(□ P) where
  combine_sep_as := intuitionistically_sep_mpr.trans (intuitionistically_mono h.combine_sep_as)

instance combineSepAs_absorbingly [MoBI PROP] (Q1 Q2 P : PROP)
    [h : CombineSepAs Q1 Q2 P] :
    CombineSepAs iprop(<absorb> Q1) iprop(<absorb> Q2) iprop(<absorb> P) where
  combine_sep_as :=
    (absorbingly_sep (P := Q1) (Q := Q2)).mpr.trans (absorbingly_mono h.combine_sep_as)

instance combineSepAs_persistently [MoBI PROP] (Q1 Q2 P : PROP)
    [h : CombineSepAs Q1 Q2 P] :
    CombineSepAs iprop(<pers> Q1) iprop(<pers> Q2) iprop(<pers> P) where
  combine_sep_as := persistently_sep_mpr.trans (persistently_mono h.combine_sep_as)

/-! ### CombineSepGives -/

instance combineSepGives_affinely [MoBI PROP] (Q1 Q2 P : PROP)
    [h : CombineSepGives Q1 Q2 P] :
    CombineSepGives iprop(<affine> Q1) iprop(<affine> Q2) P where
  combine_sep_gives := calc
    <affine> Q1 ∗ <affine> Q2 ⊢ <affine> (Q1 ∗ Q2) := affinely_sep_mpr
    _                         ⊢ <affine> <pers> P  := affinely_mono h.combine_sep_gives
    _                         ⊢ <pers> P           := affinely_elim

instance combineSepGives_intuitionistically [MoBI PROP] (Q1 Q2 P : PROP)
    [h : CombineSepGives Q1 Q2 P] :
    CombineSepGives iprop(□ Q1) iprop(□ Q2) P where
  combine_sep_gives := calc
    □ Q1 ∗ □ Q2 ⊢ □ (Q1 ∗ Q2) := intuitionistically_sep_mpr
    _           ⊢ □ <pers> P  := intuitionistically_mono h.combine_sep_gives
    _           ⊢ <pers> P    := intuitionistically_elim

instance combineSepGives_absorbingly [MoBI PROP] (Q1 Q2 P : PROP)
    [h : CombineSepGives Q1 Q2 P] :
    CombineSepGives iprop(<absorb> Q1) iprop(<absorb> Q2) P where
  combine_sep_gives := calc
    <absorb> Q1 ∗ <absorb> Q2 ⊢ <absorb> (Q1 ∗ Q2) := absorbingly_sep.mpr
    _                         ⊢ <absorb> <pers> P  := absorbingly_mono h.combine_sep_gives
    _                         ⊢ <pers> P           := absorbingly_persistently.mp

instance combineSepGives_persistently [MoBI PROP] (Q1 Q2 P : PROP)
    [h : CombineSepGives Q1 Q2 P] :
    CombineSepGives iprop(<pers> Q1) iprop(<pers> Q2) iprop(<pers> P) where
  combine_sep_gives := persistently_sep_mpr.trans (persistently_mono h.combine_sep_gives)

/-! ### ElimInv -/

instance elimInv_acc_without_close [MoBI PROP] [Quantifiers PROP] {X : Type}
    φ1 φ2 Pinv Pin (M1 M2 : PROP → PROP) α β mγ Q (Q' : X → PROP)
    [h1 : IntoAcc Pinv φ1 Pin M1 M2 α β mγ]
    [h2 : ElimAcc φ2 M1 M2 α β mγ Q Q'] :
    ElimInv (φ1 ∧ φ2) X Pinv Pin α false none Q Q' where
  elim_inv := by
    intro ⟨hφ1, _⟩
    iintro ⟨Hinv, Hin, Hcont⟩
    iapply h2.elim_acc $$ [Hcont]
    · assumption
    · iintro %x Ha
      iapply Hcont
      istop
      exact sep_emp.mpr
    · iapply h1.into_acc hφ1 $$ Hinv Hin

instance elimInv_acc_with_close [MoBI PROP] [Quantifiers PROP] {X : Type}
    φ1 φ2 Pinv Pin (M1 M2 : PROP → PROP) α β mγ Q (Q' : PROP)
    [h1 : IntoAcc Pinv φ1 Pin M1 M2 α β mγ]
    [h2 : ∀ R, ElimModal φ2 false .in false (M1 R) R Q Q'] :
    ElimInv (φ1 ∧ φ2) X Pinv Pin α true
            (some (fun x => iprop(β x -∗ M2 (mγ x |>.getD emp))))
            Q (fun _ => Q') where
  elim_inv := by
    intro ⟨hφ1, hφ2⟩
    have hAcc := h1.into_acc
    unfold accessor at hAcc
    iintro ⟨Hinv, Hin, Hcont⟩
    iapply (h2 _ |>.elim_modal hφ2)
    isplitl [Hinv Hin]
    · dsimp
      iapply hAcc hφ1 $$ Hinv Hin
    · dsimp
      iintro ⟨%_, Hα, Hclose⟩
      iapply Hcont
      isplitl [Hα] <;> iassumption

/-! ### IntoIH -/

instance intoIH_entails [MoBI PROP] (P Q : PROP) : IntoIH (entails' P Q) P Q where
  into_ih := fun hpq => intuitionistically_elim.trans hpq

instance (priority := default - 2) intoIH_forall [MoBI PROP] [Quantifiers PROP] (φ : α → Prop) (P : PROP) (Φ : α → PROP)
    [h : ∀ x, IntoIH (φ x) P (Φ x)] :
    IntoIH (∀ x, φ x) P (Jingle.all Φ) where
  into_ih := by
    intro hφ
    apply forall_intro
    intro x
    exact (h x).into_ih (hφ x)

instance (priority := default - 1) intoIH_imp [MoBI PROP] (φ ψ : Prop) (Δ P Q : PROP)
    [h1 : MakeAffinely iprop(⌜φ⌝) P]
    [h2 : IntoIH ψ Δ Q] :
    IntoIH (φ → ψ) Δ iprop(P -∗ Q) where
  into_ih := by
    intro hImp
    apply wand_intro
    refine (sep_mono_right h1.make_affinely.mpr).trans ?_
    refine persistent_and_affinely_sep_right.2.trans ?_
    exact pure_elim_right (fun hφ => h2.into_ih (hImp hφ))

end ProofMode

end Jingle
