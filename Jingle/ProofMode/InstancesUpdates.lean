/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Sammler, Yunsong Yang, Alvin Tang
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public import Jingle.ProofMode.Context
public import Jingle.ProofMode.Classes
public import Jingle.ProofMode.Instances
public import Jingle.Std.TC
public import Jingle.ProofMode.Tactics
public import Jingle.ProofMode.Display

@[expose] public section

namespace Jingle.ProofMode
open scoped Jingle.Internal

open Jingle.BI Jingle.Std MaskedUpdate

section BIBasicUpdate

variable {PROP} [MoBI PROP] [BasicUpdate PROP]

instance fromAssumption_bupd p ioP (P Q : PROP)
    [h : FromAssumption p ioP P Q] : FromAssumption p ioP P iprop(|==> Q) where
  from_assumption := h.1.trans BasicUpdate.intro

instance fromPure_bupd (a : Bool) (P : PROP) (φ : Prop)
    [h : FromPure a P io φ] : FromPure a iprop(|==> P) io φ where
  from_pure := h.1.trans BasicUpdate.intro

instance intoWand_bupd (p q : Bool) m (R P Q : PROP)
    [h : IntoWand false false R m P Q] :
    IntoWand p q iprop(|==> R) m iprop(|==> P) iprop(|==> Q) where
  into_wand := by
    refine intuitionisticallyIf_elim.trans <| wand_intro ?_
    calc
      _ ⊢ |==> (P -∗ Q) ∗ |==> P := sep_mono (BasicUpdate.mono h.into_wand) intuitionisticallyIf_elim
      _ ⊢ |==> ((P -∗ Q) ∗ P) := bupd_sep
      _ ⊢ |==> Q := BasicUpdate.mono wand_elim_left

instance (priority := low) intoWand_bupd_args (p q : Bool) (s : WandMode.Side) (R P Q : PROP)
    [h : IntoWand p false R (.matching s) P Q] :
    IntoWand p q R (.matching s) iprop(|==> P) iprop(|==> Q) where
  into_wand := wand_intro_left <|
    (sep_mono intuitionisticallyIf_elim h.into_wand).trans bupd_wand_right

instance intoWand_bupd_persistent (p q : Bool) m (R P Q : PROP)
    [h : IntoWand false q R m P Q] :
    IntoWand p q iprop(|==> R) m P iprop(|==> Q) where
  into_wand := by
    refine intuitionisticallyIf_elim.trans <| wand_intro ?_
    calc
      _ ⊢ |==> (□?q P -∗ Q) ∗ □?q P   := sep_mono_left <| BasicUpdate.mono h.1
      _ ⊢ |==> ((□?q P -∗ Q) ∗ □?q P) := bupd_frame_right
      _ ⊢ |==> Q                      := BasicUpdate.mono wand_elim_left

instance fromSep_bupd (P Q1 Q2 : PROP)
    [h : FromSep P Q1 Q2] : FromSep iprop(|==> P) iprop(|==> Q1) iprop(|==> Q2) where
  from_sep := bupd_sep.trans (BasicUpdate.mono h.1)

instance fromOr_bupd (P Q1 Q2 : PROP)
    [h : FromOr P Q1 Q2] : FromOr iprop(|==> P) iprop(|==> Q1) iprop(|==> Q2) where
  from_or := bupd_or.trans (BasicUpdate.mono h.1)

instance intoAnd_bupd (P Q1 Q2 : PROP)
    [h : IntoAnd false P Q1 Q2] : IntoAnd false iprop(|==> P) iprop(|==> Q1) iprop(|==> Q2) where
  into_and := (BasicUpdate.mono h.1).trans bupd_and

instance fromExists_bupd (P : PROP) (Φ : α → PROP)
    [h : FromExists P Φ] : FromExists iprop(|==> P) (fun a => iprop(|==> Φ a)) where
  from_exists a := BasicUpdate.mono (h.from_exists a)

instance intoForall_bupd (P : PROP) (Φ : α → PROP)
    [h : IntoForall P Φ] : IntoForall iprop(|==> P) (fun a => iprop(|==> Φ a)) where
  into_forall a := BasicUpdate.mono (h.into_forall a)

instance fromModal_bupd io (P : PROP) :
    FromModal io modality_id True iprop(|==> P) iprop(|==> P) P where
  from_modal := by simp [modality_id]; exact BasicUpdate.intro

instance elimModal_bupd p io (P Q : PROP) :
    ElimModal True p io false iprop(|==> P) P iprop(|==> Q) iprop(|==> Q) where
  elim_modal _ := calc
    _ ⊢ |==> P ∗ (P ==∗ Q)   := sep_mono_left intuitionisticallyIf_elim
    _ ⊢ |==> (P ∗ (P ==∗ Q)) := bupd_frame_right
    _ ⊢ |==> |==> Q          := BasicUpdate.mono wand_elim_right
    _ ⊢ |==> Q               := BasicUpdate.trans

instance addModal_bupd (P Q : PROP) :
    AddModal iprop(|==> P) P iprop(|==> Q) where
  add_modal := bupd_wand_right.trans bupd_trans

end BIBasicUpdate

section BIFancyUpdate

variable {PROP} [MoBI PROP] [BasicUpdate PROP] [MaskedUpdate PROP] [BIUpdateFUpdate PROP]

instance fromAssumption_fupd E p ioP (P Q : PROP)
    [h : FromAssumption p ioP P iprop(|==> Q)] : FromAssumption p ioP P iprop(|={E}=> Q) where
  from_assumption := h.from_assumption.trans BIUpdateFUpdate.fupd_of_bupd

instance fromPure_fupd E a (P : PROP) (φ : Prop)
    [h : FromPure a P io φ] : FromPure a iprop(|={E}=> P) io φ where
  from_pure := h.from_pure.trans <| fupd_intro

instance intoWand_fupd E (p q : Bool) m (R P Q : PROP)
    [h : IntoWand false false R m P Q] :
    IntoWand p q iprop(|={E}=> R) m iprop(|={E}=> P) iprop(|={E}=> Q) where
  into_wand := by
    refine intuitionisticallyIf_elim.trans <| wand_intro ?_
    calc
      _ ⊢ (|={E}=> P -∗ Q) ∗ |={E}=> P := sep_mono (mono h.into_wand) intuitionisticallyIf_elim
      _ ⊢ |={E}=> (P -∗ Q) ∗ P         := fupd_sep
      _ ⊢ |={E}=> Q                    := mono wand_elim_left

instance intoWand_fupd_persistent E1 E2 (p q : Bool) m (R P Q : PROP)
    [h : IntoWand false q R m P Q] :
    IntoWand p q iprop(|={E1,E2}=> R) m P iprop(|={E1,E2}=> Q) where
  into_wand := by
    refine intuitionisticallyIf_elim.trans <| wand_intro ?_
    calc
      _ ⊢ (|={E1, E2}=> □?q P -∗ Q) ∗ □?q P := sep_mono_left <| mono h.into_wand
      _ ⊢ |={E1, E2}=> (□?q P -∗ Q) ∗ □?q P := fupd_frame_right
      _ ⊢ |={E1, E2}=> Q                    := mono wand_elim_left

-- The `set_option` is needed because the masks `E1`/`E2` are not determined by the argument
-- and result slots.
set_option synthInstance.checkSynthOrder false in

instance (priority := low) intoWand_fupd_args E1 E2 (p q : Bool) (s : WandMode.Side)
    (R P Q : PROP) [h : IntoWand p false R (.matching s) P Q] :
    IntoWand p q R (.matching s) iprop(|={E1,E2}=> P) iprop(|={E1,E2}=> Q) where
  into_wand := wand_intro_left <|
    (sep_mono intuitionisticallyIf_elim h.into_wand).trans fupd_wand_right

instance fromSep_fupd E (P Q1 Q2 : PROP)
    [h : FromSep P Q1 Q2] : FromSep iprop(|={E}=> P) iprop(|={E}=> Q1) iprop(|={E}=> Q2) where
  from_sep := fupd_sep.trans <| mono h.from_sep

instance fromOr_fupd E1 E2 (P Q1 Q2 : PROP)
    [h : FromOr P Q1 Q2] : FromOr iprop(|={E1,E2}=> P) iprop(|={E1,E2}=> Q1) iprop(|={E1,E2}=> Q2) where
  from_or := fupd_or.trans <| mono h.from_or

instance intoAnd_fupd E1 E2 (P Q1 Q2 : PROP)
    [h : IntoAnd false P Q1 Q2] : IntoAnd false iprop(|={E1,E2}=> P) iprop(|={E1,E2}=> Q1) iprop(|={E1,E2}=> Q2) where
  into_and := (mono h.into_and).trans fupd_and

instance fromExists_fupd E1 E2 (P : PROP) (Φ : α → PROP)
    [h : FromExists P Φ] : FromExists iprop(|={E1,E2}=> P) (fun a => iprop(|={E1,E2}=> Φ a)) where
  from_exists a := mono (h.from_exists a)

instance intoForall_fupd E1 E2 (P : PROP) (Φ : α → PROP)
    [h : IntoForall P Φ] : IntoForall iprop(|={E1,E2}=> P) (fun a => iprop(|={E1,E2}=> Φ a)) where
  into_forall a := mono (h.into_forall a)

instance fromModal_fupd E io (P : PROP) :
    FromModal io modality_id True iprop(|={E}=> P) iprop(|={E}=> P) P where
  from_modal := by simp [modality_id]; exact fupd_intro

instance (priority := low) fromModal_fupd_wrongMask E1 E2 io (P : PROP) :
    FromModal io modality_id (PMError "Only non-mask-changing update modalities can be introduced directly.
      Use `iapply (fupd_mask_intro ...)` to introduce a mask-changing fancy update.")
      iprop(|={E1,E2}=> P) iprop(|={E1,E2}=> P) P where
  from_modal h := by cases h

instance elimModal_bupd_fupd p io E1 E2 (P Q : PROP) :
    ElimModal True p io false iprop(|==> P) P iprop(|={E1,E2}=> Q) iprop(|={E1,E2}=> Q) where
  elim_modal _ := calc
    _ ⊢ |==> P ∗ (P ={E1,E2}=∗ Q)       := sep_mono_left intuitionisticallyIf_elim
    _ ⊢ (|={E1}=> P) ∗ (P ={E1,E2}=∗ Q) := sep_mono_left BIUpdateFUpdate.fupd_of_bupd
    _ ⊢ |={E1}=> P ∗ (P ={E1,E2}=∗ Q)   := fupd_frame_right
    _ ⊢ |={E1}=> |={E1,E2}=> Q          := mono wand_elim_right
    _ ⊢ |={E1,E2}=> Q                   := trans

instance (priority := high) elimModal_fupd_fupd p io E1 E2 E3 (P Q : PROP) :
    ElimModal True p io false iprop(|={E1,E2}=> P) P iprop(|={E1,E3}=> Q) iprop(|={E2,E3}=> Q) where
  elim_modal _ := calc
    _ ⊢ (|={E1,E2}=> P) ∗ (P ={E2,E3}=∗ Q) := sep_mono_left intuitionisticallyIf_elim
    _ ⊢ |={E1,E2}=> P ∗ (P ={E2,E3}=∗ Q)   := fupd_frame_right
    _ ⊢ |={E1,E2}=> |={E2,E3}=> Q          := mono wand_elim_right
    _ ⊢ |={E1,E3}=> Q                      := trans

instance (priority := low) elimModal_fupd_fupd_wrongMask p io E0 E1 E2 E3 (P Q : PROP) :
    ElimModal (PMError "Goal and eliminated modality must have the same mask.
      Use `MaskedUpdate.subset` to adjust the goal mask before using `imod`.")
      p io false iprop(|={E1,E2}=> P) iprop(False) iprop(|={E0,E3}=> Q) iprop(False) where
  elim_modal h := by cases h

instance addModal_fupd E1 E2 (P Q : PROP) :
    AddModal iprop(|={E1}=> P) P iprop(|={E1,E2}=> Q) where
  add_modal := by
    calc
      _ ⊢ (P ={E1, E2}=∗ Q) ∗ (|={E1}=> P)    := sep_comm.mp
      _ ⊢ |={E1}=> ((P -∗ |={E1,E2}=> Q) ∗ P) := fupd_frame_left
      _ ⊢ |={E1}=> (|={E1,E2}=> Q)            := mono wand_elim_left
      _ ⊢ |={E1, E2}=> Q                      := trans

instance elimAcc_bupd [Quantifiers PROP] {X} (α β : X → PROP) mγ (Q : PROP) :
    ElimAcc True upd upd α β mγ
    iprop(|==> Q)
    iprop(fun x => (|==> β x ∗ (mγ x -∗? |==> Q))) where
  elim_acc := by
    simp only [accessor, BIBase.wandM]
    iintro %_ Hinner >⟨%x, Hα, Hclose⟩
    ispecialize Hinner $$ %x Hα
    cases (mγ x) with simp_all
    | none =>
      icases Hinner with ⟨Hβ, Hfin⟩
      imod Hβ
      ispecialize Hclose $$ Hβ
      imod Hclose
      iexact Hfin
    | some P =>
      icases Hinner with ⟨Hβ, Hfin⟩
      imod Hβ
      imod Hclose $$ Hβ
      iapply Hfin
      iexact Hclose

instance elimAcc_fupd [Quantifiers PROP] {X} E1 E2 E (α β : X → PROP) mγ (Q : PROP) :
    ElimAcc True (shift E1 E2) (shift E2 E1) α β mγ
    iprop(|={E1,E}=> Q)
    (fun x => iprop(|={E2}=> β x ∗ (mγ x -∗? |={E1,E}=> Q))) where
  elim_acc := by
    simp only [accessor, BIBase.wandM]
    iintro %_ Hinner >⟨%x, Hα, Hclose⟩
    ispecialize Hinner $$ %x Hα
    cases (mγ x) with simp_all
    | none =>
      imod Hinner with ⟨Hβ, Hfin⟩
      ispecialize Hclose $$ Hβ
      imod Hclose
      iexact Hfin
    | some p =>
      imod Hinner with ⟨Hβ, Hfin⟩
      ispecialize Hclose $$ Hβ
      imod Hclose
      iapply Hfin $$ Hclose

end BIFancyUpdate

end ProofMode

end Jingle
