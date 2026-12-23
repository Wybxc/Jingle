import Jingle

/-! A client can extend existing tactics by proving rules in its own
namespace. This module uses no resource model or program semantics. -/
namespace JingleExamples.Rules
open Jingle BI ProofMode

section
variable [BI A]

/-- Here the stored order differs from the order presented to a client. -/
def bundle (P Q : A) : A := iprop(Q ∗ P)

instance (P Q : A) : IntoSep (bundle P Q) P Q := ⟨sep_comm.mp⟩
instance (P Q : A) : FromSep (bundle P Q) P Q := ⟨sep_comm.mp⟩

theorem unpack (P Q : A) : bundle P Q ⊢ Q ∗ P := by
  iintro ⟨HP, HQ⟩
  isplitl [HQ]
  · iexact HQ
  · iexact HP

theorem packAgain [Persistence A] (P Q : A) :
    bundle P Q ∗ □ P ⊢ bundle Q P ∗ P := by
  iintro ⟨⟨HP, HQ⟩, #Hcopy⟩
  isplitl [HP HQ]
  · isplitl [HQ] <;> iassumption
  · iexact Hcopy

/-- Borrow a resource for the duration of a proof and return it unchanged. -/
def borrow (R P : A) : A := iprop(R -∗ P ∗ R)

end

section ModalRules
open scoped Jingle.Internal
variable [MoBI A]

instance (R P : A) io :
    FromModal io modality_id True (borrow R P) (borrow R P) P where
  from_modal _ := by
    change P ⊢ R -∗ P ∗ R
    exact wand_intro .rfl

instance (R P Q : A) p io :
    ElimModal True p io false (borrow R P) P (borrow R Q) (borrow R Q) where
  elim_modal _ := by
    change □?p (R -∗ P ∗ R) ∗ (P -∗ R -∗ Q ∗ R) ⊢ R -∗ Q ∗ R
    exact (sep_mono intuitionisticallyIf_elim wand_curry.mp).trans wand_trans

end ModalRules

theorem sameResource [BI A] (R P Q : A) :
    borrow R P ∗ Q ⊢ borrow R iprop(P ∗ Q) := by
  iintro ⟨H, HQ⟩
  imod H with HP
  imodintro
  iframe

theorem differentResource [BI A] (R S P : A) :
    borrow R P ∗ S ⊢ borrow S iprop(borrow R P ∗ S) := by
  iintro ⟨H, HS⟩
  fail_if_success imod H with HP
  imodintro
  iframe

end JingleExamples.Rules
