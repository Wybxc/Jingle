import Jingle
import Jingle.ProofMode.Tactics.Loeb

/-! Only this test imports the temporal extension. -/
namespace JingleTest
open Jingle BI

theorem noInduction [BI A] [Persistence A] [Later A] [LaterPersistence A] (P : A) :
    P ⊢ P := by
  iintro HP
  fail_if_success iloeb as IH
  iexact HP

theorem guarded [BI A] [Persistence A] [Later A] [LaterPersistence A] [BILoeb A]
    (P : A) : □ (▷ P -∗ P) ⊢ P := by
  iintro #H
  iloeb as IH
  iapply H
  iexact IH

end JingleTest
