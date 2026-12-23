import Jingle

namespace JingleTest
open Jingle BI Jingle.Std

theorem basic [BI A] [BasicUpdate A] (P Q : A) :
    (|==> P) ∗ Q ⊢ |==> (P ∗ Q) := by
  fail_if_success have _ : MaskedUpdate A := inferInstance
  iintro ⟨H, HQ⟩
  imod H with HP
  imodintro
  iframe

theorem masked [BI A] [MaskedUpdate A] (E F : CoPset) (P Q : A) :
    (|={E,F}=> P) ∗ Q ⊢ |={E,F}=> P ∗ Q := by
  fail_if_success have _ : BasicUpdate A := inferInstance
  iintro ⟨H, HQ⟩
  fail_if_success imodintro
  imod H with HP
  imodintro
  iframe

end JingleTest
