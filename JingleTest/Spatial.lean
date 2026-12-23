import Jingle
import Lean

/-! Starting assumptions and negative tests for the ordinary import. -/
namespace JingleTest
open Jingle BI ProofMode

run_cmd do
  let env ← Lean.getEnv
  for name in [`Jingle.Later, `Jingle.BI.BILoeb] do
    if env.contains name then throwError "unexpected temporal dependency {name}"

section
variable {A : Type u} [BI A]

theorem swap (P Q : A) : P ∗ Q ⊢ Q ∗ P := by
  fail_if_success have _ : Quantifiers A := inferInstance
  fail_if_success have _ : Persistence A := inferInstance
  fail_if_success have _ : BasicUpdate A := inferInstance
  fail_if_success have _ : MaskedUpdate A := inferInstance
  fail_if_success have _ : BIAffine A := inferInstance
  fail_if_success have _ : Extensional A := inferInstance
  iintro ⟨HP, HQ⟩
  fail_if_success iclear HP
  fail_if_success iexact HQ
  iframe

theorem applyOnce (P Q : A) : (P -∗ Q) ∗ P ⊢ Q := by
  iintro ⟨H, HP⟩
  iapply H
  fail_if_success iexact H
  iexact HP

theorem oneUse (P : A) : P ⊢ P := by
  fail_if_success iintro #HP
  iintro HP
  iexact HP

theorem alternatives (P Q : A) : (P ∨ Q) ⊢ Q ∨ P := by
  iintro (HP | HQ)
  · iright
    iexact HP
  · ileft
    iexact HQ

theorem purePremise (P : A) (p : Prop) : P ⊢ ⌜p⌝ → P := by
  iintro HP %hp
  iexact HP

theorem quantified [Quantifiers A] (P : Nat → A) (Q : A) :
    (∃ n, P n) ∗ Q ⊢ ∃ n, Q ∗ P n := by
  iintro ⟨⟨%n, HP⟩, HQ⟩
  iexists n
  iframe

theorem drop [BIAffine A] (P Q : A) : P ∗ Q ⊢ Q := by
  iintro ⟨HP, HQ⟩
  iclear HP
  iexact HQ

theorem reuse [Persistence A] (P Q : A) : (□ P) ∗ Q ⊢ P ∗ Q ∗ P := by
  iintro ⟨#HP, HQ⟩
  fail_if_success iclear HQ
  iframe ∗ #

theorem preferSpatial [Persistence A] (P : A) : P ∗ □ P ⊢ P := by
  iintro ⟨HP, #Hcopy⟩
  iassumption

theorem checkRemainder [Persistence A] (P Q : A) : P ∗ □ Q ⊢ Q ∗ P := by
  iintro ⟨HP, #HQ⟩
  fail_if_success (isplitl [HP]; iassumption)
  isplitl []
  · iassumption
  · iassumption

end

/- A law with an inferred, richer BI record. The caller determines the BI
before the matcher sees the still schematic entailment. -/
class Client (A : Type) extends BI A where
  pack : A → A
  wrap {P : A} : P ⊢ pack P

theorem seal_rule [Client A] {P : A} : P ⊢ Client.pack P := Client.wrap

theorem specialize [Client A] (P : A) : P ⊢ Client.pack P := by
  iintro HP
  iapply seal_rule
  iexact HP

end JingleTest
