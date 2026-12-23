import Jingle

/-! An example model under construction. A resource counts consumable units.
Assertions carry an annotation that the semantics ignores. No theorem of
Jingle or of an application importing Jingle depends on this file. -/
namespace JingleExamples.Linear
open Jingle BI

structure Claim where
  holds : Nat → Prop
  highlight : Bool := false

def owns (n : Nat) : Claim := ⟨fun k => k = n, false⟩

def separating (P Q : Claim) : Claim :=
  ⟨fun n => ∃ i j, n = i + j ∧ P.holds i ∧ Q.holds j, false⟩

def residual (P Q : Claim) : Claim :=
  ⟨fun n => ∀ k, P.holds k → Q.holds (n + k), false⟩

/- The operational definitions and theorem statements are fixed.
Only the marked model laws are deferred in this example. -/
instance counted : BI Claim where
  entails P Q := ∀ n, P.holds n → Q.holds n
  emp := owns 0
  pure p := ⟨fun _ => p, false⟩
  and P Q := ⟨fun n => P.holds n ∧ Q.holds n, false⟩
  or P Q := ⟨fun n => P.holds n ∨ Q.holds n, false⟩
  imp P Q := ⟨fun n => P.holds n → Q.holds n, false⟩
  sep := separating
  wand := residual
  refl := fun _ h => h
  trans h k := fun n hp => k n (h n hp)
  pure_spec := by sorry -- GAP L03
  and_spec := by sorry -- GAP L04
  or_spec := by sorry -- GAP L05
  imp_adj := by sorry -- GAP L06
  unit_equiv := by sorry -- GAP L07
  comm_equiv := by sorry -- GAP L08
  assoc_equiv := by sorry -- GAP L09
  wand_adj := by sorry -- GAP L10

/- These computations do not use the instance or any postponed law. -/
theorem cannotDiscard : ¬ (owns 0).holds 1 := Nat.one_ne_zero

theorem cannotCopy : ¬ (separating (owns 1) (owns 1)).holds 1 := by
  rintro ⟨i, j, eq, (hi : i = 1), (hj : j = 1)⟩
  omega

theorem distinct (n : Nat) :
    owns n ≠ { owns n with highlight := true } := by
  intro h
  have : false = true := congrArg Claim.highlight h
  contradiction

/- These are client tests of the provisional model. -/
theorem sameMeaning (n : Nat) :
    owns n ⊣⊢ { owns n with highlight := true } :=
  ⟨fun _ h => h, fun _ h => h⟩

theorem client (P : Claim) : (owns 1 -∗ P) ∗ owns 1 ⊢ P := by
  fail_if_success have _ : Quantifiers Claim := inferInstance
  iintro ⟨Hrun, Hcoin⟩
  fail_if_success iclear Hcoin
  iapply Hrun
  iexact Hcoin

namespace Quantified

/-- Opt into quantification only for proofs using unbounded families. -/
scoped instance bounds : Quantifiers Claim where
  meet S := ⟨fun n => ∀ P, S P → P.holds n, false⟩
  join S := ⟨fun n => ∃ P, S P ∧ P.holds n, false⟩
  meet_spec := by sorry -- GAP L01
  join_spec := by sorry -- GAP L02

theorem indexed (P : Nat → Claim) :
    (∃ n, P n) ∗ owns 1 ⊢ ∃ n, owns 1 ∗ P n := by
  iintro ⟨⟨%n, HP⟩, Hcoin⟩
  iexists n
  iframe

end Quantified
end JingleExamples.Linear
