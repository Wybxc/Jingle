import Jingle

/-! Logical binders need only the corresponding introduction or elimination
rule. A binary choice can therefore use the same tactics as an existential. -/
namespace JingleExamples.Finite
open Jingle BI ProofMode

variable [BI A]

def both (F : Bool → A) : A := iprop(F false ∧ F true)
def either (F : Bool → A) : A := iprop(F false ∨ F true)

instance (F : Bool → A) : FromForall (both F) F where
  from_forall h := and_intro (h false) (h true)

instance (F : Bool → A) : IntoForall (both F) F where
  into_forall
    | false => and_elim_l
    | true => and_elim_r

instance (F : Bool → A) : FromExists (either F) F where
  from_exists
    | false => or_intro_l
    | true => or_intro_r

instance (F : Bool → A) : IntoExists (either F) F where
  into_exists h := or_elim (h false) (h true)

theorem swapBoth (F : Bool → A) : both F ⊢ both (fun b => F (!b)) := by
  iintro H %b
  ispecialize H $$ %(!b)
  iexact H

theorem swapEither (F : Bool → A) : either F ⊢ either (fun b => F (!b)) := by
  iintro ⟨%b, H⟩
  iexists (!b)
  rw [Bool.not_not]
  iexact H

end JingleExamples.Finite
