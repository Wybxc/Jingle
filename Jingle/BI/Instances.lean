/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars König, Mario Carneiro
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public import Jingle.BI.Classes
public import Jingle.BI.DerivedLaws
public import Jingle.BI.Extensions
public import Jingle.BI.Persistence
public import Jingle.Std.Classes

@[expose] public section

namespace Jingle.BI
open Jingle.Std
open BI

-- Intuitionistic
instance emp_intuitionistic [BI PROP] [Persistence PROP] : Intuitionistic iprop(emp : PROP) where
  intuitionistic := intuitionistically_emp.2

instance and_intuitionistic [BI PROP] [Persistence PROP] (P Q : PROP) [Intuitionistic P] [Intuitionistic Q] :
    Intuitionistic iprop(P ∧ Q) where
  intuitionistic := (and_mono intuitionistic intuitionistic).trans intuitionistically_and.2

instance or_intuitionistic [BI PROP] [Persistence PROP] (P Q : PROP) [Intuitionistic P] [Intuitionistic Q] :
    Intuitionistic iprop(P ∨ Q) where
  intuitionistic := (or_mono intuitionistic intuitionistic).trans intuitionistically_or_mpr

instance exists_intuitionistic [BI PROP] [Quantifiers PROP] [Persistence PROP] (Φ : α → PROP) [∀ x, Intuitionistic (Φ x)] :
    Intuitionistic iprop(∃ x, Φ x) where
  intuitionistic := (exists_mono fun _ => intuitionistic).trans intuitionistically_exists_mpr

instance sep_intuitionistic [BI PROP] [Persistence PROP] (P Q : PROP) [Intuitionistic P] [Intuitionistic Q] :
    Intuitionistic iprop(P ∗ Q) where
  intuitionistic := (sep_mono intuitionistic intuitionistic).trans intuitionistically_sep_mpr

instance intuitionistically_intuitionistic [BI PROP] [Persistence PROP] (P : PROP) : Intuitionistic iprop(□ P) where
  intuitionistic := intuitionistically_idem.2

instance intuitionisticallyIf_true_intuitionistic [BI PROP] [Persistence PROP] (P : PROP) : Intuitionistic iprop(□?true P)
  := inferInstanceAs (Intuitionistic iprop(□ P))

end BI

end Jingle
