/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus de Medeiros, Michael Sammler
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public import Jingle.ProofMode.Classes

@[expose] public section

namespace Jingle.ProofMode
open scoped Jingle.Internal
open Jingle.BI

section Modalities

def modality_persistently [MoBI PROP] : Modality PROP PROP where
  M := keep
  action
  | true => .id
  | false => .clear
  spec
  | true => fun _ => persistent
  | false => fun P => persistently_absorbing P
  emp := persistently_emp_2
  mono := (persistently_mono ·)
  sep := persistently_sep_mpr

def modality_affinely [MoBI PROP] : Modality PROP PROP where
  M := affinely
  action
  | true => .id
  | false => .forall Affine
  spec
  | true => fun _ => affinely_intro .rfl
  | false => fun _ _ => affinely_intro .rfl
  emp := affinely_intro .rfl
  mono := (affinely_mono ·)
  sep := affinely_sep_mpr

def modality_intuitionistically [MoBI PROP] : Modality PROP PROP where
  M := box
  action
  | true => .id
  | false => .isEmpty
  spec
  | true => fun _ => intuitionistic
  | false => trivial
  emp := intuitionistic
  mono := (intuitionistically_mono ·)
  sep := intuitionistically_sep_mpr

end Modalities

end ProofMode

end Jingle
