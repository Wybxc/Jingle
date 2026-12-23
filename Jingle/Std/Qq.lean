/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public import Qq

@[expose] public section
open Qq Lean

instance : Inhabited (QuotedDefEq a b) := ⟨⟨⟩⟩

def instantiateMVarsQ' {u : Level} {α : Q(Sort u)} (e : Q($α)) : MetaM ((e' : Q($α)) ×' $e =Q $e') := do
  return ⟨← instantiateMVarsQ e, ⟨⟩⟩
