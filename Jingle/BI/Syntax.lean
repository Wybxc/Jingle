/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars König, Mario Carneiro
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public import Jingle.BI.Base
public import Jingle.BI.Notation
public import Jingle.Std.Classes
public import Jingle.Std.DelabRule
public import Jingle.Std.Rewrite
public import Jingle.Std.BigOp
public import Jingle.Std.Notation

@[expose] public section

namespace Jingle.BI
open Jingle.Std OrderOps Connectives Persistence
open Lean

namespace BIBase

macro:25 P:term:29 " ⊢ " Q:term:25 : term => ``(OrderOps.entails iprop($P) iprop($Q))

macro:25 P:term:29 " ⊢@{" PROP:term "} " Q:term:25 : term =>
  ``(OrderOps.entails (PROP:=$PROP) iprop($P) iprop($Q))

delab_rule OrderOps.entails
  | `($_ $P $Q) => do ``($(← unpackIprop P) ⊢ $(← unpackIprop Q))

syntax "⌜" term "⌝" : term
syntax:35 term:36 " ∗ " term:35 : term
syntax:25 term:26 " -∗ " term:25 : term
syntax:max "<pers> " term:40 : term

/-- Existential quantification on separation logic propositions. -/
macro "∃" xs:explicitBinders ", " b:term : term => do
  return ⟨← expandExplicitBinders ``Jingle.someOf xs b⟩

-- `iprop` syntax interpretation
macro_rules
  | `(iprop(emp))           => ``(Connectives.emp)
  | `(iprop(⌜%$tk1 $φ ⌝%$tk2)) => ``($(wrapIpropSpan tk1 tk2 ``Connectives.pure) $φ)
  | `(iprop($P ∧%$tk $Q))   => ``($(wrapIprop tk ``Connectives.and) iprop($P) iprop($Q))
  | `(iprop($P ∨%$tk $Q))   => ``($(wrapIprop tk ``Connectives.or) iprop($P) iprop($Q))
  | `(iprop($P →%$tk $Q))   => ``($(wrapIprop tk ``Connectives.imp) iprop($P) iprop($Q))
  | `(iprop(∃ $xs, $Ψ)) => do expandExplicitBinders ``Jingle.someOf xs (← ``(iprop($Ψ)))
  | `(iprop($P ∗%$tk $Q))   => ``($(wrapIprop tk ``Connectives.sep) iprop($P) iprop($Q))
  | `(iprop($P -∗%$tk $Q))  => ``($(wrapIprop tk ``Connectives.wand) iprop($P) iprop($Q))
  | `(iprop(<pers>%$tk $P)) => ``($(wrapIprop tk ``Persistence.keep) iprop($P))

delab_rule Connectives.emp
  | `($_) => ``(iprop($(mkIdent `emp)))
delab_rule Connectives.pure
  | `($_ $φ) => ``(iprop(⌜$φ⌝))
delab_rule Connectives.and
  | `($_ $P $Q) => do ``(iprop($(← unpackIprop P) ∧ $(← unpackIprop Q)))
delab_rule Connectives.or
  | `($_ $P $Q) => do ``(iprop($(← unpackIprop P) ∨ $(← unpackIprop Q)))
delab_rule Connectives.imp
  | `($_ $P $Q) => do ``(iprop($(← unpackIprop P) → $(← unpackIprop Q)))

/-- A delaborator for the universal quantifier. -/
@[app_delab Jingle.all]
meta def delabBIForall : PrettyPrinter.Delaborator.Delab :=
  delabQuant 4 unpackIprop
    (fun x xs body => `(iprop(∀ $x:ident $[$xs:ident]*, $body)))
    (fun | `(∀ $x:ident $[$xs:ident]*, $Ψ) => some (x, xs, Ψ) | _ => none)

/-- A delaborator for the existential quantifier. -/
@[app_delab Jingle.someOf]
meta def delabBIExist : PrettyPrinter.Delaborator.Delab :=
  delabQuant 4 unpackIprop
    (fun x xs body => `(iprop(∃ $x:ident $[$xs:ident]*, $body)))
    (fun | `(∃ $x:ident $[$xs:ident]*, $Ψ) => some (x, xs, Ψ) | _ => none)

delab_rule Connectives.sep
  | `($_ $P $Q) => do ``(iprop($(← unpackIprop P) ∗ $(← unpackIprop Q)))
delab_rule Connectives.wand
  | `($_ $P $Q) => do ``(iprop($(← unpackIprop P) -∗ $(← unpackIprop Q)))
delab_rule Persistence.keep
  | `($_ $P) => do ``(iprop(<pers> $(← unpackIprop P)))

delab_rule Connectives.pure
  | `($_ True) => ``(iprop($(mkIdent `True)))
  | `($_ False) => ``(iprop($(mkIdent `False)))
delab_rule Connectives.imp
  | `($_ $P iprop(False)) => do ``(iprop(¬$(← unpackIprop P)))

/- This is necessary since the `∀` syntax is not defined using `explicitBinders` and we can
therefore not use `expandExplicitBinders` as for `∃`. -/
macro_rules
  | `(iprop(∀%$tk' _%$tk, $Ψ)) =>
    ``($(wrapIprop tk' ``Jingle.all) (fun _%$tk => iprop($Ψ)))
macro_rules
  | `(iprop(∀%$tk' $x:ident, $Ψ)) =>
    ``($(wrapIprop tk' ``Jingle.all) (fun $x => iprop($Ψ)))
macro_rules
  | `(iprop(∀%$tk' _%$tk : $t, $Ψ)) =>
    ``($(wrapIprop tk' ``Jingle.all) (fun (_%$tk : $t) => iprop($Ψ)))
  | `(iprop(∀%$tk' (_%$tk : $t), $Ψ)) =>
    ``($(wrapIprop tk' ``Jingle.all) (fun (_%$tk : $t) => iprop($Ψ)))
  | `(iprop(∀%$tk' (_%$tk $xs* : $t), $Ψ)) =>
    ``($(wrapIprop tk' ``Jingle.all) (fun (_%$tk : $t) => iprop(∀ ($xs* : $t), $Ψ)))
macro_rules
  | `(iprop(∀%$tk' $x:ident : $t, $Ψ)) =>
    ``($(wrapIprop tk' ``Jingle.all) (fun ($x : $t) => iprop($Ψ)))
  | `(iprop(∀%$tk' ($x:ident : $t), $Ψ)) =>
    ``($(wrapIprop tk' ``Jingle.all) (fun ($x : $t) => iprop($Ψ)))
  | `(iprop(∀%$tk' ($x:ident $xs* : $t), $Ψ)) =>
    ``($(wrapIprop tk' ``Jingle.all) (fun ($x : $t) => iprop(∀ ($xs* : $t), $Ψ)))
macro_rules
  | `(iprop(∀%$tk' {_%$tk : $t}, $Ψ)) =>
    ``($(wrapIprop tk' ``Jingle.all) (fun {_%$tk : $t}  => iprop($Ψ)))
  | `(iprop(∀%$tk' {_%$tk $xs* : $t}, $Ψ)) =>
    ``($(wrapIprop tk' ``Jingle.all) (fun {_%$tk : $t}  => iprop(∀ {$xs* : $t}, $Ψ)))
macro_rules
  | `(iprop(∀%$tk' {$x:ident : $t}, $Ψ)) =>
    ``($(wrapIprop tk' ``Jingle.all) (fun ($x : $t) => iprop($Ψ)))
  | `(iprop(∀%$tk' {$x:ident $xs* : $t}, $Ψ)) =>
    ``($(wrapIprop tk' ``Jingle.all) (fun ($x : $t) => iprop(∀ {$xs* : $t}, $Ψ)))
macro_rules
  | `(iprop(∀%$tk $x $y $xs*, $Ψ)) => ``(iprop(∀%$tk $x, ∀%$tk $y $xs*, $Ψ))

-- `iprop` macros
macro_rules
  | `(iprop(True))  => ``(Connectives.pure True)
  | `(iprop(False)) => ``(Connectives.pure False)
  | `(iprop(¬%$tk $P))   => ``(iprop($P →%$tk False))

/--
  Bidirectional implication on separation logic propositions.
  `P ↔ Q` holds if and only if `P → Q` and `Q → P` both hold.
-/

def iff [Connectives PROP] (P Q : PROP) : PROP := iprop((P → Q) ∧ (Q → P))

/--
  Bidrectional separating implication on separation logic propositions:
  `P ∗-∗ Q` holds if and only if `P -∗ Q` and `Q -∗ P` both hold.
-/

def wandIff [Connectives PROP] (P Q : PROP) : PROP := iprop((P -∗ Q) ∧ (Q -∗ P))

syntax:27 term:28 " ↔ " term:28 : term
syntax:27 term:28 " ∗-∗ " term:28 : term

macro_rules
  | `(iprop($P ↔%$tk $Q))   => ``($(wrapIprop tk ``iff) iprop($P) iprop($Q))
  | `(iprop($P ∗-∗%$tk $Q)) => ``($(wrapIprop tk ``wandIff) iprop($P) iprop($Q))

delab_rule iff
  | `($_ $P $Q) => do ``(iprop($(← unpackIprop P) ↔ $(← unpackIprop Q)))
delab_rule wandIff
  | `($_ $P $Q) => do ``(iprop($(← unpackIprop P) ∗-∗ $(← unpackIprop Q)))

/--
  Separating implication with an optional premise:
  `none -∗? Q` is equivalant to `Q` while `some P -∗? Q` is equivalent to `P -∗ Q`.
-/
@[simp]
def wandM [Connectives PROP] (mP : Option PROP) (Q : PROP) : PROP :=
  match mP with
  | none => Q
  | some P => iprop(P -∗ Q)

syntax:25 term:26 " -∗? " term:25 : term

macro_rules
  | `(iprop($mP -∗?%$tk $Q)) => ``($(wrapIprop tk ``wandM) $mP iprop($Q))

delab_rule wandM
  | `($_ $mP $Q) => do ``(iprop($mP -∗? $(← unpackIprop Q)))

/-- Absorbingly modality: `<absorb> P` is equivalent to `True ∗ P`. -/

def absorbingly [Connectives PROP] (P : PROP) : PROP := iprop(True ∗ P)

syntax:max "<affine> " term:40 : term
syntax:max "<absorb> " term:40 : term

/-- Entailment on separation logic propositions with an empty context. -/

def EmpValid [OrderOps PROP] [Connectives PROP] (P : PROP) : Prop := emp ⊢ P

macro:25 "⊢ " P:term:25 : term => ``(EmpValid iprop($P))
macro:25 "⊢@{" PROP:term "} " P:term:25 : term =>
  ``(EmpValid (PROP:=$PROP) iprop($P))
macro:25 P:term:29 " ⊣⊢ " Q:term:29 : term => ``(Equivalent iprop($P) iprop($Q))
macro:25 P:term:29 " ⊣⊢@{" PROP:term "} " Q:term:29 : term =>
  ``(Equivalent (PROP:=$PROP) iprop($P) iprop($Q))

macro_rules
  | `($P -∗ $Q)  => ``(⊢ $P -∗ $Q)

delab_rule BIBase.EmpValid
  | `($_ $P) => do ``(⊢ $(← unpackIprop P))

delab_rule Jingle.Equivalent
  | `($_ $P $Q) => do ``($(← unpackIprop P) ⊣⊢ $(← unpackIprop Q))

macro_rules
  | `(iprop(<affine>%$tk $P)) => ``($(wrapIprop tk ``affinely) iprop($P))
  | `(iprop(<absorb>%$tk $P)) => ``($(wrapIprop tk ``absorbingly) iprop($P))

delab_rule Jingle.affinely
  | `($_ $P) => do ``(iprop(<affine> $(← unpackIprop P)))
delab_rule absorbingly
  | `($_ $P) => do ``(iprop(<absorb> $(← unpackIprop P)))

syntax:max "□ " term:40 : term

macro_rules
  | `(iprop(□%$tk $P)) => ``($(wrapIprop tk ``box) iprop($P))

delab_rule Jingle.box
  | `($_ $P) => do ``(iprop(□ $(← unpackIprop P)))

/--
  Conditional keep modality:
  `<pers>?p P` is equivalent to `<pers> P` when `p` is `true`, otherwise equivalent to `P`.
-/

def persistentlyIf [OrderOps PROP] [Connectives PROP] [Persistence PROP] (p : Bool) (P : PROP) : PROP := iprop(if p then <pers> P else P)
/--
  Conditional affinely modality:
  `<affine>?p P` is equivalent to `<affine> P` when `p` is `true`, otherwise equivalent to `P`.
-/

def affinelyIf [Connectives PROP] (p : Bool) (P : PROP) : PROP := iprop(if p then <affine> P else P)
/--
  Conditional absorbingly modality:
  `<absorb>?p P` is equivalent to `<absorb> P` when `p` is `true`, otherwise equivalent to `P`.
-/

def absorbinglyIf [Connectives PROP] (p : Bool) (P : PROP) : PROP := iprop(if p then <absorb> P else P)
/--
  Conditional box modality:
  `□?p P` is equivalent to `□ P` when `p` is `true`, otherwise equivalent to `P`.
-/

def intuitionisticallyIf [OrderOps PROP] [Connectives PROP] [Persistence PROP] (p : Bool) (P : PROP) : PROP := iprop(if p then □ P else P)

syntax:max "<pers>?" term:max ppHardSpace term:40 : term
syntax:max "<affine>?" term:max ppHardSpace term:40 : term
syntax:max "<absorb>?" term:max ppHardSpace term:40 : term
syntax:max "□?" term:max ppHardSpace term:40 : term

macro_rules
  | `(iprop(<pers>?%$tk $p $P))   => ``($(wrapIprop tk ``persistentlyIf) $p iprop($P))
  | `(iprop(<affine>?%$tk $p $P)) => ``($(wrapIprop tk ``affinelyIf) $p iprop($P))
  | `(iprop(<absorb>?%$tk $p $P)) => ``($(wrapIprop tk ``absorbinglyIf) $p iprop($P))
  | `(iprop(□?%$tk $p $P))        => ``($(wrapIprop tk ``intuitionisticallyIf) $p iprop($P))

delab_rule persistentlyIf
  | `($_ $p $P) => do ``(iprop(<pers>?$p $(← unpackIprop P)))
delab_rule affinelyIf
  | `($_ $p $P) => do ``(iprop(<affine>?$p $(← unpackIprop P)))
delab_rule absorbinglyIf
  | `($_ $p $P) => do ``(iprop(<absorb>?$p $(← unpackIprop P)))
delab_rule intuitionisticallyIf
  | `($_ $p $P) => do ``(iprop(□?$p $(← unpackIprop P)))

/-- Fold the conjunction `∧` over a list of separation logic propositions. -/
def bigAnd [Connectives PROP] (Ps : List PROP) : PROP := bigOp and iprop(True) Ps
/-- Fold the disjunction `∨` over a list of separation logic propositions. -/
def bigOr [Connectives PROP] (Ps : List PROP) : PROP := bigOp or iprop(False) Ps
/-- Fold the separating conjunction `∗` over a list of separation logic propositions. -/
def bigSep [Connectives PROP] (Ps : List PROP) : PROP := bigOp sep iprop(emp) Ps

notation:40 "[∧] " Ps:max => bigAnd Ps
notation:40 "[∨] " Ps:max => bigOr Ps
notation:40 "[∗] " Ps:max => bigSep Ps

end BIBase

end BI

end Jingle
