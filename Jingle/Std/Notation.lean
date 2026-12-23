/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alvin Tang
Modified for Jingle from Iris-Lean (04b7689c). See NOTICE.
-/
module

public meta import Jingle.Std.DelabRule

namespace Jingle.Std
open Lean PrettyPrinter Delaborator

public meta section

/--
  Collapse nested BI binders. Leave non-lambda expressions unexpanded.
-/
def delabQuant
    (arity : Nat) (fn : Term → DelabM Term)
    (termCreator : Ident → TSyntaxArray `ident → Term → DelabM Term)
    (collapseFunction : Term → Option (Ident × TSyntaxArray `ident × Term)) : Delab := do
  -- No delaboration when `pp.notation` is set as `false`
  guard <| ← getPPOption getPPNotation
  -- No delaboration when `pp.explicit` is set as `true`
  guard <| !(← getPPOption getPPExplicit)
  withOverApp arity do
    -- No delaboration for non-lambda expressions (e.g., `all Φ`)
    guard (← SubExpr.getExpr).appArg!.isLambda
    SubExpr.withAppArg <| withBindingBodyUnusedName fun x => do
      let body ← fn (← delab)
      -- Nested quantifiers are collapsed (e.g. `∀ x, ∀ y, P x y` as `∀ x y, P x y`)
      match collapseFunction body with
      | some (y, ys, Ψ) => termCreator ⟨x⟩ (#[y] ++ ys) Ψ
      | none            => termCreator ⟨x⟩ #[] body

end

end Std

end Jingle
