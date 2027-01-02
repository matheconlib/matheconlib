/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
import Lean
import Mathlib.Tactic.Linter.Style
open Lean

-- Names on binders and editor metadata do not affect the structural key.
private partial def shape : Expr → Json
  | .forallE _ a b i => toJson ("forall", reprStr i, shape a, shape b)
  | .lam _ a b i => toJson ("lam", reprStr i, shape a, shape b)
  | .letE _ a b c d => toJson ("let", d, shape a, shape b, shape c)
  | .mdata _ a => shape a
  | .app a b => toJson ("app", shape a, shape b)
  | .proj n i a => toJson ("proj", reprStr n, i, shape a)
  | .const n ls => toJson ("const", reprStr n, ls.map reprStr)
  | .sort l => toJson ("sort", reprStr l)
  | .bvar i => toJson ("var", i)
  | .lit l => toJson ("literal", reprStr l)
  | e => toJson ("unexpected", reprStr e)

private def names (ns : Array Name) := (ns.map toString).qsort (· < ·)

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.toArray.map String.toName
  enableInitializersExecution
  let env ← importModules (mods.map fun m => {module := m}) {} (loadExts := true)
  for m in mods do
    let path ← findOLean m
    let (data, _) ← readModuleData path
    let mut ds := #[]
    for pub in data.constants do
      let n := pub.name
      if isPrivateName n || n.isInternal then continue
      let some c := env.find? n | throw <| IO.userError s!"missing {n}"
      let v := c.value? true
      let (ax, _) ← (Lean.collectAxioms (m := CoreM) n).toIO
        {fileName := "", fileMap := default} {env}
      let kind := match c with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "definition"
        | .opaqueInfo _ => "opaque"
        | .axiomInfo _ => "axiom"
        | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor"
        | .recInfo _ => "recursor"
        | .quotInfo _ => "quotient"
      ds := ds.push <| Json.mkObj [
        ("name", toJson n.toString), ("kind", toJson kind),
        ("type", toJson (c.levelParams.map reprStr, shape c.type)),
        ("typeUses", toJson (names c.type.getUsedConstants)),
        ("bodyUses", toJson (v.map fun e => names e.getUsedConstants)),
        ("bodyHint", toJson (v.map fun e => toString (hash e))),
        ("axioms", toJson (names ax))]
    IO.println <| Json.compress <| Json.mkObj [("module", toJson m.toString),
      ("lean", toJson Lean.versionString), ("path", toJson path.toString),
      ("imports", toJson (data.imports.map fun i => (i.module.toString, i.isExported))),
      ("decls", toJson ds)]
