/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
import Lean
import Lean.CoreM
import Lean.AddDecl
import Lean.Util.FoldConsts

/-!
# `Lean.Environment.replay`

`replay env constantMap` will "replay" all the constants in `constantMap : HashMap Name ConstantInfo` into `env`,
sending each declaration to the kernel for checking.

`replay` does not send constructors or recursors in `constantMap` to the kernel,
but rather checks that they are identical to constructors or recursors generated in the environment
after replaying any inductive definitions occurring in `constantMap`.

`replay` can be used either as:
* a verifier for an `Environment`, by sending everything to the kernel, or
* a mechanism to safely transfer constants from one `Environment` to another.

-/

namespace Lean.Environment

namespace AuditReplay

structure Context where
  newConstants : Std.HashMap Name ConstantInfo

structure State where
  env : Environment
  remaining : NameSet := {}
  pending : NameSet := {}
  postponedConstructors : NameSet := {}
  postponedRecursors : NameSet := {}
  checkedDeclarations : Nat := 0

abbrev M := ReaderT Context <| StateRefT State IO

/-- Check if a `Name` still needs processing. If so, move it from `remaining` to `pending`. -/
def isTodo (name : Name) : M Bool := do
  let r := (← get).remaining
  if r.contains name then
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    return true
  else
    return false

/-- Use the current `Environment` to throw a `Kernel.Exception`. -/
def throwKernelException (ex : Kernel.Exception) : M Unit := do
  throw <| .userError <| (← ex.toMessageData {} |>.toString)

/-- Add a declaration, possibly throwing a `Kernel.Exception`. -/
def addDecl (d : Declaration) : M Unit := do
  match (← get).env.toKernelEnv.addDeclCore 0 d (cancelTk? := none) with
  | .ok env =>
    let count := (← get).checkedDeclarations + 1
    modify fun s => { s with env := Environment.ofKernelEnv env, checkedDeclarations := count }
    if count % 2048 == 0 then
      IO.println s!"KERNEL_PROGRESS {count}"
      (← IO.getStdout).flush
  | .error ex => throwKernelException ex

mutual
/--
Check if a `Name` still needs to be processed (i.e. is in `remaining`).

If so, recursively replay any constants it refers to,
to ensure we add declarations in the right order.

The construct the `Declaration` from its stored `ConstantInfo`,
and add it to the environment.
-/
partial def replayConstant (name : Name) : M Unit := do
  if ← isTodo name then
    let some ci := (← read).newConstants[name]? | unreachable!
    replayConstants ci.getUsedConstantsAsSet
    -- Check that this name is still pending: a mutual block may have taken care of it.
    if (← get).pending.contains name then
      match ci with
      | .defnInfo   info =>
        addDecl (Declaration.defnDecl   info)
      | .thmInfo    info =>
        addDecl (Declaration.thmDecl    info)
      | .axiomInfo  info =>
        addDecl (Declaration.axiomDecl  info)
      | .opaqueInfo info =>
        addDecl (Declaration.opaqueDecl info)
      | .inductInfo info =>
        let lparams := info.levelParams
        let nparams := info.numParams
        let all ← info.all.mapM fun n => do pure <| ((← read).newConstants[n]!)
        for o in all do
          modify fun s =>
            { s with remaining := s.remaining.erase o.name, pending := s.pending.erase o.name }
        let ctorInfo ← all.mapM fun ci => do
          pure (ci, ← ci.inductiveVal!.ctors.mapM fun n => do
            pure ((← read).newConstants[n]!))
        -- Make sure we are really finished with the constructors.
        for (_, ctors) in ctorInfo do
          for ctor in ctors do
            replayConstants ctor.getUsedConstantsAsSet
        let types : List InductiveType := ctorInfo.map fun ⟨ci, ctors⟩ =>
          { name := ci.name
            type := ci.type
            ctors := ctors.map fun ci => { name := ci.name, type := ci.type } }
        addDecl (Declaration.inductDecl lparams nparams types false)
      -- We postpone checking constructors,
      -- and at the end make sure they are identical
      -- to the constructors generated when we replay the inductives.
      | .ctorInfo info =>
        modify fun s => { s with postponedConstructors := s.postponedConstructors.insert info.name }
      -- Similarly we postpone checking recursors.
      | .recInfo info =>
        modify fun s => { s with postponedRecursors := s.postponedRecursors.insert info.name }
      | .quotInfo _ =>
        addDecl (Declaration.quotDecl)
      modify fun s => { s with pending := s.pending.erase name }

/-- Replay a set of constants one at a time. -/
partial def replayConstants (names : NameSet) : M Unit := do
  for n in names do replayConstant n

end

/--
Check that all postponed constructors are identical to those generated
when we replayed the inductives.
-/
def checkPostponedConstructors : M Unit := do
  for ctor in (← get).postponedConstructors do
    match (← get).env.find? ctor, (← read).newConstants[ctor]? with
    | some (.ctorInfo info), some (.ctorInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid constructor {ctor}"
    | _, _ => throw <| IO.userError s!"No such constructor {ctor}"

/--
Check that all postponed recursors are identical to those generated
when we replayed the inductives.
-/
def checkPostponedRecursors : M Unit := do
  for ctor in (← get).postponedRecursors do
    match (← get).env.find? ctor, (← read).newConstants[ctor]? with
    | some (.recInfo info), some (.recInfo info') =>
      if ! (info == info') then throw <| IO.userError s!"Invalid recursor {ctor}"
    | _, _ => throw <| IO.userError s!"No such recursor {ctor}"

end AuditReplay

open AuditReplay

/--
"Replay" some constants into an `Environment`, sending them to the kernel for checking.

Throws a `IO.userError` if the kernel rejects a constant,
or if there are malformed recursors or constructors for inductive types.
-/
def auditReplay (newConstants : Std.HashMap Name ConstantInfo) (env : Environment) : IO Environment := do
  let mut remaining : NameSet := ∅
  for (n, ci) in newConstants.toList do
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unsafe dependency {n}"
    remaining := remaining.insert n
  let (_, s) ← StateRefT'.run (s := { env, remaining }) do
    ReaderT.run (r := { newConstants }) do
      for n in remaining do
        replayConstant n
      checkPostponedConstructors
      checkPostponedRecursors
  return s.env

end Lean.Environment

open Lean

def roots : Array (Name × Name) := #[
  (`HC_RRG.fixedActivities, `HC_RRG.FixedActivities),
  (`HC_RRG.rapidMixing, `HC_RRG.RapidMixing),
  (`HC_RRG.slowMixing, `HC_RRG.SlowMixing),
  (`HC_RRG.twoAnchors, `HC_RRG.TwoAnchors),
  (`HC_RRG.layerWeights, `HC_RRG.LayerWeights),
  (`HC_RRG.relaxedExit, `HC_RRG.RelaxedExit),
  (`HC_RRG.Insertion.singleInsertion, Name.anonymous),
  (`HC_RRG.turningPoint, Name.anonymous),
  (`HC_RRG.shortLayers, `HC_RRG.ShortLayers),
  (`HC_RRG.fineStrip, Name.anonymous),
  (`HC_RRG.profileConstraint, Name.anonymous),
  (`HC_RRG.coarseRigidity, Name.anonymous),
  (`HC_RRG.densePair, `HC_RRG.DensePair),
  (`HC_RRG.weightedVacancies, `HC_RRG.WeightedVacancies),
  (`HC_RRG.refinedRigidity, Name.anonymous),
  (`HC_RRG.criticalHit, Name.anonymous),
  (`HC_RRG.sparseSupport, Name.anonymous),
  (`HC_RRG.localGraphBounds, Name.anonymous),
  (`HC_RRG.localSparsePartition, Name.anonymous),
  (`HC_RRG.insertionCompactness, Name.anonymous),
  (`HC_RRG.emptyLayerTrace, Name.anonymous),
  (`HC_RRG.environmentCoercivity, `HC_RRG.EnvironmentCoercivity),
  (`HC_RRG.finiteGraphCoercivity, Name.anonymous),
  (`HC_RRG.eulerRegularity, Name.anonymous),
  (`HC_RRG.smoothing, Name.anonymous),
  (`HC_RRG.boundaryClaim, Name.anonymous),
  (`HC_RRG.localSecondMoment, Name.anonymous),
  (`HC_RRG.markedClaim, Name.anonymous),
  (`HC_RRG.Response.reversibleFormsResponse, Name.anonymous),
  (`HC_RRG.gradientLimitExclusion, Name.anonymous),
  (`HC_RRG.barrierBounds, `HC_RRG.BarrierBounds),
  (`HC_RRG.compactIntervals, `HC_RRG.CompactIntervals),
  (`HC_RRG.criticalOccupancyBand, `HC_RRG.CriticalOccupancyBand),
  (`Transition.Local.finite_forest_gap_with_feasible_pinning, Name.anonymous),
]

abbrev DB := Std.HashMap Name ConstantInfo

def deps (ci : ConstantInfo) : NameSet :=
  match ci with
  | .inductInfo v => v.all.foldl (fun s n => s.insert n) ci.getUsedConstantsAsSet
  | .ctorInfo v => ci.getUsedConstantsAsSet |>.insert v.induct
  | _ => ci.getUsedConstantsAsSet

def closure (env : Environment) (ns : Array Name) : IO DB := do
  let mut todo := ns
  let mut seen : DB := {}
  repeat
    let some n := todo.back? | break
    todo := todo.pop
    if seen.contains n then continue
    let some ci := env.checked.get.find? n | throw <| IO.userError s!"Missing {n}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe/partial {n}"
    if let .axiomInfo _ := ci then
      unless #[`propext, `Classical.choice, `Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
    seen := seen.insert n ci
    for dep in deps ci do
      if !seen.contains dep then todo := todo.push dep
  return seen

def checkReplay (db : DB) (base : Environment) : IO Environment := do
  let mut toAdd : DB := {}
  for (n, ci) in db do
    if !(base.contains n) then toAdd := toAdd.insert n ci
  IO.println s!"REPLAYING {toAdd.size} declarations, trust={base.header.trustLevel}"
  (← IO.getStdout).flush
  let checked ← Environment.auditReplay toAdd base
  for (n, _) in db do
    unless (checked.checked.get.find? n).isSome do throw <| IO.userError s!"Not replayed: {n}"
  IO.println s!"PASS checked membership of {db.size} declarations"
  return checked

def main : IO Unit := do
  let some runID ← IO.getEnv "P8_RUN_ID" | throw <| IO.userError "Missing run ID"
  IO.println s!"RUN {runID}"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `Transition}, {module := `HC_RRGHexagon}] {} 0
  let mut project : DB := {}
  let expected := ((← IO.FS.readFile "modules.txt").trim.splitOn "\n").toArray
  let mut actual : Array String := #[]
  let mut mods := 0
  let mut outside := 0
  let mut thms := 0
  let mut skipped := #[]
  let mut lines := ""
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !expected.contains mod.toString then continue
    mods := mods + 1
    actual := actual.push mod.toString
    for ci in data.constants do
      let n := ci.name
      if ci.isUnsafe || ci.isPartial then
        let ax := if let .axiomInfo _ := ci then true else false
        skipped := skipped.push s!"{mod}\t{n}\tunsafe={ci.isUnsafe}\tpartial={ci.isPartial}\taxiomInfo={ax}"
        continue
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Axiom in project {n}"
      if let .opaqueInfo _ := ci then throw <| IO.userError s!"Opaque in project {n}"
      if let .thmInfo _ := ci then thms := thms + 1
      unless n.toString.startsWith "P8Hardcore." || n.toString.startsWith "_private.P8Hardcore." || n.toString.startsWith "Transition." || n.toString.startsWith "_private.Transition." do
        outside := outside + 1
      project := project.insert n ci
      lines := lines ++ s!"{mod}\t{n}\n"
  IO.FS.writeFile "excluded.tsv" (String.intercalate "\n" skipped.toList)
  IO.println s!"modules={mods} project={project.size} thmEntries={thms} outsidePrefixes={outside} excluded={skipped.size}"
  IO.FS.writeFile "imports.txt" (String.intercalate "\n" (actual.qsort (· < ·)).toList)
  unless (actual.qsort (· < ·)) == expected do throw <| IO.userError "Imported modules differ from source inventory"
  IO.FS.writeFile "module-decls.tsv" lines
  let mut edges := ""
  for (n, ci) in project do
    for dep in deps ci do
      if dep != n && project.contains dep then edges := edges ++ s!"{n}\t{dep}\n"
  IO.FS.writeFile "project-edges.tsv" edges
  for (root,target) in roots do
    let some (.thmInfo t) := project[root]? | throw <| IO.userError s!"Missing theorem {root}"
    unless target == Name.anonymous do
      let some goal := env.checked.get.find? target | throw <| IO.userError s!"Missing target {target}"
      unless t.levelParams.length == goal.levelParams.length &&
          t.type == mkConst target (t.levelParams.map Level.param) do
        throw <| IO.userError s!"Wrong type or extra parameters {root}, expected {target}"
    let ds ← closure env #[root]
    let mut names := #[]
    let mut axioms := #[]
    for (n, ci) in ds do
      if project.contains n then names := names.push n.toString
      if let .axiomInfo _ := ci then axioms := axioms.push n
    IO.println s!"{root} : {target} total={ds.size} project={names.size} axioms={axioms}"
    IO.FS.writeFile (root.toString ++ ".txt") (String.intercalate "\n" (names.qsort (· < ·)).toList)
  -- Replay the complete transitive closure of the 34 Hexagon roots
  -- and semantic coherence lemmas, including private/generated dependencies.
  let all ← closure env (roots.map Prod.fst ++ #[`HC_RRG.heat_tv_coherence, `HC_RRG.heat_rayleigh_coherence, `HC_RRG.hitting_time_coherence])
  let mut axs := #[]
  for (n, ci) in all do
    if let .axiomInfo _ := ci then axs := axs.push n
  IO.println s!"all reachable={all.size} axioms={axs}"
  let pre ← checkReplay (← closure env #[`Eq]) (← mkEmptyEnvironment 0)
  let .ok pre := pre.addDeclCore 0 .quotDecl none | throw <| IO.userError "Quot initialization failed"
  let _ ← checkReplay all pre
  IO.println s!"REPLAY_COMPLETE {runID}"
