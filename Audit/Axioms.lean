module

import ProbLib
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-!
# Axiom audit

Fails if a declaration of the project depends on an axiom outside the allowed three.
Run with `lake env lean Audit/Axioms.lean`, after `lake build`.

Adapted from `lean/AxiomAudit.lean` in cliquefree, https://github.com/ed359/cliquefree
(Apache License 2.0).
-/

run_cmd do
  Lean.enableInitializersExecution
  -- `level := .private` loads the theorem bodies, which ordinary module imports leave out.
  let env ← Lean.importModules #[{ module := `ProbLib }] {} (loadExts := true) (level := .private)
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`ProbLib).isPrefixOf env.allImportedModuleNames[idx]! do continue
    let bad := (← Lean.withEnv env (Lean.collectAxioms name)).filter fun ax ↦ !allowed.contains ax
    unless bad.isEmpty do throwError "{name} depends on forbidden axioms: {bad}"
    count := count + 1
  Lean.logInfo m!"Axiom audit passed for {count} declarations."
