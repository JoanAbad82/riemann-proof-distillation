import New.UpperBound.ElementaryDivisors.Edges
import Lean
open Lean Elab Command
set_option maxHeartbeats 4000000
partial def syntaxNodes : Expr → Nat
  | .app f a => 1 + syntaxNodes f + syntaxNodes a
  | .lam _ t b _ | .forallE _ t b _ => 1 + syntaxNodes t + syntaxNodes b
  | .letE _ t v b _ => 1 + syntaxNodes t + syntaxNodes v + syntaxNodes b
  | .mdata _ e | .proj _ _ e => 1 + syntaxNodes e
  | _ => 1

run_cmd do
  let env ← getEnv
  let root := `New.FrobeniusCycle.exists_originFunctions_factorization_det_dvd
  let some ci := env.find? root | throwError "missing root"
  let .thmInfo th := ci | throwError "not theorem"
  logInfo m!"TYPE {th.type}"
  let names := env.header.moduleNames
  let mid := env.getModuleIdxFor? root
  let mut seen : NameSet := {}
  let mut pending : Array Name := #[root]
  let mut i : Nat := 0
  let mut localTheorems : Array TheoremVal := #[]
  let mut localDecls : Nat := 0
  let mut nodes : Nat := 0
  while i < pending.size do
    let n := pending[i]!
    i := i+1
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "missing {n}"
    if env.getModuleIdxFor? n == mid then
      localDecls := localDecls+1
      if let .thmInfo v := c then
        localTheorems := localTheorems.push v
        nodes := nodes + syntaxNodes v.value
    for dep in c.getUsedConstantsAsSet.toArray do
      if !seen.contains dep then pending := pending.push dep
  let ax ← Lean.collectAxioms root
  for a in ax do
    unless [`propext,`Classical.choice,`Quot.sound].contains a do throwError "unexpected axiom {a}"
  logInfo m!"PROOF_METRICS root={root} closure={seen.toArray.size} local_decls={localDecls} local_theorems={localTheorems.size} root_nodes={syntaxNodes th.value} local_nodes={nodes} axioms={ax}"
  -- Recheck copies of imported theorem values in the existing environment.
  -- This measures kernel checking with trusted imported dependencies, not an independent kernel.
  for trial in ([1,2,3] : List Nat) do
    let start ← IO.monoNanosNow
    for j in [:localTheorems.size] do
      let v := localTheorems[j]!
      let n := Name.mkSimple s!"rpdBenchmarkReplay_{trial}_{j}"
      match env.unlockAsync.addDeclCore 4000000 2000 (.thmDecl {v with name := n}) none true with
      | .ok _ => pure ()
      | .error _ => throwError "kernel check failed {v.name}"
    let elapsed := (← IO.monoNanosNow) - start
    logInfo m!"KERNEL_GROUP trial={trial} ns={elapsed} checked={localTheorems.size}"
  logInfo "METRICS_PASS"
