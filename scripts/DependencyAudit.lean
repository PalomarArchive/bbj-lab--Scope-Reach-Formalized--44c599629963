import Solution

open Lean

/-- Traverse only this project's proof declarations. Imported Mathlib is a leaf. -/
partial def projectDependsOn (env : Environment) (root target : Name) (seen : NameSet := { }) :
    Bool :=
  Id.run do
    if root == target then
      return true
    if seen.contains root then
      return false
    let seen := seen.insert root
    let some info := env.find? root | return false
    let some value := info.value? (allowOpaque := true) | return false
    for name in value.getUsedConstants do
      if Name.isPrefixOf `ScoRe name && projectDependsOn env name target seen then
        return true
    return false

run_cmd
  do
    let env ← getEnv
    unless projectDependsOn env `ScoRe.reach_variance_le_monteCarlo `ScoRe.reach_raoBlackwell do
      throwError "Variance proof does not depend on the requested Rao–Blackwell theorem"
    logInfo "Verified: ScoRe.reach_variance_le_monteCarlo depends on ScoRe.reach_raoBlackwell."
