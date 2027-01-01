import Approved
import LowerFive.Spec
import FactsV2.TensorOp
import FactsV2.MatrixFactor
import FactsV2.GroupVNA

/-! Audit declarations after importing their defining modules. -/
namespace Compression.ReviewV2
open Lean Elab Command

private def approved : List (Name × Name × String) := [
  (``Compression.Library.II1.dimensionRange, `Facts.Projections, "P01"),
  (``Compression.Library.II1.compareProj, `Facts.Projections, "P02"),
  (``Compression.Library.II1.polarExists, `Facts.Projections, "P03"),
  (``Compression.Library.II1.supExists, `Facts.Projections, "P04"),
  (``Compression.Library.II1.traceCS, `Facts.Trace, "T01"),
  (``Compression.Library.II1.traceDual, `Facts.Trace, "T02"),
  (``Compression.Library.II1.orthogonalSum, `Facts.Limits, "T03"),
  (``Compression.Library.II1.diagonalSum, `Facts.Limits, "T04"),
  (``Compression.Library.II1.strongMul, `Facts.Limits, "T05"),
  (``Compression.Library.II1.strongTrace, `Facts.Limits, "T06"),
  (``Compression.Library.II1.borelExists, `Facts.Spectral, "S01"),
  (``Compression.Library.II1.scaleExists, `Facts.Scale, "S02"),
  (``Compression.Library.borsukUlam, `Facts.Tools, "A01"),
  (``Compression.LowerFive.FactsV2.tensorOpExists, `FactsV2.TensorOp, "V01"),
  (``Compression.LowerFive.FactsV2.matrixFactorExists, `FactsV2.MatrixFactor, "V02"),
  (``Compression.LowerFive.FactsV2.groupVNAExists, `FactsV2.GroupVNA, "V03")
]

private def origin (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => Name.anonymous

private def checkModules (env : Environment) : CommandElabM Unit := do
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if [`Nodes, `Facts, `Approved, `ApprovedV2, `FactsV2, `LowerFive].any (·.isPrefixOf mod) then
      for c in env.header.moduleData[i]!.constants do
        if let .axiomInfo a := c then
          -- Ignore compiler-internal stubs, which cannot occur in a safe proof.
          if a.isUnsafe then continue
          unless approved.any (fun item => item.1 == a.name && item.2.1 == mod) do
            throwError "Unregistered assumption {a.name} in {mod}"
  for (n, m, tag) in approved do
    unless origin env n == m do throwError "Incorrect module for {tag}"
    let some (.axiomInfo a) := env.find? n | throwError "Bad registry entry {tag}"
    if a.isUnsafe then throwError "Invalid safety flag on {tag}"

/-- Check the target and its transitive dependencies against the module-qualified registry. -/
elab "#v2_audit " id:ident : command => do
  let env ← getEnv
  let n ← liftCoreM <| resolveGlobalConstNoOverload id
  let info ← getConstInfo n
  if let .axiomInfo _ := info then throwError "An assumption cannot be the audit target"
  if info.isUnsafe then throwError "Rejected declaration {n} by safety flag"
  checkModules env
  let axs ← collectAxioms n
  let mut tags : Array String := #[]
  for a in axs do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      let some (_,m,tag) := approved.find? (fun item => item.1 == a)
        | throwError "Unregistered proof dependency {a} in {n}"
      unless origin env a == m do throwError "Unexpected origin for {a}"
      tags := tags.push tag
  let prop ← liftTermElabM <| Meta.isProp info.type
  logInfo m!"V2-OK {n} proposition={prop} references={tags}"

end Compression.ReviewV2
