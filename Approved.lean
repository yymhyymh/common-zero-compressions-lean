import Facts.Bridge
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean.Meta.InferType

/-! Shared project policy. The named result is checked in a fresh Lean
environment after import. Its type must still be reviewed by a mathematician. -/
namespace Compression.Review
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
  (``Compression.Library.borsukUlam, `Facts.Tools, "A01")
]

private def origin (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => Name.anonymous

private def checkModules (env : Environment) : CommandElabM Unit := do
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if (`Nodes).isPrefixOf mod || (`Facts).isPrefixOf mod || mod == `Approved then
      for c in env.header.moduleData[i]!.constants do
        if let .axiomInfo a := c then
          -- Compiler-only specialization stubs are unsafe and cannot be used in a safe theorem.
          if a.isUnsafe then continue
          unless approved.any (fun item => item.1 == a.name && item.2.1 == mod) do
            throwError "未登记的公理 {a.name} 位于 {mod}。保留代码并提交公理请求。"
  for (n, m, tag) in approved do
    unless origin env n == m do
      throwError "公理 {tag} 的模块与登记表不符。"
    let some (.axiomInfo _) := env.find? n | throwError "登记项目 {tag} 不是公理。"

/-- Inspect the actual transitive axiom set. This command is run *after* importing
the submitted module, not from a source-text-only scan. -/
elab "#node_audit " id:ident : command => do
  let env ← getEnv
  let n ← liftCoreM <| resolveGlobalConstNoOverload id
  let info ← getConstInfo n
  if let .axiomInfo _ := info then
    throwError "节点目标本身不能是公理。"
  if info.isUnsafe then throwError "不接受 unsafe 声明。"
  checkModules env
  let axs ← collectAxioms n
  let mut tags : Array String := #[]
  for a in axs do
    if a == `sorryAx then throwError "该声明包含 sorryAx，请保留进度并报告缺口。"
    unless a == `propext || a == `Classical.choice || a == `Quot.sound do
      let some (_,m,tag) := approved.find? (fun item => item.1 == a)
        | throwError "声明依赖了未获准公理 {a}。请先提交公理请求。"
      unless origin env a == m do throwError "公理 {a} 的来源模块不符。"
      tags := tags.push tag
      logInfo m!"REVIEW-USED {tag} {a} [{m}]"
  let proven ← liftTermElabM <| Meta.isProp info.type
  if !proven then
    logInfo "REVIEW-KIND definition / data. 此项为定义或数据，需要另查使用它的定理。"
  else
    logInfo "REVIEW-KIND proposition. 请核对显式前提和类型类字段。"
  logInfo m!"REVIEW-OK {n} references={tags.size}"

end Compression.Review
