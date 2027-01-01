import LowerFive.S5_Audit
import LowerFive.S5_TransferAudit
import LowerFive.S5_CaseAudit
import LowerFive.S5_EliminationAudit
import LowerFive.S5_LowerBounds
import LowerFive.S5_InnerBound

/-!
# Product-trace derivations, Chapters 05 and 17

All declarations below are in Compression.LowerFive or its S5 namespace.

* S5_OrbitJump, S5_TensorRank, S5_Rotation and S5_JointBound prove the
  corner correction, equality of the two joint dimensions and the gain
  of e² for split systems, conditional on MicrostatesKerLowerBound.
* S5_VerticalKernel, S5_Haar and S5_Tables give the successive costs
  e + 2e² and 1/2 + e + 2e². S5_Results and S5_Targets apply those costs.
  S5_Witnesses constructs the finite equations of actual corner kernels.
* S5_Pencil, S5_GroupWords and S5_GroupMixing extend the rank argument to
  two generators inside an arbitrary free basis. S5_FreeSigns proves the
  alternating moments needed by S5_GroupCase.
* The direct implication base_of_no_flag is valid for the full definitions
  in LowerFive.Spec. It gains e² for every true list, including lists with
  mixed witnesses. S5_InnerBound gives the weaker absolute bounds 1 - 2e²
  and 1 - e² without microstates.
* The stronger absolute bounds are proved for certified witnesses and for
  separated systems. S5_Residual and S5_Elimination compute the remaining
  loss in a general projection. S5_Criterion states NoFlagReduction, the
  additional sufficient condition used by triple_result and group_result.
  Proving this reduction for arbitrary mixed witnesses remains open here.
  Rows and the links to the original generators are construction inputs.
  Amplifications supplies the larger matrix factors for restricted lists.

No matrix-covering argument is included. The microstate lower bound remains
an explicit hypothesis. The imported review files contain the earlier
declaration checks. The commands below finish the review of this stream.
-/

open Compression.LowerFive Compression.LowerFive.S5

#check Compression.LowerFive.MicrostatesKerLowerBound
#check Compression.LowerFive.S5.orbit_jump
#check Compression.LowerFive.S5.triple_base_bound
#check Compression.LowerFive.S5.triple_no_flag_bound
#check Compression.LowerFive.S5.pair_bounds
#check Compression.LowerFive.S5.base_of_no_flag
#check Compression.LowerFive.S5.triple_result
#check Compression.LowerFive.S5.group_result
#check Compression.LowerFive.S5.basis_result
#check Compression.LowerFive.S5.unrestricted_no_flag
#check Compression.LowerFive.S5.unrestricted_base

#node_audit Compression.LowerFive.S5.pure_of_power
#node_audit Compression.LowerFive.S5.twist_avoid
#node_audit Compression.LowerFive.S5.trace_twist
#node_audit Compression.LowerFive.S5.lam_n2
#node_audit Compression.LowerFive.S5.off_powers
#node_audit Compression.LowerFive.S5.pythagoras
#node_audit Compression.LowerFive.S5.lam_orth
#node_audit Compression.LowerFive.S5.approx_pure
#node_audit Compression.LowerFive.S5.test_centered
#node_audit Compression.LowerFive.S5.pure_append
#node_audit Compression.LowerFive.S5.alternating_prefix
#node_audit Compression.LowerFive.S5.alternating_zero
#node_audit Compression.LowerFive.S5.centered_sign
#node_audit Compression.LowerFive.S5.rows_from_basis
#node_audit Compression.LowerFive.S5.tied_add
#node_audit Compression.LowerFive.S5.tied_scale
#node_audit Compression.LowerFive.S5.common_tied
#node_audit Compression.LowerFive.S5.common_inner
#node_audit Compression.LowerFive.S5.unrestricted_no_flag
#node_audit Compression.LowerFive.S5.unrestricted_base
#node_audit Compression.LowerFive.S5.triple_result
#node_audit Compression.LowerFive.S5.group_result
#node_audit Compression.LowerFive.S5.basis_result
#node_audit Compression.LowerFive.S5.Amp.col_cell
#node_audit Compression.LowerFive.S5.Amp.col_rank_bound
#node_audit Compression.LowerFive.S5.Amp.observed_jump
#node_audit Compression.LowerFive.S5.corner_fixed
#node_audit Compression.LowerFive.S5.corner_faithful
#node_audit Compression.LowerFive.S5.inner_jump
#node_audit Compression.LowerFive.S5.starts8
#node_audit Compression.LowerFive.S5.no_flag_at
#node_audit Compression.LowerFive.S5.vars8_gain
#node_audit Compression.LowerFive.S5.base_of_no_flag
