import LowerFive.S7_Complexify
import LowerFive.S7_PowerEquation
import LowerFive.S7_Probability

/-!
# Mean-square asymptotic freeness for Haar unitaries and balanced reflections

The integration identities are in S7_Flow and S7_Complexify.
S7_Trace and S7_Variation contract
the derivatives against matrix units. S7_Limit through S7_Reduced implement the
induction on positive powers and on reduced blocks. S7_PowerEquation also gives
the exact correction for every finite dimension. S7_Probability passes from
the word limits to simultaneous trace bounds.
-/

namespace Compression.LowerFive.S7

#node_audit haarUnitary_pow_trace_tendsto
#node_audit haarUnitaries_word_trace_tendsto
#node_audit haarReflections_word_trace_tendsto
#node_audit haarReflections_finite_words_high_probability
#node_audit haar_unique
#node_audit haar_left_ibp
#node_audit haar_conj_ibp
#node_audit haar_ibp_units
#node_audit haar_extended_ibp
#node_audit haar_power_equation
#node_audit loop_mean_zero
#node_audit loop_insert
#node_audit haarReflections_finite_words_eventually_half
#node_audit haarUnitaries_finite_words_high_probability
#node_audit haarUnitaries_finite_words_eventually_half

end Compression.LowerFive.S7
