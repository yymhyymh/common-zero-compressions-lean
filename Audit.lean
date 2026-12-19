import Approved
import Nodes.Quarter
import Nodes.U50
import Nodes.L45
import Nodes.L46
import Nodes.L47
import Nodes.L05
import Nodes.Example

/-!
Top-level verification script for the formalization of
"Common Zero Compressions of Trace-Zero Symmetries in II₁ Factors".

Running `lake build Audit` compiles the imported modules and applies
`#node_audit` to 16 headline declarations. It rejects axiom or unsafe
targets and checks their transitive axiom sets against the registry.
-/

-- Section 2: Sharp quarter-trace bound, inertia in a corner, two-symmetry bound,
-- and variable-trace generalization for the third symmetry.
#node_audit Compression.Work.Quarter.inertia_upper
#node_audit Compression.Work.Quarter.inertia_attained
#node_audit Compression.Work.Quarter.quarter_existence_sym
#node_audit Compression.Work.Quarter.quarter_existence_half
#node_audit Compression.Work.Quarter.quarter_sharpness_sym
#node_audit Compression.Work.Quarter.quarter_sharpness_half
#node_audit Compression.Work.Quarter.corollary_two
#node_audit Compression.Work.Quarter.variable_trace_existence
#node_audit Compression.Work.Quarter.variable_trace_sharpness
#node_audit Compression.Work.Quarter.result

-- Section 5 & Appendices A–D: Universal five-block theorem, prescribed traces,
-- closure of attainable trace vectors, commutator / nilpotent corollaries,
-- and independent six-block precursor.
#node_audit Compression.Work.U50.bounds_four_to_six_witnesses
#node_audit Compression.Work.L45.bounds_four_to_five_witnesses
#node_audit Compression.Work.L46.prescribed_traces_perm
#node_audit Compression.Work.L46.closure_commonTraces
#node_audit Compression.Work.L47.of_five_blocks
#node_audit Compression.Work.L47.result
