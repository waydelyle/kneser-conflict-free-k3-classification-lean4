/-
KneserCFON/AxiomsCheck.lean
Explicit kernel axiom audit (`#print axioms`) on every main theorem across
Basic, LabelTransfer, TraceCounting, and WitnessChecker.
Must report ONLY standard Lean kernel axioms (subset of [propext, Quot.sound, Classical.choice]),
with ZERO sorryAx, ZERO Lean.ofReduceBool, ZERO custom axioms!
-/

import KneserCFON.Basic
import KneserCFON.LabelTransfer
import KneserCFON.TraceCounting
import KneserCFON.WitnessChecker

-- Basic theorems
#print axioms KneserCFON.full_of_partial_succ
#print axioms KneserCFON.lemma36_partial_upper
#print axioms KneserCFON.full_upper_k_plus_2

-- LabelTransfer theorems
#print axioms KneserCFON.outside_k_set_bound
#print axioms KneserCFON.johnson_adjacent_pair
#print axioms KneserCFON.tight_label_union_bound
#print axioms KneserCFON.partial_to_full_transfer_q_ge_2
#print axioms KneserCFON.partial_to_full_transfer_sharp
#print axioms KneserCFON.partial_to_full_transfer_general
#print axioms KneserCFON.transfer_k3_n14
#print axioms KneserCFON.transfer_k4_n22
#print axioms KneserCFON.transfer_k4_q2
#print axioms KneserCFON.transfer_k4_q4
#print axioms KneserCFON.transfer_q3_exact_general
#print axioms KneserCFON.transfer_q3_general_3k
#print axioms KneserCFON.transfer_k3_q3_n9
#print axioms KneserCFON.transfer_k4_q3_n12

-- TraceCounting theorems
#print axioms KneserCFON.trace_union_bound
#print axioms KneserCFON.trace_impossible_ge_2k_add_1
#print axioms KneserCFON.trace_impossible_ge_3k
#print axioms KneserCFON.adjacent_s_set_trace_union
#print axioms KneserCFON.padding_every_class_ge_two
#print axioms KneserCFON.partial_lower_2qk_add_1
#print axioms KneserCFON.partial_lower_2k2_add_1
#print axioms KneserCFON.full_lower_2k2_add_1
#print axioms KneserCFON.partial_lower_q2_4k
#print axioms KneserCFON.partial_k3_q2_n12
#print axioms KneserCFON.partial_k4_q2_n16
#print axioms KneserCFON.full_k4_q3_n16
#print axioms KneserCFON.swap_loss_inequality
#print axioms KneserCFON.partial_lower_swap_loss_general
#print axioms KneserCFON.partial_lower_padding_barrier_k_ge_5
#print axioms KneserCFON.full_lower_padding_barrier_k_ge_5
#print axioms KneserCFON.m8_k4_trace_impossible_of_inter_le_2
#print axioms KneserCFON.partial_lower_k4_n28
#print axioms KneserCFON.full_lower_k4_n28
#print axioms KneserCFON.partial_lower_k4_n22
#print axioms KneserCFON.full_lower_k4_n22

-- WitnessChecker theorems
#print axioms KneserCFON.sound_checkSparsePartialCFON
#print axioms KneserCFON.sound_checkFullCFON
#print axioms KneserCFON.k63_full_1
#print axioms KneserCFON.k84_full_1
#print axioms KneserCFON.k73_partial_2
#print axioms KneserCFON.k73_full_3
#print axioms KneserCFON.k83_partial_2
#print axioms KneserCFON.k83_full_3
