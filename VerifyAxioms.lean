module

public import Erdos142Spec
public import PalomarSolution

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`VerifyAxioms.lean` — Selected `#print axioms` audit of 24 declarations
in `Erdos142Spec` and `PalomarSolution`. Every theorem must depend strictly on
Lean's standard axioms (`[propext, Classical.choice, Quot.sound]` or empty).
-/

#print axioms Erdos142Spec.naive_spec_trivially_inhabited
#print axioms Erdos142Spec.polylog_lt_two_pow
#print axioms Erdos142Spec.expLogExpr_strictly_below_exhaustive
#print axioms Erdos142Spec.gameProofWitness_anti_goodhart
#print axioms Erdos142Spec.classical_erdos142_shapes_admissible
#print axioms Erdos142Spec.exponent_chasm_unbounded_ratio
#print axioms Erdos142Spec.base3_digits_01_3ap_free
#print axioms Erdos142Spec.radix_max_bound
#print axioms Erdos142Spec.radixCount_flat_plateau
#print axioms Erdos142Spec.fixed_radix_no_smooth_scaling
#print axioms Erdos142Spec.cantors_stanley_no_smooth_power_law
#print axioms Erdos142Spec.behrend_integer_dim_rounding_vanishes
#print axioms Erdos142Spec.nonvacuity_bitLen_values
#print axioms Erdos142Spec.nonvacuity_cantor_stanley_plateaus
#print axioms Erdos142Spec.nonvacuity_base5_plateau
#print axioms Erdos142Spec.nonvacuity_chasm_ratio
#print axioms Erdos142Spec.nonvacuity_behrend_sandwich
#print axioms Erdos142Spec.nonvacuity_gameProofWitness_cost
#print axioms PalomarChallenge.target_naive_spec_trivially_inhabited
#print axioms PalomarChallenge.target_expLogExpr_strictly_below_exhaustive
#print axioms PalomarChallenge.target_exponent_chasm_unbounded_ratio
#print axioms PalomarChallenge.target_fixed_radix_no_smooth_scaling
#print axioms PalomarChallenge.target_behrend_integer_dim_rounding_vanishes
#print axioms Erdos142Spec.self_realization
