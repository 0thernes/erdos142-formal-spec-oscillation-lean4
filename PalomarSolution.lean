module

public import Erdos142Spec

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`PalomarSolution.lean` — Verified zero-`sorry` proofs matching every target signature
in `PalomarChallenge.lean` bit-for-bit.
-/

set_option autoImplicit false

@[expose] public section

namespace PalomarChallenge

open Erdos142Spec

theorem target_naive_spec_trivially_inhabited (r : Nat → Nat) :
    NaiveErdos142Spec r :=
  naive_spec_trivially_inhabited r

theorem target_expLogExpr_strictly_below_exhaustive (e : ExpLogExpr) :
    ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N → e.evalCostBound N < 2 ^ N :=
  expLogExpr_strictly_below_exhaustive e

theorem target_exponent_chasm_unbounded_ratio (C : Nat) (hC : 1 ≤ C) :
    (∀ M : Nat, ∃ K0 : Nat, ∀ k : Nat, K0 ≤ k → M * Nat.sqrt k ≤ C * k) ∧
    (∀ B : Nat, ∃ K1 : Nat, ∀ k : Nat, K1 ≤ k → B * chasmG C k < chasmF C k) :=
  exponent_chasm_unbounded_ratio C hC

theorem target_fixed_radix_no_smooth_scaling (B m : Nat) (hB : 3 ≤ B) (hm : 2 ≤ m) (hmB : m < B) :
    (∀ t : Nat, radixCount B m (by omega) (((m - 1) * (B ^ t - 1)) / (B - 1) + 1) =
                radixCount B m (by omega) (B ^ t)) ∧
    (∀ (g : Nat → Nat) (c_num c_den : Nat),
      0 < c_den → c_den < c_num →
      (∃ N0 : Nat, ∀ t : Nat, N0 ≤ B ^ t →
        c_num * g (((m - 1) * (B ^ t - 1)) / (B - 1) + 1) ≤ c_den * g (B ^ t)) →
      ¬IsAsymptoticNat (radixCount B m (by omega)) g) :=
  fixed_radix_no_smooth_scaling B m hB hm hmB

theorem target_behrend_integer_dim_rounding_vanishes (L α : Nat) (hα : 1 ≤ α) (hL : α ≤ L) :
    let d := Nat.sqrt (L / α)
    1 ≤ d ∧
    α ≤ L + α * d ^ 2 ∧
    4 * α * L * d ^ 2 ≤ (L + α * d ^ 2) ^ 2 ∧
    (L + α * d ^ 2 - α) ^ 2 < 4 * α * L * d ^ 2 :=
  behrend_integer_dim_rounding_vanishes L α hα hL

end PalomarChallenge
