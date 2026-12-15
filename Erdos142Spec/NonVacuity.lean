module

public import Erdos142Spec.FormalSpec
public import Erdos142Spec.OscillationDichotomy

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`Erdos142Spec/NonVacuity.lean` — Concrete, decidable non-vacuity witnesses proving that
every definition, hypothesis, and theorem in `Erdos142Spec` is inhabited by explicit
non-trivial objects and reproduces exact textbook values.
-/

set_option autoImplicit false

@[expose] public section

namespace Erdos142Spec

/-- Concrete `bitLen` sanity checks. -/
theorem nonvacuity_bitLen_values :
    bitLen 0 = 0 ∧ bitLen 1 = 1 ∧ bitLen 2 = 2 ∧ bitLen 7 = 3 ∧ bitLen 8 = 4 ∧ bitLen 1024 = 11 := by
  decide

/-- Concrete Cantor–Stanley (`B = 3, m = 2`) counting values:
    `S_{3,2}(1) = 1`, `S_{3,2}(2) = 2`, `S_{3,2}(3) = 2`,
    `S_{3,2}(5) = 4`, `S_{3,2}(9) = 4` (flat plateau `[5, 9]`),
    `S_{3,2}(14) = 8`, `S_{3,2}(27) = 8` (flat plateau `[14, 27]`). -/
theorem nonvacuity_cantor_stanley_plateaus :
    radixCount 3 2 (by decide) 1 = 1 ∧
    radixCount 3 2 (by decide) 2 = 2 ∧
    radixCount 3 2 (by decide) 3 = 2 ∧
    radixCount 3 2 (by decide) 5 = 4 ∧
    radixCount 3 2 (by decide) 9 = 4 ∧
    radixCount 3 2 (by decide) 14 = 8 ∧
    radixCount 3 2 (by decide) 27 = 8 := by
  decide

/-- Concrete base-5 `{0,1,2}` plateau check:
    at `t = 2`, `A_2 = (2 * 24) / 4 + 1 = 13`, `B_2 = 25`, both give `3^2 = 9`. -/
theorem nonvacuity_base5_plateau :
    radixCount 5 3 (by decide) 13 = 9 ∧ radixCount 5 3 (by decide) 25 = 9 := by
  decide

private theorem sqrt_eq_of_bounds {s n : Nat} (h1 : s * s ≤ n) (h2 : n < (s + 1) * (s + 1)) :
    Nat.sqrt n = s := by
  have hle := Nat.sqrt_le n
  have hlt := Nat.lt_succ_sqrt n
  by_cases hgt : s < Nat.sqrt n
  · exfalso
    have hge : s + 1 ≤ Nat.sqrt n := by omega
    have hm := Nat.mul_le_mul hge hge
    omega
  · by_cases hlt' : Nat.sqrt n < s
    · exfalso
      have hge : (Nat.sqrt n).succ ≤ s := by omega
      have hm := Nat.mul_le_mul hge hge
      omega
    · omega

/-- Concrete super-constant exponent chasm check at `C = 1, k = 16`:
    `chasmF 1 16 = 2^240`, `chasmG 1 16 = 2^236`, ratio = `16 = 2^4`. -/
theorem nonvacuity_chasm_ratio :
    chasmF 1 16 = 16 * chasmG 1 16 := by
  have hsq : Nat.sqrt 16 = 4 := sqrt_eq_of_bounds (by decide) (by decide)
  unfold chasmF chasmG
  rw [hsq]

/-- Concrete sharp Behrend rounding sandwich at `L = 100, α = 3` (`d = 5`):
    `4 * 3 * 100 * 25 = 30000 ≤ (100 + 75)^2 = 30625`,
    and `(100 + 75 - 3)^2 = 29584 < 30000`. -/
theorem nonvacuity_behrend_sandwich :
    let d := Nat.sqrt (100 / 3)
    d = 5 ∧ 4 * 3 * 100 * d ^ 2 ≤ (100 + 3 * d ^ 2) ^ 2 ∧
    (100 + 3 * d ^ 2 - 3) ^ 2 < 4 * 3 * 100 * d ^ 2 := by
  have hsq : Nat.sqrt (100 / 3) = 5 := sqrt_eq_of_bounds (by decide) (by decide)
  dsimp only
  rw [hsq]
  decide

/-- Concrete `GameProofWitness` inhabiting the anti-Goodharting specification on `r(N) = N`. -/
def identityGameProofWitness : GameProofWitness (fun N => N) where
  expr := .varN
  realization := fun N => N
  h_asymp := by
    intro epsDen heps
    refine ⟨0, fun N _ => ⟨Nat.mul_le_mul_right N (by omega), Nat.mul_le_mul_right N (by omega)⟩⟩
  h_cost_spec := fun _ => rfl

theorem nonvacuity_gameProofWitness_cost :
    identityGameProofWitness.expr.evalCostBound 1024 = 2197 := by
  decide

end Erdos142Spec
