# Statement Fidelity Audit (`03_Erdos142_FormalSpec_Oscillation_Lean4`)

1. **No extra positivity hacks in `fixed_radix_no_smooth_scaling`:** Holds unconditionally for EVERY `B ≥ 3`, `2 ≤ m < B`, and every `g : Nat → Nat` satisfying a uniform growth factor `c_num * g A_t ≤ c_den * g (B^t)` with `0 < c_den < c_num`.
2. **Cleared-denominator `Nat` asymptotic equivalence:** `IsAsymptoticNat f g` requires `∀ q ≥ 1, ∃ N0, ∀ N ≥ N0, q * f N ≤ (q + 1) * g N ∧ q * g N ≤ (q + 1) * f N`, faithfully encoding $f(N)/g(N) \to 1$ with zero division-by-zero junk values.
3. **Exact square-root-free Behrend sandwich:** `4 * α * L * d^2 ≤ (L + α * d^2)^2 ∧ (L + α * d^2 - α)^2 < 4 * α * L * d^2` with `α ≤ L + α * d^2` (ruling out `Nat` subtraction underflow!) is algebraically equivalent over $\mathbb{R}_{>0}$ to $0 \le (L/d + \alpha d) - 2\sqrt{\alpha L} < \alpha / d$.
4. **Non-vacuity witnesses (`NonVacuity.lean`):** Kernel-checked concrete checks (`nonvacuity_bitLen_values`, `nonvacuity_cantor_stanley_plateaus`, `nonvacuity_base5_plateau`, `nonvacuity_chasm_ratio`, `nonvacuity_behrend_sandwich`, `nonvacuity_gameProofWitness_cost`).
5. **Palomar Challenge Parity:** `PalomarSolution.lean` matches every target signature in `PalomarChallenge.lean` verbatim (`comparator.json`).
