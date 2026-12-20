# Statement Fidelity Audit (`03_Erdos142_FormalSpec_Oscillation_Lean4`)

## Scope correction

For an arbitrary target sequence `r` and an arbitrary expression `e`, take the realization to be `r` itself. Reflexivity supplies the asymptotic hypothesis and the stipulated cost equality holds by definition. [The Lean theorem `self_realization`](Erdos142Spec/FormalSpec.lean) checks this construction for all `r` and `e`.

The cost theorem concerns the number `e.astSize * (bitLen N + 2)^3`. No field relates evaluation of `e` to the realization. An algorithmic complexity claim would require semantics, a precision model, and a proved cost estimate for an evaluator connected to that realization. Treat the stronger wording in the archived paper as superseded.

## Arithmetic statements

1. **No extra positivity hacks in `fixed_radix_no_smooth_scaling`:** Holds unconditionally for EVERY `B ≥ 3`, `2 ≤ m < B`, and every `g : Nat → Nat` satisfying a uniform growth factor `c_num * g A_t ≤ c_den * g (B^t)` with `0 < c_den < c_num`.
2. **Cleared-denominator `Nat` asymptotic equivalence:** `IsAsymptoticNat f g` requires `∀ q ≥ 1, ∃ N0, ∀ N ≥ N0, (q - 1) * g N ≤ q * f N ∧ q * f N ≤ (q + 1) * g N`. For eventually positive $g$ this encodes $f(N)/g(N) \to 1$. Without positivity the definition also admits two identically zero sequences.
3. **Exact square-root-free Behrend sandwich:** `4 * α * L * d^2 ≤ (L + α * d^2)^2 ∧ (L + α * d^2 - α)^2 < 4 * α * L * d^2` with `α ≤ L + α * d^2` (ruling out `Nat` subtraction underflow!) is algebraically equivalent over $\mathbb{R}_{>0}$ to $0 \le (L/d + \alpha d) - 2\sqrt{\alpha L} < \alpha / d$.
4. **Non-vacuity witnesses (`NonVacuity.lean`):** Kernel-checked concrete checks (`nonvacuity_bitLen_values`, `nonvacuity_cantor_stanley_plateaus`, `nonvacuity_base5_plateau`, `nonvacuity_chasm_ratio`, `nonvacuity_behrend_sandwich`, `nonvacuity_gameProofWitness_cost`).
5. **Palomar Challenge Parity:** `PalomarSolution.lean` matches every target signature in `PalomarChallenge.lean` verbatim (`comparator.json`).
