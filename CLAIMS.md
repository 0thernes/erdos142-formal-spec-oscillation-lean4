# Claims Registry (`03_Erdos142_FormalSpec_Oscillation_Lean4`)

The [scope correction](STATEMENT_FIDELITY.md) explains why the cost inequality cannot exclude self-reference. The finite Python checks supplement the Lean proofs.

| Claim ID | Statement | Status | Evidence Artifact |
|---|---|---|---|
| `P3-C1` | Unrestricted existential spec `∃ f, IsAsymptoticNat r f` is trivially inhabited by `f := r` (`naive_spec_trivially_inhabited`) | Lean 4.35.0 | `Erdos142Spec/FormalSpec.lean`, `VerifyAxioms.lean` |
| `P3-C2` | Every `ExpLogExpr` has a stipulated symbolic cost strictly `< 2^N` for all large `N`, and all 6 canonical Erdős #142 shapes lie in `ExpLogExpr` with AST sizes `(5,5,10,10,10,9)` | Lean 4.35.0 | `Erdos142Spec/FormalSpec.lean`, `Erdos142Spec/NonVacuity.lean` |
| `P3-C2a` | Any expression can accompany the target itself as its realization | Lean 4.35.0 | `Erdos142Spec.self_realization` in `Erdos142Spec/FormalSpec.lean` |
| `P3-C3` | Super-Constant Exponent Chasm: identical leading exponent and constant with vanishing relative exponent error $O(1/\sqrt{k})$ yet unbounded ratio $2^{\lfloor\sqrt{k}\rfloor} \to \infty$ | Lean 4.35.0 | `Erdos142Spec/OscillationDichotomy.lean` |
| `P3-C4` | General Fixed-Radix Log-Periodic Obstruction for all $B \ge 3, 2 \le m < B$ (`radixCount_flat_plateau`, `fixed_radix_no_smooth_scaling`, `cantors_stanley_no_smooth_power_law`) | Lean 4.35.0 + 60-plateau oracle | `Erdos142Spec/OscillationDichotomy.lean`, `scripts/verify_oracle.py` |
| `P3-C5` | Sharp Behrend integer-dimension rounding sandwich $4\alpha L d^2 \le (L+\alpha d^2)^2$ and $(L+\alpha d^2-\alpha)^2 < 4\alpha L d^2$ for all $\alpha \ge 1, L \ge \alpha$ (`behrend_integer_dim_rounding_vanishes`) | Lean 4.35.0 + 79,220-pair oracle | `Erdos142Spec/OscillationDichotomy.lean`, `scripts/verify_oracle.py` |
| `P3-OPEN` | Whether true $r_k(N)$ admits an `ExpLogExpr` asymptotic or oscillates persistently | **OPEN** | Not claimed solved. |
