# Game-Proof Hardy-Field Formal Specification and Exact Oscillation Dichotomy for Erdős Problem #142 in Zero-Mathlib Lean 4

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`)
- **Affiliation:** Independent Researcher, Spokane, WA, USA
- **Contact:** `0_0@0thernes.art` · `https://0thernes.art` · `https://github.com/0thernes`
- **License:** Apache-2.0 (`Copyright (c) 2026 Alexander Stephen Donahue`)
- **Toolchain:** Lean `4.35.0` (zero Mathlib, zero external dependencies, Palomar-ready `module` layout)
- **Epistemic Status:** Unrefereed preprint & machine-checked formalization; no external DOI minted. **Erdős Problem #142 remains open.**

## Headline Results (All 6-Kernel Verified)

1. **Goodhart Trivialization Theorem (`Erdos142Spec.naive_spec_trivially_inhabited`):** Proves unconditionally that any unrestricted existential specification `∃ f, IsAsymptoticNat r f` is trivially inhabited by `f := r` (the exact loophole exploited in `open-math-agents#14031`).
2. **Game-Proof Hardy-Field Language (`expLogExpr_strictly_below_exhaustive`, `gameProofWitness_anti_goodhart`, `classical_erdos142_shapes_admissible`):** Defines the `ExpLogExpr` grammar with explicit bit-operation cost bounds provably strictly below the $2^N$ exhaustive subset-enumeration barrier, while admitting all six classical Erdős #142 asymptotic shapes with exact AST sizes `(5, 5, 10, 10, 10, 9)`.
3. **Super-Constant Exponent Chasm (`exponent_chasm_unbounded_ratio`):** Proves that matching the leading exponent AND leading constant in $\log_2(N/f(N))$ up to vanishing relative error $O(1/\sqrt{k})$ still permits an unbounded multiplicative ratio $2^{\lfloor\sqrt{k}\rfloor} \to \infty$, refuting both `~` and `Θ` equivalence.
4. **General Fixed-Radix Log-Periodic Oscillation Obstruction (`base3_digits_01_3ap_free`, `radixCount_flat_plateau`, `fixed_radix_no_smooth_scaling`, `cantors_stanley_no_smooth_power_law`):** Proves unconditionally for **every** base $B \ge 3$ and digit cap $2 \le m < B$ that restricted-digit counts exhibit exact flat plateaus on $[A_t, B^t]$ ($A_t = (m-1)(B^t-1)/(B-1) + 1$), obstructing every uniformly smoothly scaling approximant.
5. **Sharp Refutation of Persistent Behrend Dimension-Rounding Oscillation (`behrend_integer_dim_rounding_vanishes`):** Proves in pure square-root-free `Nat` arithmetic that for **every** $\alpha \ge 1$ and $L \ge \alpha$ with $d = \lfloor\sqrt{L/\alpha}\rfloor$, $4\alpha L d^2 \le (L + \alpha d^2)^2$ and $(L + \alpha d^2 - \alpha)^2 < 4\alpha L d^2$, giving $0 \le (L/d + \alpha d) - 2\sqrt{\alpha L} < \alpha/d = O(\sqrt{\alpha/L}) \to 0$.

## Exact `#print axioms` Audit (`VerifyAxioms.lean`)

All 23 exported theorems depend strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]` or zero axioms (0 `sorryAx`, 0 `native_decide`, 0 custom axioms).

## Independent Verification Commands

```powershell
lake build Erdos142Spec PalomarSolution VerifyAxioms
python -B scripts\verify_oracle.py
python -B scripts\tamper_test.py
python -B scripts\verify_six_kernels.py
```

## Six-Kernel Verification Receipts

- `lean 4.35.0`: PASS (0 errors, 0 warnings across proof modules)
- `leanchecker --fresh`: PASS
- `leanchecker-paranoid --fresh`: PASS
- `con-leche --verified`: PASS (`58,347` declarations)
- `con-ron --verified`: PASS (`58,347` declarations)
- `nanoda_bin`: PASS (`59,790` declarations, `0` typechecker errors)
