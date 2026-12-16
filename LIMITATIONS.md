# Limitations (`03_Erdos142_FormalSpec_Oscillation_Lean4`)

1. **Specification & mechanism theorems, not a resolution of $r_k(N)$:** Proving anti-Goodharting properties for `ExpLogExpr` and separating fixed-radix oscillation from Behrend dimension rounding does **not** determine whether $r_k(N)$ itself satisfies an explicit asymptotic formula. Erdős Problem #142 remains open.
2. **Syntactic cost bound vs. full Turing-machine complexity:** `evalCostBound` upper-bounds bit-operation complexity structurally on the `ExpLogExpr` syntax tree rather than formalizing a universal Turing machine model in Lean.
3. **Continuous-radius Behrend optimization:** `behrend_integer_dim_rounding_vanishes` rules out persistent $\Omega(1)$ oscillation from integer rounding of the dimension $d = \lfloor\sqrt{L/\alpha}\rfloor$ in $L/d + \alpha d$. Other potential discrete sources of oscillation (such as sphere-shell lattice-point fluctuations or prime-base rounding) are separate questions.
4. **Publication status:** Unrefereed preprint and software archive (Zenodo Concept DOI `10.5281/zenodo.25246134`, v1.0.1 Version DOI `10.5281/zenodo.25246135`; no peer-reviewed journal DOI).
