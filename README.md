# Expression costs and fixed-radix oscillation for Erdős Problem #142 in Lean 4

**Scope correction for the archived preprint.** The expression cost is assigned by definition. The current witness permits any expression to accompany the target sequence itself. The claimed exclusion of exhaustive or self-referential realizations does not follow. See the [proof of this limitation](Erdos142Spec/FormalSpec.lean) and [statement audit](STATEMENT_FIDELITY.md). The separately proved radix and rounding inequalities stand unchanged.

[Revised paper](dist/Donahue_2026_erdos142_gameproof_spec_oscillation.pdf) · [LaTeX](paper/main.tex) · [Source archive](dist/arxiv_submission.tar.gz) · [Checksums](CHECKSUMS.sha256)

The 20 December revision corrects the earlier manuscript. The legacy distribution filename is retained for existing links. Cite this revision by commit. The archived identifiers below describe earlier software.

- **Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`)
- **Affiliation:** Independent Researcher, Spokane, WA, USA
- **Contact:** `0_0@0thernes.art` · `https://0thernes.art` · `https://github.com/0thernes`
- **License:** Apache-2.0 (`Copyright (c) 2026 Alexander Stephen Donahue`)
- **Toolchain:** Lean `4.35.0` (zero Mathlib, zero external dependencies, Palomar-ready `module` layout)
- **Archival Provenance:**
  - Zenodo concept DOI [10.5281/zenodo.25246134](https://doi.org/10.5281/zenodo.25246134). The [first deposit](https://doi.org/10.5281/zenodo.25246135) reports version 1.0.0 in the registry and v1.0.1 in its ZIP name. Both tags point to the same commit. The [v1.0.2 deposit](https://doi.org/10.5281/zenodo.25266566) also predates this corrected edition. Cite the Git commit for the current proof and paper.
  - Software Heritage snapshot: `swh:1:snp:95bfda891a75b1427847d00444613ce00b573dd6`
  - OpenAIRE Research Graph: `od______2659::34f420080ed9965510f61a24c0abe5e7`
- **Epistemic Status:** Unrefereed preprint and machine-checked Lean 4 formalization (no peer-reviewed journal DOI). **Erdős Problem #142 remains open.**

## Headline Results

1. **Goodhart Trivialization Theorem (`PalomarChallenge.target_naive_spec_trivially_inhabited`, `Erdos142Spec.naive_spec_trivially_inhabited`):** Proves unconditionally that any unrestricted existential specification `∃ f, IsAsymptoticNat r f` is trivially inhabited by `f := r`.
2. **Symbolic expression cost (`PalomarChallenge.target_expLogExpr_strictly_below_exhaustive`, `expLogExpr_strictly_below_exhaustive`, `gameProofWitness_anti_goodhart`, `classical_erdos142_shapes_admissible`):** Defines the `ExpLogExpr` grammar with a stipulated cost eventually strictly below the $2^N$ exhaustive subset-enumeration barrier, while admitting all six classical Erdős #142 asymptotic shapes with exact AST sizes `(5, 5, 10, 10, 10, 9)`.
3. **Super-Constant Exponent Chasm (`PalomarChallenge.target_exponent_chasm_unbounded_ratio`, `exponent_chasm_unbounded_ratio`):** Proves that matching the leading exponent AND leading constant in $\log_2(N/f(N))$ up to vanishing relative error $O(1/\sqrt{k})$ still permits an unbounded multiplicative ratio $2^{\lfloor\sqrt{k}\rfloor} \to \infty$, refuting both `~` and `Θ` equivalence.
4. **General Fixed-Radix Log-Periodic Oscillation Obstruction (`PalomarChallenge.target_fixed_radix_no_smooth_scaling`, `base3_digits_01_3ap_free`, `radixCount_flat_plateau`, `fixed_radix_no_smooth_scaling`, `cantors_stanley_no_smooth_power_law`):** Proves unconditionally for **every** base $B \ge 3$ and digit cap $2 \le m < B$ that restricted-digit counts exhibit exact flat plateaus on $[A_t, B^t]$ ($A_t = (m-1)(B^t-1)/(B-1) + 1$), obstructing every uniformly smoothly scaling approximant.
5. **Rounding in the scalar model (`PalomarChallenge.target_behrend_integer_dim_rounding_vanishes`, `behrend_integer_dim_rounding_vanishes`):** Proves in pure square-root-free `Nat` arithmetic that for **every** $\alpha \ge 1$ and $L \ge \alpha$ with $d = \lfloor\sqrt{L/\alpha}\rfloor$, $4\alpha L d^2 \le (L + \alpha d^2)^2$ and $(L + \alpha d^2 - \alpha)^2 < 4\alpha L d^2$, giving $0 \le (L/d + \alpha d) - 2\sqrt{\alpha L} < \alpha/d = O_\alpha(L^{-1/2}) \to 0$ for fixed $\alpha$.

## Exact `#print axioms` Audit (`VerifyAxioms.lean`) vs. Comparator Allowlist

- **Comparator allowlist (`comparator.json` `permitted_axioms`):** `["propext", "Classical.choice", "Quot.sound"]`.
- **Exact `#print axioms` output of the five compared `PalomarSolution` declarations** (verified live via `python -B scripts/check_axioms.py` — zero `sorryAx`, zero `native_decide`/`ofReduceBool`, zero custom axioms):
  - `PalomarChallenge.target_naive_spec_trivially_inhabited` — `[propext, Quot.sound]`
  - `PalomarChallenge.target_expLogExpr_strictly_below_exhaustive` — `[propext, Classical.choice, Quot.sound]`
  - `PalomarChallenge.target_exponent_chasm_unbounded_ratio` — `[propext, Classical.choice, Quot.sound]`
  - `PalomarChallenge.target_fixed_radix_no_smooth_scaling` — `[propext, Classical.choice, Quot.sound]`
  - `PalomarChallenge.target_behrend_integer_dim_rounding_vanishes` — `[propext, Classical.choice, Quot.sound]`
- **Companion `Erdos142Spec.*` declarations (`19` additional audited declarations):** All 24 selected declarations in `VerifyAxioms.lean` depend strictly on subsets of `[propext, Classical.choice, Quot.sound]` (4 use no axioms at all, 6 use `[propext, Quot.sound]`, and 14 use `[propext, Classical.choice, Quot.sound]`).

## Reproduce the Lean checks and finite tests

```powershell
lake build Erdos142Spec PalomarSolution VerifyAxioms
python -B scripts/check_axioms.py
python -B scripts/verify_oracle.py
python -B scripts/tamper_test.py
```

Run these additional commands from the repository root to rebuild the current manuscript and verify the distributed files.

```bash
tectonic --keep-intermediates --outdir paper/build paper/main.tex
sha256sum --strict --check CHECKSUMS.sha256
```

An optional `python -B scripts/verify_six_kernels.py` run needs the external binaries on the Lake environment path. The three external checkers read the dependency closure of the 24 declarations in [the audit list](scripts/expected_axioms.json), including the five comparator targets and the self-realization theorem. A whole-environment export also includes unused declarations such as Lean's `sorryAx`. The named export keeps the strict three-axiom policy and follows all dependencies of each selected proof. A missing checker, empty export, unrecognized final report or nonzero exit fails the run.

## Historical verification receipts

The following numbers describe a previous run of the original software. They do not certify the revised manuscript or the additional theorem.

**Local checker suite (6 runs across 4 distinct typechecker implementations):**
- *Lean 4.35.0 C++ kernel (3 runs sharing Lean's kernel implementation):*
  - `lean 4.35.0` (`lake build`): PASS (0 errors, 0 warnings across proof modules)
  - `leanchecker --fresh`: PASS
  - `leanchecker-paranoid --fresh`: PASS
- *Independent external typecheckers (3 distinct implementations):*
  - `con-leche --verified`: PASS (`58,347` declarations)
  - `con-ron --verified`: PASS (`58,347` declarations)
  - `nanoda_bin`: PASS (`59,790` declarations, `0` typechecker errors)

**Palomar sandboxed verification (separate Linux `bwrap` run via `PalomarRegistry/PalomarSubmission`):**
- Replays `lake comparator` against zero-import `PalomarChallenge.lean` and records independent acceptance by Lean's kernel, `con-ron --verified`, and `nanoda_bin`.

## Verify the complete source tree

From the root of a clean Git checkout run `python -B scripts/check_manifest.py`. The [full manifest](MANIFEST.sha256) covers every tracked file except itself. The check compares both the path list and every file digest. Untracked build products are outside its scope. In an extracted archive without Git, `sha256sum --strict --check MANIFEST.sha256` verifies the listed bytes.

[CHECKSUMS.sha256](CHECKSUMS.sha256) retains the two distribution digests. The complete list additionally covers the Lean sources, proof checks, citation metadata and current paper sources. Text files use LF line endings. To update the list, review the changes, stage new and removed paths, run `python -B scripts/check_manifest.py --write`, inspect the resulting diff and stage the manifest.
