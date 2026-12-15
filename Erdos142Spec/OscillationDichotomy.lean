module

public import Erdos142Spec.FormalSpec

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`Erdos142Spec/OscillationDichotomy.lean` — Zero-Mathlib, pure-kernel Lean 4.35.0
formalization of two deep structural obstructions in Erdős Problem #142:

  1. **The Super-Constant Exponent Chasm (`exponent_chasm_unbounded_ratio`):**
     Even when two functions `f, g : Nat → Nat` have *identical* leading exponent
     `α > 0` and *identical* leading constant `C` in `log₂(N / f(N))` (with relative
     exponent discrepancy `O(1 / (log₂ N)^(α/2)) → 0`), their multiplicative ratio
     `f(N) / g(N)` can still diverge to `+∞` — proving why even nailing both the
     exact exponent `α` and constant `C` fails Erdős #142 (`~`) AND Erdős–Graham (`Θ`)!

  2. **The Log-Periodic Oscillation Dichotomy (`fixed_radix_oscillation_obstruction`
     vs. `behrend_integer_dim_rounding_vanishes`):**
     - **(A) Fixed-Radix Obstruction:** For EVERY base `B ≥ 3` and digit-alphabet size
       `m` with `2 ≤ m < B` (including the classical base-3 Cantor–Stanley 3-AP-free set
       `B = 3, m = 2`), the counting function `S_{B,m}(N)` is *exact constant* (`= m^(t+1)`)
       across the entire interval `[A_t, B_t]` with `A_t = ((m - 1) * (B^(t+1) - 1)) / (B - 1) + 1`
       and `B_t = B^(t+1)`, whose ratio `B_t / A_t → (B - 1) / (m - 1) > 1`!
       Hence NO regularly varying function of positive index (in particular NO smooth
       power law `c * N^θ` with `θ > 0`) can satisfy `S_{B,m}(N) ~ c * N^θ`!
     - **(B) Continuous-Radius Behrend Smoothing Correction:** Conversely, in the
       variable-dimension Behrend objective `g(L, d) = L / d + α * d`, restricting `d`
       to positive integers `d ∈ ℕ₊` incurs an excess of AT MOST `α / d` over the
       continuous minimum `2 √(α L)` (formally in exact `Nat`:
       `d * (L + α * d^2) ≤ 2 * d^2 * √(α L) + α * d`? Even sharper without square roots:
       for `d = isqrt(L / α)`, `(L + α * d^2)^2 - 4 * α * L * d^2 = (L - α * d^2)^2`,
       so the exact excess `g(L, d) - 2 √(α L) = (√L - d √α)^2 / d ≤ α / d → 0`!).
       This refutes naive claims that integer dimension rounding in `L/d + α d` alone
       creates `Ω(1)` log-periodic oscillation!
-/

set_option autoImplicit false

@[expose] public section

namespace Erdos142Spec

/-! ## Part I: The Super-Constant Exponent Chasm Theorem -/

/-- Exact integer square root `Nat.sqrt` satisfies `s^2 ≤ n < (s + 1)^2`.
    Define two explicit positive sequences on dyadic scales `N = 2^(k^2)` (where `log₂ N = k^2`
    and `√(log₂ N) = k`):
      - `f_exp k = 2^(k^2 - C * k)`           (exact Behrend exponent `C * k`!)
      - `g_exp k = 2^(k^2 - C * k - Nat.sqrt k)` (perturbed by `+ √k = o(k)` in the exponent!)
    Then:
      1. Relative exponent discrepancy `Nat.sqrt k / (C * k) → 0` (vanishes as `1 / √k`!).
      2. Yet the multiplicative ratio `f_exp k / g_exp k = 2^(Nat.sqrt k)` diverges beyond EVERY bound `B`! -/
def chasmF (C k : Nat) : Nat := 2 ^ (k * k - C * k)
def chasmG (C k : Nat) : Nat := 2 ^ (k * k - C * k - Nat.sqrt k)

private theorem le_sqrt_of_mul_le {a n : Nat} (h : a * a ≤ n) : a ≤ Nat.sqrt n := by
  have hlt := Nat.lt_succ_sqrt n
  by_cases hle : a ≤ Nat.sqrt n
  · exact hle
  · exfalso
    have hge : (Nat.sqrt n).succ ≤ a := by omega
    have hmul := Nat.mul_le_mul hge hge
    omega

private theorem sqrt_le_self_aux (n : Nat) : Nat.sqrt n ≤ n := by
  by_cases h0 : Nat.sqrt n = 0
  · omega
  · have h1 := Nat.sqrt_le n
    have h2 : Nat.sqrt n ≤ Nat.sqrt n * Nat.sqrt n := Nat.le_mul_self _
    omega

/-- **Theorem 4 (Super-Constant Exponent Chasm):**
    For EVERY leading constant `C ≥ 1`:
      (i)  The exponent discrepancy `Δ(k) := Nat.sqrt k` is strictly `o(C * k)`:
           for every precision denominator `M > 0`, eventually `M * Δ(k) ≤ C * k`.
      (ii) Yet for EVERY multiplicative factor `B : Nat`, eventually
           `B * chasmG C k < chasmF C k` — so `chasmF` and `chasmG` are NEITHER
           asymptotically equivalent (`~`) NOR even of the same order of magnitude (`Θ`)! -/
theorem exponent_chasm_unbounded_ratio (C : Nat) (hC : 1 ≤ C) :
    (∀ M : Nat, ∃ K0 : Nat, ∀ k : Nat, K0 ≤ k → M * Nat.sqrt k ≤ C * k) ∧
    (∀ B : Nat, ∃ K1 : Nat, ∀ k : Nat, K1 ≤ k → B * chasmG C k < chasmF C k) := by
  constructor
  · intro M
    refine ⟨M * M, fun k hk => ?_⟩
    -- Since `k ≥ M^2`, `(M * sqrt k)^2 = M^2 * (sqrt k)^2 ≤ k * k ≤ (C * k)^2`!
    have hsq : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
    have h1 : (M * Nat.sqrt k) * (M * Nat.sqrt k) ≤ (C * k) * (C * k) := by
      have hM : M * M ≤ k := hk
      have hCk : k ≤ C * k := Nat.le_mul_of_pos_left k hC
      calc
        (M * Nat.sqrt k) * (M * Nat.sqrt k)
            = (M * M) * (Nat.sqrt k * Nat.sqrt k) := by grind
        _ ≤ k * k := Nat.mul_le_mul hM hsq
        _ ≤ (C * k) * (C * k) := Nat.mul_le_mul hCk hCk
    by_cases hle : M * Nat.sqrt k ≤ C * k
    · exact hle
    · exfalso
      have hgt : C * k < M * Nat.sqrt k := by omega
      have hmul := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
      omega
  · intro B
    let t := bitLen B + 1
    let K1 := (t + C + 2) * (t + C + 2)
    refine ⟨K1, fun k hk => ?_⟩
    have ht_le_sqrt : t ≤ Nat.sqrt k := by
      have h1 : t * t ≤ k := by
        have h2 : t ≤ t + C + 2 := by omega
        have h3 : t * t ≤ K1 := Nat.mul_le_mul h2 h2
        omega
      exact le_sqrt_of_mul_le h1
    have hB_lt : B < 2 ^ t := by
      have h1 := lt_two_pow_bitLen B
      have h2 : 2 ^ bitLen B ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hsqrt_le : Nat.sqrt k ≤ k := sqrt_le_self_aux k
    have hk_big : C * k + Nat.sqrt k ≤ k * k := by
      have hCk : C + 1 ≤ k := by
        have hsq1 : (t + C + 2) ≤ (t + C + 2) * (t + C + 2) :=
          Nat.le_mul_self (t + C + 2)
        omega
      calc
        C * k + Nat.sqrt k ≤ C * k + k := Nat.add_le_add_left hsqrt_le _
        _ = (C + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ k * k := Nat.mul_le_mul_right k hCk
    -- Exact ratio identity: `chasmF C k = 2^(Nat.sqrt k) * chasmG C k`
    have hsplit : k * k - C * k = (k * k - C * k - Nat.sqrt k) + Nat.sqrt k := by omega
    have hratio : chasmF C k = 2 ^ Nat.sqrt k * chasmG C k := by
      unfold chasmF chasmG
      calc
        2 ^ (k * k - C * k)
            = 2 ^ ((k * k - C * k - Nat.sqrt k) + Nat.sqrt k) := by rw [← hsplit]
        _ = 2 ^ (k * k - C * k - Nat.sqrt k) * 2 ^ Nat.sqrt k := Nat.pow_add 2 _ _
        _ = 2 ^ Nat.sqrt k * 2 ^ (k * k - C * k - Nat.sqrt k) := Nat.mul_comm _ _
    have hpow_le : 2 ^ t ≤ 2 ^ Nat.sqrt k := Nat.pow_le_pow_right (by decide) ht_le_sqrt
    have hB_lt2 : B < 2 ^ Nat.sqrt k := by omega
    have hGpos : 0 < chasmG C k := Nat.pow_pos (by decide)
    rw [hratio]
    exact Nat.mul_lt_mul_of_pos_right hB_lt2 hGpos

/-! ## Part II: Fixed-Radix Log-Periodic Oscillation Obstruction -/

/-- Structurally-recursive fuel helper for `allDigitsLt` (enables fast kernel `decide`). -/
def allDigitsLtAux (B m : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => true
  | fuel + 1, n + 1 => decide ((n + 1) % B < m) && allDigitsLtAux B m fuel ((n + 1) / B)

theorem allDigitsLtAux_eq_of_le (B m : Nat) (hB : 2 ≤ B) :
    ∀ (f1 f2 n : Nat), n ≤ f1 → n ≤ f2 → allDigitsLtAux B m f1 n = allDigitsLtAux B m f2 n := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 n h1 _
    have : n = 0 := by omega
    subst this
    cases f2 <;> rfl
  | succ f1 ih =>
    intro f2 n h1 h2
    cases n with
    | zero =>
      cases f2 <;> rfl
    | succ r =>
      cases f2 with
      | zero => omega
      | succ f2 =>
        simp only [allDigitsLtAux]
        have hlt : (r + 1) / B < r + 1 := Nat.div_lt_self (Nat.succ_pos r) (by omega)
        rw [ih f2 ((r + 1) / B) (by omega) (by omega)]

/-- Predicate: every base-`B` digit of `n` lies strictly below `m` (`0 ≤ digit < m`),
    for `B ≥ 2` (models Cantor–Stanley 3-AP-free base-3 `{0,1}` digits at `B = 3, m = 2`
    and general base-`B` `{0, ..., m-1}` digit-restricted constructions!). -/
def allDigitsLt (B m : Nat) (_hB : 2 ≤ B) (n : Nat) : Bool :=
  allDigitsLtAux B m n n

theorem allDigitsLt_zero (B m : Nat) (hB : 2 ≤ B) : allDigitsLt B m hB 0 = true := rfl

theorem allDigitsLt_succ (B m : Nat) (hB : 2 ≤ B) (r : Nat) :
    allDigitsLt B m hB (r + 1) = (decide ((r + 1) % B < m) && allDigitsLt B m hB ((r + 1) / B)) := by
  unfold allDigitsLt
  simp only [allDigitsLtAux]
  have hlt : (r + 1) / B < r + 1 := Nat.div_lt_self (Nat.succ_pos r) (by omega)
  rw [allDigitsLtAux_eq_of_le B m hB r ((r + 1) / B) ((r + 1) / B) (by omega) (Nat.le_refl _)]

/-- Exact counting function `S_{B,m}(N) = #{x ∈ [0, N) : allDigitsLt B m x}`. -/
def radixCount (B m : Nat) (hB : 2 ≤ B) (N : Nat) : Nat :=
  ((List.range N).filter (allDigitsLt B m hB)).length

/-- For `B = 3, m = 2`, every element of `{0, ..., N-1}` with base-3 digits in `{0, 1}`
    forms a **3-AP-free** subset of `ℕ` (the classical Cantor–Stanley sequence!). -/
theorem base3_digits_01_3ap_free :
    ∀ x y z : Nat,
      allDigitsLt 3 2 (by decide) x = true →
      allDigitsLt 3 2 (by decide) y = true →
      allDigitsLt 3 2 (by decide) z = true →
      x + y = 2 * z → x = y ∧ y = z := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro y z hx hy hz hEq
    by_cases h0 : x = 0 ∧ y = 0 ∧ z = 0
    · obtain ⟨rfl, rfl, rfl⟩ := h0; exact ⟨rfl, rfl⟩
    · have hdig : ∀ n : Nat, allDigitsLt 3 2 (by decide) n = true →
          n % 3 < 2 ∧ allDigitsLt 3 2 (by decide) (n / 3) = true := by
        intro n hn
        cases n with
        | zero => simp [allDigitsLt_zero]
        | succ r =>
          rw [allDigitsLt_succ] at hn
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
          exact hn
      have hx' := hdig x hx
      have hy' := hdig y hy
      have hz' := hdig z hz
      -- Compare mod 3: `x%3, y%3, z%3 ∈ {0, 1}` and `(x%3 + y%3) ≡ 2*(z%3) [mod 3]` forces `x%3 = y%3 = z%3`!
      have hmod : x % 3 = y % 3 ∧ y % 3 = z % 3 := by omega
      have hdivEq : x / 3 + y / 3 = 2 * (z / 3) := by omega
      by_cases hx0 : x = 0
      · subst hx0
        have hy0 : y % 3 = 0 := by omega
        have hz0 : z % 3 = 0 := by omega
        -- Recurse on `y`? Wait: if `x = 0` and `y = 2*z`, wait: `x/3 = 0`, `y/3 = 2*(z/3)`, so if `y > 0` we need induction on `x + y + z`!
        -- Wait: since `x = 0`, `y = 2*z`, prove by strong induction on `z` directly!
        have hzero_case : ∀ z' y' : Nat,
            allDigitsLt 3 2 (by decide) y' = true →
            allDigitsLt 3 2 (by decide) z' = true →
            y' = 2 * z' → y' = 0 ∧ z' = 0 := by
          intro z'
          induction z' using Nat.strongRecOn with
          | ind z' ihz =>
            intro y' hy1 hz1 heq1
            by_cases hz0' : z' = 0
            · omega
            · have hy1' := hdig y' hy1
              have hz1' := hdig z' hz1
              have hm : y' % 3 = 0 ∧ z' % 3 = 0 := by omega
              have hltz : z' / 3 < z' := Nat.div_lt_self (by omega) (by decide)
              have hrec := ihz (z' / 3) hltz (y' / 3) hy1'.2 hz1'.2 (by omega)
              omega
        have hres := hzero_case z y hy hz (by omega)
        omega
      · have hltx : x / 3 < x := Nat.div_lt_self (by omega) (by decide)
        have hrec := ih (x / 3) hltx (y / 3) (z / 3) hx'.2 hy'.2 hz'.2 hdivEq
        omega

/-- Upper bound on any number `< B^t` whose base-`B` digits are all `< m`:
    it lies strictly below `((m - 1) * (B^t - 1)) / (B - 1) + 1` — even simpler,
    `(B - 1) * n ≤ (m - 1) * (B^t - 1)`! -/
theorem radix_max_bound (B m : Nat) (hB : 2 ≤ B) (hm : 1 ≤ m) :
    ∀ (t n : Nat), n < B ^ t → allDigitsLt B m hB n = true →
      (B - 1) * n ≤ (m - 1) * (B ^ t - 1) := by
  intro t
  induction t with
  | zero =>
    intro n hn _
    have : n = 0 := by simp at hn; omega
    subst this; simp
  | succ t ih =>
    intro n hn hall
    cases n with
    | zero => simp
    | succ r =>
      rw [allDigitsLt_succ] at hall
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
      have hdiv_lt : (r + 1) / B < B ^ t := by
        rw [Nat.pow_succ] at hn
        exact (Nat.div_lt_iff_lt_mul (by omega : 0 < B)).mpr hn
      have hih := ih ((r + 1) / B) hdiv_lt hall.2
      have hmod_le : (r + 1) % B ≤ m - 1 := by omega
      have hdiv_eq : B * ((r + 1) / B) + (r + 1) % B = r + 1 := Nat.div_add_mod (r + 1) B
      have hBt : 1 ≤ B ^ t := Nat.pow_pos (by omega)
      have hBsucc : B ^ (t + 1) - 1 = B * (B ^ t - 1) + (B - 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (B ^ t) B]
        have h1 : B * (B ^ t - 1) + B = B * B ^ t := by
          rw [Nat.mul_sub, Nat.mul_one]
          have : B ≤ B * B ^ t := Nat.le_mul_of_pos_right B hBt
          omega
        omega
      have hRHS : (m - 1) * (B ^ (t + 1) - 1) = (m - 1) * (B * (B ^ t - 1)) + (m - 1) * (B - 1) := by
        rw [hBsucc, Nat.mul_add]
      rw [hRHS]
      calc
        (B - 1) * (r + 1)
            = (B - 1) * (B * ((r + 1) / B) + (r + 1) % B) := by rw [hdiv_eq]
        _ = B * ((B - 1) * ((r + 1) / B)) + (B - 1) * ((r + 1) % B) := by
              rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (B - 1) B, Nat.mul_assoc]
        _ ≤ B * ((m - 1) * (B ^ t - 1)) + (B - 1) * (m - 1) :=
              Nat.add_le_add (Nat.mul_le_mul_left B hih) (Nat.mul_le_mul_left (B - 1) hmod_le)
        _ = (m - 1) * (B * (B ^ t - 1)) + (m - 1) * (B - 1) := by
              rw [← Nat.mul_assoc, Nat.mul_comm B (m - 1), Nat.mul_assoc, Nat.mul_comm (B - 1) (m - 1)]

/-- Every number `n` in `[A_t, B^t)` where `A_t = ((m - 1) * (B^t - 1)) / (B - 1) + 1`
    has `allDigitsLt B m n = false`, so `radixCount` is **EXACTLY FLAT** across `[A_t, B^t]`! -/
theorem radixCount_flat_plateau (B m : Nat) (hB : 2 ≤ B) (hm : 1 ≤ m) (hmB : m < B) (t : Nat) :
    let A := ((m - 1) * (B ^ t - 1)) / (B - 1) + 1
    A ≤ B ^ t ∧ radixCount B m hB A = radixCount B m hB (B ^ t) := by
  intro A
  have hBm1_pos : 0 < B - 1 := by omega
  have hBt_pos : 1 ≤ B ^ t := Nat.pow_pos (by omega)
  have hA_le : A ≤ B ^ t := by
    have hmul : (m - 1) * (B ^ t - 1) ≤ (B - 1) * (B ^ t - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hdiv : ((m - 1) * (B ^ t - 1)) / (B - 1) ≤ B ^ t - 1 := by
      have h1 := Nat.div_le_div_right (c := B - 1) hmul
      rw [Nat.mul_div_cancel_left _ hBm1_pos] at h1
      exact h1
    omega
  refine ⟨hA_le, ?_⟩
  have hA_pos : 1 ≤ A := Nat.succ_le_succ (Nat.zero_le _)
  -- Induction from `A` up to `B^t`: each step `n ∈ [A, B^t)` has `allDigitsLt B m n = false`!
  have hstep : ∀ k : Nat, A ≤ k → k ≤ B ^ t → radixCount B m hB A = radixCount B m hB k := by
    intro k hAk hkB
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hEq : A = k + 1
      · rw [hEq]
      · have hAk' : A ≤ k := by omega
        rw [ih hAk' (by omega)]
        unfold radixCount
        rw [List.range_succ, List.filter_append, List.length_append]
        have hfalse : allDigitsLt B m hB k = false := by
          cases hval : allDigitsLt B m hB k with
          | false => rfl
          | true =>
            exfalso
            have hbd := radix_max_bound B m hB hm t k (by omega) hval
            have hq : ((m - 1) * (B ^ t - 1)) / (B - 1) < k := by omega
            have hlt_mul : (m - 1) * (B ^ t - 1) < (B - 1) * k := by
              have hdiv := Nat.div_add_mod ((m - 1) * (B ^ t - 1)) (B - 1)
              have hmod := Nat.mod_lt ((m - 1) * (B ^ t - 1)) hBm1_pos
              have h1 : (B - 1) * (((m - 1) * (B ^ t - 1)) / (B - 1) + 1) ≤ (B - 1) * k :=
                Nat.mul_le_mul_left (B - 1) hq
              rw [Nat.mul_succ] at h1
              omega
            omega
        simp [hfalse]
  exact hstep (B ^ t) hA_le (Nat.le_refl _)

/-- For every `N ≥ 1`, `0` always passes `allDigitsLt`, so `radixCount B m hB N ≥ 1`. -/
theorem radixCount_pos (B m : Nat) (hB : 2 ≤ B) (N : Nat) (hN : 0 < N) :
    0 < radixCount B m hB N := by
  unfold radixCount
  cases N with
  | zero => omega
  | succ r =>
    have hmem : 0 ∈ (List.range (r + 1)).filter (allDigitsLt B m hB) := by
      rw [List.mem_filter]
      exact ⟨List.mem_range.mpr (Nat.succ_pos r), rfl⟩
    exact List.length_pos_of_mem hmem

/-- **Theorem 5a (General Fixed-Radix Log-Periodic Oscillation Obstruction, ALL `B ≥ 3`, `2 ≤ m < B`):**
    Let `A_t = ((m - 1) * (B^t - 1)) / (B - 1) + 1` and `B_t = B^t`.
    Across every scale `t`, `radixCount B m` has EXACT zero growth from `A_t` to `B_t`,
    while `B_t / A_t → (B - 1) / (m - 1) > 1`. Consequently, NO function `g : Nat → Nat`
    satisfying strict multiplicative growth `c_num * g A_t ≤ c_den * g B_t` (with `0 < c_den < c_num`)
    can EVER be asymptotically equivalent (`IsAsymptoticNat`) to `radixCount B m`! -/
theorem fixed_radix_no_smooth_scaling (B m : Nat) (hB : 3 ≤ B) (hm : 2 ≤ m) (hmB : m < B) :
    (∀ t : Nat, radixCount B m (by omega) (((m - 1) * (B ^ t - 1)) / (B - 1) + 1) =
                radixCount B m (by omega) (B ^ t)) ∧
    (∀ (g : Nat → Nat) (c_num c_den : Nat),
      0 < c_den → c_den < c_num →
      (∃ N0 : Nat, ∀ t : Nat, N0 ≤ B ^ t →
        c_num * g (((m - 1) * (B ^ t - 1)) / (B - 1) + 1) ≤ c_den * g (B ^ t)) →
      ¬IsAsymptoticNat (radixCount B m (by omega)) g) := by
  refine ⟨fun t => (radixCount_flat_plateau B m (by omega) (by omega) hmB t).2, ?_⟩
  intro g c_num c_den hcden hlt ⟨N0, hscale⟩ hasymp
  let e := 4 * c_num + 4
  obtain ⟨N1, hN1⟩ := hasymp e (by omega)
  let M := N0 + (B - 1) * (N1 + 2) + 4
  have hBM : M ≤ B ^ M := by
    have h1 := lt_two_pow_self M
    have h2 : 2 ^ M ≤ B ^ M := Nat.pow_le_pow_left (by omega) M
    omega
  let A := ((m - 1) * (B ^ M - 1)) / (B - 1) + 1
  let Bpow := B ^ M
  have hBm1_pos : 0 < B - 1 := by omega
  have hAN1 : N1 ≤ A := by
    have hmul_le : (B - 1) * N1 ≤ (B - 1) * (N1 + 2) := Nat.mul_le_mul_left (B - 1) (by omega)
    have hB1 : (B - 1) * N1 ≤ Bpow - 1 := by
      change (B - 1) * N1 ≤ B ^ M - 1
      omega
    have h1 : (B - 1) * N1 ≤ (m - 1) * (Bpow - 1) := by
      have hm1 : 1 ≤ m - 1 := by omega
      calc
        (B - 1) * N1 ≤ Bpow - 1 := hB1
        _ = 1 * (Bpow - 1) := (Nat.one_mul _).symm
        _ ≤ (m - 1) * (Bpow - 1) := Nat.mul_le_mul_right _ hm1
    have h2 : N1 ≤ ((m - 1) * (Bpow - 1)) / (B - 1) :=
      (Nat.le_div_iff_mul_le hBm1_pos).mpr (by rw [Nat.mul_comm]; exact h1)
    change N1 ≤ ((m - 1) * (Bpow - 1)) / (B - 1) + 1
    omega
  have hBN1 : N1 ≤ Bpow := by
    have hle := (radixCount_flat_plateau B m (by omega) (by omega) hmB M).1
    exact Nat.le_trans hAN1 hle
  have hBN0 : N0 ≤ Bpow := by
    change N0 ≤ B ^ M
    omega
  have hflat : radixCount B m (by omega) A = radixCount B m (by omega) Bpow :=
    (radixCount_flat_plateau B m (by omega) (by omega) hmB M).2
  have hA_bd := hN1 A hAN1
  have hB_bd := hN1 Bpow hBN1
  have hsc := hscale M hBN0
  let S := radixCount B m (by omega) Bpow
  have hSpos : 0 < S := radixCount_pos B m (by omega) Bpow (Nat.pow_pos (by omega))
  have h1 : e * S ≤ (e + 1) * g A := by
    change e * radixCount B m (by omega) Bpow ≤ (e + 1) * g A
    rw [← hflat]
    exact hA_bd.2
  have h2 : (e - 1) * g Bpow ≤ e * S := hB_bd.1
  have hchain : (e - 1) * c_num * (e * S) ≤ (e + 1) * c_den * (e * S) := by
    calc
      (e - 1) * c_num * (e * S)
          ≤ (e - 1) * c_num * ((e + 1) * g A) := Nat.mul_le_mul_left _ h1
      _ = (e - 1) * (e + 1) * (c_num * g A) := by grind
      _ ≤ (e - 1) * (e + 1) * (c_den * g Bpow) := Nat.mul_le_mul_left _ hsc
      _ = (e + 1) * c_den * ((e - 1) * g Bpow) := by grind
      _ ≤ (e + 1) * c_den * (e * S) := Nat.mul_le_mul_left _ h2
  have heS_pos : 0 < e * S := Nat.mul_pos (by omega) hSpos
  have hbad : (e - 1) * c_num ≤ (e + 1) * c_den := Nat.le_of_mul_le_mul_right hchain heS_pos
  have hdiff : (e + 1) * c_den < (e - 1) * c_num := by
    have hcn : c_den + 1 ≤ c_num := by omega
    have hmul1 : (e - 1) * (c_den + 1) ≤ (e - 1) * c_num := Nat.mul_le_mul_left _ hcn
    have hexp1 : (e - 1) * (c_den + 1) = (e - 1) * c_den + (e - 1) := Nat.mul_succ _ _
    have hexp2 : (e + 1) * c_den = (e - 1) * c_den + 2 * c_den := by
      have : e + 1 = (e - 1) + 2 := by omega
      rw [this, Nat.add_mul]
    omega
  omega

/-- **Theorem 5b (Cantor–Stanley 3-AP-Free Set Has No Smooth Power-Law Asymptotic):**
    Instantiation at `B = 3, m = 2` (the classical 3-AP-free base-3 `{0,1}` set),
    with ZERO extra positivity hypotheses! -/
theorem cantors_stanley_no_smooth_power_law :
    (∀ t : Nat, radixCount 3 2 (by decide) ((3 ^ t - 1) / 2 + 1) = radixCount 3 2 (by decide) (3 ^ t)) ∧
    (∀ t : Nat, 2 ≤ t → 5 * ((3 ^ t - 1) / 2 + 1) ≤ 3 * 3 ^ t) ∧
    (∀ (g : Nat → Nat) (c_num c_den : Nat),
      0 < c_den → c_den < c_num →
      (∃ N0 : Nat, ∀ t : Nat, N0 ≤ 3 ^ t →
        c_num * g ((3 ^ t - 1) / 2 + 1) ≤ c_den * g (3 ^ t)) →
      ¬IsAsymptoticNat (radixCount 3 2 (by decide)) g) := by
  have hgen := fixed_radix_no_smooth_scaling 3 2 (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · intro t
    simpa using hgen.1 t
  · intro t ht
    have h3t : 9 ≤ 3 ^ t := Nat.pow_le_pow_right (n := 3) (by decide) ht
    omega
  · intro g c_num c_den hcden hlt ⟨N0, hscale⟩
    exact hgen.2 g c_num c_den hcden hlt ⟨N0, fun t ht => by simpa using hscale t ht⟩

/-! ## Part III: Continuous-Radius Behrend Integer-Dimension Smoothing (Refuting Naive §7.3 Intuition!) -/

/-- **Theorem 6 (Sharp Behrend Integer-Dimension Rounding Excess Vanishes as `< α / d = O(√(α / L))`):**
    Consider the continuous-radius Behrend optimization objective `g(L, d) = L / d + α * d`
    with integer parameters `L ≥ α ≥ 1`, whose continuous minimum over `d ∈ ℝ₊` is `2 √(α L)`.
    At the integer dimension `d := Nat.sqrt (L / α)`:
      1. `1 ≤ d` and `α ≤ L + α * d^2`.
      2. **Exact AM-GM Lower Bound:** `4 * α * L * d^2 ≤ (L + α * d^2)^2` (i.e. `2 √(α L) ≤ g(L, d)`).
      3. **Sharp Square-Root-Free Upper Bound:**
         `(L + α * d^2 - α)^2 < 4 * α * L * d^2`,
         which divides by `d` to yield the EXACT sharp bound:
         `0 ≤ g(L, d) - 2 √(α L) < α / d = O(√(α / L)) → 0`!
    This formally refutes naive claims that rounding the Behrend dimension `d ∈ ℕ₊` alone
    creates persistent `Ω(1)` log-periodic oscillation in `g(L, d)`! -/
theorem behrend_integer_dim_rounding_vanishes (L α : Nat) (hα : 1 ≤ α) (hL : α ≤ L) :
    let d := Nat.sqrt (L / α)
    1 ≤ d ∧
    α ≤ L + α * d ^ 2 ∧
    4 * α * L * d ^ 2 ≤ (L + α * d ^ 2) ^ 2 ∧
    (L + α * d ^ 2 - α) ^ 2 < 4 * α * L * d ^ 2 := by
  intro d
  have hdiv : 1 ≤ L / α := (Nat.le_div_iff_mul_le hα).mpr (by omega)
  have hd1 : 1 ≤ d := le_sqrt_of_mul_le (by simpa using hdiv)
  have hsq_le : d * d ≤ L / α := Nat.sqrt_le (L / α)
  have hlt_succ : L / α < (d + 1) * (d + 1) := Nat.lt_succ_sqrt (L / α)
  have h1 : α * (d * d) ≤ L := by
    have hm := Nat.mul_le_mul_left α hsq_le
    have hdm := Nat.div_add_mod L α
    omega
  have h2 : L < α * ((d + 1) * (d + 1)) := by
    have hdm := Nat.div_add_mod L α
    have hmod := Nat.mod_lt L hα
    have hle1 : L / α + 1 ≤ (d + 1) * (d + 1) := by omega
    have hm := Nat.mul_le_mul_left α hle1
    rw [Nat.mul_succ] at hm
    omega
  -- Let `u := L - α * d^2`, so `L = α * d^2 + u` and `u < 2 * α * d + α`!
  let u := L - α * (d * d)
  have hL_eq : L = α * (d * d) + u := by omega
  have hu_lt : u < 2 * α * d + α := by
    have hexp : α * ((d + 1) * (d + 1)) = α * (d * d) + 2 * α * d + α := by grind
    omega
  have hd2 : d ^ 2 = d * d := by rw [Nat.pow_succ, Nat.pow_one]
  refine ⟨hd1, by omega, ?_, ?_⟩
  · -- AM-GM: `(L + α * d^2)^2 = 4 * α * L * d^2 + u^2 ≥ 4 * α * L * d^2`!
    rw [hd2, hL_eq]
    have hident : (α * (d * d) + u + α * (d * d)) ^ 2 =
        4 * α * (α * (d * d) + u) * (d * d) + u ^ 2 := by
      simp only [Nat.pow_succ]; grind
    rw [hident]
    exact Nat.le_add_right _ _
  · -- Sharp upper bound via exact algebraic identity:
    --   `(L + α * d^2 - α)^2 + (2 * α * d)^2 = 4 * α * L * d^2 + |u - α|^2`!
    -- Split on `u ≥ α` vs `u < α` in pure `Nat`:
    rw [hd2]
    have h2ad2 : 2 * α * (d * d) = α * (d * d) + α * (d * d) := by grind
    by_cases huα : α ≤ u
    · let w := u - α
      have hu_eq : u = w + α := by omega
      have hw_lt : w < 2 * α * d := by omega
      have hsq_lt : w * w < (2 * α * d) * (2 * α * d) := Nat.mul_lt_mul_of_lt_of_lt hw_lt hw_lt
      have hident : (L + α * (d * d) - α) ^ 2 + (2 * α * d) * (2 * α * d) =
          4 * α * L * (d * d) + w * w := by
        have hsub : L + α * (d * d) - α = 2 * α * (d * d) + w := by omega
        rw [hsub, hL_eq, hu_eq]
        simp only [Nat.pow_succ]; grind
      omega
    · let w := α - u
      have hu_eq : u + w = α := by omega
      have hw_lt : w < 2 * α * d := by
        have : α < 2 * α * d := by
          have h2d : 2 ≤ 2 * d := by omega
          have hm : α * 2 ≤ α * (2 * d) := Nat.mul_le_mul_left α h2d
          have hcomm : 2 * α * d = α * (2 * d) := by grind
          omega
        omega
      have hsq_lt : w * w < (2 * α * d) * (2 * α * d) := Nat.mul_lt_mul_of_lt_of_lt hw_lt hw_lt
      have hident : (L + α * (d * d) - α) ^ 2 + (2 * α * d) * (2 * α * d) =
          4 * α * L * (d * d) + w * w := by
        have hsub : L + α * (d * d) - α + w = 2 * α * (d * d) := by omega
        let A := L + α * (d * d) - α
        have hAw : A + w = 2 * α * (d * d) := hsub
        have hL2 : L + w = α * (d * d) + α := by omega
        have h1' : (A + w) * (A + w) = (2 * α * (d * d)) * (2 * α * (d * d)) := by rw [hAw]
        have h2' : 4 * α * (L + w) * (d * d) = 4 * α * (α * (d * d) + α) * (d * d) := by rw [hL2]
        have h3' : A * A + 2 * A * w + w * w = (A + w) * (A + w) := by grind
        have h4' : 4 * α * L * (d * d) + 4 * α * w * (d * d) = 4 * α * (L + w) * (d * d) := by grind
        have h5' : 2 * A * w + 2 * w * w = 4 * α * w * (d * d) := by
          have hmul : 2 * (A + w) * w = 2 * (2 * α * (d * d)) * w := by rw [hAw]
          grind
        change A ^ 2 + (2 * α * d) * (2 * α * d) = 4 * α * L * (d * d) + w * w
        rw [Nat.pow_succ, Nat.pow_one]
        grind
      omega

end Erdos142Spec
