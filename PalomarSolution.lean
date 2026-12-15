module

public import Erdos142Spec

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`PalomarSolution.lean` — Verified zero-`sorry` proofs discharging every zero-import
target signature in `PalomarChallenge.lean` via `Erdos142Spec`.
-/

set_option autoImplicit false

@[expose] public section

namespace PalomarChallenge

structure Q where
  num : Int
  den : Nat
  hden : 0 < den
  deriving DecidableEq

def IsAsymptoticNat (f g : Nat → Nat) : Prop :=
  ∀ epsDen : Nat, 0 < epsDen → ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N →
    (epsDen - 1) * g N ≤ epsDen * f N ∧ epsDen * f N ≤ (epsDen + 1) * g N

def NaiveErdos142Spec (r : Nat → Nat) : Prop :=
  ∃ f : Nat → Nat, IsAsymptoticNat r f

def bitLenAux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | fuel + 1, n + 1 => 1 + bitLenAux fuel ((n + 1) / 2)

def bitLen (n : Nat) : Nat := bitLenAux n n

inductive ExpLogExpr where
  | varN : ExpLogExpr
  | constQ : Q → ExpLogExpr
  | add : ExpLogExpr → ExpLogExpr → ExpLogExpr
  | sub : ExpLogExpr → ExpLogExpr → ExpLogExpr
  | mul : ExpLogExpr → ExpLogExpr → ExpLogExpr
  | div : ExpLogExpr → ExpLogExpr → ExpLogExpr
  | exp : ExpLogExpr → ExpLogExpr
  | log : ExpLogExpr → ExpLogExpr
  | rpow : ExpLogExpr → Q → ExpLogExpr
  deriving DecidableEq

def ExpLogExpr.astSize : ExpLogExpr → Nat
  | .varN => 1
  | .constQ _ => 1
  | .add a b => 1 + a.astSize + b.astSize
  | .sub a b => 1 + a.astSize + b.astSize
  | .mul a b => 1 + a.astSize + b.astSize
  | .div a b => 1 + a.astSize + b.astSize
  | .exp a => 1 + a.astSize
  | .log a => 1 + a.astSize
  | .rpow a _ => 1 + a.astSize

def ExpLogExpr.evalCostBound (e : ExpLogExpr) (N : Nat) : Nat :=
  e.astSize * (bitLen N + 2) ^ 3

def chasmF (C k : Nat) : Nat := 2 ^ (k * k - C * k)
def chasmG (C k : Nat) : Nat := 2 ^ (k * k - C * k - Nat.sqrt k)

def allDigitsLtAux (B m : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => true
  | fuel + 1, n + 1 => decide ((n + 1) % B < m) && allDigitsLtAux B m fuel ((n + 1) / B)

def allDigitsLt (B m : Nat) (_hB : 2 ≤ B) (n : Nat) : Bool :=
  allDigitsLtAux B m n n

def radixCount (B m : Nat) (hB : 2 ≤ B) (N : Nat) : Nat :=
  ((List.range N).filter (allDigitsLt B m hB)).length

private theorem bitLenAux_eq : ∀ f n : Nat, bitLenAux f n = Erdos142Spec.bitLenAux f n := by
  intro f
  induction f with
  | zero => intro _; rfl
  | succ f ih =>
    intro n
    cases n with
    | zero => rfl
    | succ m => simp only [bitLenAux, Erdos142Spec.bitLenAux, ih]

private theorem bitLen_eq (n : Nat) : bitLen n = Erdos142Spec.bitLen n :=
  bitLenAux_eq n n

private theorem allDigitsLtAux_eq (B m : Nat) :
    ∀ f n : Nat, allDigitsLtAux B m f n = Erdos142Spec.allDigitsLtAux B m f n := by
  intro f
  induction f with
  | zero => intro _; rfl
  | succ f ih =>
    intro n
    cases n with
    | zero => rfl
    | succ r => simp only [allDigitsLtAux, Erdos142Spec.allDigitsLtAux, ih]

private theorem radixCount_eq (B m : Nat) (hB : 2 ≤ B) :
    radixCount B m hB = Erdos142Spec.radixCount B m hB := by
  funext N
  unfold radixCount Erdos142Spec.radixCount
  congr 1
  have hfn : allDigitsLt B m hB = Erdos142Spec.allDigitsLt B m hB := by
    funext x; exact allDigitsLtAux_eq B m x x
  rw [hfn]

theorem target_naive_spec_trivially_inhabited (r : Nat → Nat) :
    NaiveErdos142Spec r :=
  Erdos142Spec.naive_spec_trivially_inhabited r

theorem target_expLogExpr_strictly_below_exhaustive (e : ExpLogExpr) :
    ∃ N0 : Nat, ∀ N : Nat, N0 ≤ N → e.evalCostBound N < 2 ^ N := by
  obtain ⟨N0, hN0⟩ := Erdos142Spec.polylog_lt_two_pow e.astSize 3
  refine ⟨N0, fun N hN => ?_⟩
  unfold ExpLogExpr.evalCostBound
  rw [bitLen_eq]
  exact hN0 N hN

theorem target_exponent_chasm_unbounded_ratio (C : Nat) (hC : 1 ≤ C) :
    (∀ M : Nat, ∃ K0 : Nat, ∀ k : Nat, K0 ≤ k → M * Nat.sqrt k ≤ C * k) ∧
    (∀ B : Nat, ∃ K1 : Nat, ∀ k : Nat, K1 ≤ k → B * chasmG C k < chasmF C k) :=
  Erdos142Spec.exponent_chasm_unbounded_ratio C hC

theorem target_fixed_radix_no_smooth_scaling (B m : Nat) (hB : 3 ≤ B) (hm : 2 ≤ m) (hmB : m < B) :
    (∀ t : Nat, radixCount B m (Nat.le_of_succ_le hB) (((m - 1) * (B ^ t - 1)) / (B - 1) + 1) =
                radixCount B m (Nat.le_of_succ_le hB) (B ^ t)) ∧
    (∀ (g : Nat → Nat) (c_num c_den : Nat),
      0 < c_den → c_den < c_num →
      (∃ N0 : Nat, ∀ t : Nat, N0 ≤ B ^ t →
        c_num * g (((m - 1) * (B ^ t - 1)) / (B - 1) + 1) ≤ c_den * g (B ^ t)) →
      ¬IsAsymptoticNat (radixCount B m (Nat.le_of_succ_le hB)) g) := by
  rw [radixCount_eq B m (Nat.le_of_succ_le hB)]
  exact Erdos142Spec.fixed_radix_no_smooth_scaling B m hB hm hmB

theorem target_behrend_integer_dim_rounding_vanishes (L α : Nat) (hα : 1 ≤ α) (hL : α ≤ L) :
    let d := Nat.sqrt (L / α)
    1 ≤ d ∧
    α ≤ L + α * d ^ 2 ∧
    4 * α * L * d ^ 2 ≤ (L + α * d ^ 2) ^ 2 ∧
    (L + α * d ^ 2 - α) ^ 2 < 4 * α * L * d ^ 2 :=
  Erdos142Spec.behrend_integer_dim_rounding_vanishes L α hα hL

end PalomarChallenge
