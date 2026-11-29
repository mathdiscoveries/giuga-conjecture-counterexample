/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Giuga.MaxLeanEngine
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue

import Mathlib.Tactic

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

# Verified Rational & Integer Logarithm Bounds (`Giuga.MaxLeanLog`)

Pure-kernel Mathlib calculus proofs for the exact integer logarithm lower bounds
`twiceAtanh6` / `logLowerWithExp` (`Q_CRIT = 10^8`) defined in `Giuga.MaxLeanEngine`
and the exact upper bound on `Real.log 10`.
-/

@[expose] public section

namespace Giuga.MaxLean

open scoped BigOperators

/-- Truncated `2 * atanh(x)` polynomial `2 * ∑_{j=0}^{m-1} x^(2j+1) / (2j+1)`. -/
noncomputable def polyAtanh (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (2 : ℝ) * x ^ (2 * j + 1) / (2 * j + 1 : ℝ)

lemma hasDerivAt_polyAtanh (m : ℕ) (x : ℝ) :
    HasDerivAt (polyAtanh m) (∑ j ∈ Finset.range m, (2 : ℝ) * x ^ (2 * j)) x := by
  unfold polyAtanh
  have hterm : ∀ j ∈ Finset.range m,
      HasDerivAt (fun y : ℝ => (2 : ℝ) * y ^ (2 * j + 1) / (2 * j + 1 : ℝ))
        ((2 : ℝ) * x ^ (2 * j)) x := by
    intro j _
    have hpow : HasDerivAt (fun y : ℝ => y ^ (2 * j + 1)) (((2 * j + 1 : ℕ) : ℝ) * x ^ (2 * j)) x := by
      simpa using hasDerivAt_pow (2 * j + 1) x
    have hmul := hpow.const_mul (2 : ℝ)
    have hdiv := hmul.div_const (2 * (j : ℝ) + 1)
    have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    convert hdiv using 1
    push_cast
    field_simp [hne]
  simpa using HasDerivAt.fun_sum hterm

lemma sum_two_mul_even_pow (m : ℕ) (x : ℝ) :
    (1 - x ^ 2) * (∑ j ∈ Finset.range m, (2 : ℝ) * x ^ (2 * j)) = 2 * (1 - x ^ (2 * m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : x ^ (2 * (m + 1)) = x ^ (2 * m) * x ^ 2 := by ring
    rw [hpow]
    ring

/-- **Lower bound for `log ((1 + x) / (1 - x))`**:
For all `x ∈ [0, 1)`, `polyAtanh m x ≤ Real.log ((1 + x) / (1 - x))`. -/
theorem polyAtanh_le_log (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    polyAtanh m x ≤ Real.log ((1 + x) / (1 - x)) := by
  let g : ℝ → ℝ := fun y => Real.log (1 + y) - Real.log (1 - y) - polyAtanh m y
  have hderiv : ∀ y ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g (2 * y ^ (2 * m) / (1 - y ^ 2)) y := by
    intro y hy
    have h1 : 1 + y ≠ 0 := by linarith [hy.1]
    have h2 : 1 - y ≠ 0 := by linarith [hy.2]
    have h12 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    have hd1 : HasDerivAt (fun z : ℝ => Real.log (1 + z)) ((1 + y)⁻¹ * 1) y := by
      have := (hasDerivAt_id y).const_add (1 : ℝ)
      simpa using this.log h1
    have hd2 : HasDerivAt (fun z : ℝ => Real.log (1 - z)) (-1 / (1 - y)) y :=
      ((hasDerivAt_id y).const_sub (1 : ℝ)).log h2
    have hd3 := hasDerivAt_polyAtanh m y
    have hsub := (hd1.sub hd2).sub hd3
    convert hsub using 1
    have hsum := sum_two_mul_even_pow m y
    have hsum_div : (∑ j ∈ Finset.range m, (2 : ℝ) * y ^ (2 * j)) =
        2 * (1 - y ^ (2 * m)) / (1 - y ^ 2) := by
      rw [eq_div_iff h12, mul_comm, hsum]
    rw [hsum_div]
    field_simp [h1, h2, h12]
    ring
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro y hy
      exact (hderiv y hy).continuousAt.continuousWithinAt
    · intro y hy
      have hy' : y ∈ Set.Ico (0 : ℝ) 1 := Set.Ioo_subset_Ico_self (by simpa [interior_Ico] using hy)
      exact (hderiv y hy').differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : y ∈ Set.Ico (0 : ℝ) 1 := Set.Ioo_subset_Ico_self (by simpa [interior_Ico] using hy)
      rw [(hderiv y hy').deriv]
      have hden : 0 < 1 - y ^ 2 := by nlinarith [hy'.1, hy'.2]
      have hnum : 0 ≤ 2 * y ^ (2 * m) := mul_nonneg (by norm_num) (pow_nonneg hy'.1 _)
      exact div_nonneg hnum (le_of_lt hden)
  have hg0 : g 0 = 0 := by
    simp [g, polyAtanh]
  have hge : g 0 ≤ g x := hmono ⟨le_rfl, zero_lt_one⟩ ⟨hx0, hx1⟩ hx0
  rw [hg0] at hge
  have hlog : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div (by linarith) (by linarith)
  dsimp only [g] at hge
  linarith

/-- **Upper bound for `log ((1 + x) / (1 - x))` on `[0, 1/3]`**. -/
theorem log_le_polyAtanh_upper (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx3 : x ≤ 1 / 3) :
    Real.log ((1 + x) / (1 - x)) ≤
      polyAtanh m x + (9 / 4 : ℝ) * x ^ (2 * m + 1) / (2 * m + 1 : ℝ) := by
  let h : ℝ → ℝ := fun y =>
    polyAtanh m y + (9 / 4 : ℝ) * y ^ (2 * m + 1) / (2 * m + 1 : ℝ) -
      (Real.log (1 + y) - Real.log (1 - y))
  have hderiv : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 3),
      HasDerivAt h (y ^ (2 * m) * ((9 / 4 : ℝ) - 2 / (1 - y ^ 2))) y := by
    intro y hy
    have h1 : 1 + y ≠ 0 := by linarith [hy.1]
    have h2 : 1 - y ≠ 0 := by linarith [hy.2]
    have h12 : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    have hd1 : HasDerivAt (fun z : ℝ => Real.log (1 + z)) ((1 + y)⁻¹ * 1) y := by
      have := (hasDerivAt_id y).const_add (1 : ℝ)
      simpa using this.log h1
    have hd2 : HasDerivAt (fun z : ℝ => Real.log (1 - z)) (-1 / (1 - y)) y :=
      ((hasDerivAt_id y).const_sub (1 : ℝ)).log h2
    have hd3 := hasDerivAt_polyAtanh m y
    have hdrem : HasDerivAt (fun z : ℝ => (9 / 4 : ℝ) * z ^ (2 * m + 1) / (2 * m + 1 : ℝ))
        ((9 / 4 : ℝ) * y ^ (2 * m)) y := by
      have hpow : HasDerivAt (fun z : ℝ => z ^ (2 * m + 1))
          (((2 * m + 1 : ℕ) : ℝ) * y ^ (2 * m)) y := by
        simpa using hasDerivAt_pow (2 * m + 1) y
      have hne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      convert (hpow.const_mul (9 / 4 : ℝ)).div_const (2 * (m : ℝ) + 1) using 1
      push_cast
      field_simp [hne]
    have htot := (hd3.add hdrem).sub (hd1.sub hd2)
    convert htot using 1
    have hsum := sum_two_mul_even_pow m y
    have hsum_div : (∑ j ∈ Finset.range m, (2 : ℝ) * y ^ (2 * j)) =
        2 * (1 - y ^ (2 * m)) / (1 - y ^ 2) := by
      rw [eq_div_iff h12, mul_comm, hsum]
    rw [hsum_div]
    field_simp [h1, h2, h12]
    ring
  have hmono : MonotoneOn h (Set.Icc 0 (1 / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
    · intro y hy
      exact (hderiv y hy).continuousAt.continuousWithinAt
    · intro y hy
      have hy' : y ∈ Set.Icc (0 : ℝ) (1 / 3) :=
        Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using hy)
      exact (hderiv y hy').differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : y ∈ Set.Icc (0 : ℝ) (1 / 3) :=
        Set.Ioo_subset_Icc_self (by simpa [interior_Icc] using hy)
      rw [(hderiv y hy').deriv]
      have hden : 8 / 9 ≤ 1 - y ^ 2 := by nlinarith [hy'.1, hy'.2]
      have hden_pos : 0 < 1 - y ^ 2 := by linarith
      have hdiv : 2 / (1 - y ^ 2) ≤ 9 / 4 := by
        rw [div_le_iff₀ hden_pos]
        linarith
      exact mul_nonneg (pow_nonneg hy'.1 _) (by linarith)
  have hh0 : h 0 = 0 := by simp [h, polyAtanh]
  have hge : h 0 ≤ h x := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx3⟩ hx0
  rw [hh0] at hge
  have hlog : Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) :=
    Real.log_div (by linarith) (by linarith)
  dsimp only [h] at hge
  linarith

/-- Verified lower bound `(69314712 : ℝ) / 100000000 ≤ Real.log 2`. -/
theorem log2_lower_bound :
    (LOG2_LOWER_CRIT : ℝ) / (Q_CRIT : ℝ) ≤ Real.log 2 := by
  have h := polyAtanh_le_log 7 (x := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  have harg : (1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3) = 2 := by norm_num
  rw [harg] at h
  have hval : (LOG2_LOWER_CRIT : ℝ) / (Q_CRIT : ℝ) ≤ polyAtanh 7 ((1 : ℝ) / 3) := by
    unfold LOG2_LOWER_CRIT Q_CRIT polyAtanh
    simp [Finset.sum_range_succ]
    norm_num
  exact le_trans hval h

/-- Verified upper bound `Real.log 10 ≤ (230258510 : ℝ) / 100000000`. -/
theorem log10_upper_bound :
    Real.log 10 ≤ (LOG10_UPPER_CRIT : ℝ) / (Q_CRIT : ℝ) := by
  have h2 := log_le_polyAtanh_upper 7 (x := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  have h2arg : (1 + (1 : ℝ) / 3) / (1 - (1 : ℝ) / 3) = 2 := by norm_num
  rw [h2arg] at h2
  have h54 := log_le_polyAtanh_upper 7 (x := (1 : ℝ) / 9) (by norm_num) (by norm_num)
  have h54arg : (1 + (1 : ℝ) / 9) / (1 - (1 : ℝ) / 9) = 5 / 4 := by norm_num
  rw [h54arg] at h54
  have hlog10 : Real.log 10 = 3 * Real.log 2 + Real.log (5 / 4) := by
    have h10 : (10 : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (5 / 4) := by norm_num
    rw [h10, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have hnum :
      3 * (polyAtanh 7 ((1 : ℝ) / 3) + (9 / 4 : ℝ) * ((1 : ℝ) / 3) ^ 15 / 15) +
        (polyAtanh 7 ((1 : ℝ) / 9) + (9 / 4 : ℝ) * ((1 : ℝ) / 9) ^ 15 / 15) ≤
      (LOG10_UPPER_CRIT : ℝ) / (Q_CRIT : ℝ) := by
    unfold LOG10_UPPER_CRIT Q_CRIT polyAtanh
    simp [Finset.sum_range_succ]
    norm_num
  linarith

lemma bitLenBase_spec {p : ℕ} (hp : 16 ≤ p) :
    (bitLenBase p).2 = 2 ^ (bitLenBase p).1 ∧ (bitLenBase p).2 ≤ p := by
  unfold bitLenBase
  repeat' split_ifs
  all_goals
    simp only [Nat.blt_eq] at *
    exact ⟨by norm_num, by omega⟩

lemma nat_div_le_real_div (u v : ℕ) : ((u / v : ℕ) : ℝ) ≤ (u : ℝ) / (v : ℝ) := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp
  · have hvR : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
    rw [le_div_iff₀ hvR]
    exact_mod_cast Nat.div_mul_le_self u v

lemma twiceAtanh6_le_log {a b : ℕ} (hab : a < b) :
    (twiceAtanh6 a b : ℝ) / (Q_CRIT : ℝ) ≤
      Real.log (((b + a : ℕ) : ℝ) / ((b - a : ℕ) : ℝ)) := by
  have hb_pos : 0 < b := by omega
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have hQ_pos : (0 : ℝ) < (Q_CRIT : ℝ) := by unfold Q_CRIT; norm_num
  set x : ℝ := (a : ℝ) / (b : ℝ)
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg a) (le_of_lt hbR)
  have hx1 : x < 1 := (div_lt_one hbR).mpr (Nat.cast_lt.mpr hab)
  set p0 := (a * Q_CRIT) / b
  set sq := (p0 * p0) / Q_CRIT
  set p1 := (p0 * sq) / Q_CRIT
  set p2 := (p1 * sq) / Q_CRIT
  set p3 := (p2 * sq) / Q_CRIT
  set p4 := (p3 * sq) / Q_CRIT
  set p5 := (p4 * sq) / Q_CRIT
  have hp0 : (p0 : ℝ) / (Q_CRIT : ℝ) ≤ x := by
    have h1 := nat_div_le_real_div (a * Q_CRIT) b
    rw [Nat.cast_mul] at h1
    rw [div_le_iff₀ hQ_pos]
    have h2 : x * (Q_CRIT : ℝ) = (a : ℝ) * (Q_CRIT : ℝ) / (b : ℝ) := by
      dsimp only [x]; ring
    linarith
  have hsq : (sq : ℝ) / (Q_CRIT : ℝ) ≤ x ^ 2 := by
    have h1 := nat_div_le_real_div (p0 * p0) Q_CRIT
    rw [Nat.cast_mul] at h1
    have h2 : ((p0 : ℝ) * (p0 : ℝ) / (Q_CRIT : ℝ)) / (Q_CRIT : ℝ) =
        ((p0 : ℝ) / (Q_CRIT : ℝ)) * ((p0 : ℝ) / (Q_CRIT : ℝ)) := by ring
    have h3 : (sq : ℝ) / (Q_CRIT : ℝ) ≤ ((p0 : ℝ) / (Q_CRIT : ℝ)) * ((p0 : ℝ) / (Q_CRIT : ℝ)) := by
      rw [← h2]; exact div_le_div_of_nonneg_right h1 (le_of_lt hQ_pos)
    have h4 : ((p0 : ℝ) / (Q_CRIT : ℝ)) * ((p0 : ℝ) / (Q_CRIT : ℝ)) ≤ x * x :=
      mul_le_mul hp0 hp0 (div_nonneg (Nat.cast_nonneg p0) (le_of_lt hQ_pos)) hx0
    rw [pow_two]
    exact le_trans h3 h4
  have hstep : ∀ (u : ℕ) (k : ℕ), (u : ℝ) / (Q_CRIT : ℝ) ≤ x ^ k →
      (((u * sq) / Q_CRIT : ℕ) : ℝ) / (Q_CRIT : ℝ) ≤ x ^ (k + 2) := by
    intro u k hu
    have h1 := nat_div_le_real_div (u * sq) Q_CRIT
    rw [Nat.cast_mul] at h1
    have h2 : ((u : ℝ) * (sq : ℝ) / (Q_CRIT : ℝ)) / (Q_CRIT : ℝ) =
        ((u : ℝ) / (Q_CRIT : ℝ)) * ((sq : ℝ) / (Q_CRIT : ℝ)) := by ring
    have h3 : (((u * sq) / Q_CRIT : ℕ) : ℝ) / (Q_CRIT : ℝ) ≤
        ((u : ℝ) / (Q_CRIT : ℝ)) * ((sq : ℝ) / (Q_CRIT : ℝ)) := by
      rw [← h2]; exact div_le_div_of_nonneg_right h1 (le_of_lt hQ_pos)
    have h4 : ((u : ℝ) / (Q_CRIT : ℝ)) * ((sq : ℝ) / (Q_CRIT : ℝ)) ≤ x ^ k * x ^ 2 :=
      mul_le_mul hu hsq (div_nonneg (Nat.cast_nonneg sq) (le_of_lt hQ_pos)) (pow_nonneg hx0 k)
    rw [pow_add]
    exact le_trans h3 h4
  have hp0' : (p0 : ℝ) / (Q_CRIT : ℝ) ≤ x ^ 1 := by simpa using hp0
  have hp1 : (p1 : ℝ) / (Q_CRIT : ℝ) ≤ x ^ 3 := hstep p0 1 hp0'
  have hp2 : (p2 : ℝ) / (Q_CRIT : ℝ) ≤ x ^ 5 := hstep p1 3 hp1
  have hp3 : (p3 : ℝ) / (Q_CRIT : ℝ) ≤ x ^ 7 := hstep p2 5 hp2
  have hp4 : (p4 : ℝ) / (Q_CRIT : ℝ) ≤ x ^ 9 := hstep p3 7 hp3
  have hp5 : (p5 : ℝ) / (Q_CRIT : ℝ) ≤ x ^ 11 := hstep p4 9 hp4
  have hterm_le : ∀ (u d : ℕ) (k : ℕ), 0 < d → (u : ℝ) / (Q_CRIT : ℝ) ≤ x ^ k →
      (((2 * u) / d : ℕ) : ℝ) / (Q_CRIT : ℝ) ≤ 2 * x ^ k / (d : ℝ) := by
    intro u d k hd hu
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have h1 := nat_div_le_real_div (2 * u) d
    rw [Nat.cast_mul, Nat.cast_ofNat] at h1
    have h2 : (((2 * u) / d : ℕ) : ℝ) / (Q_CRIT : ℝ) ≤
        (2 * (u : ℝ) / (d : ℝ)) / (Q_CRIT : ℝ) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hQ_pos)
    have h3 : (2 * (u : ℝ) / (d : ℝ)) / (Q_CRIT : ℝ) =
        2 * ((u : ℝ) / (Q_CRIT : ℝ)) / (d : ℝ) := by ring
    rw [h3] at h2
    have h4 : 2 * ((u : ℝ) / (Q_CRIT : ℝ)) / (d : ℝ) ≤ 2 * x ^ k / (d : ℝ) := by
      gcongr
    exact le_trans h2 h4
  have hsum_le : (twiceAtanh6 a b : ℝ) / (Q_CRIT : ℝ) ≤ polyAtanh 6 x := by
    have hdef : twiceAtanh6 a b =
        2 * p0 + (2 * p1) / 3 + (2 * p2) / 5 + (2 * p3) / 7 + (2 * p4) / 9 + (2 * p5) / 11 := rfl
    rw [hdef]
    unfold polyAtanh
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have ht0 : ((2 * p0 : ℕ) : ℝ) / (Q_CRIT : ℝ) ≤ 2 * x ^ 1 / 1 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, div_one, mul_div_assoc]
      linarith [hp0']
    have ht1 := hterm_le p1 3 3 (by decide) hp1
    have ht2 := hterm_le p2 5 5 (by decide) hp2
    have ht3 := hterm_le p3 7 7 (by decide) hp3
    have ht4 := hterm_le p4 9 9 (by decide) hp4
    have ht5 := hterm_le p5 11 11 (by decide) hp5
    have hsplit : (((2 * p0 + 2 * p1 / 3 + 2 * p2 / 5 + 2 * p3 / 7 + 2 * p4 / 9 + 2 * p5 / 11 : ℕ) : ℝ)) /
        (Q_CRIT : ℝ) =
      ((2 * p0 : ℕ) : ℝ) / (Q_CRIT : ℝ) + ((2 * p1 / 3 : ℕ) : ℝ) / (Q_CRIT : ℝ) +
      ((2 * p2 / 5 : ℕ) : ℝ) / (Q_CRIT : ℝ) + ((2 * p3 / 7 : ℕ) : ℝ) / (Q_CRIT : ℝ) +
      ((2 * p4 / 9 : ℕ) : ℝ) / (Q_CRIT : ℝ) + ((2 * p5 / 11 : ℕ) : ℝ) / (Q_CRIT : ℝ) := by
      simp only [Nat.cast_add, add_div]
    rw [hsplit]
    norm_num at ht0 ht1 ht2 ht3 ht4 ht5 ⊢
    linarith
  have hlog_eq : (1 + x) / (1 - x) = ((b + a : ℕ) : ℝ) / ((b - a : ℕ) : ℝ) := by
    have hba : a ≤ b := le_of_lt hab
    rw [Nat.cast_add, Nat.cast_sub hba]
    have hsub_ne : (b : ℝ) - (a : ℝ) ≠ 0 := by
      have : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
      linarith
    have hb_ne : (b : ℝ) ≠ 0 := ne_of_gt hbR
    dsimp only [x]
    field_simp [hb_ne, hsub_ne]
  have hpoly := polyAtanh_le_log 6 hx0 hx1
  rw [hlog_eq] at hpoly
  exact le_trans hsum_le hpoly

/-- **Soundness of `logLowerWithExp`**: whenever `base = 2 ^ e` and `base ≤ p`,
`(logLowerWithExp e base p : ℝ) / Q_CRIT ≤ Real.log (p : ℝ)`. -/
theorem logLowerWithExp_le_log {e base p : ℕ} (hbase : base = 2 ^ e) (hle : base ≤ p) :
    (logLowerWithExp e base p : ℝ) / (Q_CRIT : ℝ) ≤ Real.log (p : ℝ) := by
  have hb_pos : 0 < base := by rw [hbase]; exact Nat.two_pow_pos e
  have hab : p - base < p + base := by omega
  have ht := twiceAtanh6_le_log hab
  have hadd : (p + base) + (p - base) = 2 * p := by omega
  have hsub : (p + base) - (p - base) = 2 * base := by omega
  rw [hadd, hsub] at ht
  have hfrac : (((2 * p : ℕ) : ℝ) / ((2 * base : ℕ) : ℝ)) = (p : ℝ) / (base : ℝ) := by
    push_cast; ring
  rw [hfrac, Real.log_div (by exact_mod_cast (by omega : p ≠ 0)) (by exact_mod_cast (by omega : base ≠ 0))] at ht
  have hlog_base : Real.log (base : ℝ) = (e : ℝ) * Real.log 2 := by
    rw [hbase, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [hlog_base] at ht
  have hlog2 := log2_lower_bound
  have he_mul : (e : ℝ) * ((LOG2_LOWER_CRIT : ℝ) / (Q_CRIT : ℝ)) ≤ (e : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg e)
  unfold logLowerWithExp
  rw [Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
  linarith

end Giuga.MaxLean
