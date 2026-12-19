/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Giuga.Defs
public import Giuga.LemmaW
public import Giuga.CeilingAndRules
public import Giuga.UnconditionalAndDigits
public import Giuga.Witness8135
public import Giuga.MaxLeanSoundness
public import Giuga.MaxLeanCertL1
public import Giuga.MaxLeanCertL2
public import Giuga.MaxLeanCertL3
public import Giuga.MaxLeanCertL4
public import Giuga.MaxLeanCertL5
public import Giuga.MaxLeanWitness321169

import Mathlib.Tactic

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

# Unconditional Pure-Kernel Five-Leaf Proofs (`Giuga.MaxLean`)

Discharges ALL remaining external certificate hypotheses (`hN1`, `hTailK`, `hCert`)
completely inside the pure Lean 4 kernel (`0 sorry`, `0 native_decide`, standard 3 axioms
`propext`, `Classical.choice`, `Quot.sound` ONLY). In `Solution.lean`, this module supplies the
proofs for 8 of the 28 compared declarations in `Challenge.lean`, `formalization.yaml`, and
`Giuga/fidelity.json` — specifically the 3 headline comparisons (`giuga_8138_primes`,
`giuga_gt_10_pow_40747`, `thm_normal_min_unconditional`) and 5 supporting comparisons
(`normal_odd_prime_card_ge_8135`, `normal_odd_prime_prod_gt_10_pow_40732`,
`normal_odd_prime_mod4_prod_gt_10_pow_40747`, `giuga_gt_10_pow_36083_unconditional`,
`normal_odd_prime_min_eq_8135_unconditional`); the other 20 supporting comparisons are discharged
directly by the base `Giuga` library modules (which do not import `Giuga.MaxLean`):

1. **Unconditional Normal-Set Cardinality Floor (`normal_odd_prime_card_ge_8135`)**:
   `∀ P, IsNormalOddPrimeSet P → (1 : ℝ) < ∑ p ∈ P, 1 / p → 8135 ≤ P.card` (discharges `hN1`!).
2. **Unconditional Theorem 2 (`giuga_8138_primes`)**:
   Every Giuga counterexample has at least `8,138` distinct prime divisors (`thm:main-count`).
3. **Unconditional Theorem 3 (`giuga_gt_10_pow_40747`)**:
   Every Giuga counterexample satisfies `10 ^ 40747 < n` (`≥ 40,748` decimal digits, `thm:main-digits`).
4. **Unconditional Theorem 4 (`thm_normal_min_unconditional`)**:
   Exact normal-set minima `8,135` prime divisors and `40,733` decimal digits (attained by
   `greedySet8135`), and exact seven-rule value-one local class minimum `8,138` prime divisors
   with minimum digit count in `[40,748, 40,750]` (upper bound `40,750` digits attained by
   `smallerCeilingWitness8138` = `W_321169`, `thm:normal-min`).
5. **Unconditional Instantiations of Existing Conditional Theorems**:
   `lemma_C_91476_unconditional`, `giuga_gt_10_pow_36083_unconditional`,
   `lemma_C_prod_gt_10_pow_446177_unconditional`, `normal_odd_prime_min_eq_8135_unconditional`.
-/

@[expose] public section

namespace Giuga.MaxLean

open scoped BigOperators
open Giuga

/-! ### Part 1: Prime-Exchange Bound `|P| ≥ 9,086 → 10 ^ 40747 < ∏ p ∈ P, p` -/

/-- Pure-kernel GMP verification that the 8,134 odd primes `< 83,341` times `83,341 ^ 952`
strictly exceed `10 ^ 40747` (zero `native_decide`). -/
lemma prodSurvivor83341_952_gt_10_pow_40747 :
    decide ((10 ^ 200) ^ 203 * (10 ^ 147) <
      prodMaskPow2 16 0 survivorMask * ((83341 ^ 100) ^ 9 * (83341 ^ 52))) = true := rfl

/-- Any finite set `P` of at least `9,086` odd primes has product strictly exceeding `10 ^ 40747`. -/
theorem prod_gt_10_pow_40747_of_card_ge_9086 {P : Finset ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ Odd p) (hcard : 9086 ≤ P.card) :
    10 ^ 40747 < ∏ p ∈ P, p := by
  set Q := maskOddSet (2 ^ 16) 0 survivorMask
  have hQ_card : Q.card ≤ 8134 := by
    have hcard_eq : Q.card =
        ((Finset.range 65536).filter (fun i => survivorMask.testBit i = true)).card := by
      have : 2 ^ 16 = 65536 := by norm_num
      rw [← this]; exact Finset.card_map _
    have hpop := card_filter_testBit_le_swarPopcountUp survivorMask
    rw [swarPopcountUp_survivorMask] at hpop
    omega
  have hQ_le : ∀ q ∈ Q, q ≤ 83341 := by
    intro q hq
    rcases mem_maskOddSet_iff.mp hq with ⟨i, _, htb, rfl⟩
    have hi := survivorMask_lt_two_pow_41670 i htb
    omega
  have hsub : ∀ p ∈ P, p < 83341 → p ∈ Q := by
    intro p hp hlt
    obtain ⟨hpr, hodd⟩ := hP p hp
    rw [mem_maskOddSet_iff]
    refine ⟨(p - 1) / 2, by norm_num; omega,
      survivorMask_testBit_of_odd_prime hpr hodd hlt,
      by rcases hodd with ⟨t, rfl⟩; omega⟩
  have h9086 : 8134 + 952 ≤ P.card := hcard
  have hexch := prod_ge_of_low_subset_card (by omega : 1 ≤ 83341) hsub hQ_le hQ_card h9086
  rw [prod_maskOddSet_eq_prodMaskPow2 16 0 survivorMask] at hexch
  have hgt := of_decide_eq_true prodSurvivor83341_952_gt_10_pow_40747
  have hpow10 : (10 ^ 200) ^ 203 * (10 ^ 147) = 10 ^ 40747 := by
    rw [← pow_mul, ← pow_add]
  have hpow83 : (83341 ^ 100) ^ 9 * (83341 ^ 52) = 83341 ^ 952 := by
    rw [← pow_mul, ← pow_add]
  rw [hpow10, hpow83] at hgt
  exact lt_of_lt_of_le hgt hexch

/-! ### Part 2: Complete 5-Leaf Adaptive Case Split & Master Normal-Set Theorem -/

/-- Exhaustive 5-leaf partition of every normal odd prime set `P`:
- `L1`: `3 ∈ P` (`P.filter (· < 5) = {3}`)
- `L2`: `3 ∉ P ∧ 5 ∉ P` (`P.filter (· < 7) = ∅`)
- `L3`: `3 ∉ P ∧ 5 ∈ P ∧ 7 ∉ P` (`P.filter (· < 13) = {5}`)
- `L4`: `3 ∉ P ∧ 5 ∈ P ∧ 7 ∈ P ∧ 13 ∉ P` (`P.filter (· < 17) = {5, 7}`)
- `L5`: `3 ∉ P ∧ 5 ∈ P ∧ 7 ∈ P ∧ 13 ∈ P` (`P.filter (· < 17) = {5, 7, 13}`). -/
theorem normal_five_leaf_partition {P : Finset ℕ} (hP : IsNormalOddPrimeSet P) :
    P.filter (· < 5) = {3} ∨
    P.filter (· < 7) = ∅ ∨
    P.filter (· < 13) = {5} ∨
    P.filter (· < 17) = {5, 7} ∨
    P.filter (· < 17) = {5, 7, 13} := by
  have hodd_small : ∀ x ∈ P, x < 17 → x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 11 ∨ x = 13 := by
    intro x hx hlt
    obtain ⟨hpr, hodd⟩ := hP.1 x hx
    rcases hodd with ⟨t, rfl⟩
    have h2 := hpr.two_le
    have : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exfalso; norm_num at hpr
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exfalso; norm_num at hpr
  by_cases h3 : 3 ∈ P
  · left
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hxP, hlt⟩
      rcases hodd_small x hxP (by omega) with rfl | rfl | rfl | rfl | rfl <;> omega
    · rintro rfl; exact ⟨h3, by decide⟩
  · by_cases h5 : 5 ∈ P
    · have h11 : 11 ∉ P := fun h11 => hP.2 5 h5 11 h11 (by decide) (by decide)
      by_cases h7 : 7 ∈ P
      · by_cases h13 : 13 ∈ P
        · right; right; right; right
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxP, hlt⟩
            rcases hodd_small x hxP hlt with rfl | rfl | rfl | rfl | rfl
            · exact absurd hxP h3
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact absurd hxP h11
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact ⟨h5, by decide⟩
            · exact ⟨h7, by decide⟩
            · exact ⟨h13, by decide⟩
        · right; right; right; left
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxP, hlt⟩
            rcases hodd_small x hxP hlt with rfl | rfl | rfl | rfl | rfl
            · exact absurd hxP h3
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hxP h11
            · exact absurd hxP h13
          · rintro (rfl | rfl)
            · exact ⟨h5, by decide⟩
            · exact ⟨h7, by decide⟩
      · right; right; left
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hxP, hlt⟩
          rcases hodd_small x hxP (by omega) with rfl | rfl | rfl | rfl | rfl
          · exact absurd hxP h3
          · rfl
          · exact absurd hxP h7
          · exact absurd hxP h11
          · omega
        · rintro rfl; exact ⟨h5, by decide⟩
    · right; left
      ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hxP hlt
      rcases hodd_small x hxP (by omega) with rfl | rfl | rfl | rfl | rfl
      · exact h3 hxP
      · exact h5 hxP
      · omega
      · omega
      · omega

/-- **Master Unconditional Normal-Set Theorem (Pure Kernel, Zero External Hypotheses)**:
For every finite normal odd prime set `P` with `∑_{p ∈ P} 1/p > 1`:
1. `8135 ≤ P.card`;
2. `10 ^ 40732 < ∏ p ∈ P, p`;
3. If `P.card ≡ 2 [MOD 4]`, then `10 ^ 40747 < ∏ p ∈ P, p`. -/
theorem normal_odd_prime_master {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    8135 ≤ P.card ∧
      10 ^ 40732 < (∏ p ∈ P, p) ∧
      (P.card ≡ 2 [MOD 4] → 10 ^ 40747 < (∏ p ∈ P, p)) := by
  have hfrom9086 : 9086 ≤ P.card →
      8135 ≤ P.card ∧ 10 ^ 40732 < (∏ p ∈ P, p) ∧
        (P.card ≡ 2 [MOD 4] → 10 ^ 40747 < (∏ p ∈ P, p)) := by
    intro h9086
    have h47 := prod_gt_10_pow_40747_of_card_ge_9086 hP.1 h9086
    have h32 : 10 ^ 40732 ≤ 10 ^ 40747 := Nat.pow_le_pow_right (by decide) (by decide)
    exact ⟨by omega, lt_of_le_of_lt h32 h47, fun _ => h47⟩
  rcases normal_five_leaf_partition hP with hL1 | hL2 | hL3 | hL4 | hL5
  · -- Leaf L1: {3}, p_d = 5, C = 92,000
    have hsplit := split_normal_at_cut hP 5
    have hneed := need_lt_tail_sum hP hsum 5
    have hneed_lo : (66666 : ℝ) / (Q_EASY : ℝ) ≤ need (P.filter (· < 5)) := by
      rw [hL1]; unfold need Q_EASY; simp; norm_num
    have hT := checkEasyLeaf_sound (by decide) (by decide) (by norm_num) (by decide)
      (fun _ => by rw [hL1]; decide) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      hsplit.2.1 hsplit.2.2.1 hneed hneed_lo checkL1_ok
    have hSc : (P.filter (· < 5)).card = 1 := by rw [hL1]; decide
    have hcard := hsplit.2.2.2.2.2
    exact hfrom9086 (by omega)
  · -- Leaf L2: ∅, p_d = 7, C = 87,000
    have hsplit := split_normal_at_cut hP 7
    have hneed := need_lt_tail_sum hP hsum 7
    have hneed_lo : (100000 : ℝ) / (Q_EASY : ℝ) ≤ need (P.filter (· < 7)) := by
      rw [hL2]; unfold need Q_EASY; simp
    have hT := checkEasyLeaf_sound (by decide) (by decide) (by norm_num) (by decide)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      hsplit.2.1 hsplit.2.2.1 hneed hneed_lo checkL2_ok
    have hcard := hsplit.2.2.2.2.2
    exact hfrom9086 (by omega)
  · -- Leaf L3: {5}, p_d = 13, C = 68,000
    have hsplit := split_normal_at_cut hP 13
    have hneed := need_lt_tail_sum hP hsum 13
    have hneed_lo : (80000 : ℝ) / (Q_EASY : ℝ) ≤ need (P.filter (· < 13)) := by
      rw [hL3]; unfold need Q_EASY; simp; norm_num
    have hT := checkEasyLeaf_sound (by decide) (by decide) (by norm_num) (by decide)
      (fun h => by cases h) (fun _ => by rw [hL3]; decide) (fun h => by cases h) (fun h => by cases h)
      hsplit.2.1 hsplit.2.2.1 hneed hneed_lo checkL3_ok
    have hSc : (P.filter (· < 13)).card = 1 := by rw [hL3]; decide
    have hcard := hsplit.2.2.2.2.2
    exact hfrom9086 (by omega)
  · -- Leaf L4: {5, 7}, p_d = 17, C = 97,000
    have hsplit := split_normal_at_cut hP 17
    have hneed := need_lt_tail_sum hP hsum 17
    have hneed_lo : (65714 : ℝ) / (Q_EASY : ℝ) ≤ need (P.filter (· < 17)) := by
      rw [hL4]; unfold need Q_EASY
      have hne : (5 : ℕ) ∉ ({7} : Finset ℕ) := by decide
      rw [Finset.sum_insert hne, Finset.sum_singleton]; norm_num
    have hT := checkEasyLeaf_sound (by decide) (by decide) (by norm_num) (by decide)
      (fun h => by cases h) (fun _ => by rw [hL4]; decide) (fun _ => by rw [hL4]; decide) (fun h => by cases h)
      hsplit.2.1 hsplit.2.2.1 hneed hneed_lo checkL4_ok
    have hSc : (P.filter (· < 17)).card = 2 := by rw [hL4]; decide
    have hcard := hsplit.2.2.2.2.2
    exact hfrom9086 (by omega)
  · -- Leaf L5: {5, 7, 13}, p_d = 17, C = 325,078
    obtain ⟨hT8132, hprod32, hprod47⟩ := checkCritLeaf_sound hP hsum hL5 checkL5_ok
    have hsplit := split_normal_at_cut hP 17
    have hSc : (P.filter (· < 17)).card = 3 := by rw [hL5]; decide
    have hcard := hsplit.2.2.2.2.2
    exact ⟨by omega, hprod32, hprod47⟩

/-! ### Part 3: 100% Unconditional Headline Theorems (Zero External Hypotheses!) -/

/-- **Unconditional Normal-Set Cardinality Floor (`hN1` discharged in pure kernel)**:
Every finite normal set of odd primes `P` with `∑_{p ∈ P} 1/p > 1` has at least `8,135` elements. -/
theorem normal_odd_prime_card_ge_8135 (P : Finset ℕ) (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    8135 ≤ P.card :=
  (normal_odd_prime_master hP hsum).1

/-- **Unconditional Normal-Set Product Floor**:
Every finite normal set of odd primes `P` with `∑_{p ∈ P} 1/p > 1` satisfies `10 ^ 40732 < ∏ p ∈ P, p`. -/
theorem normal_odd_prime_prod_gt_10_pow_40732 {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    10 ^ 40732 < ∏ p ∈ P, p :=
  (normal_odd_prime_master hP hsum).2.1

/-- **Unconditional Route (a) Product Floor**:
Every finite normal set of odd primes `P` with `∑_{p ∈ P} 1/p > 1` and `P.card ≡ 2 [MOD 4]`
satisfies `10 ^ 40747 < ∏ p ∈ P, p`. -/
theorem normal_odd_prime_mod4_prod_gt_10_pow_40747 {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) (hmod4 : P.card ≡ 2 [MOD 4]) :
    10 ^ 40747 < ∏ p ∈ P, p :=
  (normal_odd_prime_master hP hsum).2.2 hmod4

/-- **Theorem 1 (`thm:main-count`, 100% Unconditional Pure Kernel)**:
Every counterexample `n` to Giuga's conjecture has at least `8,138` distinct prime divisors. -/
theorem giuga_8138_primes {n : ℕ} (hn : IsGiugaCounterexample n) :
    8138 ≤ n.primeFactors.card :=
  cor_giuga_8138_primes normal_odd_prime_card_ge_8135 hn

/-- **Unconditional Lemma C (`≥ 91,476` prime factors for `∑ 1/p > 2`)**. -/
theorem lemma_C_91476_unconditional {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (2 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    91476 ≤ P.card :=
  lemma_C_91476 normal_odd_prime_card_ge_8135 hP hsum

/-- **Unconditional BBBG Open Problem 5 Size Bound (`n > 10 ^ 36083`)**. -/
theorem giuga_gt_10_pow_36083_unconditional {n : ℕ} (hn : IsGiugaCounterexample n) :
    10 ^ 36083 < n :=
  cor_giuga_gt_10_pow_36083 normal_odd_prime_card_ge_8135 hn

/-- **Unconditional Lemma C Product Bound (`v ≥ 2`: `∏ p > 10 ^ 446177`)**. -/
theorem lemma_C_prod_gt_10_pow_446177_unconditional {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (2 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    10 ^ 446177 < ∏ p ∈ P, p :=
  lemma_C_prod_gt_10_pow_446177 normal_odd_prime_card_ge_8135 hP hsum

/-- **Theorem 2 (`thm:main-digits`, 100% Unconditional Pure Kernel)**:
Every counterexample `n` to Giuga's conjecture satisfies `10 ^ 40747 < n` (at least `40,748`
decimal digits). -/
theorem giuga_gt_10_pow_40747 {n : ℕ} (hn : IsGiugaCounterexample n) :
    10 ^ 40747 < n := by
  have hn2 : 2 ≤ n := hn.1
  obtain ⟨v, ⟨hv1, hv_eq⟩, _⟩ := giuga_exists_value hn
  have hnorm : IsNormalOddPrimeSet n.primeFactors := giuga_primeFactors_normal hn
  have hprod : n = ∏ p ∈ n.primeFactors, p := giuga_prod_primeFactors hn
  have hrecip := giuga_recip_sum_eq hn hv_eq
  rcases lt_or_ge v 2 with hv_lt2 | hv_ge2
  · have hv_one : v = 1 := by omega
    subst hv_one
    have hgt1 : (1 : ℝ) < ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) := giuga_recip_sum_gt_one hn
    have hmod4 : n.primeFactors.card ≡ 2 [MOD 4] :=
      odd_giuga_card_mod_four (giuga_odd hn) (giuga_squarefree hn) hv_eq
    have hgt := normal_odd_prime_mod4_prod_gt_10_pow_40747 hnorm hgt1 hmod4
    rwa [← hprod] at hgt
  · have hgt2 : (2 : ℝ) < ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) := by
      rw [hrecip]
      have hvR : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv_ge2
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hpos : (0 : ℝ) < 1 / (n : ℝ) := div_pos one_pos hn_pos
      linarith
    have hbig := lemma_C_prod_gt_10_pow_446177_unconditional hnorm hgt2
    rw [← hprod] at hbig
    have hpow_le : 10 ^ 40747 ≤ 10 ^ 446177 := Nat.pow_le_pow_right (by decide) (by decide)
    exact lt_of_le_of_lt hpow_le hbig

/-- **Unconditional Exactness of `N₁ = 8,135`**. -/
theorem normal_odd_prime_min_eq_8135_unconditional :
    (∀ P : Finset ℕ, IsNormalOddPrimeSet P → (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ) →
      8135 ≤ P.card) ∧
      ∃ G : Finset ℕ, IsNormalOddPrimeSet G ∧
        (1 : ℝ) < (∑ p ∈ G, (1 : ℝ) / (p : ℝ)) ∧ G.card = 8135 :=
  normal_odd_prime_min_eq_8135 normal_odd_prime_card_ge_8135

/-- Membership predicate for the seven-rule value-one local class of Section 4.4. -/
def IsSevenRuleLocalSet (P : Finset ℕ) : Prop :=
  IsNormalOddPrimeSet P ∧
  3 ∉ P ∧
  (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ∧
  (∀ p ∈ P, (∑ q ∈ P.erase p, (1 : ℝ) / (q : ℝ)) < 1) ∧
  P.card ≡ 2 [MOD 8] ∧
  ((P.filter (fun p => p % 4 = 3)).card % 4 = 0 ∨
    (P.filter (fun p => p % 4 = 3)).card % 4 = 1) ∧
  (∑ p ∈ P, p) ≡ 1 + (∏ p ∈ P, p) [MOD 8]

/-- **Theorem 3 (`thm:normal-min`, 100% Unconditional Pure Kernel)**:
1. Among all finite normal odd prime sets `P` with `∑ 1/p > 1`, the exact minimum cardinality
   is `8,135` and the exact minimum decimal digit count of `∏ P` is `40,733` (`10 ^ 40732 < ∏ P`
   universally, both attained by `G = greedySet8135` with `|G| = 8,135` and `10 ^ 40732 < ∏ G < 10 ^ 40733`).
2. Among all finite sets `P` in the seven-rule value-one local class (`IsSevenRuleLocalSet P`),
   the exact minimum cardinality is `8,138` and every member satisfies `10 ^ 40747 < ∏ P`, while
   `W = smallerCeilingWitness8138` (`W_321169`) lies in the class with `|W| = 8,138`,
   `10 ^ 40749 < ∏ W < 10 ^ 40750` (`40,750` decimal digits, pinning the local digit minimum to
   `{40,748, 40,749, 40,750}`), and `((∏ W) / 5) % 5 = 2`. -/
theorem thm_normal_min_unconditional :
    ((∀ P : Finset ℕ, IsNormalOddPrimeSet P → (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ) →
        8135 ≤ P.card ∧ 10 ^ 40732 < ∏ p ∈ P, p) ∧
      (∃ G : Finset ℕ, IsNormalOddPrimeSet G ∧ (1 : ℝ) < ∑ p ∈ G, (1 : ℝ) / (p : ℝ) ∧
        G.card = 8135 ∧ 10 ^ 40732 < (∏ p ∈ G, p) ∧ (∏ p ∈ G, p) < 10 ^ 40733)) ∧
    ((∀ P : Finset ℕ, IsSevenRuleLocalSet P →
        8138 ≤ P.card ∧ 10 ^ 40747 < ∏ p ∈ P, p) ∧
      (∃ W : Finset ℕ, IsSevenRuleLocalSet W ∧ W.card = 8138 ∧
        10 ^ 40749 < (∏ p ∈ W, p) ∧ (∏ p ∈ W, p) < 10 ^ 40750 ∧
        ((∏ p ∈ W, p) / 5) % 5 = 2)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro P hP hsum
    exact ⟨normal_odd_prime_card_ge_8135 P hP hsum,
      normal_odd_prime_prod_gt_10_pow_40732 hP hsum⟩
  · obtain ⟨G, hG, hcard, _, hsumR, hlo, hhi⟩ := exists_normal_odd_prime_set_8135
    exact ⟨G, hG, hsumR, hcard, hlo, hhi⟩
  · intro P ⟨hP, _, hsum, _, hmod8, _, _⟩
    have h8135 := normal_odd_prime_card_ge_8135 P hP hsum
    have hrem8 : P.card % 8 = 2 := by simpa [Nat.ModEq] using hmod8
    have hmod4 : P.card ≡ 2 [MOD 4] := by
      change P.card % 4 = 2 % 4; omega
    exact ⟨by omega, normal_odd_prime_mod4_prod_gt_10_pow_40747 hP hsum hmod4⟩
  · obtain ⟨hnorm, hcard, _, h3, _, hsumR, hexact, hk3, hmod8, hlo, hhi, hcof5⟩ :=
      smallerCeilingWitness8138_spec
    refine ⟨smallerCeilingWitness8138,
      ⟨hnorm, h3, hsumR, hexact, by rw [hcard]; decide, by rw [hk3]; exact Or.inl rfl, hmod8⟩,
      hcard, hlo, hhi, hcof5⟩

end Giuga.MaxLean
