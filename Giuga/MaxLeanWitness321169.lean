/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Giuga.Defs
public import Giuga.UnconditionalAndDigits
public import Giuga.Witness8135

import Mathlib.Tactic

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

# Unconditional 40,750-Digit Local Ceiling Witness `W_321169` (`Giuga.MaxLeanWitness321169`)

Formalizes the tighter 8,138-prime seven-rule local ceiling witness
`W_321169 = (greedySet8135 \ {97387}) ∪ {321073, 321109, 321143, 321169}` from
Theorem 3 (`thm:normal-min`) and Table 2 of `papers/giuga/draft5/hughes-giuga-draft5.tex`,
100% unconditionally inside the pure Lean 4 kernel (`0 sorry`, `0 native_decide`,
standard 3 axioms only):
- `IsNormalOddPrimeSet smallerCeilingWitness8138`
- `smallerCeilingWitness8138.card = 8138`, `3 ∉ smallerCeilingWitness8138`
- `(1 : ℚ) < ∑ p ∈ W, 1 / p` and `(1 : ℝ) < ∑ p ∈ W, 1 / p`
- **Strict** single-deletion minimality: `∀ p ∈ W, ∑ q ∈ W.erase p, (1 : ℝ) / q < 1`
- `k₃(W) = 4032 ≡ 0 [MOD 4]` and `∑ p ∈ W, p ≡ 1 + ∏ p ∈ W, p [MOD 8]`
- `10 ^ 40749 < ∏ p ∈ W, p < 10 ^ 40750` (exactly `40,750` decimal digits)
- `(∏ p ∈ W, p) / 5 % 5 = 2` (violating the Giuga cofactor condition at `p = 5`).

All set-theoretic, cardinality, reciprocal-sum, strict single-deletion, `k₃`, mod-8, and
`10 ^ 40749` lower-bound properties transfer algebraically from `ceilingWitness8138_spec`
via the single-prime swap `1999993 ↦ 321169`, while `∏ W < 10 ^ 40750` and
`(∏ (G \ {5})) % 5 = 1` are checked by a lightweight product tree `evalProdLight`.
-/

@[expose] public section

namespace Giuga.MaxLean

open scoped BigOperators
open Giuga

/-- Trial-division primality checker for `321,169` (`567^2 = 321,489 > 321,169`). -/
def checkTrial321169 (d : ℕ) : Bool :=
  decide (d < 2 ∨ 567 ≤ d ∨ 321169 % d ≠ 0)

lemma allRange_checkTrial321169 : allRangePow2 checkTrial321169 10 0 = true := rfl

/-- Pure-kernel primality of `321,169`. -/
theorem prime_321169 : Nat.Prime 321169 := by
  by_contra hnp
  set q := (321169).minFac
  have hq_pr : Nat.Prime q := Nat.minFac_prime (by decide)
  have hq_dvd : q ∣ 321169 := Nat.minFac_dvd 321169
  have hq_sq : q * q ≤ 321169 := minFac_sq_le_of_not_prime (by decide) hnp
  have hq_lt : q < 567 := by nlinarith
  have hall := allRangePow2_sound checkTrial321169 10 0 q
    allRange_checkTrial321169 (Nat.zero_le q) (by
      have h1024 : 0 + 2 ^ 10 = 1024 := by decide
      rw [h1024]; omega)
  unfold checkTrial321169 at hall
  simp only [decide_eq_true_eq] at hall
  have hq2 : 2 ≤ q := hq_pr.two_le
  have hmod0 : 321169 % q = 0 := Nat.mod_eq_zero_of_dvd hq_dvd
  rcases hall with hlt2 | hge | hne
  · omega
  · omega
  · exact hne hmod0

/-- Trial-division primality checker for `6,691` (`82^2 = 6,724 > 6,691`). -/
def checkTrial6691 (d : ℕ) : Bool :=
  decide (d < 2 ∨ 82 ≤ d ∨ 6691 % d ≠ 0)

lemma allRange_checkTrial6691 : allRangePow2 checkTrial6691 7 0 = true := rfl

/-- Pure-kernel primality of `6,691`. -/
theorem prime_6691 : Nat.Prime 6691 := by
  by_contra hnp
  set q := (6691).minFac
  have hq_pr : Nat.Prime q := Nat.minFac_prime (by decide)
  have hq_dvd : q ∣ 6691 := Nat.minFac_dvd 6691
  have hq_sq : q * q ≤ 6691 := minFac_sq_le_of_not_prime (by decide) hnp
  have hq_lt : q < 82 := by nlinarith
  have hall := allRangePow2_sound checkTrial6691 7 0 q
    allRange_checkTrial6691 (Nat.zero_le q) (by
      have h128 : 0 + 2 ^ 7 = 128 := by decide
      rw [h128]; omega)
  unfold checkTrial6691 at hall
  simp only [decide_eq_true_eq] at hall
  have hq2 : 2 ≤ q := hq_pr.two_le
  have hmod0 : 6691 % q = 0 := Nat.mod_eq_zero_of_dvd hq_dvd
  rcases hall with hlt2 | hge | hne
  · omega
  · omega
  · exact hne hmod0

/-- Parametric 8,137-prime base `B(G) = (G \ {97387}) ∪ {321073, 321109, 321143}`. -/
def baseWitnessFrom (G : Finset ℕ) : Finset ℕ :=
  insert 321143 (insert 321109 (insert 321073 (G.erase 97387)))

/-- Parametric 8,138-prime 40,750-digit seven-rule local ceiling witness `W_321169(G)`. -/
def smallerCeilingFrom (G : Finset ℕ) : Finset ℕ :=
  insert 321169 (baseWitnessFrom G)

/-- The shared 8,137-prime base `B = (G \ {97387}) ∪ {321073, 321109, 321143}`. -/
def baseWitness8137 : Finset ℕ :=
  baseWitnessFrom greedySet8135

/-- The tighter 8,138-prime 40,750-digit seven-rule local ceiling witness `W_321169`. -/
def smallerCeilingWitness8138 : Finset ℕ :=
  smallerCeilingFrom greedySet8135

/-- Lightweight bitmask-free accumulator over 20-bit packed odd integers. -/
structure ProdLightState where
  minP : ℕ
  maxP : ℕ
  prodVal : ℕ
  cof5Mod5 : ℕ
  has5 : Bool
  has97 : Bool
  sortedOk : Bool

/-- Pattern-matched merge avoiding kernel `let` duplication. -/
def mergeProdLight (sL sR : ProdLightState) : ProdLightState :=
  match sL, sR with
  | ⟨minL, maxL, prodL, m5L, h5L, h97L, okL⟩, ⟨minR, maxR, prodR, m5R, h5R, h97R, okR⟩ =>
    ⟨minL, maxR, prodL * prodR, (m5L * m5R) % 5,
     h5L || h5R, h97L || h97R, okL && okR && Nat.blt maxL minR⟩

@[simp] private lemma mergeProdLight_minP (sL sR : ProdLightState) : (mergeProdLight sL sR).minP = sL.minP := rfl
@[simp] private lemma mergeProdLight_maxP (sL sR : ProdLightState) : (mergeProdLight sL sR).maxP = sR.maxP := rfl
@[simp] private lemma mergeProdLight_prodVal (sL sR : ProdLightState) :
    (mergeProdLight sL sR).prodVal = sL.prodVal * sR.prodVal := rfl
@[simp] private lemma mergeProdLight_cof5Mod5 (sL sR : ProdLightState) :
    (mergeProdLight sL sR).cof5Mod5 = (sL.cof5Mod5 * sR.cof5Mod5) % 5 := rfl
@[simp] private lemma mergeProdLight_has5 (sL sR : ProdLightState) :
    (mergeProdLight sL sR).has5 = (sL.has5 || sR.has5) := rfl
@[simp] private lemma mergeProdLight_has97 (sL sR : ProdLightState) :
    (mergeProdLight sL sR).has97 = (sL.has97 || sR.has97) := rfl
@[simp] private lemma mergeProdLight_sortedOk (sL sR : ProdLightState) :
    (mergeProdLight sL sR).sortedOk = (sL.sortedOk && sR.sortedOk && Nat.blt sL.maxP sR.minP) := rfl

/-- Lightweight divide-and-conquer product & membership evaluator mirroring `packSet`. -/
def evalProdLight : ℕ → ℕ → ℕ → ProdLightState
  | 0, cnt, words =>
    if cnt == 0 then ⟨0, 0, 1, 1, false, false, true⟩
    else
      let k := words &&& 0xFFFFF
      let p := 2 * k + 1
      ⟨p, p, p, if p == 5 then 1 else p % 5, p == 5, p == 97387, true⟩
  | d + 1, cnt, words =>
    if cnt == 0 then ⟨0, 0, 1, 1, false, false, true⟩
    else
      let half := 1 <<< d
      if Nat.ble cnt half then evalProdLight d cnt words
      else
        let shift := 20 * half
        mergeProdLight
          (evalProdLight d half (words &&& ((1 <<< shift) - 1)))
          (evalProdLight d (cnt - half) (words >>> shift))

lemma evalProdLight_sound (d : ℕ) :
    ∀ (cnt words : ℕ), 1 ≤ cnt → cnt ≤ 2 ^ d →
      let st := evalProdLight d cnt words
      let S := packSet d cnt words
      st.sortedOk = true →
        (∀ p ∈ S, st.minP ≤ p ∧ p ≤ st.maxP) ∧
        (∏ p ∈ S, p) = st.prodVal ∧
        (∏ p ∈ S.erase 5, p) % 5 = st.cof5Mod5 ∧
        (st.has5 = true → 5 ∈ S) ∧
        (st.has97 = true → 97387 ∈ S) ∧
        S.Nonempty := by
  induction d with
  | zero =>
    intro cnt words h1 hle
    have hcnt1 : cnt = 1 := by have : 2 ^ 0 = 1 := rfl; omega
    subst hcnt1
    unfold evalProdLight packSet
    simp only [beq_iff_eq, Nat.one_ne_zero, ↓reduceIte]
    intro _
    set p := 2 * (words &&& 0xFFFFF) + 1
    refine ⟨?_, Finset.prod_singleton _ _, ?_, ?_, ?_, Finset.singleton_nonempty _⟩
    · intro x hx; rw [Finset.mem_singleton.mp hx]; exact ⟨le_rfl, le_rfl⟩
    · by_cases hp5 : p = 5
      · rw [hp5]; simp
      · have herase : ({p} : Finset ℕ).erase 5 = {p} :=
          Finset.erase_eq_of_notMem (by simp [Ne.symm hp5])
        rw [herase, Finset.prod_singleton]; simp [hp5]
    · intro h5; rw [h5]; exact Finset.mem_singleton_self 5
    · intro h97; rw [h97]; exact Finset.mem_singleton_self 97387
  | succ d ih =>
    intro cnt words h1 hle
    unfold evalProdLight packSet
    have hne0 : (cnt == 0) = false := beq_false_of_ne (by omega)
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    set half := 1 <<< d
    have hhalf_eq : half = 2 ^ d := by simp [half, Nat.one_shiftLeft]
    by_cases hch : cnt ≤ half
    · have hble : Nat.ble cnt half = true := Nat.ble_eq.mpr hch
      simp only [hble, hch, ↓reduceIte]
      exact ih cnt words h1 (hhalf_eq ▸ hch)
    · have hble : Nat.ble cnt half = false :=
        Bool.eq_false_iff.mpr (fun h => hch (Nat.ble_eq.mp h))
      simp only [hble, hch, Bool.false_eq_true, ↓reduceIte]
      set shift := 20 * half
      set lowW := words &&& ((1 <<< shift) - 1)
      set highW := words >>> shift
      intro hok
      simp only [mergeProdLight_sortedOk, mergeProdLight_minP, mergeProdLight_maxP,
        mergeProdLight_prodVal, mergeProdLight_cof5Mod5, mergeProdLight_has5,
        mergeProdLight_has97, Bool.and_eq_true, Nat.blt_eq] at hok ⊢
      rcases hok with ⟨⟨hokL, hokR⟩, hlt⟩
      have hhalf_pos : 1 ≤ half := by rw [hhalf_eq]; exact Nat.one_le_two_pow
      have h2d1 : 2 ^ (d + 1) = half + half := by rw [pow_succ, mul_two, hhalf_eq]
      obtain ⟨hbL, hpL, hm5L, h5L, h97L, hneL⟩ := ih half lowW hhalf_pos (le_of_eq hhalf_eq) hokL
      obtain ⟨hbR, hpR, hm5R, h5R, h97R, hneR⟩ := ih (cnt - half) highW (by omega) (by omega) hokR
      obtain ⟨xL, hxL⟩ := hneL
      obtain ⟨xR, hxR⟩ := hneR
      have hmin_le_maxL := le_trans (hbL xL hxL).1 (hbL xL hxL).2
      have hmin_le_maxR := le_trans (hbR xR hxR).1 (hbR xR hxR).2
      have hdisj : Disjoint (packSet d half lowW) (packSet d (cnt - half) highW) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        have := (hbL p hp1).2
        have := (hbR p hp2).1
        omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ⟨xL, Finset.mem_union_left _ hxL⟩⟩
      · intro p hp
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · have := hbL p hp1; omega
        · have := hbR p hp2; omega
      · rw [Finset.prod_union hdisj, hpL, hpR]
      · have herase_u : (packSet d half lowW ∪ packSet d (cnt - half) highW).erase 5 =
            (packSet d half lowW).erase 5 ∪ (packSet d (cnt - half) highW).erase 5 :=
          Finset.erase_union_distrib _ _ _
        have hdisj_e : Disjoint ((packSet d half lowW).erase 5)
            ((packSet d (cnt - half) highW).erase 5) :=
          hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
        rw [herase_u, Finset.prod_union hdisj_e, Nat.mul_mod, hm5L, hm5R]
      · intro h5; rw [Bool.or_eq_true] at h5
        rcases h5 with h | h
        · exact Finset.mem_union_left _ (h5L h)
        · exact Finset.mem_union_right _ (h5R h)
      · intro h97; rw [Bool.or_eq_true] at h97
        rcases h97 with h | h
        · exact Finset.mem_union_left _ (h97L h)
        · exact Finset.mem_union_right _ (h97R h)

/-- Pattern-matched checker evaluating `evalProdLight` and `prodVal` at most once. -/
def checkSmallerLight (d packed pow50 : ℕ) : Bool :=
  match evalProdLight d 8135 packed with
  | ⟨_, _, prodVal, cof5Mod5, has5, has97, sortedOk⟩ =>
    let mul4 := 321073 * 321109 * 321143 * 321169
    sortedOk && has5 && has97 && (cof5Mod5 == 1) &&
      Nat.blt (prodVal * mul4) (97387 * pow50)

lemma checkSmallerLight_eq_true :
    checkSmallerLight 13 packedK8135 ((10 ^ 200) ^ 203 * (10 ^ 150)) = true := rfl

/-- Decoupled extraction from `checkSmallerLight` (zero `Finset` hypotheses, zero `packSet` unfolding). -/
lemma smallerLight_core {d packed pow50 : ℕ} (hd : 8135 ≤ 2 ^ d)
    (hc : checkSmallerLight d packed pow50 = true) :
    let G := packSet d 8135 packed
    5 ∈ G ∧ 97387 ∈ G ∧
      (∏ p ∈ G, p) * (321073 * 321109 * 321143 * 321169) < 97387 * pow50 ∧
      (∏ p ∈ G.erase 5, p) % 5 = 1 := by
  dsimp only
  unfold checkSmallerLight at hc
  simp only [Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨hsok, h5b⟩, h97b⟩, hmod5⟩, hprod_hi⟩
  obtain ⟨_, hprodG, hm5G, h5_of, h97_of, _⟩ :=
    evalProdLight_sound d 8135 packed (by decide) hd hsok
  exact ⟨h5_of h5b, h97_of h97b, hprodG ▸ hprod_hi, hm5G.trans hmod5⟩

/-- Elementary irrationality-free obstruction: a nonempty finite set of primes never has
reciprocal sum equal to `1`. -/
lemma sum_recip_ne_one_of_primes {B : Finset ℕ} (hB : ∀ p ∈ B, Nat.Prime p)
    {q : ℕ} (hq : q ∈ B) :
    (∑ p ∈ B, (1 : ℚ) / (p : ℚ)) ≠ 1 := by
  intro heq
  have hprod_pos : 0 < ∏ r ∈ B, r := Finset.prod_pos fun r hr => (hB r hr).pos
  have hmul : (∑ p ∈ B, (1 : ℚ) / (p : ℚ)) * ((∏ r ∈ B, r : ℕ) : ℚ) =
      ((∏ r ∈ B, r : ℕ) : ℚ) := by
    rw [heq, one_mul]
  rw [Finset.sum_mul] at hmul
  have hterm : ∀ p ∈ B, (1 : ℚ) / (p : ℚ) * ((∏ r ∈ B, r : ℕ) : ℚ) =
      (((∏ r ∈ B, r) / p : ℕ) : ℚ) := by
    intro p hp
    have hdvd : p ∣ ∏ r ∈ B, r := Finset.dvd_prod_of_mem _ hp
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hB p hp).ne_zero
    have hcast : ((p : ℕ) : ℚ) * (((∏ r ∈ B, r) / p : ℕ) : ℚ) = ((∏ r ∈ B, r : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    field_simp [hp_ne]
    linarith
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum] at hmul
  have hnat : (∑ p ∈ B, (∏ r ∈ B, r) / p) = ∏ r ∈ B, r := Nat.cast_injective hmul
  have hsplit : (∏ r ∈ B, r) / q + ∑ p ∈ B.erase q, (∏ r ∈ B, r) / p = ∏ r ∈ B, r := by
    rw [Finset.add_sum_erase B (fun p => (∏ r ∈ B, r) / p) hq, hnat]
  have hq_dvd_prod : q ∣ ∏ r ∈ B, r := Finset.dvd_prod_of_mem _ hq
  have hq_dvd_sum : q ∣ ∑ p ∈ B.erase q, (∏ r ∈ B, r) / p := by
    refine Finset.dvd_sum fun p hp => ?_
    have hp_ne : p ≠ q := (Finset.mem_erase.mp hp).1
    have hpB : p ∈ B := (Finset.mem_erase.mp hp).2
    have hmul_p : p * ((∏ r ∈ B, r) / p) = p * ∏ r ∈ B.erase p, r := by
      have hdvd : p ∣ ∏ r ∈ B, r := Finset.dvd_prod_of_mem (fun x => x) hpB
      rw [Nat.mul_div_cancel' hdvd, Finset.mul_prod_erase B (fun x => x) hpB]
    have hdiv_eq : (∏ r ∈ B, r) / p = ∏ r ∈ B.erase p, r :=
      Nat.eq_of_mul_eq_mul_left (hB p hpB).pos hmul_p
    rw [hdiv_eq]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hp_ne.symm, hq⟩)
  have hq_dvd_cof : q ∣ (∏ r ∈ B, r) / q :=
    (Nat.dvd_add_left hq_dvd_sum).mp (hsplit.symm ▸ hq_dvd_prod)
  have hcof_eq : (∏ r ∈ B, r) / q = ∏ r ∈ B.erase q, r := by
    apply Nat.eq_of_mul_eq_mul_left (hB q hq).pos
    rw [Nat.mul_div_cancel' hq_dvd_prod, Finset.mul_prod_erase B (fun x => x) hq]
  rw [hcof_eq] at hq_dvd_cof
  rcases ((hB q hq).prime.dvd_finsetProd_iff _).mp hq_dvd_cof with ⟨r, hr, hqr⟩
  have hreq : q = r := (Nat.prime_dvd_prime_iff_eq (hB q hq) (hB r (Finset.mem_erase.mp hr).2)).mp hqr
  exact (Finset.mem_erase.mp hr).1 hreq.symm

/-- Abstract algebraic transfer from `ceilingWitnessFrom G` to `smallerCeilingFrom G`
via the single-prime swap `1999993 ↦ 321169`. Completely independent of `packSet` and large literals. -/
lemma smallerLight_extract {G : Finset ℕ} {pow49 pow50 : ℕ}
    (hpow50_eq : pow50 = 10 * pow49) (hpow49_pos : 0 < pow49)
    (hG_bounds : ∀ p ∈ G, 5 ≤ p ∧ p ≤ 321053)
    (hW0 : IsNormalOddPrimeSet (ceilingWitnessFrom G) ∧
      (ceilingWitnessFrom G).card = 8138 ∧
      (1 : ℚ) < (∑ p ∈ ceilingWitnessFrom G, (1 : ℚ) / (p : ℚ)) ∧
      (∀ p ∈ ceilingWitnessFrom G,
        (∑ q ∈ (ceilingWitnessFrom G).erase p, (1 : ℝ) / (q : ℝ)) ≤ 1) ∧
      ((ceilingWitnessFrom G).filter (fun p => p % 4 = 3)).card = 4032 ∧
      pow50 < (∏ p ∈ ceilingWitnessFrom G, p))
    (h5_G : 5 ∈ G) (h97_G : 97387 ∈ G)
    (hprod_hi : (∏ p ∈ G, p) * (321073 * 321109 * 321143 * 321169) < 97387 * pow50)
    (hmod5G : (∏ p ∈ G.erase 5, p) % 5 = 1) :
    let W := smallerCeilingFrom G
    IsNormalOddPrimeSet W ∧
      W.card = 8138 ∧
      (∀ p ∈ W, 5 ≤ p ∧ p ≤ 321169) ∧
      3 ∉ W ∧
      (1 : ℚ) < (∑ p ∈ W, (1 : ℚ) / (p : ℚ)) ∧
      (1 : ℝ) < (∑ p ∈ W, (1 : ℝ) / (p : ℝ)) ∧
      (∀ p ∈ W, (∑ q ∈ W.erase p, (1 : ℝ) / (q : ℝ)) < 1) ∧
      (W.filter (fun p => p % 4 = 3)).card = 4032 ∧
      (∑ p ∈ W, p) ≡ 1 + (∏ p ∈ W, p) [MOD 8] ∧
      pow49 < (∏ p ∈ W, p) ∧
      (∏ p ∈ W, p) < pow50 ∧
      ((∏ p ∈ W, p) / 5) % 5 = 2 := by
  dsimp only
  set G0 := G.erase 97387
  set B := baseWitnessFrom G
  set W0 := ceilingWitnessFrom G
  set W := smallerCeilingFrom G
  set mul4 := 321073 * 321109 * 321143 * 321169
  obtain ⟨hW0_norm, hW0_card, hW0_sumQ, hW0_exact, hW0_k3, hW0_prod_lo⟩ := hW0
  have hW0_eq : W0 = insert 1999993 B := rfl
  have h5_B : 5 ∈ B := by
    simp only [B, baseWitnessFrom, Finset.mem_insert, Finset.mem_erase]
    exact Or.inr (Or.inr (Or.inr ⟨by decide, h5_G⟩))
  have hB_sub_W0 : B ⊆ W0 := fun _ hx => Finset.mem_insert_of_mem hx
  have hB_norm : IsNormalOddPrimeSet B := hW0_norm.subset hB_sub_W0
  have hG0_le : ∀ x ∈ G0, x ≤ 321053 := fun x hx =>
    (hG_bounds x (Finset.mem_erase.mp hx).2).2
  have hB_bounds : ∀ p ∈ B, 5 ≤ p ∧ p ≤ 321143 := by
    intro p hp
    simp only [B, baseWitnessFrom, Finset.mem_insert, Finset.mem_erase] at hp
    rcases hp with rfl | rfl | rfl | ⟨_, hpG⟩
    · omega
    · omega
    · omega
    · have := hG_bounds p hpG; omega
  have hn_321073 : 321073 ∉ G0 := fun h => by have := hG0_le _ h; omega
  have hn_321109 : 321109 ∉ insert 321073 G0 := by
    rw [Finset.mem_insert]; rintro (h | h) <;> [omega; (have := hG0_le _ h; omega)]
  have hn_321143 : 321143 ∉ insert 321109 (insert 321073 G0) := by
    simp only [Finset.mem_insert]; rintro (h | h | h) <;> [omega; omega; (have := hG0_le _ h; omega)]
  have hn_321169 : 321169 ∉ B := fun h => by have := (hB_bounds _ h).2; omega
  have hn_1999993 : 1999993 ∉ B := fun h => by have := (hB_bounds _ h).2; omega
  have h6691_not_B : 6691 ∉ B := fun hmem =>
    hB_norm.2 5 h5_B 6691 hmem (by decide) (by decide)
  -- 1. Normality
  have hW_norm : IsNormalOddPrimeSet W := by
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpB
      · exact ⟨prime_321169, ⟨160584, rfl⟩⟩
      · exact hB_norm.1 p hpB
    · intro q hq r hr hlt hdvd
      rcases Finset.mem_insert.mp hr with rfl | hrB
      · rcases Finset.mem_insert.mp hq with rfl | hqB
        · omega
        · have hq_pr : Nat.Prime q := (hB_norm.1 q hqB).1
          have hq_ge5 : 5 ≤ q := (hB_bounds q hqB).1
          have hq_ndvd2 : ¬ (q ∣ 2) := fun h2 => by
            have := Nat.le_of_dvd (by decide) h2; omega
          have hf : 321169 - 1 = 2 ^ 4 * (3 * 6691) := by decide
          rw [hf] at hdvd
          rcases hq_pr.dvd_mul.mp hdvd with h2p | hrest
          · exact hq_ndvd2 (hq_pr.dvd_of_dvd_pow h2p)
          · rcases hq_pr.dvd_mul.mp hrest with h3 | h6691
            · rcases (Nat.prime_dvd_prime_iff_eq hq_pr (by decide)).mp h3 with rfl
              omega
            · rcases (Nat.prime_dvd_prime_iff_eq hq_pr prime_6691).mp h6691 with rfl
              exact h6691_not_B hqB
      · have hr_le : r ≤ 321143 := (hB_bounds r hrB).2
        rcases Finset.mem_insert.mp hq with rfl | hqB
        · omega
        · exact hB_norm.2 q hqB r hrB hlt hdvd
  -- 2. Cardinality and bounds
  have hB_card : B.card = 8137 := by
    rw [hW0_eq, Finset.card_insert_of_notMem hn_1999993] at hW0_card
    omega
  have hW_card : W.card = 8138 := by
    change (insert 321169 B).card = 8138
    rw [Finset.card_insert_of_notMem hn_321169, hB_card]
  have hW_bounds : ∀ p ∈ W, 5 ≤ p ∧ p ≤ 321169 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpB
    · omega
    · have := hB_bounds p hpB; omega
  have h3_not_W : 3 ∉ W := fun h3 => by have := (hW_bounds 3 h3).1; omega
  -- 3. Reciprocal sum > 1 and strict single-deletion minimality < 1
  have hW_sumQ : (1 : ℚ) < ∑ p ∈ W, (1 : ℚ) / (p : ℚ) := by
    rw [hW0_eq, Finset.sum_insert hn_1999993] at hW0_sumQ
    change (1 : ℚ) < ∑ p ∈ insert 321169 B, (1 : ℚ) / (p : ℚ)
    rw [Finset.sum_insert hn_321169]
    have hlt : (1 : ℚ) / (1999993 : ℕ) < (1 : ℚ) / (321169 : ℕ) := by norm_num
    linarith
  have hW_sumR : (1 : ℝ) < ∑ p ∈ W, (1 : ℝ) / (p : ℝ) := by
    have hcast := Rat.cast_lt (K := ℝ).mpr hW_sumQ
    simpa [Rat.cast_sum, Rat.cast_div, Rat.cast_natCast] using hcast
  have hB_sum_lt1 : (∑ q ∈ B, (1 : ℝ) / (q : ℝ)) < 1 := by
    have hleR : (∑ q ∈ B, (1 : ℝ) / (q : ℝ)) ≤ 1 := by
      have h1 := hW0_exact 1999993 (by rw [hW0_eq]; exact Finset.mem_insert_self _ _)
      have herase : W0.erase 1999993 = B := by
        rw [hW0_eq, Finset.erase_insert hn_1999993]
      rwa [herase] at h1
    have hneQ : (∑ q ∈ B, (1 : ℚ) / (q : ℚ)) ≠ 1 :=
      sum_recip_ne_one_of_primes (fun p hp => (hB_norm.1 p hp).1) h5_B
    have hneR : (∑ q ∈ B, (1 : ℝ) / (q : ℝ)) ≠ 1 := by
      intro hEqR
      apply hneQ
      apply Rat.cast_injective (α := ℝ)
      simpa [Rat.cast_sum, Rat.cast_div, Rat.cast_natCast] using hEqR
    exact lt_of_le_of_ne hleR hneR
  have hW_exact : ∀ p ∈ W, (∑ q ∈ W.erase p, (1 : ℝ) / (q : ℝ)) < 1 := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpB
    · have herase : W.erase 321169 = B := Finset.erase_insert hn_321169
      rwa [herase]
    · have hsumW : (∑ q ∈ W, (1 : ℝ) / (q : ℝ)) =
          (1 : ℝ) / (321169 : ℕ) + ∑ q ∈ B, (1 : ℝ) / (q : ℝ) :=
        Finset.sum_insert hn_321169
      have hsplit : (1 : ℝ) / (p : ℝ) + (∑ q ∈ W.erase p, (1 : ℝ) / (q : ℝ)) =
          ∑ q ∈ W, (1 : ℝ) / (q : ℝ) :=
        Finset.add_sum_erase W (fun q => (1 : ℝ) / (q : ℝ)) hp
      obtain ⟨hp5, hple⟩ := hB_bounds p hpB
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hlt_inv : (1 : ℝ) / (321169 : ℕ) < (1 : ℝ) / (p : ℝ) := by
        have hlt_p : (p : ℝ) < (321169 : ℕ) := by exact_mod_cast (by omega : p < 321169)
        exact one_div_lt_one_div_of_lt hp_pos hlt_p
      linarith
  -- 4. k_3 = 4032 and mod-8 residue rule
  have hk3_W : (W.filter (fun p => p % 4 = 3)).card = 4032 := by
    have h1 : ¬ (1999993 % 4 = 3) := by decide
    have h2 : ¬ (321169 % 4 = 3) := by decide
    have hf0 : W0.filter (fun p => p % 4 = 3) = B.filter (fun p => p % 4 = 3) := by
      rw [hW0_eq, Finset.filter_insert]; simp [h1]
    have hfW : W.filter (fun p => p % 4 = 3) = B.filter (fun p => p % 4 = 3) := by
      change (insert 321169 B).filter (fun p => p % 4 = 3) = _
      rw [Finset.filter_insert]; simp [h2]
    rw [hfW, ← hf0, hW0_k3]
  have hW_mod8 : (∑ p ∈ W, p) ≡ 1 + (∏ p ∈ W, p) [MOD 8] := by
    have hW_odd : ∀ p ∈ W, Odd p := fun p hp => (hW_norm.1 p hp).2
    have hid := sum_sub_prod_odd_zmod8 hW_odd
    rw [hW_card, hk3_W] at hid
    have hc2 : (4032 * (4032 - 1) / 2 : ℕ) = 2 * 4063248 := by decide
    rw [hc2, Nat.cast_mul] at hid
    have h4z : (4 : ZMod 8) * (((2 : ℕ) : ZMod 8) * ((4063248 : ℕ) : ZMod 8)) = 0 := by
      have : (4 : ZMod 8) * (((2 : ℕ) : ZMod 8) * ((4063248 : ℕ) : ZMod 8)) =
          (8 : ZMod 8) * ((4063248 : ℕ) : ZMod 8) := by push_cast; ring
      rw [this]; change (0 : ZMod 8) * _ = 0; simp
    have hcardZ : ((8138 : ℕ) : ZMod 8) = 2 := by decide
    rw [h4z, sub_zero, hcardZ] at hid
    have hsumZ : (∑ p ∈ W, (p : ZMod 8)) = (((1 + ∏ p ∈ W, p : ℕ)) : ZMod 8) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_prod]
      linear_combination hid
    have hsumL : (((∑ p ∈ W, p : ℕ)) : ZMod 8) = ∑ p ∈ W, (p : ZMod 8) := by simp [Nat.cast_sum]
    rw [← hsumL] at hsumZ
    exact (ZMod.natCast_eq_natCast_iff _ _ 8).mp hsumZ
  -- 5. Product bounds (all abstract in pow49/pow50; zero literal power evaluation)
  have hW_prod_lo : pow49 < ∏ p ∈ W, p := by
    have hpW0 : (∏ p ∈ W0, p) = 1999993 * ∏ p ∈ B, p := by
      rw [hW0_eq, Finset.prod_insert hn_1999993]
    have hpW : (∏ p ∈ W, p) = 321169 * ∏ p ∈ B, p := Finset.prod_insert hn_321169
    have hcmp : 1999993 < 321169 * 10 := by decide
    have h1 : 1999993 * pow49 < 321169 * (10 * pow49) := by
      calc 1999993 * pow49 < (321169 * 10) * pow49 := Nat.mul_lt_mul_of_pos_right hcmp hpow49_pos
        _ = 321169 * (10 * pow49) := mul_assoc 321169 10 pow49
    have h2 : 321169 * (10 * pow49) < 321169 * (1999993 * ∏ p ∈ B, p) := by
      rw [← hpow50_eq, ← hpW0]
      exact Nat.mul_lt_mul_of_pos_left hW0_prod_lo (by decide)
    have h3 : 1999993 * pow49 < 1999993 * (∏ p ∈ W, p) := by
      have hlt := lt_trans h1 h2
      rwa [mul_left_comm 321169 1999993 (∏ p ∈ B, p), ← hpW] at hlt
    exact Nat.lt_of_mul_lt_mul_left h3
  have hprodG_split : 97387 * (∏ p ∈ G0, p) = ∏ p ∈ G, p :=
    Finset.mul_prod_erase G (fun x => x) h97_G
  have hprodW_eq : 97387 * (∏ p ∈ W, p) = (∏ p ∈ G, p) * mul4 := by
    have hWB : W = insert 321169 B := rfl
    rw [hWB, Finset.prod_insert hn_321169]
    change 97387 * (321169 * (∏ p ∈ insert 321143 (insert 321109 (insert 321073 G0)), p)) =
      (∏ p ∈ G, p) * mul4
    rw [Finset.prod_insert hn_321143, Finset.prod_insert hn_321109, Finset.prod_insert hn_321073]
    have hassoc : ∀ a b c d e f : ℕ,
        a * (e * (d * (c * (b * f)))) = (a * f) * (b * c * d * e) := fun _ _ _ _ _ _ => by ring
    rw [hassoc 97387 321073 321109 321143 321169 (∏ p ∈ G0, p), hprodG_split]
  have hW_prod_hi : (∏ p ∈ W, p) < pow50 := by
    rw [← hprodW_eq] at hprod_hi
    exact Nat.lt_of_mul_lt_mul_left hprod_hi
  have h5_dvd_prodW : 5 ∣ ∏ p ∈ W, p := Finset.dvd_prod_of_mem _ (Finset.mem_insert_of_mem h5_B)
  have hW_cof5 : ((∏ p ∈ W, p) / 5) % 5 = 2 := by
    have hmul5 : 97387 * ((∏ p ∈ W, p) / 5) = (∏ p ∈ G.erase 5, p) * mul4 := by
      have h1 : 5 * (97387 * ((∏ p ∈ W, p) / 5)) = 97387 * (∏ p ∈ W, p) := by
        rw [mul_left_comm 5 97387, Nat.mul_div_cancel' h5_dvd_prodW]
      have h2 : 5 * ((∏ p ∈ G.erase 5, p) * mul4) = (∏ p ∈ G, p) * mul4 := by
        rw [← mul_assoc 5, Finset.mul_prod_erase G (fun x => x) h5_G]
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) (by rw [h1, h2, hprodW_eq])
    have hmod := congrArg (· % 5) hmul5
    rw [Nat.mul_mod 97387, Nat.mul_mod (∏ p ∈ G.erase 5, p), hmod5G] at hmod
    have h97m : 97387 % 5 = 2 := by decide
    have hmul4m : mul4 % 5 = 4 := by decide
    rw [h97m, hmul4m] at hmod
    have h2mod : ∀ x : ℕ, x < 5 → (2 * x) % 5 = 4 → x = 2 := by decide
    exact h2mod _ (Nat.mod_lt _ (by decide)) (by simpa using hmod)
  exact ⟨hW_norm, hW_card, hW_bounds, h3_not_W, hW_sumQ, hW_sumR, hW_exact,
    hk3_W, hW_mod8, hW_prod_lo, hW_prod_hi, hW_cof5⟩

/-- **Unconditional Specification of `W_321169` (`Theorem 3`, Table 2)**:
`smallerCeilingWitness8138` satisfies all seven local Giuga counterexample rules
(with **strict** single-deletion minimality `< 1`), has `40,750` decimal digits
(`10 ^ 40749 < ∏ W_321169 < 10 ^ 40750`), and fails the Giuga cofactor condition at `5`
with `(∏ W_321169 / 5) % 5 = 2`. -/
theorem smallerCeilingWitness8138_spec :
    IsNormalOddPrimeSet smallerCeilingWitness8138 ∧
      smallerCeilingWitness8138.card = 8138 ∧
      (∀ p ∈ smallerCeilingWitness8138, 5 ≤ p ∧ p ≤ 321169) ∧
      3 ∉ smallerCeilingWitness8138 ∧
      (1 : ℚ) < (∑ p ∈ smallerCeilingWitness8138, (1 : ℚ) / (p : ℚ)) ∧
      (1 : ℝ) < (∑ p ∈ smallerCeilingWitness8138, (1 : ℝ) / (p : ℝ)) ∧
      (∀ p ∈ smallerCeilingWitness8138,
        (∑ q ∈ smallerCeilingWitness8138.erase p, (1 : ℝ) / (q : ℝ)) < 1) ∧
      (smallerCeilingWitness8138.filter (fun p => p % 4 = 3)).card = 4032 ∧
      (∑ p ∈ smallerCeilingWitness8138, p) ≡ 1 + (∏ p ∈ smallerCeilingWitness8138, p) [MOD 8] ∧
      10 ^ 40749 < (∏ p ∈ smallerCeilingWitness8138, p) ∧
      (∏ p ∈ smallerCeilingWitness8138, p) < 10 ^ 40750 ∧
      ((∏ p ∈ smallerCeilingWitness8138, p) / 5) % 5 = 2 := by
  have hcore := smallerLight_core (by decide) checkSmallerLight_eq_true
  have hG_eq : packSet 13 8135 packedK8135 = greedySet8135 := rfl
  have hpow50 : (10 ^ 200) ^ 203 * (10 ^ 150) = 10 ^ 40750 := by
    rw [← pow_mul, ← pow_add]
  rw [hG_eq, hpow50] at hcore
  obtain ⟨h5_G, h97_G, hprod_hi, hmod5G⟩ := hcore
  obtain ⟨_, _, hG_bounds, _, _, _, _⟩ := greedySet8135_spec
  obtain ⟨h1, h2, _, h4, _, h6, h7, _, h9, _⟩ := ceilingWitness8138_spec
  have hW0_def : ceilingWitness8138 = ceilingWitnessFrom greedySet8135 := rfl
  rw [hW0_def] at h1 h2 h4 h6 h7 h9
  have hpow50_eq : 10 ^ 40750 = 10 * 10 ^ 40749 := by
    rw [show (40750 : ℕ) = 1 + 40749 by rfl, pow_add, pow_one]
  have hres := smallerLight_extract (G := greedySet8135) (pow49 := 10 ^ 40749) (pow50 := 10 ^ 40750)
    hpow50_eq (Nat.pow_pos (by decide : 0 < 10))
    hG_bounds ⟨h1, h2, h4, h6, h7, h9⟩ h5_G h97_G hprod_hi hmod5G
  have hW_eq : smallerCeilingFrom greedySet8135 = smallerCeilingWitness8138 := rfl
  rw [hW_eq] at hres
  exact hres

end Giuga.MaxLean
