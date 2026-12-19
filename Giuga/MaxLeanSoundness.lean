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
public import Giuga.MaxLeanEngine
public import Giuga.MaxLeanLog

import Mathlib.Tactic

/-!
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Authors: Tyler B. Hughes

# Pure-Kernel Soundness of the Leaf/Core Split Verifier (`Giuga.MaxLeanSoundness`)

Proves 100% unconditionally inside the Lean 4 kernel (`0 sorry`, `0 native_decide`,
standard 3 axioms only):
1. Soundness of the 103-prime bitmask sieve `sieveComp325078` and prefix survivor masks
   `survMaskPrefix`.
2. Exactness of `sumPow2` over `maskOddSet`.
3. Full specification of 4-ary MSB-first `Trie4` (`WF`, `getA`/`getB`, `sumA`/`sumB`,
   `singleton`, `merge`, `checkCap_sound`).
4. Soundness of the disjoint boundary-merging leaf evaluator (`LeafRes.merge_spec`,
   `evalLeafEasy_sound`, `evalLeafCrit_sound`) and core evaluator (`evalCoreEasy_sound`,
   `evalCoreCrit_sound`).
5. Master strict-capacity dual inequality (`split_dual_bound`) and top-level soundness
   theorems `checkEasyLeaf_sound` and `checkCritLeaf_sound`.
-/

@[expose] public section

namespace Giuga.MaxLean

open scoped BigOperators
open Giuga

/-! ### Part 1: Sieve & Survivor Mask Soundness -/

lemma periodicMaskML_eq (q m : ℕ) : periodicMaskML q m = periodicMask q m := rfl

lemma smallOddPrimes103_valid : ∀ q ∈ smallOddPrimes103, 3 ≤ q ∧ Odd q := by
  intro q hq
  have hcheck : smallOddPrimes103.all (fun x => decide (3 ≤ x ∧ x % 2 = 1)) = true := by decide
  have hmem := (List.all_eq_true.mp hcheck) q hq
  simp only [decide_eq_true_eq] at hmem
  exact ⟨hmem.1, Nat.odd_iff.mpr hmem.2⟩

lemma foldl_sieve325078_sound (L : List ℕ) (hL : ∀ q ∈ L, 3 ≤ q ∧ Odd q) :
    ∀ acc k : ℕ,
      (L.foldl (fun a q => a ||| ((periodicMaskML q (162540 / q + 1)) <<< ((q * q - 1) / 2))) acc).testBit k = true →
      acc.testBit k = true ∨ ¬ Nat.Prime (2 * k + 1) := by
  induction L with
  | nil => intro acc k h; exact Or.inl h
  | cons q qs ih =>
    intro acc k h
    simp only [List.foldl_cons] at h
    have hq : 3 ≤ q ∧ Odd q := hL q (List.mem_cons_self ..)
    have hqs : ∀ r ∈ qs, 3 ≤ r ∧ Odd r := fun r hr => hL r (List.mem_cons_of_mem _ hr)
    rcases ih hqs _ k h with hacc | hnotp
    · rw [Nat.testBit_or, Bool.or_eq_true] at hacc
      rcases hacc with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (not_prime_of_testBit_sieveRow hq.1 hq.2 h2)
    · exact Or.inr hnotp

lemma sieveComp325078_false_of_odd_prime {p : ℕ} (hp : Nat.Prime p) (hodd : Odd p) :
    sieveComp325078.testBit ((p - 1) / 2) = false := by
  set k := (p - 1) / 2
  have hp_eq : 2 * k + 1 = p := by rcases hodd with ⟨t, rfl⟩; dsimp only [k]; omega
  cases h : sieveComp325078.testBit k
  · rfl
  · exfalso
    rcases foldl_sieve325078_sound smallOddPrimes103 smallOddPrimes103_valid 0 k h with h0 | hnotp
    · simp at h0
    · exact hnotp (hp_eq ▸ hp)

lemma testBit_killPrime_false {S : Finset ℕ} {s m x : ℕ} (hs1 : 1 ≤ s) (hsS : s ∈ S)
    (hodd : Odd x) (hndvd : ∀ q ∈ S, ¬ (q ∣ x - 1)) :
    (periodicMaskML s m).testBit ((x - 1) / 2) = false := by
  cases h : (periodicMaskML s m).testBit ((x - 1) / 2)
  · rfl
  · exfalso
    rw [periodicMaskML_eq] at h
    have hdvd : s ∣ (x - 1) / 2 := testBit_periodicMask_dvd hs1 m _ h
    have h2 : 2 * ((x - 1) / 2) = x - 1 := by rcases hodd with ⟨t, rfl⟩; omega
    have hsdvd : s ∣ x - 1 := by
      rw [← h2]; exact dvd_mul_of_dvd_right hdvd 2
    exact hndvd s hsS hsdvd

lemma survMaskPrefix_testBit_of_tail {S : Finset ℕ} {loK hiK x : ℕ} {k3 k5 k7 k13 : Bool}
    (hle : loK ≤ hiK)
    (hk3 : k3 = true → 3 ∈ S) (hk5 : k5 = true → 5 ∈ S)
    (hk7 : k7 = true → 7 ∈ S) (hk13 : k13 = true → 13 ∈ S)
    (hTail : IsTailPrime S (2 * loK + 1) x) (hx_lt : x < 2 * hiK + 1) :
    (survMaskPrefix loK hiK k3 k5 k7 k13).testBit ((x - 1) / 2) = true := by
  obtain ⟨hpr, hodd, hge, hndvd⟩ := hTail
  set k := (x - 1) / 2
  have hx_eq : 2 * k + 1 = x := by rcases hodd with ⟨t, rfl⟩; dsimp only [k]; omega
  have hk_lo : loK ≤ k := by omega
  have hk_hi : k < hiK := by omega
  have hfull : (((1 <<< (hiK - loK)) - 1) <<< loK).testBit k = true := by
    rw [Nat.testBit_shiftLeft, testBit_one_shiftLeft_sub_one]
    simp only [hk_lo, decide_true, Bool.true_and, decide_eq_true_eq]
    omega
  have hsieve : sieveComp325078.testBit k = false := sieveComp325078_false_of_odd_prime hpr hodd
  have h3 : (if k3 then periodicMaskML 3 (hiK / 3 + 1) else 0).testBit k = false := by
    cases hk : k3
    · simp
    · exact testBit_killPrime_false (by decide) (hk3 hk) hodd hndvd
  have h5 : (if k5 then periodicMaskML 5 (hiK / 5 + 1) else 0).testBit k = false := by
    cases hk : k5
    · simp
    · exact testBit_killPrime_false (by decide) (hk5 hk) hodd hndvd
  have h7 : (if k7 then periodicMaskML 7 (hiK / 7 + 1) else 0).testBit k = false := by
    cases hk : k7
    · simp
    · exact testBit_killPrime_false (by decide) (hk7 hk) hodd hndvd
  have h13 : (if k13 then periodicMaskML 13 (hiK / 13 + 1) else 0).testBit k = false := by
    cases hk : k13
    · simp
    · exact testBit_killPrime_false (by decide) (hk13 hk) hodd hndvd
  unfold survMaskPrefix
  simp only [Nat.testBit_xor, Nat.testBit_or, hfull, hsieve, h3, h5, h7, h13]
  rfl

lemma survMaskPrefix_lt {loK hiK i : ℕ} {k3 k5 k7 k13 : Bool}
    (htb : (survMaskPrefix loK hiK k3 k5 k7 k13).testBit i = true) :
    loK ≤ i ∧ i < hiK := by
  unfold survMaskPrefix at htb
  rw [Nat.testBit_xor, Nat.testBit_or] at htb
  set kill := sieveComp325078 |||
    (if k3 then periodicMaskML 3 (hiK / 3 + 1) else 0) |||
    (if k5 then periodicMaskML 5 (hiK / 5 + 1) else 0) |||
    (if k7 then periodicMaskML 7 (hiK / 7 + 1) else 0) |||
    (if k13 then periodicMaskML 13 (hiK / 13 + 1) else 0)
  cases hk : kill.testBit i
  · rw [hk, Bool.or_false, Bool.xor_false] at htb
    rw [Nat.testBit_shiftLeft, testBit_one_shiftLeft_sub_one, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq] at htb
    omega
  · rw [hk, Bool.or_true, Bool.xor_self] at htb
    cases htb

/-! ### Part 2: `sumPow2` Exactness -/

lemma sumPow2_eq_sum_maskOddSet (f : ℕ → ℕ) (d : ℕ) :
    ∀ lo mask : ℕ, (∑ p ∈ maskOddSet (2 ^ d) lo mask, f p) = sumPow2 f d lo mask := by
  induction d with
  | zero =>
    intro lo mask
    unfold sumPow2
    have h1 : 2 ^ 0 = 1 := rfl
    rw [h1]
    by_cases htb : mask.testBit 0 = true
    · have hand : ((mask &&& 1) == 1) = true := by rwa [← testBit_zero_eq_and_one]
      have hset : maskOddSet 1 lo mask = {2 * lo + 1} := by
        ext x; rw [mem_maskOddSet_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨i, hi, _, rfl⟩; omega
        · rintro rfl; exact ⟨0, by omega, htb, by omega⟩
      rw [hset, Finset.sum_singleton, hand]; rfl
    · have htb_f : mask.testBit 0 = false := Bool.eq_false_iff.mpr htb
      have hand : ((mask &&& 1) == 1) = false := by rw [← testBit_zero_eq_and_one, htb_f]
      have hset : maskOddSet 1 lo mask = ∅ := by
        ext x; rw [mem_maskOddSet_iff]; simp only [Finset.notMem_empty, iff_false]
        rintro ⟨i, hi, ht, _⟩
        have hi0 : i = 0 := by omega
        rw [hi0, htb_f] at ht; cases ht
      rw [hset, Finset.sum_empty, hand]; rfl
  | succ d ih =>
    intro lo mask
    unfold sumPow2
    by_cases hm0 : mask = 0
    · subst hm0
      have hemp : maskOddSet (2 ^ (d + 1)) lo 0 = ∅ := by
        ext x; rw [mem_maskOddSet_iff]; simp
      simp [hemp]
    · have hm0b : (mask == 0) = false := beq_false_of_ne hm0
      rw [hm0b]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.one_shiftLeft]
      obtain ⟨hdisj, hunion⟩ := maskOddSet_pow2_split d lo mask
      rw [hunion, Finset.sum_union hdisj, ih, ih]

/-! ### Part 3: `Trie4` Specification & `checkCap` Soundness -/

def Trie4.WF : ℕ → Trie4 → Prop
  | _, .zero => True
  | 0, .leaf _ _ => True
  | 0, .node _ _ _ _ => False
  | _ + 1, .leaf _ _ => False
  | d + 1, .node c0 c1 c2 c3 =>
    Trie4.WF d c0 ∧ Trie4.WF d c1 ∧ Trie4.WF d c2 ∧ Trie4.WF d c3

lemma Trie4.wf_zero (d : ℕ) : Trie4.WF d .zero := by cases d <;> trivial

lemma Trie4.getA_zero (d j : ℕ) : Trie4.getA d .zero j = 0 := by cases d <;> rfl

lemma Trie4.getB_zero (d j : ℕ) : Trie4.getB d .zero j = 0 := by cases d <;> rfl

lemma four_pow_eq_two_pow (d : ℕ) : 4 ^ d = 2 ^ (2 * d) := by
  have : (4 : ℕ) = 2 ^ 2 := rfl
  rw [this, ← pow_mul]

lemma shiftRight_two_mul (idx d : ℕ) : idx >>> (2 * d) = idx / 4 ^ d := by
  rw [Nat.shiftRight_eq_div_pow, four_pow_eq_two_pow]

lemma and_mask_two_mul (idx d : ℕ) : idx &&& ((1 <<< (2 * d)) - 1) = idx % 4 ^ d := by
  rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, four_pow_eq_two_pow]

lemma Trie4.wf_singleton (d : ℕ) :
    ∀ idx a b : ℕ, Trie4.WF d (Trie4.singleton d idx a b) := by
  induction d with
  | zero => intro _ _ _; trivial
  | succ d ih =>
    intro idx a b
    unfold Trie4.singleton
    dsimp only
    split_ifs <;> exact ⟨by first | exact ih .. | exact Trie4.wf_zero d,
      by first | exact ih .. | exact Trie4.wf_zero d,
      by first | exact ih .. | exact Trie4.wf_zero d,
      by first | exact ih .. | exact Trie4.wf_zero d⟩

lemma Trie4.sumA_singleton (d : ℕ) :
    ∀ idx a b : ℕ, Trie4.sumA (Trie4.singleton d idx a b) = a := by
  induction d with
  | zero => intro _ _ _; rfl
  | succ d ih =>
    intro idx a b
    unfold Trie4.singleton
    dsimp only
    split_ifs <;> simp [Trie4.sumA, ih]

lemma Trie4.sumB_singleton (d : ℕ) :
    ∀ idx a b : ℕ, Trie4.sumB (Trie4.singleton d idx a b) = b := by
  induction d with
  | zero => intro _ _ _; rfl
  | succ d ih =>
    intro idx a b
    unfold Trie4.singleton
    dsimp only
    split_ifs <;> simp [Trie4.sumB, ih]

lemma Trie4.wf_merge {d : ℕ} {t1 t2 : Trie4} (h1 : Trie4.WF d t1) (h2 : Trie4.WF d t2) :
    Trie4.WF d (Trie4.merge t1 t2) := by
  induction d generalizing t1 t2 with
  | zero =>
    match t1, t2 with
    | .zero, t2 => exact h2
    | .leaf _ _, .zero => exact h1
    | .leaf _ _, .leaf _ _ => trivial
    | .node _ _ _ _, _ => cases h1
    | _, .node _ _ _ _ => cases h2
  | succ d ih =>
    match t1, t2 with
    | .zero, t2 => exact h2
    | .node _ _ _ _, .zero => exact h1
    | .node c0 c1 c2 c3, .node d0 d1 d2 d3 =>
      exact ⟨ih h1.1 h2.1, ih h1.2.1 h2.2.1, ih h1.2.2.1 h2.2.2.1, ih h1.2.2.2 h2.2.2.2⟩
    | .leaf _ _, _ => cases h1
    | _, .leaf _ _ => cases h2

lemma Trie4.sumA_merge {d : ℕ} {t1 t2 : Trie4} (h1 : Trie4.WF d t1) (h2 : Trie4.WF d t2) :
    Trie4.sumA (Trie4.merge t1 t2) = Trie4.sumA t1 + Trie4.sumA t2 := by
  induction d generalizing t1 t2 with
  | zero =>
    match t1, t2 with
    | .zero, t2 => simp [Trie4.merge, Trie4.sumA]
    | .leaf _ _, .zero => simp [Trie4.merge, Trie4.sumA]
    | .leaf _ _, .leaf _ _ => rfl
    | .node _ _ _ _, _ => cases h1
    | _, .node _ _ _ _ => cases h2
  | succ d ih =>
    match t1, t2 with
    | .zero, t2 => simp [Trie4.merge, Trie4.sumA]
    | .node _ _ _ _, .zero => simp [Trie4.merge, Trie4.sumA]
    | .node c0 c1 c2 c3, .node d0 d1 d2 d3 =>
      simp only [Trie4.merge, Trie4.sumA, ih h1.1 h2.1, ih h1.2.1 h2.2.1,
        ih h1.2.2.1 h2.2.2.1, ih h1.2.2.2 h2.2.2.2]
      omega
    | .leaf _ _, _ => cases h1
    | _, .leaf _ _ => cases h2

lemma Trie4.sumB_merge {d : ℕ} {t1 t2 : Trie4} (h1 : Trie4.WF d t1) (h2 : Trie4.WF d t2) :
    Trie4.sumB (Trie4.merge t1 t2) = Trie4.sumB t1 + Trie4.sumB t2 := by
  induction d generalizing t1 t2 with
  | zero =>
    match t1, t2 with
    | .zero, t2 => simp [Trie4.merge, Trie4.sumB]
    | .leaf _ _, .zero => simp [Trie4.merge, Trie4.sumB]
    | .leaf _ _, .leaf _ _ => rfl
    | .node _ _ _ _, _ => cases h1
    | _, .node _ _ _ _ => cases h2
  | succ d ih =>
    match t1, t2 with
    | .zero, t2 => simp [Trie4.merge, Trie4.sumB]
    | .node _ _ _ _, .zero => simp [Trie4.merge, Trie4.sumB]
    | .node c0 c1 c2 c3, .node d0 d1 d2 d3 =>
      simp only [Trie4.merge, Trie4.sumB, ih h1.1 h2.1, ih h1.2.1 h2.2.1,
        ih h1.2.2.1 h2.2.2.1, ih h1.2.2.2 h2.2.2.2]
      omega
    | .leaf _ _, _ => cases h1
    | _, .leaf _ _ => cases h2

lemma Trie4.getA_node (d : ℕ) (c0 c1 c2 c3 : Trie4) (j : ℕ) :
    Trie4.getA (d + 1) (.node c0 c1 c2 c3) j =
      if j / 4 ^ d = 0 then Trie4.getA d c0 (j % 4 ^ d)
      else if j / 4 ^ d = 1 then Trie4.getA d c1 (j % 4 ^ d)
      else if j / 4 ^ d = 2 then Trie4.getA d c2 (j % 4 ^ d)
      else Trie4.getA d c3 (j % 4 ^ d) := by
  conv_lhs => unfold Trie4.getA
  dsimp only
  rw [shiftRight_two_mul, and_mask_two_mul]
  simp only [beq_iff_eq]

lemma Trie4.getB_node (d : ℕ) (c0 c1 c2 c3 : Trie4) (j : ℕ) :
    Trie4.getB (d + 1) (.node c0 c1 c2 c3) j =
      if j / 4 ^ d = 0 then Trie4.getB d c0 (j % 4 ^ d)
      else if j / 4 ^ d = 1 then Trie4.getB d c1 (j % 4 ^ d)
      else if j / 4 ^ d = 2 then Trie4.getB d c2 (j % 4 ^ d)
      else Trie4.getB d c3 (j % 4 ^ d) := by
  conv_lhs => unfold Trie4.getB
  dsimp only
  rw [shiftRight_two_mul, and_mask_two_mul]
  simp only [beq_iff_eq]

lemma Trie4.getA_singleton (d : ℕ) :
    ∀ {idx j : ℕ} (a b : ℕ), idx < 4 ^ d → j < 4 ^ d →
      Trie4.getA d (Trie4.singleton d idx a b) j = if j = idx then a else 0 := by
  induction d with
  | zero =>
    intro idx j a b hi hj
    have : idx = 0 := by simp at hi; omega
    have : j = 0 := by simp at hj; omega
    subst_vars; rfl
  | succ d ih =>
    intro idx j a b hi hj
    have h4 : 4 ^ (d + 1) = 4 * 4 ^ d := by rw [pow_succ, mul_comm]
    have h4pos : 0 < 4 ^ d := by positivity
    set qi := idx / 4 ^ d
    set ri := idx % 4 ^ d
    set qj := j / 4 ^ d
    set rj := j % 4 ^ d
    have hqi_lt : qi < 4 := Nat.div_lt_of_lt_mul (by omega)
    have hqj_lt : qj < 4 := Nat.div_lt_of_lt_mul (by omega)
    have hri_lt : ri < 4 ^ d := Nat.mod_lt idx h4pos
    have hrj_lt : rj < 4 ^ d := Nat.mod_lt j h4pos
    have heq_iff : (j = idx) ↔ (qj = qi ∧ rj = ri) := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨hd, hm⟩
        have h1 : 4 ^ d * qj + rj = j := Nat.div_add_mod j (4 ^ d)
        have h2 : 4 ^ d * qi + ri = idx := Nat.div_add_mod idx (4 ^ d)
        rw [hd, hm] at h1; omega
    have hsing : Trie4.singleton (d + 1) idx a b =
        if qi = 0 then .node (Trie4.singleton d ri a b) .zero .zero .zero
        else if qi = 1 then .node .zero (Trie4.singleton d ri a b) .zero .zero
        else if qi = 2 then .node .zero .zero (Trie4.singleton d ri a b) .zero
        else .node .zero .zero .zero (Trie4.singleton d ri a b) := by
      conv_lhs => unfold Trie4.singleton
      dsimp only
      rw [shiftRight_two_mul, and_mask_two_mul]
      simp only [beq_iff_eq]; rfl
    rw [hsing]
    have hq_cases : qi = 0 ∨ qi = 1 ∨ qi = 2 ∨ qi = 3 := by
      generalize qi = x at hqi_lt ⊢; omega
    have hqj_cases : qj = 0 ∨ qj = 1 ∨ qj = 2 ∨ qj = 3 := by
      generalize qj = x at hqj_lt ⊢; omega
    rcases hq_cases with hqi | hqi | hqi | hqi <;>
      rcases hqj_cases with hqj | hqj | hqj | hqj
    all_goals
      simp only [hqi, ↓reduceIte, Nat.reduceEqDiff]
      rw [Trie4.getA_node]
      change (if qj = 0 then _ else if qj = 1 then _ else if qj = 2 then _ else _) = _
      simp only [hqj, ↓reduceIte, Nat.reduceEqDiff, Trie4.getA_zero]
      try rw [ih a b hri_lt hrj_lt]
      by_cases hr : rj = ri <;> simp [hr, heq_iff, hqi, hqj]

lemma Trie4.getB_singleton (d : ℕ) :
    ∀ {idx j : ℕ} (a b : ℕ), idx < 4 ^ d → j < 4 ^ d →
      Trie4.getB d (Trie4.singleton d idx a b) j = if j = idx then b else 0 := by
  induction d with
  | zero =>
    intro idx j a b hi hj
    have : idx = 0 := by simp at hi; omega
    have : j = 0 := by simp at hj; omega
    subst_vars; rfl
  | succ d ih =>
    intro idx j a b hi hj
    have h4 : 4 ^ (d + 1) = 4 * 4 ^ d := by rw [pow_succ, mul_comm]
    have h4pos : 0 < 4 ^ d := by positivity
    set qi := idx / 4 ^ d
    set ri := idx % 4 ^ d
    set qj := j / 4 ^ d
    set rj := j % 4 ^ d
    have hqi_lt : qi < 4 := Nat.div_lt_of_lt_mul (by omega)
    have hqj_lt : qj < 4 := Nat.div_lt_of_lt_mul (by omega)
    have hri_lt : ri < 4 ^ d := Nat.mod_lt idx h4pos
    have hrj_lt : rj < 4 ^ d := Nat.mod_lt j h4pos
    have heq_iff : (j = idx) ↔ (qj = qi ∧ rj = ri) := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨hd, hm⟩
        have h1 : 4 ^ d * qj + rj = j := Nat.div_add_mod j (4 ^ d)
        have h2 : 4 ^ d * qi + ri = idx := Nat.div_add_mod idx (4 ^ d)
        rw [hd, hm] at h1; omega
    have hsing : Trie4.singleton (d + 1) idx a b =
        if qi = 0 then .node (Trie4.singleton d ri a b) .zero .zero .zero
        else if qi = 1 then .node .zero (Trie4.singleton d ri a b) .zero .zero
        else if qi = 2 then .node .zero .zero (Trie4.singleton d ri a b) .zero
        else .node .zero .zero .zero (Trie4.singleton d ri a b) := by
      conv_lhs => unfold Trie4.singleton
      dsimp only
      rw [shiftRight_two_mul, and_mask_two_mul]
      simp only [beq_iff_eq]; rfl
    rw [hsing]
    have hq_cases : qi = 0 ∨ qi = 1 ∨ qi = 2 ∨ qi = 3 := by
      generalize qi = x at hqi_lt ⊢; omega
    have hqj_cases : qj = 0 ∨ qj = 1 ∨ qj = 2 ∨ qj = 3 := by
      generalize qj = x at hqj_lt ⊢; omega
    rcases hq_cases with hqi | hqi | hqi | hqi <;>
      rcases hqj_cases with hqj | hqj | hqj | hqj
    all_goals
      simp only [hqi, ↓reduceIte, Nat.reduceEqDiff]
      rw [Trie4.getB_node]
      change (if qj = 0 then _ else if qj = 1 then _ else if qj = 2 then _ else _) = _
      simp only [hqj, ↓reduceIte, Nat.reduceEqDiff, Trie4.getB_zero]
      try rw [ih a b hri_lt hrj_lt]
      by_cases hr : rj = ri <;> simp [hr, heq_iff, hqi, hqj]

lemma Trie4.getA_merge {d : ℕ} {t1 t2 : Trie4} (h1 : Trie4.WF d t1) (h2 : Trie4.WF d t2) (j : ℕ) :
    Trie4.getA d (Trie4.merge t1 t2) j = Trie4.getA d t1 j + Trie4.getA d t2 j := by
  induction d generalizing t1 t2 j with
  | zero =>
    match t1, t2 with
    | .zero, t2 => simp [Trie4.merge, Trie4.getA]
    | .leaf _ _, .zero => simp [Trie4.merge, Trie4.getA]
    | .leaf _ _, .leaf _ _ => rfl
    | .node _ _ _ _, _ => cases h1
    | _, .node _ _ _ _ => cases h2
  | succ d ih =>
    match t1, t2 with
    | .zero, t2 => simp [Trie4.merge, Trie4.getA]
    | .node _ _ _ _, .zero => simp [Trie4.merge, Trie4.getA]
    | .node c0 c1 c2 c3, .node d0 d1 d2 d3 =>
      simp only [Trie4.merge, Trie4.getA]
      split_ifs
      · exact ih h1.1 h2.1 _
      · exact ih h1.2.1 h2.2.1 _
      · exact ih h1.2.2.1 h2.2.2.1 _
      · exact ih h1.2.2.2 h2.2.2.2 _
    | .leaf _ _, _ => cases h1
    | _, .leaf _ _ => cases h2

lemma Trie4.getB_merge {d : ℕ} {t1 t2 : Trie4} (h1 : Trie4.WF d t1) (h2 : Trie4.WF d t2) (j : ℕ) :
    Trie4.getB d (Trie4.merge t1 t2) j = Trie4.getB d t1 j + Trie4.getB d t2 j := by
  induction d generalizing t1 t2 j with
  | zero =>
    match t1, t2 with
    | .zero, t2 => simp [Trie4.merge, Trie4.getB]
    | .leaf _ _, .zero => simp [Trie4.merge, Trie4.getB]
    | .leaf _ _, .leaf _ _ => rfl
    | .node _ _ _ _, _ => cases h1
    | _, .node _ _ _ _ => cases h2
  | succ d ih =>
    match t1, t2 with
    | .zero, t2 => simp [Trie4.merge, Trie4.getB]
    | .node _ _ _ _, .zero => simp [Trie4.merge, Trie4.getB]
    | .node c0 c1 c2 c3, .node d0 d1 d2 d3 =>
      simp only [Trie4.merge, Trie4.getB]
      split_ifs
      · exact ih h1.1 h2.1 _
      · exact ih h1.2.1 h2.2.1 _
      · exact ih h1.2.2.1 h2.2.2.1 _
      · exact ih h1.2.2.2 h2.2.2.2 _
    | .leaf _ _, _ => cases h1
    | _, .leaf _ _ => cases h2

/-- Splitting `maskOddSet (4^(d+1)) lo mask` into four disjoint quarters of width `4^d`. -/
lemma maskOddSet_pow4_split (d lo mask : ℕ) :
    let step := 4 ^ d
    let msk := 2 ^ step - 1
    let m0 := mask &&& msk
    let r1 := mask >>> step
    let m1 := r1 &&& msk
    let r2 := r1 >>> step
    let m2 := r2 &&& msk
    let m3 := r2 >>> step
    let S0 := maskOddSet step lo m0
    let S1 := maskOddSet step (lo + step) m1
    let S2 := maskOddSet step (lo + 2 * step) m2
    let S3 := maskOddSet step (lo + 3 * step) m3
    Disjoint S0 S1 ∧ Disjoint (S0 ∪ S1) S2 ∧ Disjoint (S0 ∪ S1 ∪ S2) S3 ∧
      maskOddSet (4 ^ (d + 1)) lo mask = S0 ∪ S1 ∪ S2 ∪ S3 := by
  dsimp only
  set step := 4 ^ d
  set msk := 2 ^ step - 1
  have hstep_pos : 0 < step := by positivity
  have h4 : 4 ^ (d + 1) = 4 * step := by rw [pow_succ, mul_comm]
  have hdisj : ∀ a b mA mB, a + step ≤ b →
      Disjoint (maskOddSet step a mA) (maskOddSet step b mB) := by
    intro a b mA mB hab
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases mem_maskOddSet_iff.mp hxA with ⟨i, hi, _, rfl⟩
    rcases mem_maskOddSet_iff.mp hxB with ⟨j, _, _, heq⟩
    omega
  refine ⟨hdisj _ _ _ _ (by omega),
    Finset.disjoint_union_left.mpr ⟨hdisj _ _ _ _ (by omega), hdisj _ _ _ _ (by omega)⟩,
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨hdisj _ _ _ _ (by omega), hdisj _ _ _ _ (by omega)⟩, hdisj _ _ _ _ (by omega)⟩, ?_⟩
  ext x
  simp only [Finset.mem_union, mem_maskOddSet_iff]
  constructor
  · rintro ⟨i, hi, htb, rfl⟩
    have hi4 : i < 4 * step := by omega
    rcases lt_or_ge i step with h0 | hge1
    · left; left; left
      refine ⟨i, h0, ?_, rfl⟩
      rw [Nat.testBit_and, htb, Nat.testBit_two_pow_sub_one, decide_eq_true_eq.mpr h0, Bool.true_and]
    · rcases lt_or_ge i (2 * step) with h1 | hge2
      · left; left; right
        refine ⟨i - step, by omega, ?_, by omega⟩
        rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
        have hadd : step + (i - step) = i := by omega
        rw [hadd, htb, decide_eq_true_eq.mpr (by omega), Bool.true_and]
      · rcases lt_or_ge i (3 * step) with h2 | hge3
        · left; right
          refine ⟨i - 2 * step, by omega, ?_, by omega⟩
          rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
            Nat.testBit_two_pow_sub_one]
          have hadd : step + (step + (i - 2 * step)) = i := by omega
          rw [hadd, htb, decide_eq_true_eq.mpr (by omega), Bool.true_and]
        · right
          refine ⟨i - 3 * step, by omega, ?_, by omega⟩
          rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
          have hadd : step + (step + (step + (i - 3 * step))) = i := by omega
          rwa [hadd]
  · rintro (((⟨i, hi, htb, rfl⟩ | ⟨i, hi, htb, rfl⟩) | ⟨i, hi, htb, rfl⟩) | ⟨i, hi, htb, rfl⟩)
    · rw [Nat.testBit_and, Bool.and_eq_true] at htb
      exact ⟨i, by omega, htb.1, rfl⟩
    · rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at htb
      exact ⟨step + i, by omega, htb.1, by omega⟩
    · rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight, Nat.testBit_shiftRight] at htb
      have hadd : step + (step + i) = 2 * step + i := by omega
      rw [hadd] at htb
      exact ⟨2 * step + i, by omega, htb.1, by omega⟩
    · rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight] at htb
      have hadd : step + (step + (step + i)) = 3 * step + i := by omega
      rw [hadd] at htb
      exact ⟨3 * step + i, by omega, htb, by omega⟩

/-- **Full Soundness of `Trie4.checkCap`**:
When `Trie4.checkCap wA wB d lo allowMask t = true`, `t` is well-formed at depth `d`,
bounded pointwise by `(wA, wB)`, zero outside `allowMask`, and sums over `maskOddSet`
to `(Trie4.sumA t, Trie4.sumB t)`. -/
theorem Trie4.checkCap_sound (wA wB : ℕ → ℕ) (d : ℕ) :
    ∀ lo allowMask : ℕ, ∀ t : Trie4,
      Trie4.checkCap wA wB d lo allowMask t = true →
      Trie4.WF d t ∧
      (∀ j < 4 ^ d, Trie4.getA d t j ≤ wA (2 * (lo + j) + 1) ∧
        Trie4.getB d t j ≤ wB (2 * (lo + j) + 1)) ∧
      (∀ j < 4 ^ d, allowMask.testBit j = false →
        Trie4.getA d t j = 0 ∧ Trie4.getB d t j = 0) ∧
      (∑ x ∈ maskOddSet (4 ^ d) lo allowMask, Trie4.getA d t ((x - 1) / 2 - lo)) = Trie4.sumA t ∧
      (∑ x ∈ maskOddSet (4 ^ d) lo allowMask, Trie4.getB d t ((x - 1) / 2 - lo)) = Trie4.sumB t := by
  induction d with
  | zero =>
    intro lo allowMask t hc
    match t with
    | .zero =>
      refine ⟨trivial, fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ _ _ => ⟨rfl, rfl⟩,
        by simp [Trie4.getA, Trie4.sumA], by simp [Trie4.getB, Trie4.sumB]⟩
    | .node _ _ _ _ => cases hc
    | .leaf a b =>
      unfold Trie4.checkCap at hc
      simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hc
      rcases hc with ⟨⟨hand, ha⟩, hb⟩
      have htb0 : allowMask.testBit 0 = true := by
        rw [testBit_zero_eq_and_one, beq_iff_eq]; exact hand
      have hset : maskOddSet (4 ^ 0) lo allowMask = {2 * lo + 1} := by
        ext x; rw [mem_maskOddSet_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨i, hi, _, rfl⟩; have hi0 : i = 0 := by simp at hi; omega
          subst hi0; rfl
        · rintro rfl; exact ⟨0, by decide, htb0, by omega⟩
      refine ⟨trivial, ?_, ?_, ?_, ?_⟩
      · intro j hj
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; simpa [Trie4.getA, Trie4.getB] using ⟨ha, hb⟩
      · intro j hj hf
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; rw [htb0] at hf; cases hf
      · rw [hset, Finset.sum_singleton]; rfl
      · rw [hset, Finset.sum_singleton]; rfl
  | succ d ih =>
    intro lo allowMask t hc
    match t with
    | .zero =>
      refine ⟨Trie4.wf_zero _, fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩,
        fun _ _ _ => ⟨Trie4.getA_zero _ _, Trie4.getB_zero _ _⟩,
        by simp [Trie4.getA_zero, Trie4.sumA], by simp [Trie4.getB_zero, Trie4.sumB]⟩
    | .leaf _ _ => cases hc
    | .node c0 c1 c2 c3 =>
      unfold Trie4.checkCap at hc
      simp only [Nat.one_shiftLeft, ← four_pow_eq_two_pow, Bool.and_eq_true] at hc
      rcases hc with ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩
      set step := 4 ^ d
      set msk := 2 ^ step - 1
      set m0 := allowMask &&& msk
      set r1 := allowMask >>> step
      set m1 := r1 &&& msk
      set r2 := r1 >>> step
      set m2 := r2 &&& msk
      set m3 := r2 >>> step
      obtain ⟨wf0, cap0, zero0, sumA0, sumB0⟩ := ih lo m0 c0 hc0
      obtain ⟨wf1, cap1, zero1, sumA1, sumB1⟩ := ih (lo + step) m1 c1 hc1
      obtain ⟨wf2, cap2, zero2, sumA2, sumB2⟩ := ih (lo + 2 * step) m2 c2 hc2
      obtain ⟨wf3, cap3, zero3, sumA3, sumB3⟩ := ih (lo + 3 * step) m3 c3 hc3
      have hstep_pos : 0 < step := by positivity
      have h4 : 4 ^ (d + 1) = 4 * step := by rw [pow_succ, mul_comm]
      have hgetA : ∀ j < 4 ^ (d + 1),
          Trie4.getA (d + 1) (.node c0 c1 c2 c3) j =
            if j < step then Trie4.getA d c0 j
            else if j < 2 * step then Trie4.getA d c1 (j - step)
            else if j < 3 * step then Trie4.getA d c2 (j - 2 * step)
            else Trie4.getA d c3 (j - 3 * step) := by
        intro j hj
        rw [Trie4.getA_node]
        change (if j / step = 0 then Trie4.getA d c0 (j % step)
          else if j / step = 1 then Trie4.getA d c1 (j % step)
          else if j / step = 2 then Trie4.getA d c2 (j % step)
          else Trie4.getA d c3 (j % step)) = _
        rcases lt_or_ge j step with h0 | h1
        · rw [Nat.div_eq_of_lt h0, Nat.mod_eq_of_lt h0]; simp [h0]
        · rcases lt_or_ge j (2 * step) with h1' | h2
          · have hjeq : j = step * 1 + (j - step) := by omega
            have hd : j / step = 1 := by
              conv_lhs => rw [hjeq]
              rw [Nat.mul_add_div hstep_pos, Nat.div_eq_of_lt (by omega)]
            have hm : j % step = j - step := by
              conv_lhs => rw [hjeq]
              rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            rw [hd, hm]; simp [not_lt.mpr h1, h1']
          · rcases lt_or_ge j (3 * step) with h2' | h3
            · have hjeq : j = step * 2 + (j - 2 * step) := by omega
              have hd : j / step = 2 := by
                conv_lhs => rw [hjeq]
                rw [Nat.mul_add_div hstep_pos, Nat.div_eq_of_lt (by omega)]
              have hm : j % step = j - 2 * step := by
                conv_lhs => rw [hjeq]
                rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              rw [hd, hm]; simp [not_lt.mpr (by omega : step ≤ j), not_lt.mpr h2, h2']
            · have hjeq : j = step * 3 + (j - 3 * step) := by omega
              have hd : j / step = 3 := by
                conv_lhs => rw [hjeq]
                rw [Nat.mul_add_div hstep_pos, Nat.div_eq_of_lt (by omega)]
              have hm : j % step = j - 3 * step := by
                conv_lhs => rw [hjeq]
                rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              rw [hd, hm]; simp [not_lt.mpr (by omega : step ≤ j),
                not_lt.mpr (by omega : 2 * step ≤ j), not_lt.mpr h3]
      have hgetB : ∀ j < 4 ^ (d + 1),
          Trie4.getB (d + 1) (.node c0 c1 c2 c3) j =
            if j < step then Trie4.getB d c0 j
            else if j < 2 * step then Trie4.getB d c1 (j - step)
            else if j < 3 * step then Trie4.getB d c2 (j - 2 * step)
            else Trie4.getB d c3 (j - 3 * step) := by
        intro j hj
        rw [Trie4.getB_node]
        change (if j / step = 0 then Trie4.getB d c0 (j % step)
          else if j / step = 1 then Trie4.getB d c1 (j % step)
          else if j / step = 2 then Trie4.getB d c2 (j % step)
          else Trie4.getB d c3 (j % step)) = _
        rcases lt_or_ge j step with h0 | h1
        · rw [Nat.div_eq_of_lt h0, Nat.mod_eq_of_lt h0]; simp [h0]
        · rcases lt_or_ge j (2 * step) with h1' | h2
          · have hjeq : j = step * 1 + (j - step) := by omega
            have hd : j / step = 1 := by
              conv_lhs => rw [hjeq]
              rw [Nat.mul_add_div hstep_pos, Nat.div_eq_of_lt (by omega)]
            have hm : j % step = j - step := by
              conv_lhs => rw [hjeq]
              rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            rw [hd, hm]; simp [not_lt.mpr h1, h1']
          · rcases lt_or_ge j (3 * step) with h2' | h3
            · have hjeq : j = step * 2 + (j - 2 * step) := by omega
              have hd : j / step = 2 := by
                conv_lhs => rw [hjeq]
                rw [Nat.mul_add_div hstep_pos, Nat.div_eq_of_lt (by omega)]
              have hm : j % step = j - 2 * step := by
                conv_lhs => rw [hjeq]
                rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              rw [hd, hm]; simp [not_lt.mpr (by omega : step ≤ j), not_lt.mpr h2, h2']
            · have hjeq : j = step * 3 + (j - 3 * step) := by omega
              have hd : j / step = 3 := by
                conv_lhs => rw [hjeq]
                rw [Nat.mul_add_div hstep_pos, Nat.div_eq_of_lt (by omega)]
              have hm : j % step = j - 3 * step := by
                conv_lhs => rw [hjeq]
                rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
              rw [hd, hm]; simp [not_lt.mpr (by omega : step ≤ j),
                not_lt.mpr (by omega : 2 * step ≤ j), not_lt.mpr h3]
      refine ⟨⟨wf0, wf1, wf2, wf3⟩, ?_, ?_, ?_, ?_⟩
      · intro j hj
        rw [hgetA j hj, hgetB j hj]
        rcases lt_or_ge j step with h0 | h1
        · simp only [h0, ↓reduceIte]; exact cap0 j h0
        · rcases lt_or_ge j (2 * step) with h1' | h2
          · simp only [not_lt.mpr h1, h1', ↓reduceIte]
            have hadd : lo + step + (j - step) = lo + j := by omega
            simpa [hadd] using cap1 (j - step) (by omega)
          · rcases lt_or_ge j (3 * step) with h2' | h3
            · simp only [not_lt.mpr (by omega : step ≤ j), not_lt.mpr h2, h2', ↓reduceIte]
              have hadd : lo + 2 * step + (j - 2 * step) = lo + j := by omega
              simpa [hadd] using cap2 (j - 2 * step) (by omega)
            · simp only [not_lt.mpr (by omega : step ≤ j), not_lt.mpr (by omega : 2 * step ≤ j),
                not_lt.mpr h3, ↓reduceIte]
              have hadd : lo + 3 * step + (j - 3 * step) = lo + j := by omega
              simpa [hadd] using cap3 (j - 3 * step) (by omega)
      · intro j hj hf
        rw [hgetA j hj, hgetB j hj]
        rcases lt_or_ge j step with h0 | h1
        · simp only [h0, ↓reduceIte]
          apply zero0 j h0
          rw [Nat.testBit_and, hf, Bool.false_and]
        · rcases lt_or_ge j (2 * step) with h1' | h2
          · simp only [not_lt.mpr h1, h1', ↓reduceIte]
            apply zero1 (j - step) (by omega)
            rw [Nat.testBit_and, Nat.testBit_shiftRight]
            have hadd : step + (j - step) = j := by omega
            rw [hadd, hf, Bool.false_and]
          · rcases lt_or_ge j (3 * step) with h2' | h3
            · simp only [not_lt.mpr (by omega : step ≤ j), not_lt.mpr h2, h2', ↓reduceIte]
              apply zero2 (j - 2 * step) (by omega)
              rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
              have hadd : step + (step + (j - 2 * step)) = j := by omega
              rw [hadd, hf, Bool.false_and]
            · simp only [not_lt.mpr (by omega : step ≤ j), not_lt.mpr (by omega : 2 * step ≤ j),
                not_lt.mpr h3, ↓reduceIte]
              apply zero3 (j - 3 * step) (by omega)
              rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
              have hadd : step + (step + (step + (j - 3 * step))) = j := by omega
              rwa [hadd]
      · obtain ⟨hd01, hd012, hd0123, hunion⟩ := maskOddSet_pow4_split d lo allowMask
        rw [hunion, Finset.sum_union hd0123, Finset.sum_union hd012, Finset.sum_union hd01]
        have hS0 : (∑ x ∈ maskOddSet step lo m0, Trie4.getA (d + 1) (.node c0 c1 c2 c3) ((x - 1) / 2 - lo)) =
            ∑ x ∈ maskOddSet step lo m0, Trie4.getA d c0 ((x - 1) / 2 - lo) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases mem_maskOddSet_iff.mp hx with ⟨i, hi, _, rfl⟩
          have hsub : (2 * (lo + i) + 1 - 1) / 2 - lo = i := by omega
          rw [hsub, hgetA i (by omega)]; simp [hi]
        have hS1 : (∑ x ∈ maskOddSet step (lo + step) m1, Trie4.getA (d + 1) (.node c0 c1 c2 c3) ((x - 1) / 2 - lo)) =
            ∑ x ∈ maskOddSet step (lo + step) m1, Trie4.getA d c1 ((x - 1) / 2 - (lo + step)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases mem_maskOddSet_iff.mp hx with ⟨i, hi, _, rfl⟩
          have hsub1 : (2 * (lo + step + i) + 1 - 1) / 2 - lo = step + i := by omega
          have hsub2 : (2 * (lo + step + i) + 1 - 1) / 2 - (lo + step) = i := by omega
          rw [hsub1, hsub2, hgetA (step + i) (by omega)]
          have hge : ¬ (step + i < step) := by omega
          have hlt : step + i < 2 * step := by omega
          simp [hge, hlt]
        have hS2 : (∑ x ∈ maskOddSet step (lo + 2 * step) m2, Trie4.getA (d + 1) (.node c0 c1 c2 c3) ((x - 1) / 2 - lo)) =
            ∑ x ∈ maskOddSet step (lo + 2 * step) m2, Trie4.getA d c2 ((x - 1) / 2 - (lo + 2 * step)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases mem_maskOddSet_iff.mp hx with ⟨i, hi, _, rfl⟩
          have hsub1 : (2 * (lo + 2 * step + i) + 1 - 1) / 2 - lo = 2 * step + i := by omega
          have hsub2 : (2 * (lo + 2 * step + i) + 1 - 1) / 2 - (lo + 2 * step) = i := by omega
          rw [hsub1, hsub2, hgetA (2 * step + i) (by omega)]
          have h1 : ¬ (2 * step + i < step) := by omega
          have h2 : ¬ (2 * step + i < 2 * step) := by omega
          have h3 : 2 * step + i < 3 * step := by omega
          simp [h1, h2, h3]
        have hS3 : (∑ x ∈ maskOddSet step (lo + 3 * step) m3, Trie4.getA (d + 1) (.node c0 c1 c2 c3) ((x - 1) / 2 - lo)) =
            ∑ x ∈ maskOddSet step (lo + 3 * step) m3, Trie4.getA d c3 ((x - 1) / 2 - (lo + 3 * step)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases mem_maskOddSet_iff.mp hx with ⟨i, hi, _, rfl⟩
          have hsub1 : (2 * (lo + 3 * step + i) + 1 - 1) / 2 - lo = 3 * step + i := by omega
          have hsub2 : (2 * (lo + 3 * step + i) + 1 - 1) / 2 - (lo + 3 * step) = i := by omega
          rw [hsub1, hsub2, hgetA (3 * step + i) (by omega)]
          have h1 : ¬ (3 * step + i < step) := by omega
          have h2 : ¬ (3 * step + i < 2 * step) := by omega
          have h3 : ¬ (3 * step + i < 3 * step) := by omega
          simp [h1, h2, h3]
        rw [hS0, hS1, hS2, hS3, sumA0, sumA1, sumA2, sumA3]; rfl
      · obtain ⟨hd01, hd012, hd0123, hunion⟩ := maskOddSet_pow4_split d lo allowMask
        rw [hunion, Finset.sum_union hd0123, Finset.sum_union hd012, Finset.sum_union hd01]
        have hS0 : (∑ x ∈ maskOddSet step lo m0, Trie4.getB (d + 1) (.node c0 c1 c2 c3) ((x - 1) / 2 - lo)) =
            ∑ x ∈ maskOddSet step lo m0, Trie4.getB d c0 ((x - 1) / 2 - lo) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases mem_maskOddSet_iff.mp hx with ⟨i, hi, _, rfl⟩
          have hsub : (2 * (lo + i) + 1 - 1) / 2 - lo = i := by omega
          rw [hsub, hgetB i (by omega)]; simp [hi]
        have hS1 : (∑ x ∈ maskOddSet step (lo + step) m1, Trie4.getB (d + 1) (.node c0 c1 c2 c3) ((x - 1) / 2 - lo)) =
            ∑ x ∈ maskOddSet step (lo + step) m1, Trie4.getB d c1 ((x - 1) / 2 - (lo + step)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases mem_maskOddSet_iff.mp hx with ⟨i, hi, _, rfl⟩
          have hsub1 : (2 * (lo + step + i) + 1 - 1) / 2 - lo = step + i := by omega
          have hsub2 : (2 * (lo + step + i) + 1 - 1) / 2 - (lo + step) = i := by omega
          rw [hsub1, hsub2, hgetB (step + i) (by omega)]
          have hge : ¬ (step + i < step) := by omega
          have hlt : step + i < 2 * step := by omega
          simp [hge, hlt]
        have hS2 : (∑ x ∈ maskOddSet step (lo + 2 * step) m2, Trie4.getB (d + 1) (.node c0 c1 c2 c3) ((x - 1) / 2 - lo)) =
            ∑ x ∈ maskOddSet step (lo + 2 * step) m2, Trie4.getB d c2 ((x - 1) / 2 - (lo + 2 * step)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases mem_maskOddSet_iff.mp hx with ⟨i, hi, _, rfl⟩
          have hsub1 : (2 * (lo + 2 * step + i) + 1 - 1) / 2 - lo = 2 * step + i := by omega
          have hsub2 : (2 * (lo + 2 * step + i) + 1 - 1) / 2 - (lo + 2 * step) = i := by omega
          rw [hsub1, hsub2, hgetB (2 * step + i) (by omega)]
          have h1 : ¬ (2 * step + i < step) := by omega
          have h2 : ¬ (2 * step + i < 2 * step) := by omega
          have h3 : 2 * step + i < 3 * step := by omega
          simp [h1, h2, h3]
        have hS3 : (∑ x ∈ maskOddSet step (lo + 3 * step) m3, Trie4.getB (d + 1) (.node c0 c1 c2 c3) ((x - 1) / 2 - lo)) =
            ∑ x ∈ maskOddSet step (lo + 3 * step) m3, Trie4.getB d c3 ((x - 1) / 2 - (lo + 3 * step)) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases mem_maskOddSet_iff.mp hx with ⟨i, hi, _, rfl⟩
          have hsub1 : (2 * (lo + 3 * step + i) + 1 - 1) / 2 - lo = 3 * step + i := by omega
          have hsub2 : (2 * (lo + 3 * step + i) + 1 - 1) / 2 - (lo + 3 * step) = i := by omega
          rw [hsub1, hsub2, hgetB (3 * step + i) (by omega)]
          have h1 : ¬ (3 * step + i < step) := by omega
          have h2 : ¬ (3 * step + i < 2 * step) := by omega
          have h3 : ¬ (3 * step + i < 3 * step) := by omega
          simp [h1, h2, h3]
        rw [hS0, hS1, hS2, hS3, sumB0, sumB1, sumB2, sumB3]; rfl

/-! ### Part 4: Disjoint Boundary-Merging `LeafRes` & `CoreRes` Soundness -/

def LeafRes.WF (td : ℕ) (s : LeafRes) : Prop :=
  Trie4.WF td s.midTrie ∧
  s.qFirst ≤ s.qLast ∧
  s.qLast < 4 ^ td ∧
  (s.qFirst = s.qLast → s.midTrie = .zero ∧ s.lastA = 0 ∧ s.lastB = 0) ∧
  (∀ i, s.rMask.testBit i = true → i < 4 ^ td)

lemma LeafRes.toTrie_wf {td : ℕ} {s : LeafRes} (h : LeafRes.WF td s) :
    Trie4.WF td (s.toTrie td) := by
  unfold LeafRes.toTrie
  split_ifs
  · exact Trie4.wf_merge (Trie4.wf_singleton td ..) h.1
  · exact Trie4.wf_merge (Trie4.wf_merge (Trie4.wf_singleton td ..) h.1) (Trie4.wf_singleton td ..)

lemma LeafRes.getA_toTrie {td : ℕ} {s : LeafRes} (h : LeafRes.WF td s) {k : ℕ} (hk : k < 4 ^ td) :
    Trie4.getA td (s.toTrie td) k =
      (if k = s.qFirst then s.firstA else 0) + Trie4.getA td s.midTrie k +
        (if s.qFirst = s.qLast then 0 else if k = s.qLast then s.lastA else 0) := by
  unfold LeafRes.toTrie
  have hqf : s.qFirst < 4 ^ td := lt_of_le_of_lt h.2.1 h.2.2.1
  have hql : s.qLast < 4 ^ td := h.2.2.1
  by_cases heq : s.qFirst = s.qLast
  · simp only [heq, beq_self_eq_true, ↓reduceIte, add_zero]
    rw [Trie4.getA_merge (Trie4.wf_singleton td ..) h.1,
      Trie4.getA_singleton td s.firstA s.firstB hql hk]
  · have hb : (s.qFirst == s.qLast) = false := beq_false_of_ne heq
    simp only [hb, Bool.false_eq_true, ↓reduceIte, heq]
    rw [Trie4.getA_merge (Trie4.wf_merge (Trie4.wf_singleton td ..) h.1) (Trie4.wf_singleton td ..),
      Trie4.getA_merge (Trie4.wf_singleton td ..) h.1,
      Trie4.getA_singleton td s.firstA s.firstB hqf hk,
      Trie4.getA_singleton td s.lastA s.lastB hql hk]

lemma LeafRes.getB_toTrie {td : ℕ} {s : LeafRes} (h : LeafRes.WF td s) {k : ℕ} (hk : k < 4 ^ td) :
    Trie4.getB td (s.toTrie td) k =
      (if k = s.qFirst then s.firstB else 0) + Trie4.getB td s.midTrie k +
        (if s.qFirst = s.qLast then 0 else if k = s.qLast then s.lastB else 0) := by
  unfold LeafRes.toTrie
  have hqf : s.qFirst < 4 ^ td := lt_of_le_of_lt h.2.1 h.2.2.1
  have hql : s.qLast < 4 ^ td := h.2.2.1
  by_cases heq : s.qFirst = s.qLast
  · simp only [heq, beq_self_eq_true, ↓reduceIte, add_zero]
    rw [Trie4.getB_merge (Trie4.wf_singleton td ..) h.1,
      Trie4.getB_singleton td s.firstA s.firstB hql hk]
  · have hb : (s.qFirst == s.qLast) = false := beq_false_of_ne heq
    simp only [hb, Bool.false_eq_true, ↓reduceIte, heq]
    rw [Trie4.getB_merge (Trie4.wf_merge (Trie4.wf_singleton td ..) h.1) (Trie4.wf_singleton td ..),
      Trie4.getB_merge (Trie4.wf_singleton td ..) h.1,
      Trie4.getB_singleton td s.firstA s.firstB hqf hk,
      Trie4.getB_singleton td s.lastA s.lastB hql hk]

lemma LeafRes.sumA_toTrie {td : ℕ} {s : LeafRes} (h : LeafRes.WF td s) :
    Trie4.sumA (s.toTrie td) = s.firstA + Trie4.sumA s.midTrie +
      (if s.qFirst = s.qLast then 0 else s.lastA) := by
  unfold LeafRes.toTrie
  by_cases heq : s.qFirst = s.qLast
  · simp only [heq, beq_self_eq_true, ↓reduceIte, add_zero]
    rw [Trie4.sumA_merge (Trie4.wf_singleton td ..) h.1, Trie4.sumA_singleton]
  · have hb : (s.qFirst == s.qLast) = false := beq_false_of_ne heq
    simp only [hb, Bool.false_eq_true, ↓reduceIte, heq]
    rw [Trie4.sumA_merge (Trie4.wf_merge (Trie4.wf_singleton td ..) h.1) (Trie4.wf_singleton td ..),
      Trie4.sumA_merge (Trie4.wf_singleton td ..) h.1,
      Trie4.sumA_singleton, Trie4.sumA_singleton]

lemma LeafRes.sumB_toTrie {td : ℕ} {s : LeafRes} (h : LeafRes.WF td s) :
    Trie4.sumB (s.toTrie td) = s.firstB + Trie4.sumB s.midTrie +
      (if s.qFirst = s.qLast then 0 else s.lastB) := by
  unfold LeafRes.toTrie
  by_cases heq : s.qFirst = s.qLast
  · simp only [heq, beq_self_eq_true, ↓reduceIte, add_zero]
    rw [Trie4.sumB_merge (Trie4.wf_singleton td ..) h.1, Trie4.sumB_singleton]
  · have hb : (s.qFirst == s.qLast) = false := beq_false_of_ne heq
    simp only [hb, Bool.false_eq_true, ↓reduceIte, heq]
    rw [Trie4.sumB_merge (Trie4.wf_merge (Trie4.wf_singleton td ..) h.1) (Trie4.wf_singleton td ..),
      Trie4.sumB_merge (Trie4.wf_singleton td ..) h.1,
      Trie4.sumB_singleton, Trie4.sumB_singleton]

lemma LeafRes.merge_spec {td : ℕ} {sL sR : LeafRes}
    (hL : LeafRes.WF td sL) (hR : LeafRes.WF td sR)
    (hok : (LeafRes.merge td sL sR).ok = true) :
    sL.ok = true ∧ sR.ok = true ∧ (sL.rMask &&& sR.rMask) = 0 ∧
    LeafRes.WF td (LeafRes.merge td sL sR) ∧
    (LeafRes.merge td sL sR).rMask = sL.rMask ||| sR.rMask ∧
    (LeafRes.merge td sL sR).sumA = sL.sumA + sR.sumA ∧
    (LeafRes.merge td sL sR).sumB = sL.sumB + sR.sumB ∧
    Trie4.sumA ((LeafRes.merge td sL sR).toTrie td) =
      Trie4.sumA (sL.toTrie td) + Trie4.sumA (sR.toTrie td) ∧
    Trie4.sumB ((LeafRes.merge td sL sR).toTrie td) =
      Trie4.sumB (sL.toTrie td) + Trie4.sumB (sR.toTrie td) ∧
    (∀ k < 4 ^ td,
      Trie4.getA td ((LeafRes.merge td sL sR).toTrie td) k =
        Trie4.getA td (sL.toTrie td) k + Trie4.getA td (sR.toTrie td) k ∧
      Trie4.getB td ((LeafRes.merge td sL sR).toTrie td) k =
        Trie4.getB td (sL.toTrie td) k + Trie4.getB td (sR.toTrie td) k) := by
  have hrOr : ∀ i, (sL.rMask ||| sR.rMask).testBit i = true → i < 4 ^ td := by
    intro i hi; rw [Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with h | h
    · exact hL.2.2.2.2 i h
    · exact hR.2.2.2.2 i h
  have hLle : sL.qFirst ≤ sL.qLast := hL.2.1
  have hRle : sR.qFirst ≤ sR.qLast := hR.2.1
  have hLqf : sL.qFirst < 4 ^ td := lt_of_le_of_lt hLle hL.2.2.1
  have hLql : sL.qLast < 4 ^ td := hL.2.2.1
  have hRqf : sR.qFirst < 4 ^ td := lt_of_le_of_lt hRle hR.2.2.1
  have hRql : sR.qLast < 4 ^ td := hR.2.2.1
  unfold LeafRes.merge at hok ⊢
  dsimp only at hok ⊢
  set baseOk := sL.ok && sR.ok && ((sL.rMask &&& sR.rMask) == 0)
  by_cases hEq : sL.qLast = sR.qFirst
  · have hbEq : (sL.qLast == sR.qFirst) = true := beq_iff_eq.mpr hEq
    simp only [hbEq, ↓reduceIte] at hok ⊢
    by_cases hL1 : sL.qFirst = sL.qLast <;> by_cases hR1 : sR.qFirst = sR.qLast
    · have hbL : (sL.qFirst == sL.qLast) = true := beq_iff_eq.mpr hL1
      have hbR : (sR.qFirst == sR.qLast) = true := beq_iff_eq.mpr hR1
      simp only [hbL, hbR, ↓reduceIte] at hok ⊢
      have hok' : sL.ok = true ∧ sR.ok = true ∧ (sL.rMask &&& sR.rMask) = 0 := by
        simpa [baseOk, Bool.and_eq_true, beq_iff_eq, and_assoc] using hok
      rcases hok' with ⟨h1, h2, h3⟩
      have hwf : LeafRes.WF td ⟨sL.rMask ||| sR.rMask, sL.qFirst, sR.qLast,
          sL.firstA + sR.firstA, sL.firstB + sR.firstB, 0, 0, .zero,
          sL.sumA + sR.sumA, sL.sumB + sR.sumB, baseOk⟩ :=
        ⟨Trie4.wf_zero td, show sL.qFirst ≤ sR.qLast by omega, hRql, fun _ => ⟨rfl, rfl, rfl⟩, hrOr⟩
      refine ⟨h1, h2, h3, hwf, by simp, by simp, by simp, ?_, ?_, ?_⟩
      · rw [LeafRes.sumA_toTrie hwf, LeafRes.sumA_toTrie hL, LeafRes.sumA_toTrie hR]
        have hLm := (hL.2.2.2.1 hL1).1
        have hRm := (hR.2.2.2.1 hR1).1
        simp [hL1, hR1, hEq, hLm, hRm, Trie4.sumA]
      · rw [LeafRes.sumB_toTrie hwf, LeafRes.sumB_toTrie hL, LeafRes.sumB_toTrie hR]
        have hLm := (hL.2.2.2.1 hL1).1
        have hRm := (hR.2.2.2.1 hR1).1
        simp [hL1, hR1, hEq, hLm, hRm, Trie4.sumB]
      · intro k hk
        rw [LeafRes.getA_toTrie hwf hk, LeafRes.getA_toTrie hL hk, LeafRes.getA_toTrie hR hk,
          LeafRes.getB_toTrie hwf hk, LeafRes.getB_toTrie hL hk, LeafRes.getB_toTrie hR hk]
        have hLm := (hL.2.2.2.1 hL1).1
        have hRm := (hR.2.2.2.1 hR1).1
        simp only [hL1, hR1, hEq, hLm, hRm, ↓reduceIte, Trie4.getA_zero, Trie4.getB_zero, add_zero]
        split_ifs <;> omega
    · have hbL : (sL.qFirst == sL.qLast) = true := beq_iff_eq.mpr hL1
      have hbR : (sR.qFirst == sR.qLast) = false := beq_false_of_ne hR1
      simp only [hbL, hbR, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hok' : sL.ok = true ∧ sR.ok = true ∧ (sL.rMask &&& sR.rMask) = 0 := by
        simpa [baseOk, Bool.and_eq_true, beq_iff_eq, and_assoc] using hok
      rcases hok' with ⟨h1, h2, h3⟩
      have hwf : LeafRes.WF td ⟨sL.rMask ||| sR.rMask, sL.qFirst, sR.qLast,
          sL.firstA + sR.firstA, sL.firstB + sR.firstB, sR.lastA, sR.lastB, sR.midTrie,
          sL.sumA + sR.sumA, sL.sumB + sR.sumB, baseOk⟩ :=
        ⟨hR.1, show sL.qFirst ≤ sR.qLast by omega, hRql, fun h => by dsimp only at h; omega, hrOr⟩
      refine ⟨h1, h2, h3, hwf, by simp, by simp, by simp, ?_, ?_, ?_⟩
      · rw [LeafRes.sumA_toTrie hwf, LeafRes.sumA_toTrie hL, LeafRes.sumA_toTrie hR]
        have hLm := (hL.2.2.2.1 hL1).1
        have hne : sL.qFirst ≠ sR.qLast := by omega
        simp only [hne, ↓reduceIte]
        simp [hL1, hR1, hLm, Trie4.sumA]; omega
      · rw [LeafRes.sumB_toTrie hwf, LeafRes.sumB_toTrie hL, LeafRes.sumB_toTrie hR]
        have hLm := (hL.2.2.2.1 hL1).1
        have hne : sL.qFirst ≠ sR.qLast := by omega
        simp only [hne, ↓reduceIte]
        simp [hL1, hR1, hLm, Trie4.sumB]; omega
      · intro k hk
        rw [LeafRes.getA_toTrie hwf hk, LeafRes.getA_toTrie hL hk, LeafRes.getA_toTrie hR hk,
          LeafRes.getB_toTrie hwf hk, LeafRes.getB_toTrie hL hk, LeafRes.getB_toTrie hR hk]
        have hLm := (hL.2.2.2.1 hL1).1
        have hne : sL.qFirst ≠ sR.qLast := by omega
        simp only [hne, ↓reduceIte]
        simp only [hL1, hR1, hEq, hLm, ↓reduceIte, Trie4.getA_zero, Trie4.getB_zero, add_zero]
        split_ifs <;> omega
    · have hbL : (sL.qFirst == sL.qLast) = false := beq_false_of_ne hL1
      have hbR : (sR.qFirst == sR.qLast) = true := beq_iff_eq.mpr hR1
      simp only [hbL, hbR, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hok' : sL.ok = true ∧ sR.ok = true ∧ (sL.rMask &&& sR.rMask) = 0 := by
        simpa [baseOk, Bool.and_eq_true, beq_iff_eq, and_assoc] using hok
      rcases hok' with ⟨h1, h2, h3⟩
      have hwf : LeafRes.WF td ⟨sL.rMask ||| sR.rMask, sL.qFirst, sR.qLast,
          sL.firstA, sL.firstB, sL.lastA + sR.firstA, sL.lastB + sR.firstB, sL.midTrie,
          sL.sumA + sR.sumA, sL.sumB + sR.sumB, baseOk⟩ :=
        ⟨hL.1, show sL.qFirst ≤ sR.qLast by omega, hRql, fun h => by dsimp only at h; omega, hrOr⟩
      refine ⟨h1, h2, h3, hwf, by simp, by simp, by simp, ?_, ?_, ?_⟩
      · rw [LeafRes.sumA_toTrie hwf, LeafRes.sumA_toTrie hL, LeafRes.sumA_toTrie hR]
        have hRm := (hR.2.2.2.1 hR1).1
        have hne : sL.qFirst ≠ sR.qLast := by omega
        simp only [hne, ↓reduceIte]
        simp [hL1, hR1, hRm, Trie4.sumA]; omega
      · rw [LeafRes.sumB_toTrie hwf, LeafRes.sumB_toTrie hL, LeafRes.sumB_toTrie hR]
        have hRm := (hR.2.2.2.1 hR1).1
        have hne : sL.qFirst ≠ sR.qLast := by omega
        simp only [hne, ↓reduceIte]
        simp [hL1, hR1, hRm, Trie4.sumB]; omega
      · intro k hk
        rw [LeafRes.getA_toTrie hwf hk, LeafRes.getA_toTrie hL hk, LeafRes.getA_toTrie hR hk,
          LeafRes.getB_toTrie hwf hk, LeafRes.getB_toTrie hL hk, LeafRes.getB_toTrie hR hk]
        have hRm := (hR.2.2.2.1 hR1).1
        have hne : sL.qFirst ≠ sR.qLast := by omega
        simp only [hne, ↓reduceIte]
        simp only [hR1, hEq, hRm, ↓reduceIte, Trie4.getA_zero, Trie4.getB_zero, add_zero]
        split_ifs <;> omega
    · have hbL : (sL.qFirst == sL.qLast) = false := beq_false_of_ne hL1
      have hbR : (sR.qFirst == sR.qLast) = false := beq_false_of_ne hR1
      simp only [hbL, hbR, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hok' : sL.ok = true ∧ sR.ok = true ∧ (sL.rMask &&& sR.rMask) = 0 := by
        simpa [baseOk, Bool.and_eq_true, beq_iff_eq, and_assoc] using hok
      rcases hok' with ⟨h1, h2, h3⟩
      set mid := Trie4.merge (Trie4.merge sL.midTrie
        (Trie4.singleton td sL.qLast (sL.lastA + sR.firstA) (sL.lastB + sR.firstB))) sR.midTrie
      have hmid_wf : Trie4.WF td mid :=
        Trie4.wf_merge (Trie4.wf_merge hL.1 (Trie4.wf_singleton td ..)) hR.1
      have hne : sL.qFirst ≠ sR.qLast := by omega
      have hwf : LeafRes.WF td ⟨sL.rMask ||| sR.rMask, sL.qFirst, sR.qLast,
          sL.firstA, sL.firstB, sR.lastA, sR.lastB, mid,
          sL.sumA + sR.sumA, sL.sumB + sR.sumB, baseOk⟩ :=
        ⟨hmid_wf, show sL.qFirst ≤ sR.qLast by omega, hRql, fun h => absurd h hne, hrOr⟩
      refine ⟨h1, h2, h3, hwf, by simp, by simp, by simp, ?_, ?_, ?_⟩
      · rw [LeafRes.sumA_toTrie hwf, LeafRes.sumA_toTrie hL, LeafRes.sumA_toTrie hR]
        have hms : Trie4.sumA mid = Trie4.sumA sL.midTrie + (sL.lastA + sR.firstA) + Trie4.sumA sR.midTrie := by
          dsimp only [mid]
          rw [Trie4.sumA_merge (Trie4.wf_merge hL.1 (Trie4.wf_singleton td ..)) hR.1,
            Trie4.sumA_merge hL.1 (Trie4.wf_singleton td ..), Trie4.sumA_singleton]
        simp only [hL1, hR1, hne, ↓reduceIte, hms]; omega
      · rw [LeafRes.sumB_toTrie hwf, LeafRes.sumB_toTrie hL, LeafRes.sumB_toTrie hR]
        have hms : Trie4.sumB mid = Trie4.sumB sL.midTrie + (sL.lastB + sR.firstB) + Trie4.sumB sR.midTrie := by
          dsimp only [mid]
          rw [Trie4.sumB_merge (Trie4.wf_merge hL.1 (Trie4.wf_singleton td ..)) hR.1,
            Trie4.sumB_merge hL.1 (Trie4.wf_singleton td ..), Trie4.sumB_singleton]
        simp only [hL1, hR1, hne, ↓reduceIte, hms]; omega
      · intro k hk
        rw [LeafRes.getA_toTrie hwf hk, LeafRes.getA_toTrie hL hk, LeafRes.getA_toTrie hR hk,
          LeafRes.getB_toTrie hwf hk, LeafRes.getB_toTrie hL hk, LeafRes.getB_toTrie hR hk]
        have hma : Trie4.getA td mid k = Trie4.getA td sL.midTrie k +
            (if k = sL.qLast then sL.lastA + sR.firstA else 0) + Trie4.getA td sR.midTrie k := by
          dsimp only [mid]
          rw [Trie4.getA_merge (Trie4.wf_merge hL.1 (Trie4.wf_singleton td ..)) hR.1,
            Trie4.getA_merge hL.1 (Trie4.wf_singleton td ..),
            Trie4.getA_singleton td _ _ hLql hk]
        have hmb : Trie4.getB td mid k = Trie4.getB td sL.midTrie k +
            (if k = sL.qLast then sL.lastB + sR.firstB else 0) + Trie4.getB td sR.midTrie k := by
          dsimp only [mid]
          rw [Trie4.getB_merge (Trie4.wf_merge hL.1 (Trie4.wf_singleton td ..)) hR.1,
            Trie4.getB_merge hL.1 (Trie4.wf_singleton td ..),
            Trie4.getB_singleton td _ _ hLql hk]
        simp only [hR1, hne, ↓reduceIte, hma, hmb, hEq]
        split_ifs <;> omega
  · have hbEq : (sL.qLast == sR.qFirst) = false := beq_false_of_ne hEq
    simp only [hbEq, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hLt : sL.qLast < sR.qFirst
    · have hbLt : Nat.blt sL.qLast sR.qFirst = true := Nat.blt_eq.mpr hLt
      simp only [hbLt, ↓reduceIte] at hok ⊢
      have hok' : sL.ok = true ∧ sR.ok = true ∧ (sL.rMask &&& sR.rMask) = 0 := by
        simpa [baseOk, Bool.and_eq_true, beq_iff_eq, and_assoc] using hok
      rcases hok' with ⟨h1, h2, h3⟩
      set tL := if sL.qFirst == sL.qLast then Trie4.zero
        else Trie4.merge sL.midTrie (Trie4.singleton td sL.qLast sL.lastA sL.lastB)
      set tR := if sR.qFirst == sR.qLast then Trie4.zero
        else Trie4.merge (Trie4.singleton td sR.qFirst sR.firstA sR.firstB) sR.midTrie
      set lA := if sR.qFirst == sR.qLast then sR.firstA else sR.lastA
      set lB := if sR.qFirst == sR.qLast then sR.firstB else sR.lastB
      have htL_wf : Trie4.WF td tL := by
        dsimp only [tL]; split_ifs
        · exact Trie4.wf_zero td
        · exact Trie4.wf_merge hL.1 (Trie4.wf_singleton td ..)
      have htR_wf : Trie4.WF td tR := by
        dsimp only [tR]; split_ifs
        · exact Trie4.wf_zero td
        · exact Trie4.wf_merge (Trie4.wf_singleton td ..) hR.1
      have hne : sL.qFirst ≠ sR.qLast := by omega
      have hwf : LeafRes.WF td ⟨sL.rMask ||| sR.rMask, sL.qFirst, sR.qLast,
          sL.firstA, sL.firstB, lA, lB, Trie4.merge tL tR,
          sL.sumA + sR.sumA, sL.sumB + sR.sumB, baseOk⟩ :=
        ⟨Trie4.wf_merge htL_wf htR_wf, show sL.qFirst ≤ sR.qLast by omega, hRql, fun h => absurd h hne, hrOr⟩
      have htL_sumA : Trie4.sumA tL = Trie4.sumA sL.midTrie +
          (if sL.qFirst = sL.qLast then 0 else sL.lastA) := by
        dsimp only [tL]; by_cases hL1 : sL.qFirst = sL.qLast
        · have hLm := (hL.2.2.2.1 hL1).1; simp [hL1, hLm, Trie4.sumA]
        · have hb : (sL.qFirst == sL.qLast) = false := beq_false_of_ne hL1
          simp only [hb, Bool.false_eq_true, ↓reduceIte, hL1]
          rw [Trie4.sumA_merge hL.1 (Trie4.wf_singleton td ..), Trie4.sumA_singleton]
      have htL_sumB : Trie4.sumB tL = Trie4.sumB sL.midTrie +
          (if sL.qFirst = sL.qLast then 0 else sL.lastB) := by
        dsimp only [tL]; by_cases hL1 : sL.qFirst = sL.qLast
        · have hLm := (hL.2.2.2.1 hL1).1; simp [hL1, hLm, Trie4.sumB]
        · have hb : (sL.qFirst == sL.qLast) = false := beq_false_of_ne hL1
          simp only [hb, Bool.false_eq_true, ↓reduceIte, hL1]
          rw [Trie4.sumB_merge hL.1 (Trie4.wf_singleton td ..), Trie4.sumB_singleton]
      have htR_sumA : Trie4.sumA tR + lA = sR.firstA + Trie4.sumA sR.midTrie +
          (if sR.qFirst = sR.qLast then 0 else sR.lastA) := by
        dsimp only [tR, lA]; by_cases hR1 : sR.qFirst = sR.qLast
        · have hRm := (hR.2.2.2.1 hR1).1; simp [hR1, hRm, Trie4.sumA]
        · have hb : (sR.qFirst == sR.qLast) = false := beq_false_of_ne hR1
          simp only [hb, Bool.false_eq_true, ↓reduceIte, hR1]
          rw [Trie4.sumA_merge (Trie4.wf_singleton td ..) hR.1, Trie4.sumA_singleton]
      have htR_sumB : Trie4.sumB tR + lB = sR.firstB + Trie4.sumB sR.midTrie +
          (if sR.qFirst = sR.qLast then 0 else sR.lastB) := by
        dsimp only [tR, lB]; by_cases hR1 : sR.qFirst = sR.qLast
        · have hRm := (hR.2.2.2.1 hR1).1; simp [hR1, hRm, Trie4.sumB]
        · have hb : (sR.qFirst == sR.qLast) = false := beq_false_of_ne hR1
          simp only [hb, Bool.false_eq_true, ↓reduceIte, hR1]
          rw [Trie4.sumB_merge (Trie4.wf_singleton td ..) hR.1, Trie4.sumB_singleton]
      refine ⟨h1, h2, h3, hwf, by simp, by simp, by simp, ?_, ?_, ?_⟩
      · rw [LeafRes.sumA_toTrie hwf, LeafRes.sumA_toTrie hL, LeafRes.sumA_toTrie hR]
        simp only [hne, ↓reduceIte]
        rw [Trie4.sumA_merge htL_wf htR_wf]
        omega
      · rw [LeafRes.sumB_toTrie hwf, LeafRes.sumB_toTrie hL, LeafRes.sumB_toTrie hR]
        simp only [hne, ↓reduceIte]
        rw [Trie4.sumB_merge htL_wf htR_wf]
        omega
      · intro k hk
        rw [LeafRes.getA_toTrie hwf hk, LeafRes.getA_toTrie hL hk, LeafRes.getA_toTrie hR hk,
          LeafRes.getB_toTrie hwf hk, LeafRes.getB_toTrie hL hk, LeafRes.getB_toTrie hR hk]
        simp only [hne, ↓reduceIte]
        rw [Trie4.getA_merge htL_wf htR_wf, Trie4.getB_merge htL_wf htR_wf]
        have hgLA : Trie4.getA td tL k = Trie4.getA td sL.midTrie k +
            (if sL.qFirst = sL.qLast then 0 else if k = sL.qLast then sL.lastA else 0) := by
          dsimp only [tL]; by_cases hL1 : sL.qFirst = sL.qLast
          · have hLm := (hL.2.2.2.1 hL1).1; simp [hL1, hLm, Trie4.getA_zero]
          · have hb : (sL.qFirst == sL.qLast) = false := beq_false_of_ne hL1
            simp only [hb, Bool.false_eq_true, ↓reduceIte, hL1]
            rw [Trie4.getA_merge hL.1 (Trie4.wf_singleton td ..),
              Trie4.getA_singleton td _ _ hLql hk]
        have hgLB : Trie4.getB td tL k = Trie4.getB td sL.midTrie k +
            (if sL.qFirst = sL.qLast then 0 else if k = sL.qLast then sL.lastB else 0) := by
          dsimp only [tL]; by_cases hL1 : sL.qFirst = sL.qLast
          · have hLm := (hL.2.2.2.1 hL1).1; simp [hL1, hLm, Trie4.getB_zero]
          · have hb : (sL.qFirst == sL.qLast) = false := beq_false_of_ne hL1
            simp only [hb, Bool.false_eq_true, ↓reduceIte, hL1]
            rw [Trie4.getB_merge hL.1 (Trie4.wf_singleton td ..),
              Trie4.getB_singleton td _ _ hLql hk]
        have hgRA : Trie4.getA td tR k + (if k = sR.qLast then lA else 0) =
            (if k = sR.qFirst then sR.firstA else 0) + Trie4.getA td sR.midTrie k +
              (if sR.qFirst = sR.qLast then 0 else if k = sR.qLast then sR.lastA else 0) := by
          dsimp only [tR, lA]; by_cases hR1 : sR.qFirst = sR.qLast
          · have hRm := (hR.2.2.2.1 hR1).1; simp [hR1, hRm, Trie4.getA_zero]
          · have hb : (sR.qFirst == sR.qLast) = false := beq_false_of_ne hR1
            simp only [hb, Bool.false_eq_true, ↓reduceIte, hR1]
            rw [Trie4.getA_merge (Trie4.wf_singleton td ..) hR.1,
              Trie4.getA_singleton td _ _ hRqf hk]
        have hgRB : Trie4.getB td tR k + (if k = sR.qLast then lB else 0) =
            (if k = sR.qFirst then sR.firstB else 0) + Trie4.getB td sR.midTrie k +
              (if sR.qFirst = sR.qLast then 0 else if k = sR.qLast then sR.lastB else 0) := by
          dsimp only [tR, lB]; by_cases hR1 : sR.qFirst = sR.qLast
          · have hRm := (hR.2.2.2.1 hR1).1; simp [hR1, hRm, Trie4.getB_zero]
          · have hb : (sR.qFirst == sR.qLast) = false := beq_false_of_ne hR1
            simp only [hb, Bool.false_eq_true, ↓reduceIte, hR1]
            rw [Trie4.getB_merge (Trie4.wf_singleton td ..) hR.1,
              Trie4.getB_singleton td _ _ hRqf hk]
        omega
    · have hbLt : Nat.blt sL.qLast sR.qFirst = false :=
        Bool.eq_false_iff.mpr (fun h => hLt (Nat.blt_eq.mp h))
      simp only [hbLt, Bool.false_eq_true, ↓reduceIte] at hok

/-- Helper: disjointness & union of `maskOddSet` under bitwise OR of disjoint masks. -/
lemma maskOddSet_or_of_and_zero {N m1 m2 : ℕ} (hdisj : (m1 &&& m2) = 0) :
    Disjoint (maskOddSet N 0 m1) (maskOddSet N 0 m2) ∧
      maskOddSet N 0 (m1 ||| m2) = maskOddSet N 0 m1 ∪ maskOddSet N 0 m2 := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_maskOddSet_iff.mp hx1 with ⟨i, _, ht1, rfl⟩
    rcases mem_maskOddSet_iff.mp hx2 with ⟨j, _, ht2, heq⟩
    have hij : i = j := by omega
    subst hij
    have hand : (m1 &&& m2).testBit i = true := by rw [Nat.testBit_and, ht1, ht2]; rfl
    rw [hdisj, Nat.zero_testBit] at hand; cases hand
  · ext x
    simp only [Finset.mem_union, mem_maskOddSet_iff]
    constructor
    · rintro ⟨i, hi, htb, rfl⟩
      rw [Nat.testBit_or, Bool.or_eq_true] at htb
      rcases htb with h | h
      · exact Or.inl ⟨i, hi, h, rfl⟩
      · exact Or.inr ⟨i, hi, h, rfl⟩
    · rintro (⟨i, hi, htb, rfl⟩ | ⟨i, hi, htb, rfl⟩)
      · exact ⟨i, hi, by rw [Nat.testBit_or, htb, Bool.true_or], rfl⟩
      · exact ⟨i, hi, by rw [Nat.testBit_or, htb, Bool.or_true], rfl⟩

lemma maskOddSet_one_shiftLeft {N rk : ℕ} (hrk : rk < N) :
    maskOddSet N 0 (1 <<< rk) = {2 * rk + 1} := by
  ext x
  rw [mem_maskOddSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨i, _, htb, rfl⟩
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at htb
    subst htb; omega
  · rintro rfl
    refine ⟨rk, hrk, ?_, by omega⟩
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_self]

/-- Base-step inequality for a single conflict leaf edge `(q, r, a)` with `a ≤ w r`:
`a * 1_{q ∈ A} + w r * 1_{r ∈ A} ≤ w r` for any normal odd prime set `A`. -/
lemma leaf_edge_ineq {A : Finset ℕ} (hA : IsNormalOddPrimeSet A) {q r a : ℕ} {w : ℕ → ℕ}
    (hlt : q < r) (hdvd : q ∣ r - 1) (ha : a ≤ w r) :
    (if q ∈ A then a else 0) + (if r ∈ A then w r else 0) ≤ w r := by
  by_cases hr : r ∈ A
  · have hnq : q ∉ A := fun hq => hA.2 q hq r hr hlt hdvd
    simp [hr, hnq]
  · simp only [hr, ↓reduceIte, add_zero]
    split_ifs <;> omega

lemma evalLeafEasy_sound {C loK hiK : ℕ} (hhi : hiK ≤ 4 ^ 8) (hlo : 1 ≤ loK)
    {A : Finset ℕ} (hA : IsNormalOddPrimeSet A) (hA_lt : ∀ x ∈ A, x < 2 * hiK + 1)
    (d : ℕ) :
    ∀ cnt words : ℕ,
      let res := evalLeafEasy C loK hiK d cnt words
      res.ok = true →
        LeafRes.WF 8 res ∧
        Trie4.sumA (res.toTrie 8) = res.sumA ∧
        Trie4.sumB (res.toTrie 8) = 0 ∧
        res.sumB = 0 ∧
        (∑ x ∈ A, Trie4.getA 8 (res.toTrie 8) ((x - 1) / 2)) +
          (∑ x ∈ A ∩ maskOddSet (4 ^ 8) 0 res.rMask, wCount C Q_EASY x) ≤
            ∑ x ∈ maskOddSet (4 ^ 8) 0 res.rMask, wCount C Q_EASY x := by
  induction d with
  | zero =>
    intro cnt words
    unfold evalLeafEasy
    by_cases hc : cnt = 0
    · subst hc; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]; intro hok; cases hok
    · have hcb : (cnt == 0) = false := beq_false_of_ne hc
      simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      intro hok
      set qk := words &&& 0xFFFF
      set rk := (words >>> 16) &&& 0xFFFF
      set a := (words >>> 32) &&& 0xFFFFFFFF
      set q := 2 * qk + 1
      set r := 2 * rk + 1
      set okB := Nat.ble loK qk && Nat.blt qk rk && Nat.blt rk hiK &&
        ((2 * rk) % q == 0) && Nat.ble a (wCount C Q_EASY r)
      have hok' : okB = true := hok
      simp only [okB, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at hok'
      rcases hok' with ⟨⟨⟨⟨hlo_q, hqr⟩, hr_hi⟩, hmod0⟩, ha_le⟩
      have hqk_lt : qk < 4 ^ 8 := by omega
      have hrk_lt : rk < 4 ^ 8 := by omega
      have hwf : LeafRes.WF 8 ⟨1 <<< rk, qk, qk, a, 0, 0, 0, .zero, a, 0, okB⟩ := by
        refine ⟨Trie4.wf_zero 8, le_rfl, hqk_lt, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
        intro i hi
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hi
        omega
      refine ⟨hwf, ?_, ?_, by simp, ?_⟩
      · rw [LeafRes.sumA_toTrie hwf]; simp [Trie4.sumA]
      · rw [LeafRes.sumB_toTrie hwf]; simp [Trie4.sumB]
      · have hrset : maskOddSet (4 ^ 8) 0 (1 <<< rk) = {r} := maskOddSet_one_shiftLeft hrk_lt
        rw [hrset, Finset.sum_singleton]
        have hsum1 : (∑ x ∈ A, Trie4.getA 8
            (LeafRes.toTrie 8 ⟨1 <<< rk, qk, qk, a, 0, 0, 0, .zero, a, 0, okB⟩) ((x - 1) / 2)) =
            if q ∈ A then a else 0 := by
          have hterm : ∀ x ∈ A,
              Trie4.getA 8 (LeafRes.toTrie 8 ⟨1 <<< rk, qk, qk, a, 0, 0, 0, .zero, a, 0, okB⟩) ((x - 1) / 2) =
                if x = q then a else 0 := by
            intro x hx
            have hodd : Odd x := (hA.1 x hx).2
            have hlt : x < 2 * hiK + 1 := hA_lt x hx
            have hx_idx : (x - 1) / 2 < 4 ^ 8 := by omega
            rw [LeafRes.getA_toTrie hwf hx_idx]
            simp only [Trie4.getA_zero, ↓reduceIte, add_zero]
            have h2x : 2 * ((x - 1) / 2) + 1 = x := by rcases hodd with ⟨t, rfl⟩; omega
            have hiff : ((x - 1) / 2 = qk) ↔ (x = q) := by dsimp only [q]; omega
            simp [hiff]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        have hsum2 : (∑ x ∈ A ∩ {r}, wCount C Q_EASY x) = if r ∈ A then wCount C Q_EASY r else 0 := by
          by_cases hr : r ∈ A
          · have hri : A ∩ {r} = {r} := Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hr)
            rw [hri, Finset.sum_singleton]; simp [hr]
          · have hre : A ∩ {r} = ∅ := by
              ext y; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty,
                iff_false, not_and]; rintro hy rfl; exact hr hy
            rw [hre, Finset.sum_empty]; simp [hr]
        rw [hsum1, hsum2]
        have hdvd : q ∣ r - 1 := by
          have : r - 1 = 2 * rk := by dsimp only [r]; omega
          rw [this]; exact Nat.dvd_of_mod_eq_zero hmod0
        exact leaf_edge_ineq hA (by dsimp only [q, r]; omega) hdvd ha_le
  | succ d ih =>
    intro cnt words
    unfold evalLeafEasy
    by_cases hc : cnt = 0
    · subst hc; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]; intro hok; cases hok
    · have hcb : (cnt == 0) = false := beq_false_of_ne hc
      simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : cnt ≤ 1 <<< d
      · have hleb : Nat.ble cnt (1 <<< d) = true := Nat.ble_eq.mpr hle
        simp only [hleb, ↓reduceIte]; exact ih cnt words
      · have hleb : Nat.ble cnt (1 <<< d) = false :=
          Bool.eq_false_iff.mpr (fun h => hle (Nat.ble_eq.mp h))
        simp only [hleb, Bool.false_eq_true, ↓reduceIte]
        set half := 1 <<< d
        set sL := evalLeafEasy C loK hiK d half (words &&& ((1 <<< (64 * half)) - 1))
        set sR := evalLeafEasy C loK hiK d (cnt - half) (words >>> (64 * half))
        intro hok
        have hokLR : sL.ok = true ∧ sR.ok = true := by
          unfold LeafRes.merge at hok
          dsimp only at hok
          split_ifs at hok
          all_goals
            first
            | cases hok
            | (simp only [Bool.and_eq_true] at hok; exact ⟨hok.1.1, hok.1.2⟩)
        obtain ⟨wfL, sumAL, sumBL, sbL, ineqL⟩ := ih half (words &&& ((1 <<< (64 * half)) - 1)) hokLR.1
        obtain ⟨wfR, sumAR, sumBR, sbR, ineqR⟩ := ih (cnt - half) (words >>> (64 * half)) hokLR.2
        obtain ⟨_, _, hdisjM, wfM, hrM, hsA, hsB, hstA, hstB, hget⟩ := LeafRes.merge_spec wfL wfR hok
        refine ⟨wfM, by rw [hstA, sumAL, sumAR, hsA], by rw [hstB, sumBL, sumBR], by rw [hsB, sbL, sbR], ?_⟩
        obtain ⟨hdisjS, hunionS⟩ := maskOddSet_or_of_and_zero (N := 4 ^ 8) hdisjM
        rw [hrM, hunionS, Finset.inter_union_distrib_left]
        have hdisjI : Disjoint (A ∩ maskOddSet (4 ^ 8) 0 sL.rMask) (A ∩ maskOddSet (4 ^ 8) 0 sR.rMask) :=
          hdisjS.mono Finset.inter_subset_right Finset.inter_subset_right
        rw [Finset.sum_union hdisjI, Finset.sum_union hdisjS]
        have hterm : ∀ x ∈ A,
            Trie4.getA 8 ((LeafRes.merge 8 sL sR).toTrie 8) ((x - 1) / 2) =
              Trie4.getA 8 (sL.toTrie 8) ((x - 1) / 2) + Trie4.getA 8 (sR.toTrie 8) ((x - 1) / 2) := by
          intro x hx
          have hlt := hA_lt x hx
          exact (hget ((x - 1) / 2) (by omega)).1
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        dsimp only [sL, sR]
        omega

lemma evalCoreEasy_sound {loK hiK : ℕ} (hhi : hiK ≤ 4 ^ 8) (hlo : 1 ≤ loK)
    {A : Finset ℕ} (hA : IsNormalOddPrimeSet A) (hA_lt : ∀ x ∈ A, x < 2 * hiK + 1)
    (d : ℕ) :
    ∀ cnt words : ℕ,
      let res := evalCoreEasy loK hiK d cnt words
      res.ok = true →
        Trie4.WF 8 res.trie ∧
        Trie4.sumA res.trie = 2 * res.sumA ∧
        Trie4.sumB res.trie = 0 ∧
        res.sumB = 0 ∧
        (∑ x ∈ A, Trie4.getA 8 res.trie ((x - 1) / 2)) ≤ res.sumA := by
  induction d with
  | zero =>
    intro cnt words
    unfold evalCoreEasy
    by_cases hc : cnt = 0
    · subst hc; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]
      intro _; simp [Trie4.wf_zero, Trie4.sumA, Trie4.sumB, Trie4.getA_zero]
    · have hcb : (cnt == 0) = false := beq_false_of_ne hc
      simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      intro hok
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at hok
      rcases hok with ⟨⟨⟨hlo_q, hqr⟩, hr_hi⟩, hmod0⟩
      set qk := words &&& 0xFFFF
      set rk := (words >>> 16) &&& 0xFFFF
      set a := (words >>> 32) &&& 0xFFFFFFFF
      set q := 2 * qk + 1
      set r := 2 * rk + 1
      have hqk_lt : qk < 4 ^ 8 := by omega
      have hrk_lt : rk < 4 ^ 8 := by omega
      have hwf : Trie4.WF 8 (Trie4.merge (Trie4.singleton 8 qk a 0) (Trie4.singleton 8 rk a 0)) :=
        Trie4.wf_merge (Trie4.wf_singleton ..) (Trie4.wf_singleton ..)
      refine ⟨hwf, ?_, ?_, by simp, ?_⟩
      · rw [Trie4.sumA_merge (Trie4.wf_singleton ..) (Trie4.wf_singleton ..),
          Trie4.sumA_singleton, Trie4.sumA_singleton]; omega
      · rw [Trie4.sumB_merge (Trie4.wf_singleton ..) (Trie4.wf_singleton ..),
          Trie4.sumB_singleton, Trie4.sumB_singleton]
      · have hterm : ∀ x ∈ A,
            Trie4.getA 8 (Trie4.merge (Trie4.singleton 8 qk a 0) (Trie4.singleton 8 rk a 0)) ((x - 1) / 2) =
              (if x = q then a else 0) + (if x = r then a else 0) := by
          intro x hx
          have hodd := (hA.1 x hx).2
          have hlt := hA_lt x hx
          have hxi : (x - 1) / 2 < 4 ^ 8 := by omega
          rw [Trie4.getA_merge (Trie4.wf_singleton ..) (Trie4.wf_singleton ..),
            Trie4.getA_singleton 8 a 0 hqk_lt hxi, Trie4.getA_singleton 8 a 0 hrk_lt hxi]
          have h2x : 2 * ((x - 1) / 2) + 1 = x := by rcases hodd with ⟨t, rfl⟩; omega
          have h1 : ((x - 1) / 2 = qk) ↔ (x = q) := by dsimp only [q]; omega
          have h2 : ((x - 1) / 2 = rk) ↔ (x = r) := by dsimp only [r]; omega
          simp [h1, h2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        have hdvd : q ∣ r - 1 := by
          have : r - 1 = 2 * rk := by dsimp only [r]; omega
          rw [this]; exact Nat.dvd_of_mod_eq_zero hmod0
        have hnb : ¬ (q ∈ A ∧ r ∈ A) := fun ⟨hqA, hrA⟩ => hA.2 q hqA r hrA (by dsimp only [q, r]; omega) hdvd
        by_cases hqA : q ∈ A <;> by_cases hrA : r ∈ A
        · exact absurd ⟨hqA, hrA⟩ hnb
        · simp [hqA, hrA]
        · simp [hqA, hrA]
        · simp [hqA, hrA]
  | succ d ih =>
    intro cnt words
    unfold evalCoreEasy
    by_cases hc : cnt = 0
    · subst hc; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]
      intro _; simp [Trie4.wf_zero, Trie4.sumA, Trie4.sumB, Trie4.getA_zero]
    · have hcb : (cnt == 0) = false := beq_false_of_ne hc
      simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : cnt ≤ 1 <<< d
      · have hleb : Nat.ble cnt (1 <<< d) = true := Nat.ble_eq.mpr hle
        simp only [hleb, ↓reduceIte]; exact ih cnt words
      · have hleb : Nat.ble cnt (1 <<< d) = false :=
          Bool.eq_false_iff.mpr (fun h => hle (Nat.ble_eq.mp h))
        simp only [hleb, Bool.false_eq_true, ↓reduceIte]
        set half := 1 <<< d
        set sL := evalCoreEasy loK hiK d half (words &&& ((1 <<< (64 * half)) - 1))
        set sR := evalCoreEasy loK hiK d (cnt - half) (words >>> (64 * half))
        intro hok
        rw [Bool.and_eq_true] at hok
        obtain ⟨wfL, sumAL, sumBL, _, ineqL⟩ := ih half (words &&& ((1 <<< (64 * half)) - 1)) hok.1
        obtain ⟨wfR, sumAR, sumBR, _, ineqR⟩ := ih (cnt - half) (words >>> (64 * half)) hok.2
        refine ⟨Trie4.wf_merge wfL wfR,
          by rw [Trie4.sumA_merge wfL wfR, sumAL, sumAR]; dsimp only [sL, sR]; omega,
          by rw [Trie4.sumB_merge wfL wfR, sumBL, sumBR], by simp, ?_⟩
        have hterm : ∀ x ∈ A,
            Trie4.getA 8 (Trie4.merge sL.trie sR.trie) ((x - 1) / 2) =
              Trie4.getA 8 sL.trie ((x - 1) / 2) + Trie4.getA 8 sR.trie ((x - 1) / 2) :=
          fun x _ => Trie4.getA_merge wfL wfR _
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        exact Nat.add_le_add ineqL ineqR

lemma evalLeafCrit_sound
    {A : Finset ℕ} (hA : IsNormalOddPrimeSet A) (hA_lt : ∀ x ∈ A, x < 325079)
    (d : ℕ) :
    ∀ cnt words : ℕ,
      let res := evalLeafCrit d cnt words
      res.ok = true →
        LeafRes.WF 9 res ∧
        Trie4.sumA (res.toTrie 9) = res.sumA ∧
        Trie4.sumB (res.toTrie 9) = res.sumB ∧
        (∑ x ∈ A, Trie4.getA 9 (res.toTrie 9) ((x - 1) / 2)) +
          (∑ x ∈ A ∩ maskOddSet (4 ^ 9) 0 res.rMask, wCritA x) ≤
            ∑ x ∈ maskOddSet (4 ^ 9) 0 res.rMask, wCritA x ∧
        (∑ x ∈ A, Trie4.getB 9 (res.toTrie 9) ((x - 1) / 2)) +
          (∑ x ∈ A ∩ maskOddSet (4 ^ 9) 0 res.rMask, wCritB x) ≤
            ∑ x ∈ maskOddSet (4 ^ 9) 0 res.rMask, wCritB x := by
  induction d with
  | zero =>
    intro cnt words
    unfold evalLeafCrit
    by_cases hc : cnt = 0
    · subst hc; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]; intro hok; cases hok
    · have hcb : (cnt == 0) = false := beq_false_of_ne hc
      simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      intro hok
      set qk := words &&& 0x3FFFF
      set rk := (words >>> 18) &&& 0x3FFFF
      set a := (words >>> 36) &&& 0x3FFFFFFFFFFF
      set b := (words >>> 82) &&& 0x3FFFFFFFFFFF
      set q := 2 * qk + 1
      set r := 2 * rk + 1
      set okB := Nat.ble 8 qk && Nat.blt qk rk && Nat.blt rk 162539 &&
        ((2 * rk) % q == 0) && Nat.ble a (wCritA r) && Nat.ble b (wCritB r)
      have hok' : okB = true := hok
      simp only [okB, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at hok'
      rcases hok' with ⟨⟨⟨⟨⟨hlo_q, hqr⟩, hr_hi⟩, hmod0⟩, ha_le⟩, hb_le⟩
      have hqk_lt : qk < 4 ^ 9 := by norm_num; omega
      have hrk_lt : rk < 4 ^ 9 := by norm_num; omega
      have hwf : LeafRes.WF 9 ⟨1 <<< rk, qk, qk, a, b, 0, 0, .zero, a, b, okB⟩ := by
        refine ⟨Trie4.wf_zero 9, le_rfl, hqk_lt, fun _ => ⟨rfl, rfl, rfl⟩, ?_⟩
        intro i hi
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hi
        omega
      refine ⟨hwf, ?_, ?_, ?_, ?_⟩
      · rw [LeafRes.sumA_toTrie hwf]; simp [Trie4.sumA]
      · rw [LeafRes.sumB_toTrie hwf]; simp [Trie4.sumB]
      · have hrset : maskOddSet (4 ^ 9) 0 (1 <<< rk) = {r} := maskOddSet_one_shiftLeft hrk_lt
        rw [hrset, Finset.sum_singleton]
        have hsum1 : (∑ x ∈ A, Trie4.getA 9
            (LeafRes.toTrie 9 ⟨1 <<< rk, qk, qk, a, b, 0, 0, .zero, a, b, okB⟩) ((x - 1) / 2)) =
            if q ∈ A then a else 0 := by
          have hterm : ∀ x ∈ A,
              Trie4.getA 9 (LeafRes.toTrie 9 ⟨1 <<< rk, qk, qk, a, b, 0, 0, .zero, a, b, okB⟩) ((x - 1) / 2) =
                if x = q then a else 0 := by
            intro x hx
            have hodd : Odd x := (hA.1 x hx).2
            have hlt : x < 325079 := hA_lt x hx
            have hx_idx : (x - 1) / 2 < 4 ^ 9 := by norm_num; omega
            rw [LeafRes.getA_toTrie hwf hx_idx]
            simp only [Trie4.getA_zero, ↓reduceIte, add_zero]
            have h2x : 2 * ((x - 1) / 2) + 1 = x := by rcases hodd with ⟨t, rfl⟩; omega
            have hiff : ((x - 1) / 2 = qk) ↔ (x = q) := by dsimp only [q]; omega
            simp [hiff]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        have hsum2 : (∑ x ∈ A ∩ {r}, wCritA x) = if r ∈ A then wCritA r else 0 := by
          by_cases hr : r ∈ A
          · rw [Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hr),
              Finset.sum_singleton]; simp [hr]
          · have hre : A ∩ {r} = ∅ := by
              ext y; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty,
                iff_false, not_and]; rintro hy rfl; exact hr hy
            rw [hre, Finset.sum_empty]; simp [hr]
        rw [hsum1, hsum2]
        have hdvd : q ∣ r - 1 := by
          have : r - 1 = 2 * rk := by dsimp only [r]; omega
          rw [this]; exact Nat.dvd_of_mod_eq_zero hmod0
        exact leaf_edge_ineq hA (by dsimp only [q, r]; omega) hdvd ha_le
      · have hrset : maskOddSet (4 ^ 9) 0 (1 <<< rk) = {r} := maskOddSet_one_shiftLeft hrk_lt
        rw [hrset, Finset.sum_singleton]
        have hsum1 : (∑ x ∈ A, Trie4.getB 9
            (LeafRes.toTrie 9 ⟨1 <<< rk, qk, qk, a, b, 0, 0, .zero, a, b, okB⟩) ((x - 1) / 2)) =
            if q ∈ A then b else 0 := by
          have hterm : ∀ x ∈ A,
              Trie4.getB 9 (LeafRes.toTrie 9 ⟨1 <<< rk, qk, qk, a, b, 0, 0, .zero, a, b, okB⟩) ((x - 1) / 2) =
                if x = q then b else 0 := by
            intro x hx
            have hodd : Odd x := (hA.1 x hx).2
            have hlt : x < 325079 := hA_lt x hx
            have hx_idx : (x - 1) / 2 < 4 ^ 9 := by norm_num; omega
            rw [LeafRes.getB_toTrie hwf hx_idx]
            simp only [Trie4.getB_zero, ↓reduceIte, add_zero]
            have h2x : 2 * ((x - 1) / 2) + 1 = x := by rcases hodd with ⟨t, rfl⟩; omega
            have hiff : ((x - 1) / 2 = qk) ↔ (x = q) := by dsimp only [q]; omega
            simp [hiff]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        have hsum2 : (∑ x ∈ A ∩ {r}, wCritB x) = if r ∈ A then wCritB r else 0 := by
          by_cases hr : r ∈ A
          · rw [Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr hr),
              Finset.sum_singleton]; simp [hr]
          · have hre : A ∩ {r} = ∅ := by
              ext y; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty,
                iff_false, not_and]; rintro hy rfl; exact hr hy
            rw [hre, Finset.sum_empty]; simp [hr]
        rw [hsum1, hsum2]
        have hdvd : q ∣ r - 1 := by
          have : r - 1 = 2 * rk := by dsimp only [r]; omega
          rw [this]; exact Nat.dvd_of_mod_eq_zero hmod0
        exact leaf_edge_ineq hA (by dsimp only [q, r]; omega) hdvd hb_le
  | succ d ih =>
    intro cnt words
    unfold evalLeafCrit
    by_cases hc : cnt = 0
    · subst hc; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]; intro hok; cases hok
    · have hcb : (cnt == 0) = false := beq_false_of_ne hc
      simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : cnt ≤ 1 <<< d
      · have hleb : Nat.ble cnt (1 <<< d) = true := Nat.ble_eq.mpr hle
        simp only [hleb, ↓reduceIte]; exact ih cnt words
      · have hleb : Nat.ble cnt (1 <<< d) = false :=
          Bool.eq_false_iff.mpr (fun h => hle (Nat.ble_eq.mp h))
        simp only [hleb, Bool.false_eq_true, ↓reduceIte]
        set half := 1 <<< d
        set sL := evalLeafCrit d half (words &&& ((1 <<< (128 * half)) - 1))
        set sR := evalLeafCrit d (cnt - half) (words >>> (128 * half))
        intro hok
        have hokLR : sL.ok = true ∧ sR.ok = true := by
          unfold LeafRes.merge at hok
          dsimp only at hok
          split_ifs at hok
          all_goals
            first
            | cases hok
            | (simp only [Bool.and_eq_true] at hok; exact ⟨hok.1.1, hok.1.2⟩)
        obtain ⟨wfL, sumAL, sumBL, ineqAL, ineqBL⟩ := ih half (words &&& ((1 <<< (128 * half)) - 1)) hokLR.1
        obtain ⟨wfR, sumAR, sumBR, ineqAR, ineqBR⟩ := ih (cnt - half) (words >>> (128 * half)) hokLR.2
        obtain ⟨_, _, hdisjM, wfM, hrM, hsA, hsB, hstA, hstB, hget⟩ := LeafRes.merge_spec wfL wfR hok
        obtain ⟨hdisjS, hunionS⟩ := maskOddSet_or_of_and_zero (N := 4 ^ 9) hdisjM
        have hdisjI : Disjoint (A ∩ maskOddSet (4 ^ 9) 0 sL.rMask) (A ∩ maskOddSet (4 ^ 9) 0 sR.rMask) :=
          hdisjS.mono Finset.inter_subset_right Finset.inter_subset_right
        refine ⟨wfM, by rw [hstA, sumAL, sumAR, hsA], by rw [hstB, sumBL, sumBR, hsB], ?_, ?_⟩
        · rw [hrM, hunionS, Finset.inter_union_distrib_left, Finset.sum_union hdisjI, Finset.sum_union hdisjS]
          have hterm : ∀ x ∈ A,
              Trie4.getA 9 ((LeafRes.merge 9 sL sR).toTrie 9) ((x - 1) / 2) =
                Trie4.getA 9 (sL.toTrie 9) ((x - 1) / 2) + Trie4.getA 9 (sR.toTrie 9) ((x - 1) / 2) := by
            intro x hx; have hlt := hA_lt x hx
            exact (hget ((x - 1) / 2) (by norm_num; omega)).1
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
          dsimp only [sL, sR]
          omega
        · rw [hrM, hunionS, Finset.inter_union_distrib_left, Finset.sum_union hdisjI, Finset.sum_union hdisjS]
          have hterm : ∀ x ∈ A,
              Trie4.getB 9 ((LeafRes.merge 9 sL sR).toTrie 9) ((x - 1) / 2) =
                Trie4.getB 9 (sL.toTrie 9) ((x - 1) / 2) + Trie4.getB 9 (sR.toTrie 9) ((x - 1) / 2) := by
            intro x hx; have hlt := hA_lt x hx
            exact (hget ((x - 1) / 2) (by norm_num; omega)).2
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
          dsimp only [sL, sR]
          omega

lemma evalCoreCrit_sound
    {A : Finset ℕ} (hA : IsNormalOddPrimeSet A) (hA_lt : ∀ x ∈ A, x < 325079)
    (d : ℕ) :
    ∀ cnt words : ℕ,
      let res := evalCoreCrit d cnt words
      res.ok = true →
        Trie4.WF 9 res.trie ∧
        Trie4.sumA res.trie = 2 * res.sumA ∧
        Trie4.sumB res.trie = 2 * res.sumB ∧
        (∑ x ∈ A, Trie4.getA 9 res.trie ((x - 1) / 2)) ≤ res.sumA ∧
        (∑ x ∈ A, Trie4.getB 9 res.trie ((x - 1) / 2)) ≤ res.sumB := by
  induction d with
  | zero =>
    intro cnt words
    unfold evalCoreCrit
    by_cases hc : cnt = 0
    · subst hc; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]
      intro _; simp [Trie4.wf_zero, Trie4.sumA, Trie4.sumB, Trie4.getA_zero, Trie4.getB_zero]
    · have hcb : (cnt == 0) = false := beq_false_of_ne hc
      simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      intro hok
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at hok
      rcases hok with ⟨⟨⟨hlo_q, hqr⟩, hr_hi⟩, hmod0⟩
      set qk := words &&& 0x3FFFF
      set rk := (words >>> 18) &&& 0x3FFFF
      set a := (words >>> 36) &&& 0x3FFFFFFFFFFF
      set b := (words >>> 82) &&& 0x3FFFFFFFFFFF
      set q := 2 * qk + 1
      set r := 2 * rk + 1
      have hqk_lt : qk < 4 ^ 9 := by norm_num; omega
      have hrk_lt : rk < 4 ^ 9 := by norm_num; omega
      have hwf : Trie4.WF 9 (Trie4.merge (Trie4.singleton 9 qk a b) (Trie4.singleton 9 rk a b)) :=
        Trie4.wf_merge (Trie4.wf_singleton ..) (Trie4.wf_singleton ..)
      have hdvd : q ∣ r - 1 := by
        have : r - 1 = 2 * rk := by dsimp only [r]; omega
        rw [this]; exact Nat.dvd_of_mod_eq_zero hmod0
      have hnb : ¬ (q ∈ A ∧ r ∈ A) := fun ⟨hqA, hrA⟩ => hA.2 q hqA r hrA (by dsimp only [q, r]; omega) hdvd
      refine ⟨hwf, ?_, ?_, ?_, ?_⟩
      · rw [Trie4.sumA_merge (Trie4.wf_singleton ..) (Trie4.wf_singleton ..),
          Trie4.sumA_singleton, Trie4.sumA_singleton]; omega
      · rw [Trie4.sumB_merge (Trie4.wf_singleton ..) (Trie4.wf_singleton ..),
          Trie4.sumB_singleton, Trie4.sumB_singleton]; omega
      · have hterm : ∀ x ∈ A,
            Trie4.getA 9 (Trie4.merge (Trie4.singleton 9 qk a b) (Trie4.singleton 9 rk a b)) ((x - 1) / 2) =
              (if x = q then a else 0) + (if x = r then a else 0) := by
          intro x hx
          have hodd := (hA.1 x hx).2
          have hlt := hA_lt x hx
          have hxi : (x - 1) / 2 < 4 ^ 9 := by norm_num; omega
          rw [Trie4.getA_merge (Trie4.wf_singleton ..) (Trie4.wf_singleton ..),
            Trie4.getA_singleton 9 a b hqk_lt hxi, Trie4.getA_singleton 9 a b hrk_lt hxi]
          have h2x : 2 * ((x - 1) / 2) + 1 = x := by rcases hodd with ⟨t, rfl⟩; omega
          have h1 : ((x - 1) / 2 = qk) ↔ (x = q) := by dsimp only [q]; omega
          have h2 : ((x - 1) / 2 = rk) ↔ (x = r) := by dsimp only [r]; omega
          simp [h1, h2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        by_cases hqA : q ∈ A <;> by_cases hrA : r ∈ A
        · exact absurd ⟨hqA, hrA⟩ hnb
        · simp [hqA, hrA]
        · simp [hqA, hrA]
        · simp [hqA, hrA]
      · have hterm : ∀ x ∈ A,
            Trie4.getB 9 (Trie4.merge (Trie4.singleton 9 qk a b) (Trie4.singleton 9 rk a b)) ((x - 1) / 2) =
              (if x = q then b else 0) + (if x = r then b else 0) := by
          intro x hx
          have hodd := (hA.1 x hx).2
          have hlt := hA_lt x hx
          have hxi : (x - 1) / 2 < 4 ^ 9 := by norm_num; omega
          rw [Trie4.getB_merge (Trie4.wf_singleton ..) (Trie4.wf_singleton ..),
            Trie4.getB_singleton 9 a b hqk_lt hxi, Trie4.getB_singleton 9 a b hrk_lt hxi]
          have h2x : 2 * ((x - 1) / 2) + 1 = x := by rcases hodd with ⟨t, rfl⟩; omega
          have h1 : ((x - 1) / 2 = qk) ↔ (x = q) := by dsimp only [q]; omega
          have h2 : ((x - 1) / 2 = rk) ↔ (x = r) := by dsimp only [r]; omega
          simp [h1, h2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        by_cases hqA : q ∈ A <;> by_cases hrA : r ∈ A
        · exact absurd ⟨hqA, hrA⟩ hnb
        · simp [hqA, hrA]
        · simp [hqA, hrA]
        · simp [hqA, hrA]
  | succ d ih =>
    intro cnt words
    unfold evalCoreCrit
    by_cases hc : cnt = 0
    · subst hc; dsimp only; simp only [beq_self_eq_true, ↓reduceIte]
      intro _; simp [Trie4.wf_zero, Trie4.sumA, Trie4.sumB, Trie4.getA_zero, Trie4.getB_zero]
    · have hcb : (cnt == 0) = false := beq_false_of_ne hc
      simp only [hcb, Bool.false_eq_true, ↓reduceIte]
      by_cases hle : cnt ≤ 1 <<< d
      · have hleb : Nat.ble cnt (1 <<< d) = true := Nat.ble_eq.mpr hle
        simp only [hleb, ↓reduceIte]; exact ih cnt words
      · have hleb : Nat.ble cnt (1 <<< d) = false :=
          Bool.eq_false_iff.mpr (fun h => hle (Nat.ble_eq.mp h))
        simp only [hleb, Bool.false_eq_true, ↓reduceIte]
        set half := 1 <<< d
        set sL := evalCoreCrit d half (words &&& ((1 <<< (128 * half)) - 1))
        set sR := evalCoreCrit d (cnt - half) (words >>> (128 * half))
        intro hok
        rw [Bool.and_eq_true] at hok
        obtain ⟨wfL, sumAL, sumBL, ineqAL, ineqBL⟩ := ih half (words &&& ((1 <<< (128 * half)) - 1)) hok.1
        obtain ⟨wfR, sumAR, sumBR, ineqAR, ineqBR⟩ := ih (cnt - half) (words >>> (128 * half)) hok.2
        refine ⟨Trie4.wf_merge wfL wfR,
          by rw [Trie4.sumA_merge wfL wfR, sumAL, sumAR]; dsimp only [sL, sR]; omega,
          by rw [Trie4.sumB_merge wfL wfR, sumBL, sumBR]; dsimp only [sL, sR]; omega, ?_, ?_⟩
        · have hterm : ∀ x ∈ A,
              Trie4.getA 9 (Trie4.merge sL.trie sR.trie) ((x - 1) / 2) =
                Trie4.getA 9 sL.trie ((x - 1) / 2) + Trie4.getA 9 sR.trie ((x - 1) / 2) :=
            fun x _ => Trie4.getA_merge wfL wfR _
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
          exact Nat.add_le_add ineqAL ineqAR
        · have hterm : ∀ x ∈ A,
              Trie4.getB 9 (Trie4.merge sL.trie sR.trie) ((x - 1) / 2) =
                Trie4.getB 9 sL.trie ((x - 1) / 2) + Trie4.getB 9 sR.trie ((x - 1) / 2) :=
            fun x _ => Trie4.getB_merge wfL wfR _
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
          exact Nat.add_le_add ineqBL ineqBR

/-! ### Part 5: Master Strict-Capacity Dual Bound & Leaf Soundness Theorems -/

/-- Mask complement split: if `(rMask &&& surv) = rMask`, then `allow = (surv ||| rMask) ^^^ rMask`
partitions `maskOddSet N 0 surv` into the disjoint union `maskOddSet N 0 rMask ⊔ maskOddSet N 0 allow`. -/
lemma maskOddSet_sub_split {N surv rMask : ℕ} (hsub : (rMask &&& surv) = rMask) :
    let allow := (surv ||| rMask) ^^^ rMask
    Disjoint (maskOddSet N 0 rMask) (maskOddSet N 0 allow) ∧
      maskOddSet N 0 surv = maskOddSet N 0 rMask ∪ maskOddSet N 0 allow := by
  dsimp only
  set allow := (surv ||| rMask) ^^^ rMask
  have hbit : ∀ i, allow.testBit i = (surv.testBit i && !rMask.testBit i) := by
    intro i
    dsimp only [allow]
    rw [Nat.testBit_xor, Nat.testBit_or]
    cases surv.testBit i <;> cases rMask.testBit i <;> rfl
  have hrm_imp : ∀ i, rMask.testBit i = true → surv.testBit i = true := by
    intro i hr
    have h1 : (rMask &&& surv).testBit i = true := by rwa [hsub]
    rw [Nat.testBit_and, Bool.and_eq_true] at h1
    exact h1.2
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_maskOddSet_iff.mp hx1 with ⟨i, _, ht1, rfl⟩
    rcases mem_maskOddSet_iff.mp hx2 with ⟨j, _, ht2, heq⟩
    have hij : i = j := by omega
    subst hij
    rw [hbit, ht1] at ht2; simp at ht2
  · ext x
    simp only [Finset.mem_union, mem_maskOddSet_iff]
    constructor
    · rintro ⟨i, hi, hs, rfl⟩
      cases hr : rMask.testBit i
      · right; exact ⟨i, hi, by rw [hbit, hs, hr]; rfl, rfl⟩
      · left; exact ⟨i, hi, hr, rfl⟩
    · rintro (⟨i, hi, hr, rfl⟩ | ⟨i, hi, ha, rfl⟩)
      · exact ⟨i, hi, hrm_imp i hr, rfl⟩
      · rw [hbit, Bool.and_eq_true] at ha
        exact ⟨i, hi, ha.1, rfl⟩

/-- **Master Strict-Capacity Split-Dual Bound (`ℕ`, zero subtraction)**:
Given `A ⊆ U = maskOddSet (4^td) 0 surv`, `rMask ⊆ surv`, `allow = surv \ rMask`,
leaf/core incidence trie `comb = tLeaf ⊕ tCore` verified by `checkCap` on `allow`:
`(∑ x ∈ A, w x) + (leafSum + coreSum) ≤ ∑ x ∈ U, w x`. -/
theorem split_dual_bound {td surv rMask leafSum coreSum : ℕ} {U A : Finset ℕ}
    {w get : ℕ → ℕ}
    (hU : U = maskOddSet (4 ^ td) 0 surv)
    (hsub_A : A ⊆ U)
    (hrSub : (rMask &&& surv) = rMask)
    (hget_cap : ∀ x ∈ maskOddSet (4 ^ td) 0 ((surv ||| rMask) ^^^ rMask), get x ≤ w x)
    (hget_zero_r : ∀ x ∈ maskOddSet (4 ^ td) 0 rMask, get x = 0)
    (hget_sum : (∑ x ∈ maskOddSet (4 ^ td) 0 ((surv ||| rMask) ^^^ rMask), get x) =
      leafSum + 2 * coreSum)
    (hleaf_core : (∑ x ∈ A, get x) + (∑ x ∈ A ∩ maskOddSet (4 ^ td) 0 rMask, w x) ≤
      (∑ x ∈ maskOddSet (4 ^ td) 0 rMask, w x) + coreSum) :
    (∑ x ∈ A, w x) + (leafSum + coreSum) ≤ ∑ x ∈ U, w x := by
  classical
  set R := maskOddSet (4 ^ td) 0 rMask
  set W := maskOddSet (4 ^ td) 0 ((surv ||| rMask) ^^^ rMask)
  obtain ⟨hdisjRW, hunionU⟩ := maskOddSet_sub_split (N := 4 ^ td) hrSub
  rw [← hU] at hunionU
  have hA_eq : A = (A ∩ R) ∪ (A ∩ W) := by
    rw [← Finset.inter_union_distrib_left, ← hunionU, Finset.inter_eq_left.mpr hsub_A]
  have hdisjA : Disjoint (A ∩ R) (A ∩ W) :=
    hdisjRW.mono Finset.inter_subset_right Finset.inter_subset_right
  have hA_sum_w : (∑ x ∈ A, w x) = (∑ x ∈ A ∩ R, w x) + ∑ x ∈ A ∩ W, w x := by
    conv_lhs => rw [hA_eq]
    exact Finset.sum_union hdisjA
  have hA_sum_get : (∑ x ∈ A, get x) = ∑ x ∈ A ∩ W, get x := by
    conv_lhs => rw [hA_eq]
    rw [Finset.sum_union hdisjA]
    have h0 : (∑ x ∈ A ∩ R, get x) = 0 :=
      Finset.sum_eq_zero fun x hx => hget_zero_r x (Finset.mem_inter.mp hx).2
    rw [h0, zero_add]
  have hU_sum_w : (∑ x ∈ U, w x) = (∑ x ∈ R, w x) + ∑ x ∈ W, w x := by
    rw [hunionU, Finset.sum_union hdisjRW]
  have hslack_le : (∑ x ∈ A ∩ W, (w x - get x)) ≤ ∑ x ∈ W, (w x - get x) :=
    Finset.sum_le_sum_of_subset Finset.inter_subset_right
  have hAW_split : (∑ x ∈ A ∩ W, get x) + (∑ x ∈ A ∩ W, (w x - get x)) = ∑ x ∈ A ∩ W, w x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hle := hget_cap x (Finset.mem_inter.mp hx).2
    omega
  have hW_split : (∑ x ∈ W, get x) + (∑ x ∈ W, (w x - get x)) = ∑ x ∈ W, w x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hle := hget_cap x hx
    omega
  rw [hA_sum_get] at hleaf_core
  omega

/-- **Soundness of `checkEasyLeaf`**: certifies `targetK + 1 ≤ T.card` from a pure-kernel `rfl` check. -/
theorem checkEasyLeaf_sound {S T : Finset ℕ} {C loK hiK : ℕ} {k3 k5 k7 k13 : Bool}
    {leafD leafCnt leafPacked coreD coreCnt corePacked needLo targetK : ℕ}
    (hlo : 1 ≤ loK) (hle : loK ≤ hiK) (hhi : hiK ≤ 4 ^ 8) (hC_eq : C = 2 * hiK)
    (hk3 : k3 = true → 3 ∈ S) (hk5 : k5 = true → 5 ∈ S)
    (hk7 : k7 = true → 7 ∈ S) (hk13 : k13 = true → 13 ∈ S)
    (hT : IsNormalOddPrimeSet T)
    (hTail : ∀ x ∈ T, IsTailPrime S (2 * loK + 1) x)
    (hneed : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ))
    (hneed_lo : (needLo : ℝ) / (Q_EASY : ℝ) ≤ need S)
    (hcheck : checkEasyLeaf C loK hiK k3 k5 k7 k13
      leafD leafCnt leafPacked coreD coreCnt corePacked needLo targetK = true) :
    targetK + 1 ≤ T.card := by
  unfold checkEasyLeaf at hcheck
  set surv := survMaskPrefix loK hiK k3 k5 k7 k13
  set sumW := sumPow2 (wCount C Q_EASY) 16 0 surv
  set lRes := evalLeafEasy C loK hiK leafD leafCnt leafPacked
  set cRes := evalCoreEasy loK hiK coreD coreCnt corePacked
  set allow := (surv ||| lRes.rMask) ^^^ lRes.rMask
  set comb := Trie4.merge (lRes.toTrie 8) cRes.trie
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨hlOk, hcOk⟩, hrSub⟩, hcapOk⟩, hboundOk⟩
  set A := T.filter (· < C)
  have hA_norm : IsNormalOddPrimeSet A := hT.subset (Finset.filter_subset _ _)
  have hA_ltC : ∀ x ∈ A, x < C := fun _ hx => (Finset.mem_filter.mp hx).2
  have hA_lt2 : ∀ x ∈ A, x < 2 * hiK + 1 := fun x hx => by have := hA_ltC x hx; omega
  have hU_eq : maskOddSet (4 ^ 8) 0 surv = maskOddSet (2 ^ 16) 0 surv := rfl
  have hA_sub : A ⊆ maskOddSet (4 ^ 8) 0 surv := by
    intro x hx
    have hxT := (Finset.mem_filter.mp hx).1
    have hlt := hA_lt2 x hx
    have hxt := hTail x hxT
    rw [mem_maskOddSet_iff]
    refine ⟨(x - 1) / 2, by omega,
      survMaskPrefix_testBit_of_tail hle hk3 hk5 hk7 hk13 hxt hlt,
      by rcases hxt.2.1 with ⟨t, rfl⟩; omega⟩
  obtain ⟨wfL, sumAL, _, _, ineqL⟩ := evalLeafEasy_sound hhi hlo hA_norm hA_lt2 leafD leafCnt leafPacked hlOk
  obtain ⟨wfC, sumAC, _, _, ineqC⟩ := evalCoreEasy_sound hhi hlo hA_norm hA_lt2 coreD coreCnt corePacked hcOk
  obtain ⟨_, hcap, hzero, hsumA_cap, _⟩ := Trie4.checkCap_sound (wCount C Q_EASY) (fun _ => 0) 8 0 allow comb hcapOk
  have hget_comb : ∀ x ∈ A,
      Trie4.getA 8 comb ((x - 1) / 2) =
        Trie4.getA 8 (lRes.toTrie 8) ((x - 1) / 2) + Trie4.getA 8 cRes.trie ((x - 1) / 2) :=
    fun x _ => Trie4.getA_merge (LeafRes.toTrie_wf wfL) wfC _
  have hsum_comb : Trie4.sumA comb = lRes.sumA + 2 * cRes.sumA := by
    rw [Trie4.sumA_merge (LeafRes.toTrie_wf wfL) wfC, sumAL, sumAC]
  have hdual : (∑ x ∈ A, wCount C Q_EASY x) + (lRes.sumA + cRes.sumA) ≤ sumW := by
    have hsumU : (∑ x ∈ maskOddSet (4 ^ 8) 0 surv, wCount C Q_EASY x) = sumW := by
      rw [hU_eq]; exact sumPow2_eq_sum_maskOddSet (wCount C Q_EASY) 16 0 surv
    rw [← hsumU]
    refine split_dual_bound (td := 8) (get := fun x => Trie4.getA 8 comb ((x - 1) / 2))
      rfl hA_sub hrSub ?_ ?_ ?_ ?_
    · intro x hx
      rcases mem_maskOddSet_iff.mp hx with ⟨j, hj, _, rfl⟩
      have hidx : (2 * (0 + j) + 1 - 1) / 2 = j := by omega
      rw [hidx]; simpa using (hcap j hj).1
    · intro x hx
      rcases mem_maskOddSet_iff.mp hx with ⟨j, hj, hr, rfl⟩
      have hidx : (2 * (0 + j) + 1 - 1) / 2 = j := by omega
      rw [hidx]
      have hf : allow.testBit j = false := by
        dsimp only [allow]; rw [Nat.testBit_xor, Nat.testBit_or, hr, Bool.or_true, Bool.xor_self]
      exact (hzero j hj hf).1
    · simpa [Nat.sub_zero, hsum_comb] using hsumA_cap
    · rw [Finset.sum_congr rfl hget_comb, Finset.sum_add_distrib]
      dsimp only [lRes, cRes]
      omega
  have hsumA_le : targetK * Q_EASY + (∑ x ∈ A, wCount C Q_EASY x) ≤ C * needLo := by omega
  -- Bridge from Nat sum to Real Lemma W bound
  let wR : ℕ → ℝ := fun x => (Q_EASY : ℝ) * ((C : ℝ) / (x : ℝ) - 1)
  have hnonpos : ∀ x ∈ T, x ∉ A → wR x ≤ 0 := by
    intro x hx hxA
    have hge : C ≤ x := by
      by_contra hlt; exact hxA (Finset.mem_filter.mpr ⟨hx, Nat.lt_of_not_ge hlt⟩)
    have hgeR : (C : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr hge
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hdiv : (C : ℝ) / (x : ℝ) ≤ 1 := (div_le_one hxpos).mpr hgeR
    dsimp only [wR]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hdiv)
  have hT_le_A : (∑ x ∈ T, wR x) ≤ ∑ x ∈ A, wR x := by
    have := sum_le_sum_inter_of_nonpos hnonpos
    rwa [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at this
  have hw_le_nat : ∀ x ∈ A, wR x ≤ (wCount C Q_EASY x : ℝ) := by
    intro x hx
    have hxT := (Finset.mem_filter.mp hx).1
    have hxlt := hA_ltC x hx
    have hx_posN : 0 < x := (hTail x hxT).1.pos
    have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx_posN
    set q := (C * Q_EASY + x - 1) / x
    have hq_ge : Q_EASY ≤ q := by
      have : Q_EASY * x ≤ C * Q_EASY + x - 1 := by
        have hCx : x ≤ C := le_of_lt hxlt
        have hmul : x * Q_EASY ≤ C * Q_EASY := Nat.mul_le_mul_right Q_EASY hCx
        rw [mul_comm] at hmul; omega
      exact (Nat.le_div_iff_mul_le hx_posN).mpr this
    have hmul_ge : C * Q_EASY ≤ x * q := by
      have h1 : x * q + (C * Q_EASY + x - 1) % x = C * Q_EASY + x - 1 :=
        Nat.div_add_mod (C * Q_EASY + x - 1) x
      have h2 := Nat.mod_lt (C * Q_EASY + x - 1) hx_posN
      generalize x * q = m at h1 ⊢; omega
    have hmq : C * Q_EASY ≤ q * x := by rw [mul_comm q x]; exact hmul_ge
    have hdivR : ((C * Q_EASY : ℕ) : ℝ) / (x : ℝ) ≤ (q : ℝ) :=
      (div_le_iff₀ hxpos).mpr (by exact_mod_cast hmq)
    unfold wCount
    change wR x ≤ ((q - Q_EASY : ℕ) : ℝ)
    rw [Nat.cast_sub hq_ge]
    dsimp only [wR]
    rw [Nat.cast_mul] at hdivR
    have hrew : (Q_EASY : ℝ) * ((C : ℝ) / (x : ℝ) - 1) = (C : ℝ) * (Q_EASY : ℝ) / (x : ℝ) - (Q_EASY : ℝ) := by ring
    linarith only [hdivR, hrew]
  have hA_le_nat : (∑ x ∈ A, wR x) ≤ ((∑ x ∈ A, wCount C Q_EASY x : ℕ) : ℝ) := by
    rw [Nat.cast_sum]; exact Finset.sum_le_sum hw_le_nat
  have hsum_wR : (∑ x ∈ T, wR x) =
      (Q_EASY : ℝ) * ((C : ℝ) * (∑ x ∈ T, (1 : ℝ) / (x : ℝ)) - (T.card : ℝ)) := by
    have h1 : ∀ x : ℕ, wR x = (Q_EASY : ℝ) * (C : ℝ) * ((1 : ℝ) / (x : ℝ)) - (Q_EASY : ℝ) := fun x => by
      dsimp only [wR]; ring
    simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
  have hubR : (targetK : ℝ) * (Q_EASY : ℝ) + ((∑ x ∈ A, wCount C Q_EASY x : ℕ) : ℝ) ≤
      (C : ℝ) * (needLo : ℝ) := by
    exact_mod_cast hsumA_le
  have hQ_pos : (0 : ℝ) < (Q_EASY : ℝ) := by unfold Q_EASY; norm_num
  have hC_pos : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (by omega : 0 < C)
  have hneedC : (C : ℝ) * (needLo : ℝ) ≤ (Q_EASY : ℝ) * ((C : ℝ) * need S) := by
    have h1 : (needLo : ℝ) ≤ (Q_EASY : ℝ) * need S := by
      have := (div_le_iff₀ hQ_pos).mp hneed_lo; linarith only [this]
    have h2 : (C : ℝ) * (needLo : ℝ) ≤ (C : ℝ) * ((Q_EASY : ℝ) * need S) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hC_pos)
    linarith only [h2]
  have hstrict : (Q_EASY : ℝ) * ((C : ℝ) * need S - (T.card : ℝ)) <
      (Q_EASY : ℝ) * ((C : ℝ) * (∑ x ∈ T, (1 : ℝ) / (x : ℝ)) - (T.card : ℝ)) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right (mul_lt_mul_of_pos_left hneed hC_pos) _) hQ_pos
  have hmulK : (targetK : ℝ) * (Q_EASY : ℝ) < (T.card : ℝ) * (Q_EASY : ℝ) := by
    linarith only [hubR, hneedC, hstrict, hsum_wR, hT_le_A, hA_le_nat]
  have hltK : (targetK : ℝ) < (T.card : ℝ) := lt_of_mul_lt_mul_right hmulK (le_of_lt hQ_pos)
  have hltN : targetK < T.card := Nat.cast_lt.mp hltK
  omega

/-- **Soundness of `checkCritLeaf` (`S = {5, 7, 13}`, `p_d = 17`, `C = 325,078`)**:
Simultaneously proves for ANY normal odd prime set `P` with `∑ 1/p > 1` and
`P.filter (· < 17) = {5, 7, 13}`:
1. `8132 ≤ (P.filter (17 ≤ ·)).card` (hence `8135 ≤ P.card`);
2. `10 ^ 40732 < ∏ p ∈ P, p` (unlifted normal-set digit lower bound);
3. If `P.card ≡ 2 [MOD 4]`, then `10 ^ 40747 < ∏ p ∈ P, p` (Route (a) lifted bound). -/
theorem checkCritLeaf_sound {P : Finset ℕ}
    {leafD leafCnt leafPacked coreD coreCnt corePacked : ℕ}
    (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ))
    (hS : P.filter (· < 17) = {5, 7, 13})
    (hcheck : checkCritLeaf leafD leafCnt leafPacked coreD coreCnt corePacked = true) :
    8132 ≤ (P.filter (17 ≤ ·)).card ∧
      10 ^ 40732 < (∏ p ∈ P, p) ∧
      (P.card ≡ 2 [MOD 4] → 10 ^ 40747 < (∏ p ∈ P, p)) := by
  unfold checkCritLeaf at hcheck
  set surv := survMaskPrefix 8 162539 false true true true
  set sumWA := sumPow2 wCritA 18 0 surv
  set sumWB := sumPow2 wCritB 18 0 surv
  set lRes := evalLeafCrit leafD leafCnt leafPacked
  set cRes := evalCoreCrit coreD coreCnt corePacked
  set allow := (surv ||| lRes.rMask) ^^^ lRes.rMask
  set comb := Trie4.merge (lRes.toTrie 9) cRes.trie
  set needLo : ℕ := 58021978
  set totEA := lRes.sumA + cRes.sumA
  set totEB := lRes.sumB + cRes.sumB
  set logPref := logLowerWithExp 2 4 5 + logLowerWithExp 2 4 7 + logLowerWithExp 3 8 13
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Nat.blt_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨⟨⟨⟨hlOk, hcOk⟩, hrSub⟩, hcapOk⟩, hokCount⟩, hokRaw⟩, hokFin⟩, hokFC⟩
  have hsplit := split_normal_at_cut hP 17
  set S := P.filter (· < 17)
  set T := P.filter (17 ≤ ·)
  have hT_norm : IsNormalOddPrimeSet T := hsplit.2.1
  have hTail : ∀ x ∈ T, IsTailPrime S 17 x := hsplit.2.2.1
  have hdisjST : Disjoint S T := hsplit.2.2.2.1
  have hunionST : S ∪ T = P := hsplit.2.2.2.2.1
  have hcardP : P.card = S.card + T.card := hsplit.2.2.2.2.2
  have hneed : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ) := need_lt_tail_sum hP hsum 17
  have hneed_lo : (needLo : ℝ) / (Q_CRIT : ℝ) ≤ need S := by
    rw [hS]; unfold need
    have h1 : (5 : ℕ) ∉ ({7, 13} : Finset ℕ) := by decide
    have h2 : (7 : ℕ) ∉ ({13} : Finset ℕ) := by decide
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
    dsimp only [needLo]; unfold Q_CRIT; norm_num
  set A := T.filter (· < CUTOFF_CRIT)
  have hA_norm : IsNormalOddPrimeSet A := hT_norm.subset (Finset.filter_subset _ _)
  have hA_ltC : ∀ x ∈ A, x < CUTOFF_CRIT := fun _ hx => (Finset.mem_filter.mp hx).2
  have hA_lt2 : ∀ x ∈ A, x < 325079 := fun x hx => by have := hA_ltC x hx; unfold CUTOFF_CRIT at this; omega
  have hU_eq : maskOddSet (4 ^ 9) 0 surv = maskOddSet (2 ^ 18) 0 surv := rfl
  have hA_sub : A ⊆ maskOddSet (4 ^ 9) 0 surv := by
    intro x hx
    have hxT := (Finset.mem_filter.mp hx).1
    have hlt := hA_lt2 x hx
    have hxt := hTail x hxT
    rw [mem_maskOddSet_iff]
    refine ⟨(x - 1) / 2, by norm_num; omega,
      survMaskPrefix_testBit_of_tail (by decide) (fun h => by cases h)
        (fun _ => by rw [hS]; decide) (fun _ => by rw [hS]; decide)
        (fun _ => by rw [hS]; decide) hxt hlt,
      by rcases hxt.2.1 with ⟨t, rfl⟩; omega⟩
  obtain ⟨wfL, sumAL, sumBL, ineqAL, ineqBL⟩ := evalLeafCrit_sound hA_norm hA_lt2 leafD leafCnt leafPacked hlOk
  obtain ⟨wfC, sumAC, sumBC, ineqAC, ineqBC⟩ := evalCoreCrit_sound hA_norm hA_lt2 coreD coreCnt corePacked hcOk
  obtain ⟨_, hcap, hzero, hsumA_cap, hsumB_cap⟩ :=
    Trie4.checkCap_sound wCritA wCritB 9 0 allow comb hcapOk
  have hgetA_comb : ∀ x ∈ A,
      Trie4.getA 9 comb ((x - 1) / 2) =
        Trie4.getA 9 (lRes.toTrie 9) ((x - 1) / 2) + Trie4.getA 9 cRes.trie ((x - 1) / 2) :=
    fun x _ => Trie4.getA_merge (LeafRes.toTrie_wf wfL) wfC _
  have hgetB_comb : ∀ x ∈ A,
      Trie4.getB 9 comb ((x - 1) / 2) =
        Trie4.getB 9 (lRes.toTrie 9) ((x - 1) / 2) + Trie4.getB 9 cRes.trie ((x - 1) / 2) :=
    fun x _ => Trie4.getB_merge (LeafRes.toTrie_wf wfL) wfC _
  have hsumA_comb : Trie4.sumA comb = lRes.sumA + 2 * cRes.sumA := by
    rw [Trie4.sumA_merge (LeafRes.toTrie_wf wfL) wfC, sumAL, sumAC]
  have hsumB_comb : Trie4.sumB comb = lRes.sumB + 2 * cRes.sumB := by
    rw [Trie4.sumB_merge (LeafRes.toTrie_wf wfL) wfC, sumBL, sumBC]
  have hdualA : (∑ x ∈ A, wCritA x) + totEA ≤ sumWA := by
    have hsumU : (∑ x ∈ maskOddSet (4 ^ 9) 0 surv, wCritA x) = sumWA := by
      rw [hU_eq]; exact sumPow2_eq_sum_maskOddSet wCritA 18 0 surv
    rw [← hsumU]
    refine split_dual_bound (td := 9) (get := fun x => Trie4.getA 9 comb ((x - 1) / 2))
      rfl hA_sub hrSub ?_ ?_ ?_ ?_
    · intro x hx
      rcases mem_maskOddSet_iff.mp hx with ⟨j, hj, _, rfl⟩
      have hidx : (2 * (0 + j) + 1 - 1) / 2 = j := by omega
      rw [hidx]; simpa using (hcap j hj).1
    · intro x hx
      rcases mem_maskOddSet_iff.mp hx with ⟨j, hj, hr, rfl⟩
      have hidx : (2 * (0 + j) + 1 - 1) / 2 = j := by omega
      rw [hidx]
      have hf : allow.testBit j = false := by
        dsimp only [allow]; rw [Nat.testBit_xor, Nat.testBit_or, hr, Bool.or_true, Bool.xor_self]
      exact (hzero j hj hf).1
    · simpa [Nat.sub_zero, hsumA_comb] using hsumA_cap
    · rw [Finset.sum_congr rfl hgetA_comb, Finset.sum_add_distrib]
      dsimp only [lRes, cRes]
      omega
  have hdualB : (∑ x ∈ A, wCritB x) + totEB ≤ sumWB := by
    have hsumU : (∑ x ∈ maskOddSet (4 ^ 9) 0 surv, wCritB x) = sumWB := by
      rw [hU_eq]; exact sumPow2_eq_sum_maskOddSet wCritB 18 0 surv
    rw [← hsumU]
    refine split_dual_bound (td := 9) (get := fun x => Trie4.getB 9 comb ((x - 1) / 2))
      rfl hA_sub hrSub ?_ ?_ ?_ ?_
    · intro x hx
      rcases mem_maskOddSet_iff.mp hx with ⟨j, hj, _, rfl⟩
      have hidx : (2 * (0 + j) + 1 - 1) / 2 = j := by omega
      rw [hidx]; simpa using (hcap j hj).2
    · intro x hx
      rcases mem_maskOddSet_iff.mp hx with ⟨j, hj, hr, rfl⟩
      have hidx : (2 * (0 + j) + 1 - 1) / 2 = j := by omega
      rw [hidx]
      have hf : allow.testBit j = false := by
        dsimp only [allow]; rw [Nat.testBit_xor, Nat.testBit_or, hr, Bool.or_true, Bool.xor_self]
      exact (hzero j hj hf).2
    · simpa [Nat.sub_zero, hsumB_comb] using hsumB_cap
    · rw [Finset.sum_congr rfl hgetB_comb, Finset.sum_add_distrib]
      dsimp only [lRes, cRes]
      omega
  have hQ_pos : (0 : ℝ) < (Q_CRIT : ℝ) := by unfold Q_CRIT; norm_num
  have hC_pos : (0 : ℝ) < (CUTOFF_CRIT : ℝ) := by unfold CUTOFF_CRIT; norm_num
  -- 1. Count bound: 8132 ≤ T.card
  have hK8132 : 8132 ≤ T.card := by
    have hsumA_le : 8131 * Q_CRIT + (∑ x ∈ A, wCritA x) ≤ CUTOFF_CRIT * needLo := by omega
    let wR : ℕ → ℝ := fun x => (Q_CRIT : ℝ) * ((CUTOFF_CRIT : ℝ) / (x : ℝ) - 1)
    have hnonpos : ∀ x ∈ T, x ∉ A → wR x ≤ 0 := by
      intro x hx hxA
      have hge : CUTOFF_CRIT ≤ x := by
        by_contra hlt; exact hxA (Finset.mem_filter.mpr ⟨hx, Nat.lt_of_not_ge hlt⟩)
      have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by unfold CUTOFF_CRIT at hge; omega : 0 < x)
      have hdiv : (CUTOFF_CRIT : ℝ) / (x : ℝ) ≤ 1 := (div_le_one hxpos).mpr (Nat.cast_le.mpr hge)
      dsimp only [wR]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hdiv)
    have hT_le_A : (∑ x ∈ T, wR x) ≤ ∑ x ∈ A, wR x := by
      have := sum_le_sum_inter_of_nonpos hnonpos
      rwa [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at this
    have hw_le_nat : ∀ x ∈ A, wR x ≤ (wCritA x : ℝ) := by
      intro x hx
      have hxT := (Finset.mem_filter.mp hx).1
      have hxlt := hA_ltC x hx
      have hx_posN : 0 < x := (hTail x hxT).1.pos
      have hxpos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx_posN
      set q := (CUTOFF_CRIT * Q_CRIT + x - 1) / x
      have hq_ge : Q_CRIT ≤ q := by
        have : Q_CRIT * x ≤ CUTOFF_CRIT * Q_CRIT + x - 1 := by
          have hmul : x * Q_CRIT ≤ CUTOFF_CRIT * Q_CRIT := Nat.mul_le_mul_right Q_CRIT (le_of_lt hxlt)
          rw [mul_comm] at hmul; omega
        exact (Nat.le_div_iff_mul_le hx_posN).mpr this
      have hmul_ge : CUTOFF_CRIT * Q_CRIT ≤ x * q := by
        have h1 := Nat.div_add_mod (CUTOFF_CRIT * Q_CRIT + x - 1) x
        have h2 := Nat.mod_lt (CUTOFF_CRIT * Q_CRIT + x - 1) hx_posN
        generalize x * q = m at h1 ⊢; omega
      have hmq : CUTOFF_CRIT * Q_CRIT ≤ q * x := by rw [mul_comm q x]; exact hmul_ge
      have hdivR : ((CUTOFF_CRIT * Q_CRIT : ℕ) : ℝ) / (x : ℝ) ≤ (q : ℝ) :=
        (div_le_iff₀ hxpos).mpr (by exact_mod_cast hmq)
      unfold wCritA wCount
      change wR x ≤ ((q - Q_CRIT : ℕ) : ℝ)
      rw [Nat.cast_sub hq_ge]
      dsimp only [wR]; rw [Nat.cast_mul] at hdivR
      have hrew : (Q_CRIT : ℝ) * ((CUTOFF_CRIT : ℝ) / (x : ℝ) - 1) =
          (CUTOFF_CRIT : ℝ) * (Q_CRIT : ℝ) / (x : ℝ) - (Q_CRIT : ℝ) := by ring
      linarith only [hdivR, hrew]
    have hA_le_nat : (∑ x ∈ A, wR x) ≤ ((∑ x ∈ A, wCritA x : ℕ) : ℝ) := by
      rw [Nat.cast_sum]; exact Finset.sum_le_sum hw_le_nat
    have hsum_wR : (∑ x ∈ T, wR x) =
        (Q_CRIT : ℝ) * ((CUTOFF_CRIT : ℝ) * (∑ x ∈ T, (1 : ℝ) / (x : ℝ)) - (T.card : ℝ)) := by
      have h1 : ∀ x : ℕ, wR x = (Q_CRIT : ℝ) * (CUTOFF_CRIT : ℝ) * ((1 : ℝ) / (x : ℝ)) - (Q_CRIT : ℝ) := fun x => by
        dsimp only [wR]; ring
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    have hubR : (8131 : ℝ) * (Q_CRIT : ℝ) + ((∑ x ∈ A, wCritA x : ℕ) : ℝ) ≤
        (CUTOFF_CRIT : ℝ) * (needLo : ℝ) := by exact_mod_cast hsumA_le
    have hneedC : (CUTOFF_CRIT : ℝ) * (needLo : ℝ) ≤ (Q_CRIT : ℝ) * ((CUTOFF_CRIT : ℝ) * need S) := by
      have h1 : (needLo : ℝ) ≤ (Q_CRIT : ℝ) * need S := by
        have := (div_le_iff₀ hQ_pos).mp hneed_lo; linarith only [this]
      have h2 : (CUTOFF_CRIT : ℝ) * (needLo : ℝ) ≤ (CUTOFF_CRIT : ℝ) * ((Q_CRIT : ℝ) * need S) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hC_pos)
      linarith only [h2]
    have hstrict : (Q_CRIT : ℝ) * ((CUTOFF_CRIT : ℝ) * need S - (T.card : ℝ)) <
        (Q_CRIT : ℝ) * ((CUTOFF_CRIT : ℝ) * (∑ x ∈ T, (1 : ℝ) / (x : ℝ)) - (T.card : ℝ)) :=
      mul_lt_mul_of_pos_left (sub_lt_sub_right (mul_lt_mul_of_pos_left hneed hC_pos) _) hQ_pos
    have hmulK : (8131 : ℝ) * (Q_CRIT : ℝ) < (T.card : ℝ) * (Q_CRIT : ℝ) := by
      linarith only [hubR, hneedC, hstrict, hsum_wR, hT_le_A, hA_le_nat]
    have hltK : (8131 : ℝ) < (T.card : ℝ) := lt_of_mul_lt_mul_right hmulK (le_of_lt hQ_pos)
    have hltN : 8131 < T.card := Nat.cast_lt.mp hltK
    omega
  -- 2. Size bound helper for any K ≤ T.card
  set μ : ℝ := (MU_CRIT : ℝ) / (Q_CRIT : ℝ)
  set ν : ℝ := (NU_CRIT : ℝ) / (Q_CRIT : ℝ)
  have hμ0 : 0 ≤ μ := div_nonneg (Nat.cast_nonneg _) (le_of_lt hQ_pos)
  have hν0 : 0 ≤ ν := div_nonneg (Nat.cast_nonneg _) (le_of_lt hQ_pos)
  have hfC : μ / (CUTOFF_CRIT : ℝ) + ν - Real.log (CUTOFF_CRIT : ℝ) ≤ 0 := by
    have hlogC : (logLowerWithExp 18 262144 CUTOFF_CRIT : ℝ) / (Q_CRIT : ℝ) ≤
        Real.log (CUTOFF_CRIT : ℝ) :=
      logLowerWithExp_le_log (by norm_num) (by unfold CUTOFF_CRIT; decide)
    have hceilC : (MU_CRIT : ℝ) / (CUTOFF_CRIT : ℝ) ≤
        (((MU_CRIT + CUTOFF_CRIT - 1) / CUTOFF_CRIT : ℕ) : ℝ) := by
      set q := (MU_CRIT + CUTOFF_CRIT - 1) / CUTOFF_CRIT
      have hmul : MU_CRIT ≤ q * CUTOFF_CRIT := by
        have h1 := Nat.div_add_mod (MU_CRIT + CUTOFF_CRIT - 1) CUTOFF_CRIT
        have h2 := Nat.mod_lt (MU_CRIT + CUTOFF_CRIT - 1) (by unfold CUTOFF_CRIT; decide : 0 < CUTOFF_CRIT)
        rw [mul_comm] at h1; generalize q * CUTOFF_CRIT = m at h1 ⊢; omega
      rw [div_le_iff₀ hC_pos]; exact_mod_cast hmul
    have hokR : (((MU_CRIT + CUTOFF_CRIT - 1) / CUTOFF_CRIT : ℕ) : ℝ) + (NU_CRIT : ℝ) ≤
        (logLowerWithExp 18 262144 CUTOFF_CRIT : ℝ) := by exact_mod_cast hokFC
    have hdivQ : (((MU_CRIT + CUTOFF_CRIT - 1) / CUTOFF_CRIT : ℕ) : ℝ) / (Q_CRIT : ℝ) +
        (NU_CRIT : ℝ) / (Q_CRIT : ℝ) ≤
        (logLowerWithExp 18 262144 CUTOFF_CRIT : ℝ) / (Q_CRIT : ℝ) := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hokR (le_of_lt hQ_pos)
    have hmu_div : μ / (CUTOFF_CRIT : ℝ) = ((MU_CRIT : ℝ) / (CUTOFF_CRIT : ℝ)) / (Q_CRIT : ℝ) := by
      dsimp only [μ]; ring
    have hmu_le : μ / (CUTOFF_CRIT : ℝ) ≤
        (((MU_CRIT + CUTOFF_CRIT - 1) / CUTOFF_CRIT : ℕ) : ℝ) / (Q_CRIT : ℝ) := by
      rw [hmu_div]; exact div_le_div_of_nonneg_right hceilC (le_of_lt hQ_pos)
    linarith
  have hlog_bound : ∀ (K D : ℕ), K ≤ T.card →
      D * LOG10_UPPER_CRIT + sumWB < logPref + (MU_CRIT * needLo) / Q_CRIT + NU_CRIT * K + totEB →
      10 ^ D < ∏ p ∈ P, p := by
    intro K D hK hD_nat
    have hD_trim : D * LOG10_UPPER_CRIT + (∑ x ∈ A, wCritB x) <
        logPref + (MU_CRIT * needLo) / Q_CRIT + NU_CRIT * K := by omega
    let fR : ℕ → ℝ := fun x => (Q_CRIT : ℝ) * (μ / (x : ℝ) + ν - Real.log (x : ℝ))
    have hnonpos : ∀ x ∈ T, x ∉ A → fR x ≤ 0 := by
      intro x hx hxA
      have hge : CUTOFF_CRIT ≤ x := by
        by_contra hlt; exact hxA (Finset.mem_filter.mpr ⟨hx, Nat.lt_of_not_ge hlt⟩)
      have hf := refinement2_weight_nonpos hμ0 hC_pos hfC (Nat.cast_le.mpr hge)
      dsimp only [fR]; exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hQ_pos) hf
    have hT_le_A : (∑ x ∈ T, fR x) ≤ ∑ x ∈ A, fR x := by
      have := sum_le_sum_inter_of_nonpos hnonpos
      rwa [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at this
    have hf_le_nat : ∀ x ∈ A, fR x ≤ (wCritB x : ℝ) := by
      intro x hx
      have hxT := (Finset.mem_filter.mp hx).1
      have hx17 : 17 ≤ x := (hTail x hxT).2.2.1
      have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
      have hceil : (MU_CRIT : ℝ) / (x : ℝ) ≤ (((MU_CRIT + x - 1) / x : ℕ) : ℝ) := by
        set q := (MU_CRIT + x - 1) / x
        have hmul : MU_CRIT ≤ q * x := by
          have h1 := Nat.div_add_mod (MU_CRIT + x - 1) x
          have h2 := Nat.mod_lt (MU_CRIT + x - 1) (by omega : 0 < x)
          rw [mul_comm] at h1; generalize q * x = m at h1 ⊢; omega
        rw [div_le_iff₀ hxpos]; exact_mod_cast hmul
      have hbl := bitLenBase_spec (by omega : 16 ≤ x)
      have hlogx : (logLowerWithExp (bitLenBase x).1 (bitLenBase x).2 x : ℝ) ≤
          (Q_CRIT : ℝ) * Real.log (x : ℝ) := by
        have := logLowerWithExp_le_log hbl.1 hbl.2
        have := (div_le_iff₀ hQ_pos).mp this
        linarith
      have hrew : fR x = (MU_CRIT : ℝ) / (x : ℝ) + (NU_CRIT : ℝ) - (Q_CRIT : ℝ) * Real.log (x : ℝ) := by
        dsimp only [fR, μ, ν]
        field_simp [ne_of_gt hQ_pos]
      rw [hrew]
      unfold wCritB
      set lhsN := (MU_CRIT + x - 1) / x + NU_CRIT
      set rhsN := logLowerWithExp (bitLenBase x).1 (bitLenBase x).2 x
      by_cases hle : rhsN ≤ lhsN
      · rw [Nat.cast_sub hle]
        have hlhs_cast : (lhsN : ℝ) = (((MU_CRIT + x - 1) / x : ℕ) : ℝ) + (NU_CRIT : ℝ) := by
          dsimp only [lhsN]; push_cast; rfl
        linarith
      · have hsub0 : lhsN - rhsN = 0 := by omega
        rw [hsub0, Nat.cast_zero]
        have hlt_nr : (lhsN : ℝ) < (rhsN : ℝ) := Nat.cast_lt.mpr (by omega)
        have hlhs_cast : (lhsN : ℝ) = (((MU_CRIT + x - 1) / x : ℕ) : ℝ) + (NU_CRIT : ℝ) := by
          dsimp only [lhsN]; push_cast; rfl
        linarith
    have hA_le_nat : (∑ x ∈ A, fR x) ≤ ((∑ x ∈ A, wCritB x : ℕ) : ℝ) := by
      rw [Nat.cast_sum]; exact Finset.sum_le_sum hf_le_nat
    have hsum_fR : (∑ x ∈ T, fR x) =
        (Q_CRIT : ℝ) * (μ * (∑ x ∈ T, (1 : ℝ) / (x : ℝ)) + ν * (T.card : ℝ) -
          ∑ x ∈ T, Real.log (x : ℝ)) := by
      have h1 : ∀ x : ℕ, fR x = (Q_CRIT : ℝ) * μ * ((1 : ℝ) / (x : ℝ)) +
          (Q_CRIT : ℝ) * ν - (Q_CRIT : ℝ) * Real.log (x : ℝ) := fun x => by
        dsimp only [fR]; ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul]; ring
    have hlogPref_le : (logPref : ℝ) ≤ (Q_CRIT : ℝ) * ∑ s ∈ S, Real.log (s : ℝ) := by
      rw [hS]
      have h1 : (5 : ℕ) ∉ ({7, 13} : Finset ℕ) := by decide
      have h2 : (7 : ℕ) ∉ ({13} : Finset ℕ) := by decide
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
      have hl5 := (div_le_iff₀ hQ_pos).mp (logLowerWithExp_le_log (e := 2) (base := 4) (p := 5) (by norm_num) (by decide))
      have hl7 := (div_le_iff₀ hQ_pos).mp (logLowerWithExp_le_log (e := 2) (base := 4) (p := 7) (by norm_num) (by decide))
      have hl13 := (div_le_iff₀ hQ_pos).mp (logLowerWithExp_le_log (e := 3) (base := 8) (p := 13) (by norm_num) (by decide))
      rw [Nat.cast_ofNat, mul_comm] at hl5 hl7 hl13
      dsimp only [logPref]; push_cast; linarith only [hl5, hl7, hl13]
    have hmu_need : (((MU_CRIT * needLo) / Q_CRIT : ℕ) : ℝ) ≤ (Q_CRIT : ℝ) * (μ * need S) := by
      have h1 := nat_div_le_real_div (MU_CRIT * needLo) Q_CRIT
      rw [Nat.cast_mul] at h1
      have h2 : (Q_CRIT : ℝ) * (μ * need S) = (MU_CRIT : ℝ) * need S := by
        dsimp only [μ]; field_simp [ne_of_gt hQ_pos]
      have h3 : (MU_CRIT : ℝ) * ((needLo : ℝ) / (Q_CRIT : ℝ)) ≤ (MU_CRIT : ℝ) * need S :=
        mul_le_mul_of_nonneg_left hneed_lo (Nat.cast_nonneg _)
      have h4 : (MU_CRIT : ℝ) * (needLo : ℝ) / (Q_CRIT : ℝ) =
          (MU_CRIT : ℝ) * ((needLo : ℝ) / (Q_CRIT : ℝ)) := by ring
      linarith
    have hnu_K : ((NU_CRIT * K : ℕ) : ℝ) ≤ (Q_CRIT : ℝ) * (ν * (T.card : ℝ)) := by
      rw [Nat.cast_mul]
      have h1 : (Q_CRIT : ℝ) * (ν * (T.card : ℝ)) = (NU_CRIT : ℝ) * (T.card : ℝ) := by
        dsimp only [ν]; field_simp [ne_of_gt hQ_pos]
      rw [h1]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hK) (Nat.cast_nonneg _)
    have hD_R : (D : ℝ) * (LOG10_UPPER_CRIT : ℝ) + ((∑ x ∈ A, wCritB x : ℕ) : ℝ) <
        (logPref : ℝ) + (((MU_CRIT * needLo) / Q_CRIT : ℕ) : ℝ) + ((NU_CRIT * K : ℕ) : ℝ) := by
      exact_mod_cast hD_trim
    have h10_le : (Q_CRIT : ℝ) * ((D : ℝ) * Real.log 10) ≤ (D : ℝ) * (LOG10_UPPER_CRIT : ℝ) := by
      have h1 := (le_div_iff₀ hQ_pos).mp log10_upper_bound
      have h2 : (Q_CRIT : ℝ) * ((D : ℝ) * Real.log 10) = (D : ℝ) * (Real.log 10 * (Q_CRIT : ℝ)) := by ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg D)
    have hlog_prod : Real.log ((∏ p ∈ P, p : ℕ) : ℝ) =
        (∑ s ∈ S, Real.log (s : ℝ)) + ∑ x ∈ T, Real.log (x : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (hP.1 p hp).1.ne_zero),
        ← hunionST, Finset.sum_union hdisjST]
    have hmu_lt : (Q_CRIT : ℝ) * (μ * need S) ≤ (Q_CRIT : ℝ) * (μ * ∑ x ∈ T, (1 : ℝ) / (x : ℝ)) := by
      have := mul_le_mul_of_nonneg_left (le_of_lt hneed) hμ0
      exact mul_le_mul_of_nonneg_left this (le_of_lt hQ_pos)
    have hlog_lt : (D : ℝ) * Real.log 10 < Real.log ((∏ p ∈ P, p : ℕ) : ℝ) := by
      have hmul_lt : (Q_CRIT : ℝ) * ((D : ℝ) * Real.log 10) <
          (Q_CRIT : ℝ) * Real.log ((∏ p ∈ P, p : ℕ) : ℝ) := by
        rw [hlog_prod]
        linarith only [h10_le, hD_R, hlogPref_le, hmu_need, hnu_K, hmu_lt, hsum_fR, hT_le_A, hA_le_nat]
      exact lt_of_mul_lt_mul_left hmul_lt (le_of_lt hQ_pos)
    have hlog_pow : (D : ℝ) * Real.log 10 = Real.log (((10 ^ D : ℕ) : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    rw [hlog_pow] at hlog_lt
    have hpos10 : (0 : ℝ) < ((10 ^ D : ℕ) : ℝ) := by positivity
    have hposP : (0 : ℝ) < ((∏ p ∈ P, p : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun p hp => (hP.1 p hp).1.pos
    exact Nat.cast_lt.mp ((Real.log_lt_log_iff hpos10 hposP).mp hlog_lt)
  refine ⟨hK8132, hlog_bound 8132 40732 hK8132 hokRaw, ?_⟩
  intro hmod4
  have hScard : S.card = 3 := by rw [hS]; decide
  have hrem : (3 + T.card) % 4 = 2 := by
    rw [← hScard, ← hcardP]
    simpa [Nat.ModEq] using hmod4
  have hK8135 : 8135 ≤ T.card := by omega
  exact hlog_bound 8135 40747 hK8135 hokFin

end Giuga.MaxLean
