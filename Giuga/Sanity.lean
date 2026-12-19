/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Solution

/-!
Hypothesis-satisfiability witnesses, conditional open-problem receipts, and affirmative and
negative definition tests for `GiugaChallenge`.

* Every compared theorem whose hypotheses can be met gets a `*_nonvacuous`
  witness: explicit data satisfying every hypothesis at once.
* Every compared theorem whose hypotheses include a Giuga counterexample gets a
  `cond_*` receipt instead: its hypotheses are jointly satisfiable if and only if
  the named open problem (`GiugaConjecture` or `GiugaValueOneConjecture`) fails.
  No theorem here proves either open problem or its negation.
-/

@[expose] public section

namespace GiugaSanity

open GiugaChallenge

/-! ## Shared facts -/

/-- `need {1, 2} = -1/2`, so `need {1, 2}` is below the empty reciprocal sum. -/
theorem need_one_two_lt_zero : need {1, 2} < ∑ x ∈ (∅ : Finset ℕ), (1 : ℝ) / (x : ℝ) := by
  norm_num [need]

/-- No integer is a tail prime of a prefix containing `1`, since `1 ∣ x - 1`. -/
theorem not_isTailPrime_one_two (p_d x : ℕ) : ¬ IsTailPrime {1, 2} p_d x :=
  fun hx => hx.2.2.2 1 (by simp) (one_dvd _)

/-- The empty set is a normal odd prime set. -/
theorem isNormalOddPrimeSet_empty : IsNormalOddPrimeSet ∅ :=
  ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩

/-! ## Hypothesis-satisfiability witnesses -/

/-- Hypothesis-satisfiability witness for `GiugaChallenge.unconditional_normal_set_575` (the 8,135-prime set). -/
theorem unconditional_normal_set_575_nonvacuous :
    ∃ (P : Finset ℕ) (_ : IsNormalOddPrimeSet P)
      (_ : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)), True := by
  obtain ⟨G, hG, -, -, hs, -⟩ := exists_normal_odd_prime_set_8135
  exact ⟨G, hG, hs, trivial⟩

/-- Hypothesis-satisfiability witness for `GiugaChallenge.normal_odd_prime_card_ge_8135` (the 8,135-prime set). -/
theorem normal_odd_prime_card_ge_8135_nonvacuous :
    ∃ (P : Finset ℕ) (_ : IsNormalOddPrimeSet P)
      (_ : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)), True :=
  unconditional_normal_set_575_nonvacuous

/-- Hypothesis-satisfiability witness for `GiugaChallenge.normal_odd_prime_prod_gt_10_pow_40732`
(the 8,135-prime set). -/
theorem normal_odd_prime_prod_gt_10_pow_40732_nonvacuous :
    ∃ (P : Finset ℕ) (_ : IsNormalOddPrimeSet P)
      (_ : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)), True :=
  unconditional_normal_set_575_nonvacuous

/-- Hypothesis-satisfiability witness for `GiugaChallenge.normal_odd_prime_mod4_prod_gt_10_pow_40747`
(the 8,138-prime ceiling set, `8138 ≡ 2 [MOD 4]`). -/
theorem normal_odd_prime_mod4_prod_gt_10_pow_40747_nonvacuous :
    ∃ (P : Finset ℕ) (_ : IsNormalOddPrimeSet P)
      (_ : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) (_ : P.card ≡ 2 [MOD 4]), True := by
  obtain ⟨W, hW, hc, -, hs, -⟩ := exists_ceiling_witness_8138
  exact ⟨W, hW, hs, by rw [hc]; decide, trivial⟩

/-- Hypothesis-satisfiability witness for `GiugaChallenge.odd_prime_8135_ge_83341` (the 8,135-prime set). -/
theorem odd_prime_8135_ge_83341_nonvacuous :
    ∃ (Q : Finset ℕ) (_ : ∀ p ∈ Q, Nat.Prime p ∧ Odd p) (_ : 8135 ≤ Q.card), True := by
  obtain ⟨G, hG, hc, -⟩ := exists_normal_odd_prime_set_8135
  exact ⟨G, hG.1, hc.ge, trivial⟩

/-- Hypothesis-satisfiability witness for `GiugaChallenge.edge_dual_le_ub_of_independent`:
`U = {3, 5}`, `A = {3} ⊆ U`, `E = {(3, 7)}`, unit weights `w = 1`, dual `η = 0`. -/
theorem edge_dual_le_ub_of_independent_nonvacuous :
    ∃ (U A : Finset ℕ) (E : Finset (ℕ × ℕ)) (w : ℕ → ℝ) (η : ℕ × ℕ → ℝ)
      (_ : A ⊆ U) (_ : IsIndependent E A) (_ : ∀ e ∈ E, 0 ≤ η e), True :=
  ⟨{3, 5}, {3}, {(3, 7)}, fun _ => 1, fun _ => 0, by decide,
    by unfold IsIndependent; decide, fun _ _ => le_rfl, trivial⟩

/-- Hypothesis-satisfiability witness for `GiugaChallenge.lemma_w_edge_dual_count`:
`S = {1, 2}` (so `need S = -1/2` and no tail primes exist), `T = U = E = ∅`, `Λ = 1`. -/
theorem lemma_w_edge_dual_count_nonvacuous :
    ∃ (S T U : Finset ℕ) (E : Finset (ℕ × ℕ)) (p_d : ℕ) (Λ : ℝ) (η : ℕ × ℕ → ℝ)
      (_ : IsNormalOddPrimeSet T)
      (_ : ∀ x ∈ T, IsTailPrime S p_d x)
      (_ : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ))
      (_ : 0 < Λ)
      (_ : ∀ x, IsTailPrime S p_d x → (x : ℝ) < Λ → x ∈ U)
      (_ : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U ∧ IsConflictEdge e.1 e.2)
      (_ : ∀ e ∈ E, 0 ≤ η e), True :=
  ⟨{1, 2}, ∅, ∅, ∅, 0, 1, fun _ => 0, isNormalOddPrimeSet_empty,
    fun _ h => absurd h (Finset.notMem_empty _), need_one_two_lt_zero, one_pos,
    fun x hx _ => absurd hx (not_isTailPrime_one_two 0 x),
    fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _),
    trivial⟩

/-- Hypothesis-satisfiability witness for `GiugaChallenge.lemma_w_edge_dual_prod`:
`S = {1, 2}`, `T = U = E = ∅`, `Λ = 3`, `μ = 1` (`1 ≤ 3 log 3`). -/
theorem lemma_w_edge_dual_prod_nonvacuous :
    ∃ (S T U : Finset ℕ) (E : Finset (ℕ × ℕ)) (p_d : ℕ) (Λ μ : ℝ) (η : ℕ × ℕ → ℝ)
      (_ : IsNormalOddPrimeSet T)
      (_ : ∀ x ∈ T, IsTailPrime S p_d x)
      (_ : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ))
      (_ : 1 ≤ Λ)
      (_ : 0 < μ)
      (_ : μ ≤ Λ * Real.log Λ)
      (_ : ∀ x, IsTailPrime S p_d x → (x : ℝ) < Λ → x ∈ U)
      (_ : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U ∧ IsConflictEdge e.1 e.2)
      (_ : ∀ e ∈ E, 0 ≤ η e), True := by
  refine ⟨{1, 2}, ∅, ∅, ∅, 0, 3, 1, fun _ => 0, isNormalOddPrimeSet_empty,
    fun _ h => absurd h (Finset.notMem_empty _), need_one_two_lt_zero, by norm_num, one_pos,
    ?_, fun x hx _ => absurd hx (not_isTailPrime_one_two 0 x),
    fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _),
    trivial⟩
  have h3 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
  norm_num at h3
  linarith

/-- Hypothesis-satisfiability witness for `GiugaChallenge.lemma_w_frontier_count`:
`p_d = 0` (so `F = {∅}`), `Λ = 1`, `U = E = ∅`, `η = 0`, `B = 0`, and `P` the
8,135-prime set. -/
theorem lemma_w_frontier_count_nonvacuous :
    ∃ (p_d : ℕ) (F : Finset (Finset ℕ))
      (_ : ∀ S : Finset ℕ, IsNormalOddPrimeSet S → (∀ s ∈ S, s < p_d) → S ∈ F)
      (Λ : Finset ℕ → ℝ) (U : Finset ℕ → Finset ℕ) (E : Finset ℕ → Finset (ℕ × ℕ))
      (η : Finset ℕ → ℕ × ℕ → ℝ) (B : Finset ℕ → ℕ)
      (_ : ∀ S ∈ F, 0 < Λ S)
      (_ : ∀ S ∈ F, ∀ x, IsTailPrime S p_d x → (x : ℝ) < Λ S → x ∈ U S)
      (_ : ∀ S ∈ F, ∀ e ∈ E S, e.1 ∈ U S ∧ e.2 ∈ U S ∧ IsConflictEdge e.1 e.2)
      (_ : ∀ S ∈ F, ∀ e ∈ E S, 0 ≤ η S e)
      (_ : ∀ S ∈ F, (B S : ℝ) - 1 ≤
        Λ S * (need S - edgeDualUB (U S) (E S) (fun x => (1 : ℝ) / (x : ℝ) - 1 / Λ S) (η S)))
      (P : Finset ℕ) (_ : IsNormalOddPrimeSet P)
      (_ : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)), True := by
  obtain ⟨G, hG, -, -, hs, -⟩ := exists_normal_odd_prime_set_8135
  refine ⟨0, {∅}, ?_, fun _ => 1, fun _ => ∅, fun _ => ∅, fun _ _ => 0, fun _ => 0,
    fun _ _ => one_pos, ?_, ?_, ?_, ?_, G, hG, hs, trivial⟩
  · intro S _ h
    have hS : S = ∅ :=
      Finset.eq_empty_of_forall_notMem fun s hs => absurd (h s hs) (Nat.not_lt_zero _)
    simp [hS]
  · intro _ _ x hx hlt
    have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx.1.one_lt.le
    exact absurd hlt (not_lt.mpr h1)
  · intro _ _ _ h
    exact absurd h (Finset.notMem_empty _)
  · intro _ _ _ h
    exact absurd h (Finset.notMem_empty _)
  · intro S hS
    rw [Finset.mem_singleton] at hS
    subst hS
    simp [need, edgeDualUB]

/-- Hypothesis-satisfiability witness for `GiugaChallenge.lemma_w_refinement1`:
`S = {1, 2}` (so `need S = -1/2` and no tail primes exist), `T = U = E = ∅`, `Λ = 1`. -/
theorem lemma_w_refinement1_nonvacuous :
    ∃ (S T U : Finset ℕ) (E : Finset (ℕ × ℕ)) (p_d : ℕ) (Λ : ℝ) (η : ℕ × ℕ → ℝ)
      (_ : IsNormalOddPrimeSet T)
      (_ : ∀ x ∈ T, IsTailPrime S p_d x)
      (_ : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ))
      (_ : 0 < Λ)
      (_ : ∀ x, IsTailPrime S p_d x → (x : ℝ) < Λ → x ∈ U)
      (_ : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U ∧ IsConflictEdge e.1 e.2)
      (_ : ∀ e ∈ E, 0 ≤ η e), True :=
  lemma_w_edge_dual_count_nonvacuous

/-- Hypothesis-satisfiability witness for `GiugaChallenge.lemma_w_refinement2`:
`S = {1, 2}`, `T = U = E = ∅`, `K = 0`, `μ = 1`, `ν = 0`, `C = 3`
(`1/3 - log 3 ≤ 0`). -/
theorem lemma_w_refinement2_nonvacuous :
    ∃ (S T U : Finset ℕ) (E : Finset (ℕ × ℕ)) (p_d K : ℕ) (μ ν C : ℝ) (η : ℕ × ℕ → ℝ)
      (_ : IsNormalOddPrimeSet T)
      (_ : ∀ x ∈ T, IsTailPrime S p_d x)
      (_ : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ))
      (_ : K ≤ T.card)
      (_ : 0 ≤ μ) (_ : 0 ≤ ν) (_ : 0 < C)
      (_ : μ / C + ν - Real.log C ≤ 0)
      (_ : ∀ x, IsTailPrime S p_d x → (x : ℝ) < C → x ∈ U)
      (_ : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U ∧ IsConflictEdge e.1 e.2)
      (_ : ∀ e ∈ E, 0 ≤ η e), True := by
  refine ⟨{1, 2}, ∅, ∅, ∅, 0, 0, 1, 0, 3, fun _ => 0, isNormalOddPrimeSet_empty,
    fun _ h => absurd h (Finset.notMem_empty _), need_one_two_lt_zero, le_rfl, zero_le_one, le_rfl,
    by norm_num, ?_, fun x hx _ => absurd hx (not_isTailPrime_one_two 0 x),
    fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _),
    trivial⟩
  have h3 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
  norm_num at h3
  linarith

/-- Hypothesis-satisfiability witness for `GiugaChallenge.lemma_w_refinement2_strict`:
`S = {1, 2}`, `T = U = E = ∅`, `K = 0`, `μ = 1`, `ν = 0`, `C = 3`
(`1/3 - log 3 ≤ 0`). -/
theorem lemma_w_refinement2_strict_nonvacuous :
    ∃ (S T U : Finset ℕ) (E : Finset (ℕ × ℕ)) (p_d K : ℕ) (μ ν C : ℝ) (η : ℕ × ℕ → ℝ)
      (_ : IsNormalOddPrimeSet T)
      (_ : ∀ x ∈ T, IsTailPrime S p_d x)
      (_ : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ))
      (_ : K ≤ T.card)
      (_ : 0 < μ) (_ : 0 ≤ ν) (_ : 0 < C)
      (_ : μ / C + ν - Real.log C ≤ 0)
      (_ : ∀ x, IsTailPrime S p_d x → (x : ℝ) < C → x ∈ U)
      (_ : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U ∧ IsConflictEdge e.1 e.2)
      (_ : ∀ e ∈ E, 0 ≤ η e), True := by
  refine ⟨{1, 2}, ∅, ∅, ∅, 0, 0, 1, 0, 3, fun _ => 0, isNormalOddPrimeSet_empty,
    fun _ h => absurd h (Finset.notMem_empty _), need_one_two_lt_zero, le_rfl, one_pos, le_rfl,
    by norm_num, ?_, fun x hx _ => absurd hx (not_isTailPrime_one_two 0 x),
    fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _),
    trivial⟩
  have h3 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
  norm_num at h3
  linarith

/-- Hypothesis-satisfiability witness for `GiugaChallenge.lemma_w_refinement2_route_a`: `P` the
8,138-prime ceiling set (`8138 ≡ 2 [MOD 4]`), `p_d = 0`, `K = 0`, `μ = ν = 0`,
`C = 1`, `U = E = ∅`. -/
theorem lemma_w_refinement2_route_a_nonvacuous :
    ∃ (P U : Finset ℕ) (E : Finset (ℕ × ℕ)) (p_d K : ℕ) (μ ν C : ℝ) (η : ℕ × ℕ → ℝ)
      (_ : IsNormalOddPrimeSet P)
      (_ : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ))
      (_ : P.card ≡ 2 [MOD 4])
      (_ : K ≤ (P.filter (p_d ≤ ·)).card)
      (_ : 0 ≤ μ) (_ : 0 ≤ ν) (_ : 0 < C)
      (_ : μ / C + ν - Real.log C ≤ 0)
      (_ : ∀ x, IsTailPrime (P.filter (· < p_d)) p_d x → (x : ℝ) < C → x ∈ U)
      (_ : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U ∧ IsConflictEdge e.1 e.2)
      (_ : ∀ e ∈ E, 0 ≤ η e), True := by
  obtain ⟨W, hW, hc, -, hs, -⟩ := exists_ceiling_witness_8138
  refine ⟨W, ∅, ∅, 0, 0, 0, 0, 1, fun _ => 0, hW, hs, by rw [hc]; decide, Nat.zero_le _,
    le_rfl, le_rfl, one_pos, by simp,
    fun x hx hlt => absurd hlt (not_lt.mpr (by exact_mod_cast hx.1.one_lt.le)),
    fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _),
    trivial⟩

/-! ## Conditional open-problem receipts -/

/-- The hypothesis `IsGiugaCounterexample n` is satisfiable exactly when Giuga's
conjecture fails. -/
theorem counterexample_iff_not_conjecture :
    (∃ (n : ℕ) (_ : IsGiugaCounterexample n), True) ↔ ¬ GiugaConjecture := by
  constructor
  · rintro ⟨n, hn, -⟩ h
    exact h n hn
  · intro h
    obtain ⟨n, hn⟩ := not_forall_not.mp h
    exact ⟨n, hn, trivial⟩

/-- Conditional receipt for `GiugaChallenge.giuga_unconditional_578_primes`. -/
theorem cond_giuga_unconditional_578_primes :
    (∃ (n : ℕ) (_ : IsGiugaCounterexample n), True) ↔ ¬ GiugaConjecture :=
  counterexample_iff_not_conjecture

/-- Conditional receipt for `GiugaChallenge.giuga_unconditional_gt_10_pow_1803`. -/
theorem cond_giuga_unconditional_gt_10_pow_1803 :
    (∃ (n : ℕ) (_ : IsGiugaCounterexample n), True) ↔ ¬ GiugaConjecture :=
  counterexample_iff_not_conjecture

/-- Conditional receipt for `GiugaChallenge.giuga_reciprocity_rule`. -/
theorem cond_giuga_reciprocity_rule :
    (∃ (n : ℕ) (_ : IsGiugaCounterexample n), True) ↔ ¬ GiugaConjecture :=
  counterexample_iff_not_conjecture

/-- Conditional receipt for `GiugaChallenge.giuga_8138_primes`. -/
theorem cond_giuga_8138_primes :
    (∃ (n : ℕ) (_ : IsGiugaCounterexample n), True) ↔ ¬ GiugaConjecture :=
  counterexample_iff_not_conjecture

/-- Conditional receipt for `GiugaChallenge.giuga_gt_10_pow_36083_unconditional`. -/
theorem cond_giuga_gt_10_pow_36083_unconditional :
    (∃ (n : ℕ) (_ : IsGiugaCounterexample n), True) ↔ ¬ GiugaConjecture :=
  counterexample_iff_not_conjecture

/-- Conditional receipt for `GiugaChallenge.giuga_gt_10_pow_40747`. -/
theorem cond_giuga_gt_10_pow_40747 :
    (∃ (n : ℕ) (_ : IsGiugaCounterexample n), True) ↔ ¬ GiugaConjecture :=
  counterexample_iff_not_conjecture

/-- The hypotheses "counterexample `n` of value `v`" are satisfiable exactly when Giuga's
conjecture fails: every counterexample has a value (`Giuga.giuga_exists_value`). -/
theorem counterexample_value_iff_not_conjecture :
    (∃ (n v : ℕ) (_ : IsGiugaCounterexample n)
      (_ : ∑ p ∈ n.primeFactors, n / p = v * n + 1), True) ↔ ¬ GiugaConjecture := by
  constructor
  · rintro ⟨n, -, hn, -, -⟩ h
    exact h n hn
  · intro h
    obtain ⟨n, hn⟩ := not_forall_not.mp h
    obtain ⟨v, ⟨-, hv⟩, -⟩ := Giuga.giuga_exists_value hn
    exact ⟨n, v, hn, hv, trivial⟩

/-- Conditional receipt for `GiugaChallenge.giuga_residue_mod_8`. -/
theorem cond_giuga_residue_mod_8 :
    (∃ (n v : ℕ) (_ : IsGiugaCounterexample n)
      (_ : ∑ p ∈ n.primeFactors, n / p = v * n + 1), True) ↔ ¬ GiugaConjecture :=
  counterexample_value_iff_not_conjecture

/-- Conditional receipt for `GiugaChallenge.giuga_card_mod_eight`. -/
theorem cond_giuga_card_mod_eight :
    (∃ (n v : ℕ) (_ : IsGiugaCounterexample n)
      (_ : ∑ p ∈ n.primeFactors, n / p = v * n + 1), True) ↔ ¬ GiugaConjecture :=
  counterexample_value_iff_not_conjecture

/-- The hypotheses "normal-set floor `hN1` and a counterexample `n`" are satisfiable exactly
when Giuga's conjecture fails: `hN1` is the proved `normal_odd_prime_card_ge_8135`. -/
theorem floor_counterexample_iff_not_conjecture :
    (∃ (_ : ∀ P : Finset ℕ, IsNormalOddPrimeSet P → (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ) →
        8135 ≤ P.card) (n : ℕ) (_ : IsGiugaCounterexample n), True) ↔ ¬ GiugaConjecture := by
  constructor
  · rintro ⟨-, n, hn, -⟩ h
    exact h n hn
  · intro h
    obtain ⟨n, hn⟩ := not_forall_not.mp h
    exact ⟨fun P hP hs => normal_odd_prime_card_ge_8135 P hP hs, n, hn, trivial⟩

/-- Conditional receipt for `GiugaChallenge.cor_giuga_8138_primes`. -/
theorem cond_cor_giuga_8138_primes :
    (∃ (_ : ∀ P : Finset ℕ, IsNormalOddPrimeSet P → (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ) →
        8135 ≤ P.card) (n : ℕ) (_ : IsGiugaCounterexample n), True) ↔ ¬ GiugaConjecture :=
  floor_counterexample_iff_not_conjecture

/-- Conditional receipt for `GiugaChallenge.cor_giuga_gt_10_pow_36083`. -/
theorem cond_cor_giuga_gt_10_pow_36083 :
    (∃ (_ : ∀ P : Finset ℕ, IsNormalOddPrimeSet P → (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ) →
        8135 ≤ P.card) (n : ℕ) (_ : IsGiugaCounterexample n), True) ↔ ¬ GiugaConjecture :=
  floor_counterexample_iff_not_conjecture

/-- Conditional receipt for `GiugaChallenge.giuga_exactness_rule`: a counterexample of
value one with a chosen prime factor exists exactly when `GiugaValueOneConjecture` fails
(every counterexample `n ≥ 2` has a prime factor). -/
theorem cond_giuga_exactness_rule :
    (∃ (n : ℕ) (_ : IsGiugaCounterexample n)
      (_ : ∑ p ∈ n.primeFactors, n / p = n + 1) (p : ℕ) (_ : p ∈ n.primeFactors), True) ↔
      ¬ GiugaValueOneConjecture := by
  constructor
  · rintro ⟨n, hn, hv, -, -, -⟩ h
    exact h n hn hv
  · intro h
    simp only [GiugaValueOneConjecture, not_forall, not_not] at h
    obtain ⟨n, hn, hv⟩ := h
    have hn1 : n ≠ 1 := by have := hn.1; omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn1
    have hn0 : n ≠ 0 := by have := hn.1; omega
    exact ⟨n, hn, hv, p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hn0⟩, trivial⟩

/-! ## Definition tests

Each test states the `GiugaChallenge` definition together with its library twin
(`Giuga.*`, and `Giuga.MaxLean.IsSevenRuleLocalSet`), whose body it repeats verbatim:
an affirmative test is a conjunction of the two, and a negative test rules out both. -/

/-- Affirmative test: `IsGiugaCounterexample n` unfolds to composite `n ≥ 2` with
`∑_{k=1}^{n-1} k^(n-1) ≡ n - 1 [MOD n]`, in the Challenge and in the library. -/
theorem affirmative_isGiugaCounterexample_iff (n : ℕ) :
    (IsGiugaCounterexample n ↔
      2 ≤ n ∧ ¬ Nat.Prime n ∧ (∑ k ∈ Finset.Ico 1 n, k ^ (n - 1)) ≡ n - 1 [MOD n]) ∧
    (Giuga.IsGiugaCounterexample n ↔
      2 ≤ n ∧ ¬ Nat.Prime n ∧ (∑ k ∈ Finset.Ico 1 n, k ^ (n - 1)) ≡ n - 1 [MOD n]) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- Negative test: the prime `7` satisfies the congruence but is not a counterexample. -/
theorem negative_isGiugaCounterexample_7 :
    ¬ (IsGiugaCounterexample 7 ∨ Giuga.IsGiugaCounterexample 7) :=
  fun h => h.elim (fun h => h.2.1 (by decide)) (fun h => h.2.1 (by decide))

/-- Negative test (planted mutant): the composite `4` fails the congruence
(`1 + 8 + 27 = 36 ≡ 0`, not `3`, modulo `4`). -/
theorem mutant_isGiugaCounterexample_4 :
    ¬ (IsGiugaCounterexample 4 ∨ Giuga.IsGiugaCounterexample 4) :=
  fun h => h.elim (fun h => absurd h.2.2 (by decide)) (fun h => absurd h.2.2 (by decide))

/-- Affirmative test: `{3, 5}` is a normal odd prime set (`3 ∤ 4`). -/
theorem affirmative_isNormalOddPrimeSet_3_5 :
    IsNormalOddPrimeSet {3, 5} ∧ Giuga.IsNormalOddPrimeSet {3, 5} := by
  unfold IsNormalOddPrimeSet Giuga.IsNormalOddPrimeSet
  decide

/-- Negative test (planted mutant): `{3, 7}` is not normal, since `3 ∣ 7 - 1`. -/
theorem mutant_isNormalOddPrimeSet_3_7 :
    ¬ (IsNormalOddPrimeSet {3, 7} ∨ Giuga.IsNormalOddPrimeSet {3, 7}) := by
  unfold IsNormalOddPrimeSet Giuga.IsNormalOddPrimeSet
  decide

/-- Negative test: `{2}` is not a normal odd prime set, since `2` is even. -/
theorem negative_isNormalOddPrimeSet_2 :
    ¬ (IsNormalOddPrimeSet {2} ∨ Giuga.IsNormalOddPrimeSet {2}) := by
  unfold IsNormalOddPrimeSet Giuga.IsNormalOddPrimeSet
  decide

/-- Affirmative test: `need {2} = 1/2`. -/
theorem affirmative_need_2 : need {2} = 1 / 2 ∧ Giuga.need {2} = 1 / 2 := by
  constructor <;> simp [need, Giuga.need] <;> norm_num

/-- Negative test: `need {2} ≠ 0`. -/
theorem negative_need_2 : ¬ (need {2} = 0 ∨ Giuga.need {2} = 0) := by
  rw [affirmative_need_2.1, affirmative_need_2.2]
  norm_num

/-- Affirmative test: `3 < 7` and `3 ∣ 7 - 1`, so `(3, 7)` is a conflict edge. -/
theorem affirmative_isConflictEdge_3_7 : IsConflictEdge 3 7 ∧ Giuga.IsConflictEdge 3 7 := by
  unfold IsConflictEdge Giuga.IsConflictEdge
  decide

/-- Negative test: `(3, 5)` is not a conflict edge (`3 ∤ 4`). -/
theorem negative_isConflictEdge_3_5 : ¬ (IsConflictEdge 3 5 ∨ Giuga.IsConflictEdge 3 5) := by
  unfold IsConflictEdge Giuga.IsConflictEdge
  decide

/-- Negative test (planted mutant): the order matters, `(7, 3)` is not a conflict edge. -/
theorem mutant_isConflictEdge_7_3 : ¬ (IsConflictEdge 7 3 ∨ Giuga.IsConflictEdge 7 3) := by
  unfold IsConflictEdge Giuga.IsConflictEdge
  decide

/-- Affirmative test: `11` is a tail prime of leaf `(5, {3})` (`11` odd prime, `5 ≤ 11`,
`3 ∤ 10`). -/
theorem affirmative_isTailPrime_3_5_11 :
    IsTailPrime {3} 5 11 ∧ Giuga.IsTailPrime {3} 5 11 := by
  unfold IsTailPrime Giuga.IsTailPrime
  decide

/-- Negative test: `7` is not a tail prime of leaf `(5, {3})`, since `3 ∣ 6`. -/
theorem negative_isTailPrime_3_5_7 :
    ¬ (IsTailPrime {3} 5 7 ∨ Giuga.IsTailPrime {3} 5 7) := by
  unfold IsTailPrime Giuga.IsTailPrime
  decide

/-- Negative test (planted mutant): `3` is below the threshold `5`, so not a tail prime. -/
theorem mutant_isTailPrime_empty_5_3 :
    ¬ (IsTailPrime ∅ 5 3 ∨ Giuga.IsTailPrime ∅ 5 3) := by
  unfold IsTailPrime Giuga.IsTailPrime
  decide

/-- Affirmative test: `{3, 5}` is independent with respect to edge set `{(3, 7)}`. -/
theorem affirmative_isIndependent_3_5 :
    IsIndependent {(3, 7)} {3, 5} ∧ Giuga.IsIndependent {(3, 7)} {3, 5} := by
  unfold IsIndependent Giuga.IsIndependent
  decide

/-- Negative test (planted mutant): `{3, 7}` contains both endpoints of edge `(3, 7)`. -/
theorem mutant_isIndependent_3_7 :
    ¬ (IsIndependent {(3, 7)} {3, 7} ∨ Giuga.IsIndependent {(3, 7)} {3, 7}) := by
  unfold IsIndependent Giuga.IsIndependent
  decide

/-- Affirmative test: one edge `(3, 7)` with dual `1/2` and unit weights on `{3, 7}` gives
`1/2 + (1 - 1/2) + (1 - 1/2) = 3/2`. -/
theorem affirmative_edgeDualUB_3_7 :
    edgeDualUB {3, 7} {(3, 7)} (fun _ => 1) (fun _ => 1 / 2) = 3 / 2 ∧
      Giuga.edgeDualUB {3, 7} {(3, 7)} (fun _ => 1) (fun _ => 1 / 2) = 3 / 2 := by
  constructor <;> simp [edgeDualUB, Giuga.edgeDualUB, Finset.filter_singleton] <;> norm_num

/-- Negative test (planted mutant): the `max 0` clamp means a negative weight is not
subtracted, so `edgeDualUB {3} ∅ (fun _ => -1) 0 ≠ -1`. -/
theorem mutant_edgeDualUB_clamp :
    ¬ (edgeDualUB {3} ∅ (fun _ => -1) (fun _ => 0) = -1 ∨
      Giuga.edgeDualUB {3} ∅ (fun _ => -1) (fun _ => 0) = -1) := by
  simp [edgeDualUB, Giuga.edgeDualUB]

/-- Affirmative test: from `sCard + K = 0`, the lift adds `2` to reach `2 [MOD 4]`. -/
theorem affirmative_routeALiftK_0_0 : routeALiftK 0 0 = 2 ∧ Giuga.routeALiftK 0 0 = 2 := by
  decide

/-- Affirmative test: `3 + 1 ≡ 0 [MOD 4]`, so `K = 1` lifts to `3` (`3 + 3 ≡ 2`). -/
theorem affirmative_routeALiftK_3_1 : routeALiftK 3 1 = 3 ∧ Giuga.routeALiftK 3 1 = 3 := by
  decide

/-- Negative test: when `sCard + K ≡ 2 [MOD 4]` already, the lift does not move `K`
past it (`routeALiftK 1 1 ≠ 5`). -/
theorem negative_routeALiftK_1_1 : ¬ (routeALiftK 1 1 = 5 ∨ Giuga.routeALiftK 1 1 = 5) := by
  decide

/-- Affirmative test: the seven-rule local class is inhabited at `8,138` primes
(`GiugaChallenge.thm_normal_min_unconditional`). -/
theorem affirmative_isSevenRuleLocalSet_8138 :
    ∃ W : Finset ℕ, IsSevenRuleLocalSet W ∧ Giuga.MaxLean.IsSevenRuleLocalSet W ∧
      W.card = 8138 := by
  obtain ⟨W, hW, hc, -⟩ := thm_normal_min_unconditional.2.2
  exact ⟨W, hW, hW, hc⟩

/-- Negative test: the empty set is not in the seven-rule local class (empty reciprocal sum). -/
theorem negative_isSevenRuleLocalSet_empty :
    ¬ (IsSevenRuleLocalSet ∅ ∨ Giuga.MaxLean.IsSevenRuleLocalSet ∅) := by
  rintro (h | h)
  · have := h.2.2.1
    norm_num at this
  · have := h.2.2.1
    norm_num at this

/-- Negative test (planted mutant): a set containing `3` is not in the seven-rule local
class. -/
theorem mutant_isSevenRuleLocalSet_3 :
    ¬ (IsSevenRuleLocalSet {3, 5} ∨ Giuga.MaxLean.IsSevenRuleLocalSet {3, 5}) :=
  fun h => h.elim (fun h => h.2.1 (by simp)) (fun h => h.2.1 (by simp))

end GiugaSanity
