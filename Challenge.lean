/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq

/-!
# Palomar Challenge: Lower Bounds and Local Ceilings for Giuga's Conjecture

Defines Giuga counterexamples (`IsGiugaCounterexample`), normal odd prime sets
(`IsNormalOddPrimeSet`), the edge-dual linear-programming relaxation primitives
(`need`, `IsConflictEdge`, `IsTailPrime`, `IsIndependent`, `edgeDualUB`), the Route (a)
modulo-4 lifting map (`routeALiftK`) and the seven-rule local class
(`IsSevenRuleLocalSet`), together with 28 compared theorems. It also names two
open propositions, `GiugaConjecture` and `GiugaValueOneConjecture`; no theorem
here asserts or refutes either of them.

- **Counterexample lower bounds** (hypothesis: `n` is a Giuga counterexample):
  `giuga_unconditional_578_primes`, `giuga_unconditional_gt_10_pow_1803`,
  `giuga_8138_primes`, `giuga_gt_10_pow_36083_unconditional`,
  `giuga_gt_10_pow_40747`.
- **Normal-set bounds**: `unconditional_normal_set_575`,
  `normal_odd_prime_card_ge_8135`, `normal_odd_prime_prod_gt_10_pow_40732`,
  `normal_odd_prime_mod4_prod_gt_10_pow_40747`, `odd_prime_8135_ge_83341`.
- **Exact witnesses and minima**: `exists_normal_odd_prime_set_8135`,
  `exists_ceiling_witness_8138`, `normal_odd_prime_min_eq_8135_unconditional`,
  `thm_normal_min_unconditional`.
- **Lemma W structural theorems**: `edge_dual_le_ub_of_independent`,
  `lemma_w_edge_dual_count`, `lemma_w_edge_dual_prod`, `lemma_w_frontier_count`,
  `lemma_w_refinement1`, `lemma_w_refinement2`, `lemma_w_refinement2_strict`,
  `lemma_w_refinement2_route_a`.
- **Local obstruction rules**: `giuga_reciprocity_rule`, `giuga_residue_mod_8`,
  `giuga_exactness_rule`, `giuga_card_mod_eight`.
- **Transfer theorems taking the normal-set floor `hN1` as a hypothesis**:
  `cor_giuga_8138_primes`, `cor_giuga_gt_10_pow_36083`.
-/

@[expose] public section

namespace GiugaChallenge

open scoped BigOperators

/-- A composite integer `n ≥ 2` is a counterexample to Giuga's conjecture when
`∑_{k=1}^{n-1} k^(n-1) ≡ n - 1 [MOD n]`. -/
def IsGiugaCounterexample (n : ℕ) : Prop :=
  2 ≤ n ∧ ¬ Nat.Prime n ∧ (∑ k ∈ Finset.Ico 1 n, k ^ (n - 1)) ≡ n - 1 [MOD n]

/-- Giuga's conjecture (open): no integer is a counterexample in the sense of
`IsGiugaCounterexample`. This is only a named proposition; nothing here asserts it. -/
def GiugaConjecture : Prop :=
  ∀ n : ℕ, ¬ IsGiugaCounterexample n

/-- Giuga's conjecture at value one (open): no counterexample `n` satisfies
`∑_{p ∣ n} n / p = n + 1`. This is only a named proposition; nothing here asserts it. -/
def GiugaValueOneConjecture : Prop :=
  ∀ n : ℕ, IsGiugaCounterexample n → ∑ p ∈ n.primeFactors, n / p ≠ n + 1

/-- A finite set `P` of odd primes is normal when no prime `q ∈ P` divides `r - 1`
for any larger prime `r ∈ P`. -/
def IsNormalOddPrimeSet (P : Finset ℕ) : Prop :=
  (∀ p ∈ P, Nat.Prime p ∧ Odd p) ∧ (∀ q ∈ P, ∀ r ∈ P, q < r → ¬ (q ∣ r - 1))

/-- Remaining reciprocal mass needed past a fixed prefix `S`: `need S = 1 - ∑_{s ∈ S} 1/s`. -/
noncomputable def need (S : Finset ℕ) : ℝ :=
  1 - ∑ s ∈ S, (1 : ℝ) / (s : ℝ)

/-- Two primes `q < r` form a conflict edge when `q ∣ r - 1`. -/
def IsConflictEdge (q r : ℕ) : Prop :=
  q < r ∧ q ∣ r - 1

/-- `x` is a tail prime of leaf `(p_d, S)` when `x` is an odd prime with `p_d ≤ x`
and `¬ (s ∣ x - 1)` for every `s ∈ S`. -/
def IsTailPrime (S : Finset ℕ) (p_d x : ℕ) : Prop :=
  Nat.Prime x ∧ Odd x ∧ p_d ≤ x ∧ ∀ s ∈ S, ¬ (s ∣ x - 1)

/-- A vertex subset `A` is independent with respect to edge set `E` when no edge of `E`
has both endpoints in `A`. -/
def IsIndependent (E : Finset (ℕ × ℕ)) (A : Finset ℕ) : Prop :=
  ∀ e ∈ E, ¬ (e.1 ∈ A ∧ e.2 ∈ A)

/-- The edge-dual upper bound on vertex set `U`, edge set `E`, vertex weights `w`,
and dual edge variables `η`. -/
noncomputable def edgeDualUB (U : Finset ℕ) (E : Finset (ℕ × ℕ))
    (w : ℕ → ℝ) (η : ℕ × ℕ → ℝ) : ℝ :=
  (∑ e ∈ E, η e) +
    ∑ v ∈ U, max 0 (w v - ∑ e ∈ E.filter (fun e => e.1 = v ∨ e.2 = v), η e)

/-- Least integer `K' ≥ K` satisfying `sCard + K' ≡ 2 [MOD 4]`. -/
def routeALiftK (sCard K : ℕ) : ℕ :=
  K + (6 - (sCard + K) % 4) % 4

/-- Unconditional 575-prime lower bound for any normal odd prime set with reciprocal sum `> 1`. -/
theorem unconditional_normal_set_575 {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    575 ≤ P.card := by
  sorry

/-- Unconditional 578-prime lower bound for every counterexample to Giuga's conjecture. -/
theorem giuga_unconditional_578_primes {n : ℕ} (hn : IsGiugaCounterexample n) :
    578 ≤ n.primeFactors.card := by
  sorry

/-- Unconditional 1,804-digit lower bound (`10 ^ 1803 < n`) for every Giuga counterexample. -/
theorem giuga_unconditional_gt_10_pow_1803 {n : ℕ} (hn : IsGiugaCounterexample n) :
    10 ^ 1803 < n := by
  sorry

/-- Unconditional existence of an 8,135-element normal odd prime set with reciprocal sum `> 1`
and product strictly between `10 ^ 40732` and `10 ^ 40733` (`40,733` decimal digits). -/
theorem exists_normal_odd_prime_set_8135 :
    ∃ G : Finset ℕ, IsNormalOddPrimeSet G ∧ G.card = 8135 ∧
      (1 : ℚ) < (∑ p ∈ G, (1 : ℚ) / (p : ℚ)) ∧
      (1 : ℝ) < (∑ p ∈ G, (1 : ℝ) / (p : ℝ)) ∧
      10 ^ 40732 < (∏ p ∈ G, p) ∧ (∏ p ∈ G, p) < 10 ^ 40733 := by
  sorry

/-- Unconditional existence of an 8,138-element normal odd prime set satisfying all seven
local Giuga counterexample rules simultaneously, with product between `10 ^ 40750` and
`10 ^ 40751` (`40,751` decimal digits). -/
theorem exists_ceiling_witness_8138 :
    ∃ W : Finset ℕ,
      IsNormalOddPrimeSet W ∧
      W.card = 8138 ∧
      3 ∉ W ∧
      (1 : ℝ) < (∑ p ∈ W, (1 : ℝ) / (p : ℝ)) ∧
      (∀ p ∈ W, (∑ q ∈ W.erase p, (1 : ℝ) / (q : ℝ)) ≤ 1) ∧
      ((W.filter (fun p => p % 4 = 3)).card % 4 = 0 ∨
        (W.filter (fun p => p % 4 = 3)).card % 4 = 1) ∧
      (∑ p ∈ W, p) ≡ 1 + (∏ p ∈ W, p) [MOD 8] ∧
      10 ^ 40750 < (∏ p ∈ W, p) ∧
      (∏ p ∈ W, p) < 10 ^ 40751 := by
  sorry

/-- General edge-dual upper bound for any independent subset `A ⊆ U`. -/
theorem edge_dual_le_ub_of_independent {U A : Finset ℕ} {E : Finset (ℕ × ℕ)}
    {w : ℕ → ℝ} {η : ℕ × ℕ → ℝ}
    (hsub : A ⊆ U) (hind : IsIndependent E A) (hη : ∀ e ∈ E, 0 ≤ η e) :
    (∑ x ∈ A, w x) ≤ edgeDualUB U E w η := by
  sorry

/-- Lemma W, Form (E) (Edge-Dual Count Bound). -/
theorem lemma_w_edge_dual_count {S T U : Finset ℕ} {E : Finset (ℕ × ℕ)}
    {p_d : ℕ} {Λ : ℝ} {η : ℕ × ℕ → ℝ}
    (hT : IsNormalOddPrimeSet T)
    (hTail : ∀ x ∈ T, IsTailPrime S p_d x)
    (hneed : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ))
    (hΛ : 0 < Λ)
    (hU : ∀ x, IsTailPrime S p_d x → (x : ℝ) < Λ → x ∈ U)
    (hE : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U ∧ IsConflictEdge e.1 e.2)
    (hη : ∀ e ∈ E, 0 ≤ η e) :
    Λ * (need S - edgeDualUB U E (fun x => (1 : ℝ) / (x : ℝ) - 1 / Λ) η) < (T.card : ℝ) := by
  sorry

/-- Lemma W, Form (E) (Edge-Dual Product / Log Bound). -/
theorem lemma_w_edge_dual_prod {S T U : Finset ℕ} {E : Finset (ℕ × ℕ)}
    {p_d : ℕ} {Λ μ : ℝ} {η : ℕ × ℕ → ℝ}
    (hT : IsNormalOddPrimeSet T)
    (hTail : ∀ x ∈ T, IsTailPrime S p_d x)
    (hneed : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ))
    (hΛ : 1 ≤ Λ)
    (hμ0 : 0 < μ)
    (hμ : μ ≤ Λ * Real.log Λ)
    (hU : ∀ x, IsTailPrime S p_d x → (x : ℝ) < Λ → x ∈ U)
    (hE : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U ∧ IsConflictEdge e.1 e.2)
    (hη : ∀ e ∈ E, 0 ≤ η e) :
    μ * need S - edgeDualUB U E (fun x => μ / (x : ℝ) - Real.log (x : ℝ)) η <
      ∑ x ∈ T, Real.log (x : ℝ) := by
  sorry

/-- Complete Frontier Theorem combining Lemma W Form (E) count certificates over a finite
cover `F` containing every normal odd prime set below `p_d`. Every member `S ∈ F` (including
any extra sets beyond normal odd prime prefixes) enters `min_{S ∈ F} (|S| + B S)`, so extra
members can only lower the certified bound. -/
theorem lemma_w_frontier_count {p_d : ℕ} {F : Finset (Finset ℕ)}
    (hF : ∀ S : Finset ℕ, IsNormalOddPrimeSet S → (∀ s ∈ S, s < p_d) → S ∈ F)
    (Λ : Finset ℕ → ℝ) (U : Finset ℕ → Finset ℕ) (E : Finset ℕ → Finset (ℕ × ℕ))
    (η : Finset ℕ → ℕ × ℕ → ℝ) (B : Finset ℕ → ℕ)
    (hΛ : ∀ S ∈ F, 0 < Λ S)
    (hU : ∀ S ∈ F, ∀ x, IsTailPrime S p_d x → (x : ℝ) < Λ S → x ∈ U S)
    (hE : ∀ S ∈ F, ∀ e ∈ E S, e.1 ∈ U S ∧ e.2 ∈ U S ∧ IsConflictEdge e.1 e.2)
    (hη : ∀ S ∈ F, ∀ e ∈ E S, 0 ≤ η S e)
    (hB : ∀ S ∈ F, (B S : ℝ) - 1 ≤
      Λ S * (need S - edgeDualUB (U S) (E S) (fun x => (1 : ℝ) / (x : ℝ) - 1 / Λ S) (η S)))
    {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    F.inf' ⟨∅, hF ∅ ⟨fun _ h => False.elim (Finset.notMem_empty _ h),
        fun _ h => False.elim (Finset.notMem_empty _ h)⟩
        (fun _ h => False.elim (Finset.notMem_empty _ h))⟩
        (fun S => S.card + B S) ≤ P.card := by
  sorry

/-- Lemma W, Refinement 1 (scaled count weights `Λ / x - 1`). -/
theorem lemma_w_refinement1 {S T U : Finset ℕ} {E : Finset (ℕ × ℕ)}
    {p_d : ℕ} {Λ : ℝ} {η : ℕ × ℕ → ℝ}
    (hT : IsNormalOddPrimeSet T)
    (hTail : ∀ x ∈ T, IsTailPrime S p_d x)
    (hneed : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ))
    (hΛ : 0 < Λ)
    (hU : ∀ x, IsTailPrime S p_d x → (x : ℝ) < Λ → x ∈ U)
    (hE : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U ∧ IsConflictEdge e.1 e.2)
    (hη : ∀ e ∈ E, 0 ≤ η e) :
    Λ * need S - edgeDualUB U E (fun x => Λ / (x : ℝ) - 1) η < (T.card : ℝ) := by
  sorry

/-- Lemma W, Refinement 2 (exact `≤` form with `0 ≤ μ`). Uses totalized vertex weight
`w(x) = μ / x + ν - Real.log x` for `x > 0` with Lean's totalized extension `w(0) = ν`
(since `μ / (0 : ℝ) = 0` and `Real.log 0 = 0`); `hU` only requires `U` to cover eligible tail
primes below `C`, and any auxiliary `0 ∈ U` adds a nonnegative contribution
`max 0 (ν - ∑_{e ∋ 0} η e)` to `edgeDualUB`, weakening (lowering) the certified bound. -/
theorem lemma_w_refinement2 {S T U : Finset ℕ} {E : Finset (ℕ × ℕ)}
    {p_d K : ℕ} {μ ν C : ℝ} {η : ℕ × ℕ → ℝ}
    (hT : IsNormalOddPrimeSet T)
    (hTail : ∀ x ∈ T, IsTailPrime S p_d x)
    (hneed : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ))
    (hK : K ≤ T.card)
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hC : 0 < C)
    (hfC : μ / C + ν - Real.log C ≤ 0)
    (hU : ∀ x, IsTailPrime S p_d x → (x : ℝ) < C → x ∈ U)
    (hE : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U ∧ IsConflictEdge e.1 e.2)
    (hη : ∀ e ∈ E, 0 ≤ η e) :
    μ * need S + ν * (K : ℝ) -
        edgeDualUB U E (fun x => μ / (x : ℝ) + ν - Real.log (x : ℝ)) η ≤
      ∑ x ∈ T, Real.log (x : ℝ) := by
  sorry

/-- Lemma W, Refinement 2 (strict `<` form when `0 < μ`). Uses totalized vertex weight
`w(x) = μ / x + ν - Real.log x` for `x > 0` with Lean's totalized extension `w(0) = ν`
(since `μ / (0 : ℝ) = 0` and `Real.log 0 = 0`); `hU` only requires `U` to cover eligible tail
primes below `C`, and any auxiliary `0 ∈ U` adds a nonnegative contribution
`max 0 (ν - ∑_{e ∋ 0} η e)` to `edgeDualUB`, weakening (lowering) the certified bound. -/
theorem lemma_w_refinement2_strict {S T U : Finset ℕ} {E : Finset (ℕ × ℕ)}
    {p_d K : ℕ} {μ ν C : ℝ} {η : ℕ × ℕ → ℝ}
    (hT : IsNormalOddPrimeSet T)
    (hTail : ∀ x ∈ T, IsTailPrime S p_d x)
    (hneed : need S < ∑ x ∈ T, (1 : ℝ) / (x : ℝ))
    (hK : K ≤ T.card)
    (hμ : 0 < μ) (hν : 0 ≤ ν) (hC : 0 < C)
    (hfC : μ / C + ν - Real.log C ≤ 0)
    (hU : ∀ x, IsTailPrime S p_d x → (x : ℝ) < C → x ∈ U)
    (hE : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U ∧ IsConflictEdge e.1 e.2)
    (hη : ∀ e ∈ E, 0 ≤ η e) :
    μ * need S + ν * (K : ℝ) -
        edgeDualUB U E (fun x => μ / (x : ℝ) + ν - Real.log (x : ℝ)) η <
      ∑ x ∈ T, Real.log (x : ℝ) := by
  sorry

/-- Lemma W Refinement 2 with Route (a) modulo-4 linear lift. Uses totalized vertex weight
`w(x) = μ / x + ν - Real.log x` for `x > 0` with Lean's totalized extension `w(0) = ν`
(since `μ / (0 : ℝ) = 0` and `Real.log 0 = 0`); `hU` only requires `U` to cover eligible tail
primes below `C`, and any auxiliary `0 ∈ U` adds a nonnegative contribution
`max 0 (ν - ∑_{e ∋ 0} η e)` to `edgeDualUB`, weakening (lowering) the certified bound. -/
theorem lemma_w_refinement2_route_a {P U : Finset ℕ} {E : Finset (ℕ × ℕ)}
    {p_d K : ℕ} {μ ν C : ℝ} {η : ℕ × ℕ → ℝ}
    (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ))
    (hmod4 : P.card ≡ 2 [MOD 4])
    (hK : K ≤ (P.filter (p_d ≤ ·)).card)
    (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hC : 0 < C)
    (hfC : μ / C + ν - Real.log C ≤ 0)
    (hU : ∀ x, IsTailPrime (P.filter (· < p_d)) p_d x → (x : ℝ) < C → x ∈ U)
    (hE : ∀ e ∈ E, e.1 ∈ U ∧ e.2 ∈ U ∧ IsConflictEdge e.1 e.2)
    (hη : ∀ e ∈ E, 0 ≤ η e) :
    let S := P.filter (· < p_d)
    let K' := routeALiftK S.card K
    (∑ s ∈ S, Real.log (s : ℝ)) + μ * need S + ν * (K' : ℝ) -
        edgeDualUB U E (fun x => μ / (x : ℝ) + ν - Real.log (x : ℝ)) η ≤
      Real.log (∏ p ∈ P, (p : ℝ)) := by
  sorry

/-- Unconditional 8,135th odd prime lower bound: every finite set of at least `8,135` odd primes
contains a prime `≥ 83,341`. -/
theorem odd_prime_8135_ge_83341 {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, Nat.Prime p ∧ Odd p) (hcard : 8135 ≤ Q.card) :
    ∃ p ∈ Q, 83341 ≤ p := by
  sorry

/-- Unconditional quadratic-reciprocity obstruction: the count of prime factors `p ≡ 3 [MOD 4]`
of any Giuga counterexample is congruent to `0` or `1` modulo `4`. -/
theorem giuga_reciprocity_rule {n : ℕ} (hn : IsGiugaCounterexample n) :
    (n.primeFactors.filter (fun p => p % 4 = 3)).card % 4 = 0 ∨
      (n.primeFactors.filter (fun p => p % 4 = 3)).card % 4 = 1 := by
  sorry

/-- Unconditional modulo-8 residue rule: `∑ p ≡ v + n [MOD 8]` for every Giuga counterexample
of value `v`. -/
theorem giuga_residue_mod_8 {n v : ℕ} (hn : IsGiugaCounterexample n)
    (hv : ∑ p ∈ n.primeFactors, n / p = v * n + 1) :
    (∑ p ∈ n.primeFactors, p) ≡ v + n [MOD 8] := by
  sorry

/-- Unconditional exactness rule at value `v = 1`: `(∑ 1/q) - 1 < 1/p` for every `p ∣ n`. -/
theorem giuga_exactness_rule {n : ℕ} (hn : IsGiugaCounterexample n)
    (hv1 : ∑ p ∈ n.primeFactors, n / p = n + 1)
    {p : ℕ} (hp : p ∈ n.primeFactors) :
    (∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ)) - 1 < 1 / (p : ℝ) := by
  sorry

/-- Unconditional modulo-8 count congruence: `n.primeFactors.card ≡ v + 1 [MOD 8]` for every
Giuga counterexample `n` of value `v`. -/
theorem giuga_card_mod_eight {n v : ℕ} (hn : IsGiugaCounterexample n)
    (hv : ∑ p ∈ n.primeFactors, n / p = v * n + 1) :
    n.primeFactors.card ≡ v + 1 [MOD 8] := by
  sorry

/-- Conditional 8,138-prime counterexample bound (parameterized by `hN1`). -/
theorem cor_giuga_8138_primes
    (hN1 : ∀ P : Finset ℕ, IsNormalOddPrimeSet P → (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ) →
      8135 ≤ P.card)
    {n : ℕ} (hn : IsGiugaCounterexample n) :
    8138 ≤ n.primeFactors.card := by
  sorry

/-- Conditional 36,084-digit counterexample bound (`10 ^ 36083 < n`) from `hN1` alone,
with zero external logarithm-certificate hypotheses. -/
theorem cor_giuga_gt_10_pow_36083
    (hN1 : ∀ P : Finset ℕ, IsNormalOddPrimeSet P → (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ) →
      8135 ≤ P.card)
    {n : ℕ} (hn : IsGiugaCounterexample n) :
    10 ^ 36083 < n := by
  sorry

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

/-- Unconditional normal-set cardinality floor (`|P| ≥ 8,135`). -/
theorem normal_odd_prime_card_ge_8135 (P : Finset ℕ) (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    8135 ≤ P.card := by
  sorry

/-- Unconditional normal-set product floor (`10 ^ 40732 < ∏ P`). -/
theorem normal_odd_prime_prod_gt_10_pow_40732 {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) :
    10 ^ 40732 < ∏ p ∈ P, p := by
  sorry

/-- Unconditional Route (a) product floor (`10 ^ 40747 < ∏ P` when `|P| ≡ 2 [MOD 4]`). -/
theorem normal_odd_prime_mod4_prod_gt_10_pow_40747 {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) (hmod4 : P.card ≡ 2 [MOD 4]) :
    10 ^ 40747 < ∏ p ∈ P, p := by
  sorry

/-- Unconditional Theorem 1: every Giuga counterexample has at least `8,138` prime divisors. -/
theorem giuga_8138_primes {n : ℕ} (hn : IsGiugaCounterexample n) :
    8138 ≤ n.primeFactors.card := by
  sorry

/-- Unconditional BBBG Open Problem 5 bound (`10 ^ 36083 < n`). -/
theorem giuga_gt_10_pow_36083_unconditional {n : ℕ} (hn : IsGiugaCounterexample n) :
    10 ^ 36083 < n := by
  sorry

/-- Unconditional Theorem 2: every Giuga counterexample satisfies `10 ^ 40747 < n` (≥ 40,748 digits). -/
theorem giuga_gt_10_pow_40747 {n : ℕ} (hn : IsGiugaCounterexample n) :
    10 ^ 40747 < n := by
  sorry

/-- Unconditional exactness of `N₁ = 8,135`. -/
theorem normal_odd_prime_min_eq_8135_unconditional :
    (∀ P : Finset ℕ, IsNormalOddPrimeSet P → (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ) →
      8135 ≤ P.card) ∧
      ∃ G : Finset ℕ, IsNormalOddPrimeSet G ∧
        (1 : ℝ) < (∑ p ∈ G, (1 : ℝ) / (p : ℝ)) ∧ G.card = 8135 := by
  sorry

/-- Unconditional Theorem 3: exact normal-set minima (`8,135` primes; every such set has
product above `10 ^ 40732`, and some set of `8,135` primes has `40,733` digits) and
seven-rule value-one local class minima (`8,138` primes; every member has product above
`10 ^ 40747`). The final existential asserts only that some seven-rule local set `W` of
`8,138` primes has product strictly between `10 ^ 40749` and `10 ^ 40750` (exactly
`40,750` digits) and `((∏ W) / 5) % 5 = 2` (the Giuga cofactor failure at `p = 5`
additionally uses `5 ∣ ∏ W`, proved in the library for the concrete witness rather
than exported in this statement). -/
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
  sorry

end GiugaChallenge
