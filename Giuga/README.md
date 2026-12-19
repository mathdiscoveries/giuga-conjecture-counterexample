# `Giuga`: Lean 4 Library for Lower Bounds on Giuga Counterexamples

Lean 4 (`v4.35.0`) + Mathlib library behind the 28 compared theorems of
`Challenge.lean` / `Solution.lean`. `Solution.lean` proves each compared
theorem by applying the corresponding declaration in namespace `Giuga` or
`Giuga.MaxLean`. The compared theorems use zero `sorry`, zero `native_decide`,
and only `propext`, `Classical.choice`, and `Quot.sound`. `Giuga/Verify.lean`
runs `#print axioms` on 212 library declarations.

## File Layout

- `Giuga.lean`: root module; imports `Defs`, `LemmaW`, `CeilingAndRules`,
  `UnconditionalAndDigits`, `Witness8135`, and `MaxLean`.
- `Giuga/Defs.lean`: `IsGiugaCounterexample`, Carmichael and Giuga
  conditions, normal odd prime sets, and the classical reductions K1, K2, K3
  and K7 (a counterexample is squarefree, odd, has a normal set of prime
  factors, and has a unique value `v` with `∑ n/p = v*n + 1`).
- `Giuga/LemmaW.lean`: the edge-dual relaxation (Lemma W): `need`,
  `IsConflictEdge`, `IsTailPrime`, `edgeDualUB`, the core edge-dual
  inequality, forest and edge-dual forms, the complete-frontier theorem, and
  Refinements 1 and 2.
- `Giuga/CeilingAndRules.lean`: Lemma C, the bound that any 8,135 odd primes
  include one at least 83,341 (kernel-checked bitmask sieve), the transfer
  corollary `cor_giuga_8138_primes`, and the local rules for reciprocity
  modulo 4, residues modulo 8, and exactness at value one.
- `Giuga/UnconditionalAndDigits.lean`: the modulo-8 count congruence
  `giuga_card_mod_eight`, the two-leaf certificate behind the bounds of 575
  elements, 578 prime factors and `10 ^ 1803 < n`, the transfer corollary
  `cor_giuga_gt_10_pow_36083`, and the Route (a) modulo-4 lift
  (`routeALiftK`, `lemma_w_refinement2_route_a`).
- `Giuga/Witness8135.lean`: the explicit 8,135-element normal set and the
  explicit 8,138-element set behind `exists_ceiling_witness_8138`.
- `Giuga/MaxLeanEngine.lean`: `Init`-only computational definitions
  evaluated by kernel reduction: a bitmask sieve up to 325,078, an integer
  logarithm lower bound, a radix trie, and the leaf and core evaluators.
- `Giuga/MaxLeanLog.lean`: Mathlib proofs that the integer logarithm bounds
  and the upper bound on `Real.log 10` are correct.
- `Giuga/MaxLeanSoundness.lean`: soundness of the sieve, trie and leaf/core
  verifiers, and the strict-capacity dual inequality `split_dual_bound`.
- `Giuga/MaxLeanCertL1.lean` to `Giuga/MaxLeanCertL5.lean`: one Boolean
  certificate per leaf of the five-leaf partition of normal odd prime sets,
  each checked inside the Lean 4 kernel by `rfl`. Combined with
  `normal_five_leaf_partition` (`Giuga/MaxLean.lean`) and certificate
  soundness (`Giuga/MaxLeanSoundness.lean`), for any normal odd prime set $P$
  with reciprocal sum $\sum_{p \in P} 1/p > 1$, leaves L1 to L4 give at least
  9,086 elements, and the critical leaf L5 (prefix `{5, 7, 13}`, `p_d = 17`,
  `C = 325,078`) gives at least 8,135 elements, product above `10 ^ 40732`,
  and product above `10 ^ 40747` under the modulo-4 lift.
- `Giuga/MaxLeanWitness321169.lean`: the explicit 8,138-element seven-rule
  set `W_321169` with product between `10 ^ 40749` and `10 ^ 40750`.
- `Giuga/MaxLean.lean`: the partition `normal_five_leaf_partition` and the
  main theorems in namespace `Giuga.MaxLean`.
- `Giuga/Verify.lean`: `#print axioms` for 212 library declarations.
- `Giuga/Sanity.lean` (not imported by the library): hypothesis-satisfiability witnesses,
  the equivalences between counterexample hypotheses and the failure of
  `GiugaConjecture` or `GiugaValueOneConjecture`, and definition tests
  (affirmative and negative tests for the nine definitions other than the
  two conjectures, with planted-mutant negative tests for seven of them).

## Compared Theorems and Their Proofs

| Compared theorem (`GiugaChallenge`) | Library declaration | Module |
|---|---|---|
| `giuga_8138_primes` (Theorem 2) | `Giuga.MaxLean.giuga_8138_primes` | `MaxLean.lean` |
| `giuga_gt_10_pow_40747` (Theorem 3) | `Giuga.MaxLean.giuga_gt_10_pow_40747` | `MaxLean.lean` |
| `thm_normal_min_unconditional` (Theorem 4) | `Giuga.MaxLean.thm_normal_min_unconditional` | `MaxLean.lean` |
| `normal_odd_prime_min_eq_8135_unconditional` | `Giuga.MaxLean.normal_odd_prime_min_eq_8135_unconditional` | `MaxLean.lean` |
| `normal_odd_prime_card_ge_8135` | `Giuga.MaxLean.normal_odd_prime_card_ge_8135` | `MaxLean.lean` |
| `normal_odd_prime_prod_gt_10_pow_40732` | `Giuga.MaxLean.normal_odd_prime_prod_gt_10_pow_40732` | `MaxLean.lean` |
| `normal_odd_prime_mod4_prod_gt_10_pow_40747` | `Giuga.MaxLean.normal_odd_prime_mod4_prod_gt_10_pow_40747` | `MaxLean.lean` |
| `giuga_gt_10_pow_36083_unconditional` | `Giuga.MaxLean.giuga_gt_10_pow_36083_unconditional` | `MaxLean.lean` |
| `exists_normal_odd_prime_set_8135` | `Giuga.exists_normal_odd_prime_set_8135` | `Witness8135.lean` |
| `exists_ceiling_witness_8138` | `Giuga.exists_ceiling_witness_8138` | `Witness8135.lean` |
| `unconditional_normal_set_575` | `Giuga.unconditional_normal_set_575` | `UnconditionalAndDigits.lean` |
| `giuga_unconditional_578_primes` | `Giuga.giuga_unconditional_578_primes` | `UnconditionalAndDigits.lean` |
| `giuga_unconditional_gt_10_pow_1803` | `Giuga.giuga_unconditional_gt_10_pow_1803` | `UnconditionalAndDigits.lean` |
| `lemma_w_edge_dual_count`, `lemma_w_edge_dual_prod`, `lemma_w_frontier_count`, `lemma_w_refinement2_strict` | same names in `Giuga` | `LemmaW.lean` |
| `edge_dual_le_ub_of_independent` | `Giuga.edge_dual_le_ub_of_independent` | `LemmaW.lean` |
| `lemma_w_refinement1` | `Giuga.lemma_w_refinement1` | `LemmaW.lean` |
| `lemma_w_refinement2` | `Giuga.lemma_w_refinement2` | `LemmaW.lean` |
| `lemma_w_refinement2_route_a` | `Giuga.lemma_w_refinement2_route_a` | `UnconditionalAndDigits.lean` |
| `odd_prime_8135_ge_83341` | `Giuga.odd_prime_8135_ge_83341` | `CeilingAndRules.lean` |
| `giuga_reciprocity_rule`, `giuga_residue_mod_8`, `giuga_exactness_rule` | same names in `Giuga` | `CeilingAndRules.lean` |
| `giuga_card_mod_eight` | `Giuga.giuga_card_mod_eight` | `UnconditionalAndDigits.lean` |
| `cor_giuga_8138_primes` | `Giuga.cor_giuga_8138_primes` | `CeilingAndRules.lean` |
| `cor_giuga_gt_10_pow_36083` | `Giuga.cor_giuga_gt_10_pow_36083` | `UnconditionalAndDigits.lean` |

The transfer corollaries `cor_giuga_8138_primes` and
`cor_giuga_gt_10_pow_36083` take the normal-set floor (every normal odd prime
set with reciprocal sum greater than 1 has at least 8,135 elements) as an
explicit hypothesis; that floor is proved as `normal_odd_prime_card_ge_8135`.

## Scope and Trust Boundary

- No external certificates or numerical hypotheses: `Giuga/MaxLean.lean`
  (`normal_five_leaf_partition`) proves exhaustiveness of the five-leaf
  partition of normal odd prime sets, `Giuga/MaxLeanCertL1.lean` through
  `Giuga/MaxLeanCertL5.lean` check the five Boolean leaf certificates inside
  the Lean 4 kernel by `rfl`, and `Giuga/MaxLeanSoundness.lean` proves
  certificate soundness.
- Eleven compared theorems assume a Giuga counterexample. Ten have hypotheses
  satisfiable exactly when `GiugaChallenge.GiugaConjecture` fails, and
  `giuga_exactness_rule` has hypotheses satisfiable exactly when
  `GiugaChallenge.GiugaValueOneConjecture` fails (`Giuga/Sanity.lean`). Both
  conjectures are open; neither is proved or refuted here.
- Proved in Lean, not compared, because their hypotheses are not shown
  satisfiable in Lean: `lemma_C_general`, `lemma_C_91476` (Lemma C), and
  `cor_giuga_route_a_gt_10_pow_40747` (`CeilingAndRules.lean`,
  `UnconditionalAndDigits.lean`); `lemma_C_prod_gt_10_pow_446177`
  (`UnconditionalAndDigits.lean`); and `lemma_C_91476_unconditional` and
  `lemma_C_prod_gt_10_pow_446177_unconditional` (`MaxLean.lean`).
  `cor_giuga_route_a_gt_10_pow_40747` is superseded by
  `giuga_gt_10_pow_40747`.

AI systems produced this library; the human author selected the problem,
operated the workflow, and curated the release. No human mathematician has yet refereed the proof.
