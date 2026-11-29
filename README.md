# How Many Prime Factors Could a Counterexample to Giuga's Conjecture Have? (`Giuga`)

Unconditional pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization proving that every counterexample $n$ to Giuga's primality conjecture ($\sum_{k=1}^{n-1} k^{n-1} \equiv -1 \pmod n$ for composite $n \ge 2$) has at least **8,138 distinct prime factors** and satisfies **$n > 10^{40747}$ (at least 40,748 decimal digits)**, improving Borwein, Maitland, and Skerritt (4,771 prime factors, 19,908 digits).

**Verification Scope (100% Pure-Kernel Lean 4):**
Covers **all 7 of 7 main results (100%)**, **all 10 of 10 abstract claims (100%)**, and **all 14 of 14 proved preprint claims (100%)** inside Lean 4's pure kernel, with zero external certificate hypotheses (`31` compared theorems in `Challenge.lean` / `Solution.lean` / `comparator.json`; `212` axiom-audited declarations in the companion verification archive at mathdiscoveries.org; zero `sorry`, zero `native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only). Existence of a composite counterexample remains open.

## Formalized Headline Results (`Challenge.lean` / `Solution.lean`)

1. **Unconditional headline counterexample bounds (zero external hypotheses):**
   - `giuga_8138_primes`: every Giuga counterexample $n$ has at least $8{,}138$ distinct prime factors.
   - `giuga_gt_10_pow_40747`: every Giuga counterexample satisfies $n > 10^{40747}$ (at least $40{,}748$ decimal digits).
   - `giuga_gt_10_pow_36083_unconditional`: direct unconditional $n > 10^{36083}$ bound without log certificates.
   - `lemma_C_91476_unconditional` & `lemma_C_prod_gt_10_pow_446177_unconditional`: every high-value ($v \ge 2$) normal odd prime set has at least $91{,}476$ primes and product $> 10^{446177}$.
2. **Unconditional normal-set and seven-rule local class minima:**
   - `normal_odd_prime_card_ge_8135`, `normal_odd_prime_min_eq_8135_unconditional`, `thm_normal_min_unconditional`, `normal_odd_prime_prod_gt_10_pow_40732`, `exists_normal_odd_prime_set_8135`: exact minimum normal odd prime set size $8{,}135$ and $40{,}733$ decimal digits (attained by explicit greedy witness $G$).
   - `normal_odd_prime_mod4_prod_gt_10_pow_40747` & `exists_ceiling_witness_8138`: exact seven-rule value-one local class minimum ($8{,}138$ primes, $40{,}748\text{--}40{,}751$ digits).
3. **Unconditional Lemma W, Lemma C, local obstruction rules, and 8,135th odd prime lower bound (`>= 83,341`):**
   - `lemma_w_edge_dual_count`, `lemma_w_edge_dual_prod`, `lemma_w_frontier_count`, `lemma_w_refinement2_strict`, `lemma_w_refinement2_route_a`, `lemma_C_general`, `odd_prime_8135_ge_83341`, `giuga_reciprocity_rule`, `giuga_residue_mod_8`, `giuga_exactness_rule`, `giuga_card_mod_eight`.
4. **Retained Draft 5 unconditional baselines and parameterized transfer theorems:**
   - `unconditional_normal_set_575`, `giuga_unconditional_578_primes`, `giuga_unconditional_gt_10_pow_1803`, `lemma_C_91476`, `cor_giuga_8138_primes`, `cor_giuga_gt_10_pow_36083`, `lemma_C_prod_gt_10_pow_446177`, `cor_giuga_route_a_gt_10_pow_40747`.

## Companion Paper & Verification Archive

The companion Draft 6 preprint PDF, interactive Lean 4 Proof Blueprint, deterministic exact-integer corroboration script (`recompute.py`), full Lean 4 verification receipt (`VerifyDraft6.lean`, 212 declarations), and prior-work search logs live at https://mathdiscoveries.org/results/giuga.

## Local Verification

```sh
lake build Challenge Solution Giuga
```

## Disclosure & License

Generated and checked by AI research agents built and directed by **Tyler B. Hughes**. No human mathematician has yet refereed the proof. Licensed under Apache-2.0 (see `LICENSE`).
