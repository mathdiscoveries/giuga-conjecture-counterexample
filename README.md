# How Many Prime Factors Could a Counterexample to Giuga's Conjecture Have? (`Giuga`)

Lean 4 (`v4.35.0`) + Mathlib formalization of lower bounds for counterexamples
to Giuga's conjecture (1950): no composite $n \ge 2$ satisfies
$\sum_{k=1}^{n-1} k^{n-1} \equiv -1 \pmod n$.

**Verification scope.** All 28 compared theorem specifications in `Challenge.lean`
(which intentionally holds Palomar Comparator `sorry` placeholders) are proved in
`Solution.lean` and the audited `Giuga` library using Lean 4 + Mathlib with zero
`sorry`, zero `native_decide`, and only Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`); `Solution.lean` is prepared for Palomar
Comparator checking against `Challenge.lean`, which runs in the Palomar
submission pipeline after submission and is pending. `Giuga/Verify.lean` runs `#print axioms` on
212 declarations of the library. No external
certificates are used: `Giuga/MaxLean.lean` (`normal_five_leaf_partition`)
proves exhaustiveness of the five-leaf partition of normal odd prime sets,
`Giuga/MaxLeanCertL1.lean` through `Giuga/MaxLeanCertL5.lean` check the five
Boolean leaf certificates inside the Lean 4 kernel by `rfl`, and
`Giuga/MaxLeanSoundness.lean` proves certificate soundness. Whether a
counterexample to Giuga's conjecture exists remains open; no theorem here
asserts or refutes Giuga's conjecture.

## Core Main Theorems (Theorems 2–4)

The 28 compared declarations in namespace `GiugaChallenge` form the exported
verification inventory (not 28 independent advances). The three core headline
theorems of the companion paper (numbered Theorems 2–4 after Conjecture 1) are:

1. **Counterexample factor count (Theorem 2, label `thm:main-count`).**
   `giuga_8138_primes`: every Giuga counterexample has at least $8{,}138$
   distinct prime factors.
2. **Counterexample decimal digits (Theorem 3, label `thm:main-digits`).**
   `giuga_gt_10_pow_40747`: every Giuga counterexample satisfies
   $n > 10^{40747}$, so it has at least $40{,}748$ decimal digits.
3. **Exact minima (Theorem 4, label `thm:normal-min`).**
   `thm_normal_min_unconditional`: the minimum size of a normal odd prime set
   $P$ with $\sum_{p \in P} 1/p > 1$ is exactly $8{,}135$, with product above
   $10^{40732}$ and attained by a normal set $G$ with
   $10^{40732} < \prod G < 10^{40733}$; and the seven-rule local class
   `IsSevenRuleLocalSet` (normal odd prime sets with $3 \notin P$ satisfying
   local conditions modeled on value-one counterexamples) has minimum size
   exactly $8{,}138$, with product above $10^{40747}$ for every member, attained
   by a set $W$ with $10^{40749} < \prod W < 10^{40750}$ (exactly $40{,}750$
   digits) and $\lfloor \prod W / 5 \rfloor \equiv 2 \pmod 5$. The compared
   theorem asserts existence only, and that floor-quotient congruence by itself
   does not export $5 \mid \prod W$. The failure of the Giuga cofactor condition
   at $p = 5$ is proved in the library for the concrete witness `W_321169`
   (`Giuga/MaxLeanWitness321169.lean` proves $5 \in W$, hence
   $5 \mid \prod W$, alongside $(\prod W / 5) \bmod 5 = 2$).

## Supporting Compared Declarations (25 Declarations)

The remaining 25 compared declarations provide supporting projections,
intermediate normal-set floors, standalone witness constructions, smaller-certificate
benchmarks, local rules, and edge-dual lemmas:
`normal_odd_prime_card_ge_8135`, `normal_odd_prime_prod_gt_10_pow_40732`,
`normal_odd_prime_mod4_prod_gt_10_pow_40747`,
`normal_odd_prime_min_eq_8135_unconditional` (count-only projection of
Theorem 4); the smaller-certificate benchmarks `unconditional_normal_set_575`,
`giuga_unconditional_578_primes`, `giuga_unconditional_gt_10_pow_1803`, and
`giuga_gt_10_pow_36083_unconditional`; the standalone witness existence
theorems `exists_normal_odd_prime_set_8135` (Theorem 5) and
`exists_ceiling_witness_8138` (Theorem 6; each compared statement asserts
existence only, proved via concrete sets in the `Giuga` library: an
8,135-element normal set and an 8,138-element normal set with $3 \notin W$,
all leave-one-out reciprocal sums at most $1$, and product between $10^{40750}$
and $10^{40751}$); the edge-dual relaxation theorems
`edge_dual_le_ub_of_independent`, `lemma_w_edge_dual_count`,
`lemma_w_edge_dual_prod`, `lemma_w_frontier_count`, `lemma_w_refinement1`,
`lemma_w_refinement2`, `lemma_w_refinement2_strict`, and
`lemma_w_refinement2_route_a` (Lemma W); `odd_prime_8135_ge_83341` (every set
of at least $8{,}135$ odd primes contains a prime $\ge 83{,}341$); the local
rules `giuga_reciprocity_rule`, `giuga_residue_mod_8`, `giuga_exactness_rule`,
and `giuga_card_mod_eight`; and the transfer corollaries
`cor_giuga_8138_primes` and `cor_giuga_gt_10_pow_36083`, which take the
normal-set floor as an explicit hypothesis (that floor is itself proved as
`normal_odd_prime_card_ge_8135`).

## Conditional Statements

Eleven of the 28 compared theorems assume that a counterexample exists, so
they hold vacuously if Giuga's conjecture is true. Ten have hypotheses that
are satisfiable exactly when `GiugaChallenge.GiugaConjecture` fails:
`giuga_unconditional_578_primes`, `giuga_unconditional_gt_10_pow_1803`,
`giuga_reciprocity_rule`, `giuga_residue_mod_8`, `giuga_card_mod_eight`,
`cor_giuga_8138_primes`, `cor_giuga_gt_10_pow_36083`, `giuga_8138_primes`,
`giuga_gt_10_pow_36083_unconditional` and `giuga_gt_10_pow_40747`. One,
`giuga_exactness_rule`, has hypotheses satisfiable exactly when
`GiugaChallenge.GiugaValueOneConjecture` fails. `Giuga/Sanity.lean` proves
these equivalences and gives explicit data satisfying the hypotheses of the
thirteen other compared theorems that have hypotheses; the remaining four are
hypothesis-free existence or exact-minimum statements. Both conjectures are
named propositions only.

## Proved in Lean, Not Compared

Six further theorems are proved in Lean (axioms printed in
`Giuga/Verify.lean`) but are not compared, because their hypotheses are not
shown satisfiable in Lean: `lemma_C_general`, `lemma_C_91476`,
`lemma_C_prod_gt_10_pow_446177`, `cor_giuga_route_a_gt_10_pow_40747`,
`lemma_C_91476_unconditional` and
`lemma_C_prod_gt_10_pow_446177_unconditional`. The Route (a) bound
`cor_giuga_route_a_gt_10_pow_40747` is superseded by the compared theorem
`giuga_gt_10_pow_40747`.

## Local Verification

```sh
lake build Challenge Solution Giuga
lake env lean Giuga/Verify.lean
lake env lean Giuga/Sanity.lean
lake comparator --inadvisably-no-sandbox --config comparator.json
```

The companion write-up and archive are at
https://mathdiscoveries.org/results/giuga.

## Disclosure & License

The human author selected the problem, operated the workflow, and curated the
release. AI systems carried out the mathematical discovery, proof drafting,
Lean 4 formalization, and internal reviews; specific AI model names,
versions, and raw prompt/session transcripts are unrecorded in this archive
(see the `automation` block of `formalization.yaml`).
Mechanical checking was done by the Lean 4 kernel through
`lake build` and `Giuga/Verify.lean`; independent Palomar Comparator
verification runs in the Palomar submission pipeline after submission and is
pending. No human mathematician has yet refereed the proof. Licensed under Apache-2.0 (see `LICENSE`).

## Prior Work and Antecedents

- **Giuseppe Giuga**, *"Su una presumibile proprietà caratteristica dei numeri primi"* (`https://zbmath.org/0045.01801`) — *Ist. Lombardo Sci. Lett., Rend., Cl. Sci. Mat. Natur.*, III. Ser. 14(83) (1951), 511–518. Secondary attribution and zbMATH record (Zbl 0045.01801) checked; original Italian primary text unavailable/unread (Bedocchi 1985, pp. 229–230 cites 1950 and pp. 516–519). Poses Giuga's conjecture and introduces the prime-divisor characterization and normal-set reduction credited in `Giuga/Defs.lean`.
- **Edmondo Bedocchi**, *"Note on a conjecture on prime numbers"* (`https://zbmath.org/0598.10018`) — Original Italian title: Nota ad una congettura sui numeri primi (Zbl 0598.10018). Primary text pp. 229–231 and 235 checked. Establishes the > 1,700-digit bound and identifies the greedy normal odd prime sequence crossing reciprocal sum 1 at 8,135 primes (rank 8,134).
- **D. Borwein, J. M. Borwein, P. B. Borwein, and R. Girgensohn**, *"Giuga's Conjecture on Primality"* (`https://doi.org/10.1080/00029890.1996.12004697`) — Read in full (pp. 40–50). Reviews Giuga's 1950 conjecture and > 1,000-digit bound, proves the modulo-4 count congruence $m \equiv v + 1 \pmod 4$, establishes 3,459 primes / 13,887 digits, and states Open Problem 5 (36,069 digits / normal-set ceiling).
- **Laerte Sorini**, *"Un metodo euristico per la soluzione della congettura di Giuga"* (`https://ora.uniurb.it/handle/11576/2677336`) — Quaderni di Economia, Matematica e Statistica 68, Università di Urbino (2001); CORE 88825444. Abstract only checked; full primary text unread. Title explicitly describes the method as heuristic; secondary summaries report a bound near $10^{36,067}$ (noted in `Giuga/UnconditionalAndDigits.lean` for historical comparison only; no theorem or priority claim here depends on it).
- **Jonathan Borwein, Christopher Maitland, and Matthew Skerritt**, *"Computation of an improved lower bound to Giuga's primality conjecture"* (`https://doi.org/10.5281/zenodo.10408952`) — Read in full (Zbl 1284.11002; Zenodo mirror DOI 10.5281/zenodo.10408952). Prior published counterexample lower bound of 4,771 prime factors and 19,908 decimal digits ($n > 10^{19907}$) at depth 311 via prefix-only normal-set domination.
- **Nikolaos Mavrotheris**, *"Characteristic-vector congruences for weak primary pseudoperfect and Giuga numbers"* (`https://doi.org/10.5281/zenodo.22085830`) — Zenodo (2026). Partial full text read: title page, abstract, introduction, and Theorem 1 (Giuga specialization) checked; full unimodular lattice proof unread. Establishes the modulo-8 factor-count congruence $m \equiv v + 1 \pmod 8$ for Giuga counterexamples; `Giuga/UnconditionalAndDigits.lean` (`giuga_card_mod_eight`) proves this specialization independently via an elementary mod-8 identity and quadratic reciprocity.
- **Shubham Barmase et al. (listed with an AI co-author)**, *"Dual-LP Certified Lower Bounds and Spectral Matrix Invariants for Giuga's Primality Conjecture"* (`https://doi.org/10.5281/zenodo.24539270`) — Zenodo (November 25, 2026). Read in full (8 pages). Contemporary overlapping edge-dual LP preprint proving $k \ge 8{,}138$ prime factors, largest prime factor $> 265{,}000$, and $n > 10^{40730}$ ($40{,}731$ digits; Theorem 1.1) via weak LP duality up to $321{,}000$ ($\nu = 0$ case) and $3 \nmid n$ at value one (Proposition 2.3), verified in 50-digit interval arithmetic with five structural spine theorems in Lean 4 (v4.36.0). This repository adds the positive count multiplier reaching $40{,}748$ digits ($10^{40747} < n$), exact relaxed minima and the $40{,}748$–$40{,}750$ local digit window, and pure-kernel Lean 4 verification of the full five-leaf finite certificate.
- **Floris Alderliefste (submitter; AI-authored)**, *"Size and counting bounds for Giuga-Agoh counterexamples, after Borwein, Hughes, Luca, Pomerance and Shparlinski"* (`https://hexagonmath.org/abs/2612.00263v1`) — Hexagon preprint 2612.00263v1 (December 3, 2026). Abstract and landing page checked; full PDF unread. Subsequent December 2026 preprint citing our November 2026 bounds ($8{,}138$ prime divisors, $40{,}748$ digits) and imposing cofactor congruences via integer flows and Euclidean division to report $n > 10^{43750}$ ($43{,}751$ digits) and a prime factor $> 475{,}000$.
- **José María Grau and Raúl Sánchez Galán**, *"Size and counting bounds for Giuga's primality conjecture"* (`https://arxiv.org/abs/2612.08266`) — `arXiv:2612.08266v1` (December 4, 2026). Main text pp. 1–12 and references read; supplement unread. Subsequent December 2026 preprint citing our November 2026 draft and $40{,}750$-digit cofactor-at-5 witness, combining edge prices with auxiliary polynomial divisibility tables encoding simultaneous cofactor congruences across $146{,}965$ to prove $n > 5 \cdot 10^{65319}$ ($65{,}320$ digits, Theorem 2) and a prime divisor $> 721{,}282$ (Theorem 4), with Lean 4.19 certificates using `native_decide`.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
