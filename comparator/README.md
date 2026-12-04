# Comparator setup

Machine-checkable verification, with comparator (Lean's `lake comparator`, formerly
[leanprover/comparator](https://github.com/leanprover/comparator)),
that this repository proves the headline results claimed in [`formalization.yaml`](../formalization.yaml)
without having to read or trust the Lean development in `Grunwald2024Safe/`.

**Status.** 7 of the 22 challenges are proved in the project (`proposition_1`, `equation_6`,
`proposition_2_1`, `proposition_2_2`, `corollary_1`, `equation_9`, `theorem_2_grow`); 15 are
`sorry`. `scripts/comparator-verify.sh proposition_1` passed, sandboxed, on 2026-12-04.

Each challenge is one file that imports modules of LMLExplore, LML, Tau Ceti and Mathlib only (those
the project uses), no project modules and no sibling helpers.

## The trust story

For each headline theorem `Grunwald2024Safe.<name>` there is a challenge file `Challenge_<name>.lean` and a
config `<name>.json`; the list is `targets.txt`:

| paper result | challenge(s) |
|---|---|
| Proposition 1 (e-values are conservative p-values) | `proposition_1` |
| (6) (Bayes factors against a simple null have expectation one) | `equation_6` |
| Proposition 2 (1) (products of conditional e-variables are test supermartingales) | `proposition_2_1` |
| Proposition 2 (2) (stopped test supermartingales are e-variables) | `proposition_2_2` |
| Corollary 1 (Ville–Robbins) | `corollary_1` |
| Example 1, (8) (Bayesian updating of Bayes factors) | `example_1` |
| (9) (the e-variables of a simple null are likelihood ratios) | `equation_9` |
| Theorem 1, (10), (11) (the GRO e-variable) | `theorem_1` |
| Corollary 2 (the GRO e-variable is the only Bayes factor with numerator q) | `corollary_2` |
| Example 2, (14) (the 2 × 2 table) | `example_2` |
| Example 3, (15) (the z-test with a Gaussian prior; errata E1, E2) | `example_3` |
| Theorem 1, first generalisation, (16) (GROW) | `theorem_1_grow` |
| Proposition 3, (18) (GROW under a monotone likelihood ratio) | `proposition_3` |
| Example 4 (exponential families) | `example_4` |
| Theorem 1, further generalisation, (19), (20) (REGROW) | `theorem_1_regrow` |
| (22) (redundancy–capacity) | `equation_22` |
| Theorem 1, full generality, (25)–(27) (errata E3, E4, E6) | `theorem_1_full` |
| (28), (29) (the right Haar Bayes factor of the t-test) | `equation_29` |
| Theorem 2, (30) (the divergence of the t-test) | `theorem_2` |
| §4.3, (28) (the t-test e-variable is GROW) | `theorem_2_grow` |
| §4.3 (the safe t-test with minimum effect sizes) | `safe_tTest` |
| (32), corrected (sample size of the GROW z-test; erratum E5) | `equation_32` |

Each challenge states the theorem with `sorry`, with every definition of the project that the
statement rests on copied verbatim from its source by
[challenge-gen](https://github.com/LeanTrustBuilders/challenge-gen); the definitions of
LMLExplore, LML, Tau Ceti and Mathlib that it uses are imported. A reader checks the *statement*
(the challenge file) by hand and lets comparator check that the project proves exactly it, with
no axioms beyond `propext`, `Classical.choice` and `Quot.sound`, the proofs replayed through the
kernel. The config also lists the lemmas the definitions use, left `sorry` in the challenge and
proved by the project, and the theorems Lean makes of the proofs inside definitions.

## Regenerating and running

`scripts/make-challenges.py` regenerates every challenge and config from `targets.txt`;
`lake build Comparator` checks that they compile; `scripts/comparator-verify.sh [--insecure]`
runs comparator on every config (see the script header for the sandbox requirements).
