# Grunwald2024Safe

A Lean 4 formalization of *Safe testing* (Peter Grünwald, Rianne de Heide and Wouter M. Koolen,
Journal of the Royal Statistical Society Series B 86 (2024),
[arXiv:1906.07801](https://arxiv.org/abs/1906.07801)), on top of
[LMLExplore](https://github.com/LeanMachineLearning/LMLExplore), and so of
[LML](https://github.com/LeanMachineLearning/LML), [Tau Ceti](https://github.com/TauCetiProject/TauCeti)
and [Mathlib](https://github.com/leanprover-community/mathlib4). Made from
[lml-paper-template](https://github.com/LeanMachineLearning/lml-paper-template).

It covers the main text, Sections 1 to 6: e-variables and optional continuation
(Propositions 1 and 2, Corollary 1, Example 1), the GRO e-variable as a Bayes factor against the
reverse information projection (Theorem 1, Corollary 2, Examples 2 and 3), its GROW, REGROW and
full versions with monotone likelihood ratios and the redundancy–capacity theorem (Proposition 3,
Example 4, (22)), the Bayesian and safe t-tests (Theorem 2, (29)), and the sample size of the GROW
z-test ((32), corrected). LMLExplore's e-values library already contains much of it.

- Website: https://RemyDegenne.github.io/Grunwald2024Safe/, with the blueprint, the referee site and the
  literature links (which declarations formalize which results of the paper). CI builds it on each
  push to `main`. `scripts/formalize.sh` also commits the literature links, as
  `literature/annotations.jsonl`, when the paper is formalized and after the final bump.
- The paper: `source/`. Errors found in it, with their corrections: `notes/paper-errata.md`.
- The paper's results: `Grunwald2024Safe/GdHK2024/`, one file per result, listed with their status in
  `formalization.yaml`; comparator challenges in `comparator/`.
- Library-shaped material: `Grunwald2024Safe/ForLMLExplore/`, which Tau Ceti workers port to LMLExplore;
  `PAPER_ROADMAP.md` says where each item goes.

## Building

```bash
scripts/build.sh
```

The script fetches Mathlib's and Tau Ceti's prebuilt files, then runs `lake build`; its arguments go
to `lake build`.

## Working on it

The workflow is the `formalize-paper` skill of the `lml` Claude Code plugin
([lml-claude](https://github.com/LeanMachineLearning/lml-claude)). Phase 1 (outline, blueprint,
statements) is done in a Claude Code session. After it, `scripts/formalize.sh`, in a terminal or
tmux, proves the rest and sends the reusable parts to LMLExplore, with one agent or, as the end of
phase 1 chose (`--agents N` changes it), several agents on independent areas of the blueprint, each
in its own worktree under `.tauceti/slots/`.
