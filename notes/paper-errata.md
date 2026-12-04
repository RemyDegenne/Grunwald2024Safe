# Errata of *Safe testing*

Errors found in P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B
86 (2024), arXiv:1906.07801v5, while formalizing it, with their corrections. Each entry gives where
the error is (the revision of the paper, the result, the page or equation), the error, the
correction, the declarations that state the corrected form, the kind of error and when it was
found. Entries are numbered `E1`, `E2`, … and never renumbered.

## E1. Example 3: the displayed formula has no left-hand side

- **Where:** arXiv:1906.07801v5, Section 2.2, Example 3, the display after "By straightforward
  calculation".
- **Error:** the display reads `-(1/2) log (n + 1) + (1/2) (n + 1) μ̆_n²` with no left-hand side,
  and `μ̆_n = (∑_{i=1} Y_i) / (n + 1)` has no upper limit.
- **Correction:** `log E = -(1/2) log (n + 1) + (1/2) (n + 1) μ̆_n²` with
  `μ̆_n = (∑_{i=1}^n Y_i) / (n + 1)`, for the Bayes factor `E = p_W(Y) / p_0(Y)` of the example.
  The formula is then correct (a Gaussian integral), and it gives the threshold (15) with
  `5.99 ≈ 2 log 20`.
- **Lean:** `Grunwald2024Safe.example_3` states the formula and the threshold, with
  `2 log 20`, and proves them (round of 2026-12-04).
- **Kind:** typo.
- **Found:** phase-1 statement check (2026-12-04).

## E2. Example 3: the Bayes estimator differs from the maximum likelihood estimator by `-μ̂_n / (n + 1)`

- **Where:** arXiv:1906.07801v5, Section 2.2, Example 3, the sentence after the display: "the
  Bayes MAP estimator, which only differs from the ML estimator by `O(1/n²)`:
  `μ̆_n - μ̂_n = μ̂_n / (n (n + 1))`".
- **Error:** with `μ̂_n = (∑ Y_i) / n` and `μ̆_n = (∑ Y_i) / (n + 1)`,
  `μ̆_n - μ̂_n = (∑ Y_i) (1 / (n + 1) - 1 / n) = -(∑ Y_i) / (n (n + 1)) = -μ̂_n / (n + 1)`. The
  paper's expression has the wrong sign and an extra factor `1 / n`, and the difference is of
  order `μ̂_n / n`, not `O(1/n²)`. (Under the null, `μ̂_n` is of order `n^{-1/2}`, so the difference
  is of order `n^{-3/2}`; the conclusion of the example, `|μ̂_n| ⪰ √((log n) / n)`, is unaffected.)
- **Correction:** `μ̆_n - μ̂_n = -μ̂_n / (n + 1)`. A numerical check with `n = 5` gives
  `-0.0816` for both sides of the corrected identity, against `0.0163` for the paper's expression.
- **Lean:** the last conjunct of `Grunwald2024Safe.example_3`.
- **Kind:** wrong constant.
- **Found:** phase-1 statement check (2026-12-04).

## E3. Theorem 1, full generality: the projection property of `P₀*^[V]` is stated on the data instead of the coarsening

- **Where:** arXiv:1906.07801v5, Section 4.3, Theorem 1 in full generality, the sentence after
  (26): "`p₀*'` being the density of `P₀*^[V]`, a (potentially sub-) distribution for `V` that
  satisfies `inf_{W₀ ∈ 𝒲(Θ₀)} D(P_{W₁*} ‖ P_{W₀}) = D(P_{W₁*}^[V] ‖ P₀*^[V])`".
- **Error:** the left-hand side is the divergence between the laws of the data `Y`; by data
  processing it is at least `inf_{W₀} D(P_{W₁*}^[V] ‖ P_{W₀}^[V])`, and it can be larger: in the
  t-test, for a fixed prior `W₁*` on `(δ, σ)`, the infimum over the null of the divergence of the
  data exceeds the divergence of the laws of `V` (the infimum of (30) over the priors on `σ` is
  not attained), which is why the theorem is stated with a coarsening. Part (a) of the proof in
  Appendix A.2 constructs `P₀*^[V]` as the reverse information projection of `P_{W₁*}^[V]` on the
  laws of `V` under the null.
- **Correction:** `inf_{W₀ ∈ 𝒲(Θ₀)} D(P_{W₁*}^[V] ‖ P_{W₀}^[V]) = D(P_{W₁*}^[V] ‖ P₀*^[V])`.
- **Lean:** `Grunwald2024Safe.theorem_1_full` states the corrected property.
- **Kind:** typo.
- **Found:** phase-1 statement check (2026-12-04).

## E4. Theorem 1, full generality: the proof of essential uniqueness only covers `V = Y`

- **Where:** arXiv:1906.07801v5, Section 4.3, Theorem 1 in full generality ("`E^f` satisfies,
  essentially uniquely, (27)"), and Appendix A.2, Part (a), the paragraph ending "to conclude that
  `E^f` must be essentially equal to `E`".
- **Error:** the proof takes an e-variable `E` satisfying (27), deduces
  `E_{P_{W₁*}} [log E] ≥ E_{P_{W₁*}} [log E^f]`, and applies the simplest version of Theorem 1 to
  `Q = P_{W₁*}` to conclude `E = E^f`. That version, on the data `Y`, says that the e-variables
  with the largest expected logarithm under `P_{W₁*}` are essentially equal to the GRO e-variable
  of `P_{W₁*}` on `Y`, whose expected logarithm is `inf_{W₀} D(P_{W₁*} ‖ P_{W₀})`. When the
  coarsening loses information (see E3) that value can exceed
  `E_{P_{W₁*}} [log E^f] = D(P_{W₁*}^[V] ‖ P₀*^[V])`, and then the inequality does not make `E`
  GRO, and nothing forces `E = E^f`. Applied on `V` instead, the simplest version only covers the
  e-variables that are functions of `V`. The argument is complete when `V = Y` (the further
  generalisation), and when `inf_{W₀} D(P_{W₁*} ‖ P_{W₀}) = inf_{W₀} D(P_{W₁*}^[V] ‖ P_{W₀}^[V])`.
- **Correction:** essential uniqueness is proved among the e-variables that are functions of
  `V`, or for `V = Y`. We do not know whether it holds among all e-variables, for instance for the
  t-test.
- **Lean:** `Grunwald2024Safe.theorem_1_full` omits the uniqueness;
  `Grunwald2024Safe.theorem_1_regrow` (the case `V = Y`) states it.
- **Kind:** gap in the proof.
- **Found:** phase-1 statement check (2026-12-04).

## E5. Equation (32): the sample size of the fixed-sample GROW test

- **Where:** arXiv:1906.07801v5, Section 6, paragraph *Power: planning for a fixed n*, equation
  (32): "By a simple calculation, for `α > 1/2`, the smallest `n` at which we have power at least
  `1 - β`, is given by setting `n_{GROW-FIXED} = 2 (-log α) / δ² (1 + z_β / z_α)² = c_α n_NP`
  with `c_α = 2 (-log α) / z_α²`".
- **Error:** the GROW test rejects when `log (p_δ / p_0)(Y^n) = n δ μ̂ - n δ² / 2 ≥ -log α`, that
  is when `μ̂ ≥ δ / 2 + (-log α) / (n δ)`, and `μ̂ ∼ N(δ, 1/n)` under `P_δ`. Its power is at least
  `1 - β` exactly when `√n δ / 2 - (-log α) / (√n δ) ≥ z_β`, a quadratic inequality in `√n δ`,
  so the smallest `n` is `⌈(z_β + √(z_β² + 2 (-log α)))² / δ²⌉`. This agrees with (32) only for
  `z_β = 0` (`β = 1/2`). For `α = 0.05` and `β = 0.2`, (32) gives `n δ² ≈ 13.69`
  (`c_α ≈ 2.2` times `n_NP δ² ≈ 6.18`), while the exact value is `n δ² ≈ 11.77`, a factor about
  `1.9` over `n_NP`; for `α = 0.01`, `β = 0.2` the factor is about `1.6`, against `c_α ≈ 1.7`. The
  exact powers, computed numerically for `δ ∈ {0.2, 0.5}`, agree with the corrected formula. The
  condition "`α > 1/2`" is not needed (nor is any condition on `β`). The conclusion of the
  paragraph, that the GROW test needs at most about twice the data of the Neyman–Pearson test,
  stands.
- **Correction:** `n_{GROW-FIXED} = ⌈(z_β + √(z_β² + 2 log (1/α)))² / δ²⌉`.
- **Lean:** `Grunwald2024Safe.equation_32` states the corrected power condition, and proves it
  (round of 2026-12-04), for every `n`, including `n = 0`.
- **Kind:** wrong formula.
- **Found:** phase-1 statement check (2026-12-04).
