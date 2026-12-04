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

## E6. Theorem 1, full generality: finite divergences between the `P_θ` do not bound those between the Bayes marginals, and (27) can fail

- **Where:** arXiv:1906.07801v5, Section 4.3, Theorem 1 in full generality, the hypothesis
  "Suppose all `P_θ, P_θ'` with `θ, θ' ∈ Θ₁` satisfy `D(P_θ ‖ P_θ') < ∞`"; Appendix A.2,
  Part (b), "under our finite KL condition, `D(P_{W_n} ‖ P_{W_u}) = … < ∞`".
- **Error:** the proof needs `D(P_W ‖ P_{W'}) < ∞` for the priors `W, W'` of `𝒲₁`. When `Θ₁` is
  infinite, the finiteness of `D(P_θ ‖ P_θ')` for `θ, θ' ∈ Θ₁` does not give it: a heavy-tailed
  mixture of the `P_θ` can be at infinite divergence from `P_{W₁*}`. Then (27) can fail.
  Counterexample, with `V = Y` and `f = 0`. The data are `Y ∈ ℕ`, with the counting measure. Let
  `Q` and `P₀` be the geometric laws `q(n) = (1 - e^{-1}) e^{-n}` and
  `p₀(n) = (1 - e^{-1/2}) e^{-n/2}`, and let the null be `{P₀}`. Let the alternative be
  `P_0 = Q` and `P_k = (Q + δ_k) / 2` for `k ≥ 1`, let `W = ∑_{k ≥ 1} w_k δ_k` with
  `w_k = 6 / (π² k²)`, and let `𝒲₁` be the segment `{(1 - t) δ_0 + t W : t ∈ [0, 1]}`, convex,
  with `W₁* = δ_0`.
  - The hypotheses hold. All the `P_θ` have full support. Any two members of the alternative
    have densities whose ratio is bounded except at one or two points, so their divergences
    are finite. For `t > 0`, `P_{(1 - t) δ_0 + t W} ≥ (t / 2) ∑_k w_k δ_k`, whose term at `n`
    contributes about `(t w_n / 2) (n / 2) = 3t / (2π² n)` to the divergence from `P₀`: that
    divergence is infinite. So the minimum in (25) is attained at `W₁*`, with the finite value
    `D(Q ‖ P₀) = log (1 + e^{-1/2}) - 1 / (2 (e - 1)) ≈ 0.183`.
  - The conclusion fails. The null is simple, so `P₀* = P₀` and `E^f = q / p₀`, with
    `log E^f(n) = log (1 + e^{-1/2}) - n / 2`, positive only at `n = 0`. (Any `P₀*` with the
    properties of the theorem is `P₀`: `q / p₀*` must be the GRO e-variable `q / p₀` of the simple
    null, and `Q` has full support.) Under `P_W = (Q + ∑_k w_k δ_k) / 2`, the negative part of
    `log E^f` has expectation at least `∑_n (w_n / 2) (n / 2 - 0.48) = ∞`, and its positive part
    a finite one: `E_{P_W} [log E^f] = -∞`. So
    `inf_{W' ∈ 𝒲₁} E_{P_{W'}} [log E^f] = -∞`, while the constant e-variable `1` gives
    `sup_E inf_{W' ∈ 𝒲₁} E_{P_{W'}} [log E] ≥ 0` and the theorem claims the value `0.183`.

  The counterexample is not checked in Lean.
- **Correction:** replace the finiteness of `D(P_θ ‖ P_θ')`, `θ, θ' ∈ Θ₁`, by
  `D(P_W^[V] ‖ P_{W₁*}^[V]) < ∞` for every `W ∈ 𝒲₁`. It follows from `D(P_W ‖ P_{W₁*}) < ∞` by
  data processing, and from the paper's condition when `θ ↦ D(P_θ ‖ P_θ')` is bounded on
  `Θ₁ × Θ₁` or when `Θ₁` is finite. With it, the minimality of `W₁*` along the segment from `W₁*`
  to `W`, where the divergence from `P_{W₁*}^[V]` is `o(t)`, gives the lower bound in (27)
  directly, without the saddle-point theorem of Grünwald and Dawid. The further generalisation
  is not affected: its infimum is over `θ ∈ Θ₁`, only the divergences `D(P_θ ‖ P_{W₁*})` are
  needed, and they are finite under the paper's condition (restrict `W₁*` to a set where
  `θ' ↦ D(P_θ ‖ P_θ')` is bounded).
- **Lean:** `Grunwald2024Safe.theorem_1_full`, frozen at the end of phase 1 with the paper's
  hypothesis, was false and blocked. Decision of the user (2026-12-04): it is restated in the
  corrected form, with `D(P_W^[V] ‖ P_{W₁*}^[V]) < ∞` for every `W ∈ 𝒲₁` in place of the paper's
  hypothesis, and proved; the comparator challenge is regenerated for that statement.
  `Grunwald2024Safe.theorem_1_regrow` and `Grunwald2024Safe.theorem_1_grow` hold with the paper's
  hypothesis and are proved.
- **Kind:** missing hypothesis (a gap in the proof, and a false statement).
- **Found:** round of 2026-12-04 (R15, on top of commit e8c8a9c), while proving the
  generalisations of Theorem 1.
