# Blueprint outline: *Safe testing* (Grünwald, de Heide and Koolen, JRSSB 2024)

The paper: arXiv:1906.07801v5 (10 March 2023), the version published in J. R. Stat. Soc. Ser. B 86
(2024). Citation key `GdHK24`, LMLExplore's key for it. Lean library `Grunwald2024Safe`, the paper's
results in `Grunwald2024Safe/GdHK2024/`, one file per result. Main text only (Sections 1–6;
Sections 7–9 are discussion with no formal result); the appendices are used for their proofs of
main-text results (Appendix A for Theorem 1 and Corollary 2, B.2 for Proposition 3, B.3 for (29),
B.4 for (32)).

The numbering below is that of v5, checked by compiling the arXiv sources: equations (1)–(32) in
the main text, Theorems 1–2, Propositions 1–3, Corollaries 1–2, Definition 1, Examples 1–9.
Theorem 1 has four versions: the simplest (§2), the *first generalisation* (GROW, §3), the
*further generalisation* (REGROW, §4) and *full generality* (coarsenings and convex sets of
priors, §4.3); they are unnumbered in the paper and get their own Lean statements here.

## Modelling

- **The family.** `{P_θ : θ ∈ Θ}` is a Markov kernel `κ : Kernel Θ 𝓨`; the paper's densities with
  respect to `μ` are `κ θ ≪ μ`. The null is `κ '' Θ₀`, the e-variables are Statlib's
  `IsEVar E (κ '' Θ₀)` (the set `𝓔(Θ₀)`).
- **Priors.** `priors Θ₀ := {W | IsProbabilityMeasure W ∧ W Θ₀ᶜ = 0}` (`𝒲(Θ₀)`, in `Defs.lean`),
  and the Bayes marginal `P_W` of (4) is `κ ∘ₘ W`. `MeasurableSet Θ₀` replaces the paper's
  "σ-algebra containing the singletons", so that Dirac priors on `Θ₀` are priors.
- **Divergence.** The paper's `D(Q ‖ P) = E_Q [log q / p]` allows sub-probability `P`: Statlib's
  `klIntegral Q P` (`EReal`). Between probability measures the statements use Mathlib's `klDiv`
  where LMLExplore does (the t-test).
- **Expected logarithms** are Statlib's extended integrals `∫ᵉ y, ENNReal.log (E y) ∂P`, so that
  `±∞` values need no integrability hypothesis.
- **Full support** of `Q` is `μ ≪ Q` (with `Q ≪ μ`). Essential uniqueness ("`P_θ`-almost surely for
  every `θ`") is stated `μ`-almost everywhere, which implies it.
- **The t-test.** LMLExplore's `tTestNull E σ` (law of `σ Z`) and `tTestAlt W v σ` (law of
  `σ (δ v + Z)`, `δ ∼ W`) on a finite-dimensional inner product space `E`; the paper is `E = ℝⁿ`,
  `v = (1, …, 1)`, with effect size `δ` = mean / σ. The paper's coarsening `V = Y / |Y_1|` is
  replaced by the direction `Y / ‖Y‖` (`NormedSpace.normalize`), which generates the same
  σ-algebra on `{Y_1 ≠ 0}` and is LMLExplore's choice. Priors on the scale are
  `priors (Ioi 0)` on `ℝ`, mixtures `Wσ.bind (tTestAlt W v)`. Densities: `tTestDensity` in
  `Defs.lean`.
- **Conditional e-variables** (Definition 1) are LMLExplore's `IsCondEVar`, in set-integral form.

## Part I: the paper

### §1 Introduction (`chapters/intro.tex`)

| Label | Result | Lean | Status |
|---|---|---|---|
| `prop:1` | Proposition 1: `1/E` is a conservative p-value, `P(E ≥ 1/α) ≤ α` | `proposition_1` | proved (LMLExplore `IsEVar.isPVar_inv`, `IsEVar.measure_inv_le_le`) |
| `eq:6` | (6): a Bayes factor against a simple null with positive density has expectation 1 | `equation_6` | proved |
| `def:1` | Definition 1: conditional e-variables | LMLExplore `IsCondEVar` | exists (tagged 2026-12-04) |
| `prop:2` | Proposition 2 (1): running products of conditional e-variables are test supermartingales; (2): stopped values are e-variables, for any stopping time | `proposition_2_1`, `proposition_2_2` | proved (LMLExplore) |
| `cor:1` | Corollary 1 (Ville–Robbins), (7) | `corollary_1` | proved (LMLExplore) |
| `ex:1` | Example 1, (8): the posterior Bayes factor of a second batch is a conditional e-variable, and the product of the two Bayes factors is the Bayes factor of all the data | `example_1` | to prove: posterior density (Mathlib `posterior`, `rnDeriv` of `compProd`) |

### §2 The GRO e-variable (`chapters/gro.tex`)

| Label | Result | Lean | Status |
|---|---|---|---|
| `eq:9` | (9): e-variables of a simple null = likelihood ratios of sub-densities | `equation_9` | proved |
| `thm:1` | Theorem 1, (10), (11) | `theorem_1` | to prove |
| `cor:2` | Corollary 2 (a), (b) | `corollary_2` | to prove |
| `ex:2` | Example 2, (14): RIPr of the 2 × 2 alternative is the point `μ°` | `example_2` | to prove |
| `ex:3` | Example 3, (15): z-test Bayes factor formula and threshold | `example_3` | to prove; erratum E1, E2 |

Proof route of Theorem 1 (from LMLExplore, not from Li's thesis):
1. `lem:bayes-mixtures`: for `W` a prior on `Θ₀`, every e-variable for `κ '' Θ₀` has expectation
   at most 1 under `κ ∘ₘ W` (Fubini), so `κ ∘ₘ W ∈ effectiveSet (κ '' Θ₀)`; the Bayes marginals
   form a σ-convex set containing `κ '' Θ₀` (Dirac priors).
2. `lem:gro-value`: by LMLExplore's `maxEPower_eq_iInf_klIntegral_of_isSigmaConvex`,
   `maxEPower Q (κ '' Θ₀) = inf_W klIntegral Q (κ ∘ₘ W)`; no finiteness needed.
3. `P₀* := ripr Q (κ '' Θ₀)` (Statlib), `E* := numeraire`; `q / p₀* = numeraire` `μ`-a.e. because
   `Q ~ μ`; Statlib's `maxUtility_eq_klIntegral_ripr` gives `D(Q ‖ P₀*)`.
4. Uniqueness: LMLExplore's `IsEVar.ae_eq_numeraire_of_maxEPower_le` (finite value), then
   `Q`-a.s. to `μ`-a.e. by `μ ≪ Q`.
5. Attained minimum: `lem:kl-min-unique`. As formalized (round of 2026-12-04), not by strict
   convexity: the numeraire of the null is an e-variable for `{P_{W₀*}}` attaining its largest
   e-power, so it is `dQ/dP_{W₀*}`, and `P₀* = Q.withDensity N⁻¹ = P_{W₀*}`
   (`ripr_eq_of_klIntegral_le_maxEPower`).
Corollary 2: an e-variable `q / p_{W₀}` is `Q`-a.s. finite (`lem:evar-finite`), so `Q ≪ P_{W₀}`;
it is then `dQ/dP_{W₀}` with `E_Q log = D(Q ‖ P_{W₀}) ≥ sup`, hence the numeraire, and
`P_{W₀} = P₀*` (`lem:ripr-likelihood-ratio`, `ripr_eq_of_isEVar_div_rnDeriv`). As formalized,
the corollary does not go through `thm:1`.

Example 2 proof: for every `m ∈ [0, 1]`, `E_m [E*] = ∏_i (m θ_i / θ̄ + (1 - m)(1 - θ_i)/(1 - θ̄))`,
log-concave in `m`, equal to 1 with zero derivative at `m = θ̄`, so `≤ 1`; then `E*` is a likelihood
ratio against a member of the null, hence the numeraire (LMLExplore
`isNumeraire_of_ae_eq_rnDeriv`), and `klIntegral` of the point mass is the infimum by duality.

### §3 GROW (`chapters/grow.tex`)

| Label | Result | Lean | Status |
|---|---|---|---|
| `thm:1-grow` | Theorem 1, first generalisation, (16) | `theorem_1_grow` | proved (2026-12-04): the case `f = 0` of `thm:1-regrow` |
| `prop:3` | Proposition 3, (18), (42) | `proposition_3` | to prove |
| `ex:4` | Example 4: exponential families | `example_4` | to prove |

Proposition 3 route: `lem:mlr-dominance` (MLR ⇒ `θ ↦ E_θ [g(t)]` nondecreasing for `g`
nondecreasing, `[0, ∞]`- and `[-∞, ∞]`-valued) gives: `E_θ [E*] ≤ E_{δ⁻} [E*] ≤ 1` for `θ ≤ δ⁻`;
`E_θ [log E*] ≥ E_{δ⁺} [log E*]` for `θ ≥ δ⁺`; and `E*` is the numeraire under `P_{δ⁺}` (likelihood
ratio against a member of the null), so the chain (43) closes. Positive finite densities keep the
ratio defined everywhere (the paper leaves `0/0` implicit). Example 4: densities
`exp (η T - ψ(η))` with respect to `ρ`, MLR in `∑ T(y_i)` for the `n`-sample; or directly from
LMLExplore's `isEVar_expFamily_image` and the monotonicity of the mean `ψ'`.
As formalized, Example 4 goes through Proposition 3 only. `Example4.lean` still imports LMLExplore's
`EValues/Numeraire/ExponentialFamily.lean`, so that `lem:expfamily-numeraire` can carry its
`\lean` tags (`checkdecls` sees only the import closure of the library), decided in the round of
2026-12-04.

### §4 REGROW, nuisance parameters and the t-test (`chapters/regrow.tex`)

| Label | Result | Lean | Status |
|---|---|---|---|
| `thm:1-regrow` | Theorem 1, further generalisation, (19), (20) | `theorem_1_regrow` | proved (2026-12-04) |
| `eq:22` | (22): redundancy–capacity for simple nulls | `equation_22` | to prove |
| `thm:1-full` | Theorem 1, full generality, (25)–(27), without the essential uniqueness, with finite divergences between the Bayes marginals | `theorem_1_full` | proved (2026-12-04); false with the paper's hypothesis (erratum E6), restated on the user's decision; errata E3, E4 |
| `eq:29` | (28), (29): right Haar Bayes factor = direction likelihood ratio, and `tTestDensity` is the density | `equation_29` | to prove |
| `thm:2` | Theorem 2, (30), under a logarithmic moment | `theorem_2` | to prove |
| `thm:2-grow` | the GROW property of (28) derived after Theorem 2 | `theorem_2_grow` | proved (LMLExplore `isGreatest_iInf_eintegral_log_tTestAlt`) |
| `safe-ttest` | *REGROW-GROW safe t-test with minimum effect sizes* | `safe_tTest` | proved |

Proof route of the generalisations (Appendix A.2, with the minimax step done directly):
1. `lem:regrow-upper` (Part (a), one-sided (35)–(36)): for every e-variable `E` and prior `W₁`,
   `E_{P_{W₁}} [log E] ≤ inf_{W₀} D(P_{W₁} ‖ P_{W₀})` (weak duality, `maxEPower_le_klInf` with the
   Bayes marginals in the effective null), so `sup_E inf_θ (...) ≤ inf_{W₁, W₀} (D - f)`.
2. `lem:regrow-lower` (Part (b), (37)): for `θ ∈ Θ₁` and `λ ∈ (0, 1)`, the prior
   `W_λ = (1 - λ) W₁* + λ δ_θ` is admissible, `inf_{W₀} D(P_{W_λ} ‖ P_{W₀}) ≤ D(P_{W_λ} ‖ P₀*)`
   (`P₀*` in the effective null), and expanding
   `D(P_{W_λ} ‖ P₀*) = (1 - λ) D* + λ E_θ [log E^f] + D(P_{W_λ} ‖ P_{W₁*})` gives
   `E_θ [log E^f] - f(θ) ≥ D* - f(W₁*) - D(P_{W_λ} ‖ P_{W₁*}) / λ`; the last term tends to 0
   (`lem:kl-mixture-small`: `φ(1 + λ (r - 1)) / λ → r - 1`, dominated by `r log r`, needs
   `D(P_θ ‖ P_{W₁*}) < ∞`, which follows from the pairwise finite divergences on `Θ₁` by restricting
   `W₁*` to a set where `θ' ↦ D(P_θ ‖ P_θ')` is bounded, `lem:kl-mixture-finite`). This replaces
   the Grünwald–Dawid saddle-point theorem and Posner's semicontinuity used in the paper.
3. Uniqueness (V = Y only): a REGROW `E` has `E_{P_{W₁*}} [log E] ≥ D*`, the GRO value of
   `P_{W₁*}`, so `E = E^f` by `thm:1` applied to `Q = P_{W₁*}` (full support from that of the
   `P_θ`, `θ ∈ Θ₁`).
4. Full generality: the same on the coarsening `𝓥` with `ν`, plus (25) for the upper bound.
As formalized (round of 2026-12-04): step 2 is the first-order condition of the largest e-power
along the segment (`lem:regrow-lower`), through the supergradient inequality
`maxEPower P S ≤ E_P [log N_Q] + KL(P ‖ Q)` (`lem:maxepower-supergradient`), instead of the
expansion of `D(P_{W_λ} ‖ P₀*)`. Step 4 fails as the paper states it: the lower bound at a prior
`W ∈ 𝒲₁` needs `D(P_W^[V] ‖ P_{W₁*}^[V]) < ∞`, which the finite divergences between the `P_θ`,
`θ ∈ Θ₁`, do not give (erratum E6, with a counterexample); with that hypothesis it goes through,
and `thm:1-full` assumes it (the user's decision of 2026-12-04).
(22): `thm:1-regrow` with `Θ₀ = {θ₀}`, `f(θ) = D(P_θ ‖ P_θ₀)`, `eq:9` for the e-variables of the
simple null, and the compensation identity
`D(P_W ‖ P₀) - E_W [D(P_θ ‖ P₀)] = -E_W [D(P_θ ‖ P_W)]` (`lem:compensation`).

t-test routes:
- `eq:29`: Mathlib's polar decomposition of the volume (`homeomorphUnitSphereProd`,
  `Measure.toSphere`): the law of the direction under a density `f` has density
  `∫_0^∞ r^{d-1} f(r m) dr` w.r.t. `toSphere`; the change of variables `r = ‖y‖ / σ` turns both
  right-Haar integrals into `‖y‖^{-d}` times these direction densities (Appendix B.3).
- `thm:2`: `≥` by data processing along `normalize` (direction law of a scale mixture = direction
  law at scale 1, `map_normalize_tTestAlt`); `≤` from LMLExplore's scale-family bound
  `klDiv_bind_scaleAlt_le` with Laplace priors on the log-scale, through the log-polar coordinates
  of `TTest.lean` (private there: a refactor of LMLExplore, R13).
- `safe-ttest`: e-variable and value by `lem:mlr-dominance` for the direction laws, which have a
  monotone likelihood ratio in `⟨Y/‖Y‖, v⟩` (noncentral t, Kruskal 1954; `lem:noncentral-t-mlr`:
  `x ↦ x E_x[r]` nondecreasing for the tilts of `r^{d-1} e^{-r²/2}`); upper bound by the
  scale-family argument for a null that is itself a shifted law (`lem:scale-family-general-null`,
  a generalization of `ScaleFamily.lean` whose null has an independent radius).

### §6 Competitiveness (`chapters/competitive.tex`)

| Label | Result | Lean | Status |
|---|---|---|---|
| `eq:32` | (32), corrected: power of the fixed-sample GROW z-test | `equation_32` | to prove; erratum E5 |

Route: `log (p_δ / p_0)(y) = n δ μ̂ - n δ² / 2`, `μ̂ ∼ N(δ, 1/n)` under `P_δ` (sum of independent
Gaussians), so the power is `P(Z ≥ L/(√n δ) - √n δ / 2)`, and the quadratic inequality in `√n δ`.

Sections 5 (optional continuation versus optional stopping) and 7–9 contain no formal results
beyond instances of Proposition 2 and Corollary 1.

## Part II: prerequisites (`chapters/prerequisites.tex`)

Already in LMLExplore or Statlib (used, not restated): `IsEVar.isPVar_inv`,
`isTestSupermartingale_prod`, `IsTestSupermartingale.isEVar_stoppedValueLimsup`,
`IsTestSupermartingale.measure_exists_inv_le_le`, Statlib's `numeraire`, `ripr`,
`maxUtility_eq_klIntegral_ripr`, `maxEPower_eq_klInf_effectiveSet`,
`maxEPower_eq_iInf_klIntegral_of_isSigmaConvex`, `IsEVar.ae_eq_numeraire_of_maxEPower_le`,
`isNumeraire_expFamily_image`, `isGreatest_iInf_eintegral_log_tTestAlt`, `klDiv_bind_scaleAlt_le`.

New, library-shaped (to `ForLMLExplore/`), with their labels:
- `lem:bayes-mixtures` — Bayes marginals of priors on `Θ₀` are a σ-convex part of the effective null.
- `lem:kl-min-unique` — uniqueness of the minimizer of `klIntegral Q ·` over the effective null
  when the minimum is finite (among the members `≪ Q`); with `lem:bayes-duality`,
  `lem:evar-finite` and `lem:ripr-likelihood-ratio`, added in the round of 2026-12-04.
- `lem:mlr-dominance` — MLR implies stochastic dominance, for `[0,∞]` and `[-∞,∞]`-valued
  nondecreasing functions of the statistic.
- `lem:kl-mixture-finite`, `lem:kl-mixture-small` — `D(P ‖ ∫ P_θ' dW)` finite under pointwise
  finiteness; `D((1-λ)R + λP ‖ R) = o(λ)` when `D(P ‖ R) < ∞`.
- `lem:regrow-upper`, `lem:maxepower-supergradient`, `lem:regrow-lower` — the minimax argument of
  the generalisations: the worst case is at most the average; the logarithm of the numeraire is a
  supergradient of the largest e-power; the first-order condition along a segment (2026-12-04).
- `lem:compensation` — the compensation identity for mixtures.
- `lem:direction-density` — the density of the direction under a density on `E`.
- `lem:gaussian-direction-density` — the density of the direction of `c + Z` with respect to that
  of `Z`, through the chi law of the radius.
- `lem:chi-tp2` — Kruskal's total positivity of the moment generating function of the chi law.
- `lem:noncentral-t-mlr` — MLR of the direction laws of the Gaussian location family.
- `lem:scale-family-general-null` — GROW bound for scale families with a null that is a shifted
  law with a dependent radius.
- `lem:posterior-density` — the posterior has density `p₁(θ, y₁) / p_W(y₁)` with respect to the
  prior, for `(κ₁ ∘ₘ W)`-a.e. `y₁`.
