# Paper roadmap: Safe testing

Paper: RemyDegenne/Grunwald2024Safe · LMLExplore ec577f062d98 · LMLRoadmaps 942eb2f42a39 · Refreshed 2026-12-04

## Items

| Id | Item | Tag | Link | Status | Files |
|---|---|---|---|---|---|
| R1 | E-variables are conservative p-variables (Markov) | exists | `ProbabilityTheory.IsEVar.isPVar_inv` | – | |
| R2 | Conditional e-variables and their running products, test supermartingales | exists | `ProbabilityTheory.isTestSupermartingale_prod` | – | |
| R3 | Values of test supermartingales at stopping times, possibly infinite | exists | `ProbabilityTheory.IsTestSupermartingale.isEVar_stoppedValueLimsup` | – | |
| R4 | Ville's inequality for test supermartingales | exists | `ProbabilityTheory.IsTestSupermartingale.measure_exists_inv_le_le` | – | |
| R5 | Numeraire, reverse information projection and the duality with the effective null | exists | `ProbabilityTheory.maxEPower_eq_klInf_effectiveSet` | – | |
| R6 | σ-convex sets between a dominated null and its effective null: countable mixtures suffice | exists | `ProbabilityTheory.maxEPower_eq_iInf_klIntegral_of_isSigmaConvex` | – | |
| R7 | Log-optimal e-variables are the numeraire, finite case | exists | `ProbabilityTheory.IsEVar.ae_eq_numeraire_of_maxEPower_le` | – | |
| R8 | Exponential families: the boundary likelihood ratio is the numeraire of a one-sided null | exists | `ProbabilityTheory.isNumeraire_expFamily_image` | – | |
| R9 | The t-test e-variable is GROW under a logarithmic moment | exists | `ProbabilityTheory.isGreatest_iInf_eintegral_log_tTestAlt` | – | |
| R10 | Bayes marginals over priors on a null: σ-convex, in the effective null; the GRO e-variable for Bayes mixtures and its uniqueness (Theorem 1, Corollary 2) | target | EValues 1.2 | PR #773 | `ForLMLExplore/EValues/EffectiveSet/BayesMixture.lean`, `ForLMLExplore/EValues/Numeraire/Minimizer.lean`, `GdHK2024/Theorem1.lean`, `GdHK2024/Corollary2.lean` |
| R11 | Monotone likelihood ratios: stochastic dominance, the boundary likelihood ratio as numeraire and GROW e-variable of one-sided tests (Proposition 3, Example 4) | target | EValues 1.2 | PR #774 | `ForLMLExplore/Probability/MonotoneLikelihoodRatio.lean`, `ForLMLExplore/EValues/Numeraire/MonotoneLikelihoodRatio.lean`, `GdHK2024/Proposition3.lean`, `GdHK2024/Example4.lean` |
| R12 | Bayesian updating: the posterior Bayes factor is a conditional e-variable, and the product of Bayes factors is the Bayes factor of all the data (Example 1) | target | EValues 4.1 | PR #775 | `ForLMLExplore/Probability/Kernel/Posterior.lean`, `GdHK2024/Example1.lean` |
| R13 | The divergence of the t-test: scale mixtures of the alternative and the null against the laws of the direction (Theorem 2) | refactor | `ProbabilityTheory.klDiv_bind_scaleAlt_le` | PR #776 | `ForLMLExplore/EValues/ScaleFamily.lean`, `ForLMLExplore/EValues/TTest.lean`, `GdHK2024/Theorem2.lean` |
| R14 | The right Haar Bayes factor of the t-test is the likelihood ratio of the direction; the density of the direction in polar coordinates ((29)) | target | EValues 1.5 | proved | `ForLMLExplore/MeasureTheory/Constructions/HaarToSphere.lean`, `ForLMLExplore/EValues/TTest.lean`, `GdHK2024/Equation29.lean` |
| R15 | GROW and REGROW e-variables from an attained joint information projection, with offsets, coarsenings and convex sets of priors (the generalisations of Theorem 1) | staged | S1 | proved | `ForLMLExplore/InformationTheory/KullbackLeibler/MixtureSegment.lean`, `ForLMLExplore/EValues/Numeraire/Minimax.lean`, `GdHK2024/Theorem1Grow.lean`, `GdHK2024/Theorem1Regrow.lean`, `GdHK2024/Theorem1Full.lean` |
| R16 | The redundancy–capacity theorem and the compensation identity ((22)) | staged | S2 | proved | `ForLMLExplore/InformationTheory/KullbackLeibler/RedundancyCapacity.lean`, `GdHK2024/Equation22.lean` |
| R17 | Scale families with a general null; monotone likelihood ratio of the laws of the direction (noncentral t); the safe t-test with minimum effect sizes | staged | S3 | proved | `ForLMLExplore/EValues/ScaleFamily.lean`, `ForLMLExplore/Probability/Distributions/Chi.lean`, `ForLMLExplore/Probability/Distributions/Gaussian/Polar.lean`, `ForLMLExplore/EValues/SafeTTest.lean`, `GdHK2024/SafeTTest.lean` |
| R18 | Independent Bernoulli observations against the i.i.d. Bernoulli null: the reverse information projection is the i.i.d. law at the average parameter (Example 2) | staged | S4 | proved | `ForLMLExplore/Probability/Distributions/ProdBernoulli.lean`, `ForLMLExplore/EValues/Numeraire/ProdBernoulli.lean`, `GdHK2024/Example2.lean` |
| R19 | The paper's own statements: (6), (9), the z-test Bayes factor (Example 3) and the sample size of the GROW z-test ((32)) | paper | | proved | `GdHK2024/Equation6.lean`, `GdHK2024/Equation9.lean`, `GdHK2024/Example3.lean`, `GdHK2024/Equation32.lean` |
| R20 | Gaussian computations: the law of the sum of the coordinates under a product of Gaussian laws, and the Gaussian integral `𝔼[exp (s X - a X ^ 2 / 2)]` (for Example 3 and (32)) | staged | S5 | proved | `ForLMLExplore/Probability/Distributions/Gaussian/Real.lean` |

## Notes

- R10: EValues 1.2 lists "the GROW theorem of [GdHK24, Theorem 1] for Bayes mixtures over a
  null" among the corollaries of the identification of numeraires; LMLExplore's
  `maxEPower_eq_iInf_klIntegral_of_isSigmaConvex` already gives the value, so the port adds the
  σ-convexity of the Bayes marginals of a kernel over the priors on a measurable set, their
  membership in the effective null, and the uniqueness of the minimizer of `klIntegral Q ·` over a
  convex set (on the support of `Q`). State them for any Markov kernel, not only for densities.
  As proved: `BayesMixture.lean` holds the σ-convexity (`IsSigmaConvex.image_comp`, for any
  kernel and any σ-convex set of priors) and `maxEPower_image_eq_iInf_klIntegral_comp`;
  `Minimizer.lean` holds the uniqueness of the reverse information projection among the minimizers
  of `klIntegral Q ·` over the effective null (`ripr_eq_of_klIntegral_le_maxEPower`, through the
  numeraire of the simple null `{R}`, without convexity), the a.s. finiteness of e-variables under
  a finite largest e-power, and the identification of the reverse information projection by a
  likelihood ratio that is an e-variable (Corollary 2). The last two fit next to LMLExplore's
  `ripr_eq_of_isEVar_rnDeriv` in `LMLExplore/EValues/Numeraire.lean`.
  PR #773 ports the two files with no new file and changes some names, for the bump to apply:
  `eintegral_log_rnDeriv_eq_klIntegral` becomes `klIntegral_eq_eintegral_log_rnDeriv`;
  `IsEVar.ae_ne_top_of_maxEPower_ne_top` becomes `absolutelyContinuousSet_of_maxEPower_ne_top`
  (any `Q`), followed by `AbsolutelyContinuousSet.ae_ne_top`;
  `absolutelyContinuous_of_isEVar_div_rnDeriv` is replaced by
  `Measure.absolutelyContinuous_of_ae_rnDeriv_ne_zero`, and `ripr_eq_of_isEVar_div_rnDeriv`
  assumes `R ≪ Q` instead of `μ ≪ Q`. `theorem_1` and `corollary_2` stay in the paper.
- R11: EValues 1.2 asks for "families with a monotone likelihood ratio, whose likelihood ratio of
  `θ'` to `θ₀ ≤ θ'` is the numeraire of `{P θ | θ ≤ θ₀}` under `P θ'` [RW, Proposition 2.18]". The
  port should define the monotone likelihood ratio for densities with respect to a σ-finite
  measure (the cross-product form of `HasMonotoneLikelihoodRatio`), prove stochastic dominance for
  `[0, ∞]`- and `[-∞, ∞]`-valued nondecreasing functions of the statistic, and derive the numeraire
  statement; the GROW part of Proposition 3 goes beyond the target and belongs with S1. Done in
  `ForLMLExplore/`: `HasMonotoneLikelihoodRatio p t` for a family indexed by a preorder (the
  paper's version on a set `Θ` is its restriction to the subtype, `hasMonotoneLikelihoodRatio_iff`),
  stochastic dominance for every function that varies monotonically with `t` (`Monovary`, the
  statistic need not be measurable), `isNumeraire_div`, and the GROW statement
  `isGreatest_iInf_eintegral_log` alongside.
  PR #774 ports the definition, the stochastic dominance and `isEVar_div`, `isNumeraire_div`,
  under weaker hypotheses, but not the GROW statement `isGreatest_iInf_eintegral_log` (beyond the
  EValues target): at the bump it stays in `ForLMLExplore/`, re-proved on top of LMLExplore's
  version.
- R12: EValues 4.1's likelihood ratio processes, for the Bayes mixture `κ ∘ₘ W`: the chain rule of
  the Bayes factor through Mathlib's `posterior`. As proved:
  `ForLMLExplore/Probability/Kernel/Posterior.lean` holds Bayes' formula for a kernel with jointly
  measurable densities with respect to an s-finite measure (`comp_eq_withDensity_lintegral` for
  the marginal, `posterior_eq_withDensity_of_eq_withDensity` for the posterior, without the
  absolute continuity and countability that Mathlib's `posterior_eq_withDensity` needs), and its
  consequence `lintegral_mul_lintegral_posterior`, `μ`-almost everywhere: the marginal density
  times a posterior expectation is the joint integral, from which Example 1 follows by
  arithmetic. The file extends Mathlib's `Probability/Kernel/Posterior.lean` and could go there
  directly.
  PR #775 ports the file with the same names: the four results on the posterior go to
  `LMLExplore/Probability/Kernel/Posterior.lean`, `lintegral_mul_eq_zero_of_lintegral_eq_zero` to
  `LMLExplore/MeasureTheory/Integral/Lebesgue/Basic.lean` and
  `lintegral_mul_lintegral_withDensity_div` to `LMLExplore/MeasureTheory/Measure/WithDensity.lean`;
  the densities of the kernel are required only `π`-almost everywhere. At the bump the paper's file
  is deleted and Example 1 uses the LMLExplore declarations.
- R13: the t-test file proves its bound through private log-polar coordinates; the port makes the
  reduction public and states the infimum of the divergence over priors on the scale. As proved:
  `ForLMLExplore/EValues/ScaleFamily.lean` appends to LMLExplore's `EValues/ScaleFamily.lean` the
  lower bound by data processing (`klDiv_snd_le_klDiv_bind_scaleAlt`, with `snd_bind_scaleNull`),
  the Laplace priors that come within `ε` (`exists_klDiv_bind_scaleAlt_le`, the part of
  `exists_eintegral_eintegral_log_scaleAlt_le` that does not involve e-variables, which could then
  call it) and the infimum over pairs of priors (`iInf_klDiv_bind_scaleAlt`).
  `ForLMLExplore/EValues/TTest.lean` holds, for LMLExplore's `EValues/TTest.lean`, the public
  versions of its private `logPolar`, `expPolar`, `map_logPolar_tTestNull`,
  `map_logPolar_tTestAlt`, `integrable_id_map_log_norm_stdGaussian` and
  `integrable_fst_map_logPolar_tTestAlt` (same names and proofs: the port deletes the private
  copies), with `klDiv_map_logPolar`, the measurability of the null and the alternative in the
  scale (`measurable_tTestAlt`, `measurable_tTestNull`), the laws of the direction and of the
  log-polar coordinates under mixtures over the scale, and the infimum
  `iInf_klDiv_bind_tTestAlt` with its two halves.
  PR #776 opens the refactor, with these changes for the bump to apply: `logPolar`, `expPolar` and
  their lemmas move, for any real normed space, to `LMLExplore/Analysis/Normed/Module/LogPolar.lean`
  in the namespace `LMLExplore` (`LMLExplore.logPolar`, …, `LMLExplore.snd_map_logPolar`), and
  `logPolar_smul` states `logPolar (σ • y) = (log ‖y‖ + log σ, normalize y)`; `klDiv_map_logPolar`
  and `expPolar_comp_logPolar` are not ported (one rewrite from Statlib's
  `fDiv_map_eq_of_leftInverse`, one term from `expPolar_logPolar`), and
  `integrable_id_map_log_norm_stdGaussian` and `integrable_fst_map_logPolar_tTestAlt` stay private;
  `klDiv_snd_le_klDiv_bind_scaleAlt` and `iInf_klDiv_bind_scaleAlt` assume `IsFiniteMeasure π₀`,
  and `map_normalize_bind_tTestAlt` assumes `SFinite W`. `exists_eintegral_eintegral_log_scaleAlt_le`
  now calls `exists_klDiv_bind_scaleAlt_le`. The density of the alternative (R14) stays in the
  paper's `ForLMLExplore/EValues/TTest.lean`.
- R14: EValues 1.5's t-test item speaks of "the Bayes factor of the t-test with a prior `W` on the
  effect size", while LMLExplore states its result for the likelihood ratio of the direction and
  notes that the identity with the Bayes factor is not formalized; this item supplies it, through
  the density of the direction under a density on a finite-dimensional inner product space
  (Mathlib's `homeomorphUnitSphereProd`). As proved:
  `ForLMLExplore/MeasureTheory/Constructions/HaarToSphere.lean` complements LMLExplore's file of
  the same path with the density of the direction of a measure with a density with respect to an
  additive Haar measure (`map_normalize_withDensity`, through LMLExplore's
  `lintegral_indicator_normalize_preimage`) and the mixture of a scale family over the right Haar
  measure `dσ / σ` (`lintegral_Ioi_rpow_neg_mul_inv_smul_div`, the substitution `σ = ‖y‖ / r`);
  `ForLMLExplore/EValues/TTest.lean` gains the density of the alternative with respect to the
  volume (`tTestAlt_eq_withDensity`, from the density of `σ (c + Z)`,
  `map_smul_add_stdGaussian_eq_withDensity`). The paper's file identifies the Bayes factor with
  the likelihood ratio of the direction; a port could state that identity in LMLExplore's
  `EValues/TTest.lean` with the explicit density.
- R15: the GROW, REGROW and full versions are proved. The full version as frozen was false
  (erratum E6); on the user's decision (2026-12-04) `theorem_1_full` assumes finite divergences
  between the Bayes marginals of `𝒲₁` and `P_{W₁*}` on the coarsening instead. The minimax step is done directly, without the
  saddle-point theorem of Grünwald and Dawid: `MixtureSegment.lean` holds the two facts on the
  relative entropy of mixtures (`KL((1 - t) R + t P ‖ R) = o(t)` when `KL(P ‖ R) < ∞`, and
  `KL(μ ‖ κ ∘ₘ π) < ∞` when `KL(μ ‖ κ a) < ∞` for `π`-almost every `a`), next to LMLExplore's
  `InformationTheory/KullbackLeibler/Mixture.lean`; `Minimax.lean` holds the supergradient
  inequality `maxEPower P S ≤ E_P [log N_Q] + KL(P ‖ Q)` for the numeraire `N_Q` of `Q`, the
  first-order condition of a minimizer of the largest e-power along a segment, the integrability
  of the positive part of the logarithm of an e-variable, and the bound of a worst case over the
  components of a mixture by its average (a lemma on extended integrals, for
  `LMLExplore/MeasureTheory/Integral/EReal.lean`). The port to S1 should state the GROW theorem
  for any set of priors closed under the segments towards Dirac masses, or towards the priors at
  finite divergence, as in the corrected full version.
- R16: proved. `ForLMLExplore/InformationTheory/KullbackLeibler/RedundancyCapacity.lean` is the
  S2 material, for any Markov kernel into a countably generated space (or from a countable one),
  with the mutual information written `∫ KL(κ a ‖ κ ∘ₘ W) dW(a)` (Statlib's `mutualInfo (W ⊗ₘ κ)`):
  the compensation identity for any finite measure `ξ`
  (`lintegral_klDiv_eq_lintegral_klDiv_comp_add`, from Statlib's `klDiv_prod_eq_klDiv_snd_add`
  and Tau Ceti's `klDiv_compProd_right`), the first-order condition of a maximizer of the mutual
  information along a segment of priors (`lintegral_klDiv_comp_le_of_forall_le`, through
  `tendsto_klDiv_smul_add_smul_div` of R15), the bound of the mutual information of a prior on `s`
  by the worst-case divergence to any finite measure, and the redundancy–capacity theorem
  (`iSup_klDiv_comp_eq_lintegral`, `iInf_iSup_klDiv_eq_lintegral`) when a prior attains the
  capacity and the divergences to its Bayes marginal are finite. (22) follows directly, without
  the REGROW theorem: the criterion that `W₁*` minimizes is minus the mutual information.
- R17: proved. `ForLMLExplore/EValues/ScaleFamily.lean` appends to LMLExplore's
  `EValues/ScaleFamily.lean` the scale family whose null is itself `scaleAlt Q₀ t`, with a
  log-radius that may depend on the direction: the bound on the relative entropy between the
  mixtures through the conditional laws of the log-radius (`klDiv_bind_scaleAlt_scaleAlt_le`, by the
  chain rule along the direction and `klDiv_conv_le`, the case of a trivial direction of
  `klDiv_bind_scaleAlt_le`), the mixture method as a lemma of its own
  (`iInf_eintegral_log_le_of_forall_exists_klDiv_bind_le`, which LMLExplore's
  `exists_eintegral_eintegral_log_scaleAlt_le` could then call) and the GROW bound
  `iInf_eintegral_log_scaleAlt_le_of_isEVar_scaleAlt`, which generalizes
  `iInf_eintegral_log_scaleAlt_le` (a product null is a `scaleAlt`, `scaleAlt_prod`). These came
  after the R13 pull request (#776), which does not contain them.
  `ForLMLExplore/Probability/Distributions/Chi.lean` (namespace `TauCeti.Probability`, next to
  LMLExplore's `Probability/Distributions/Laplace.lean`) proves Kruskal's total positivity of the
  moment generating function of the chi law, `mgf_chiMeasure_mul_mul_le`, by a change of scale and
  stochastic dominance in place of Kruskal's computation.
  `ForLMLExplore/Probability/Distributions/Gaussian/Polar.lean` complements LMLExplore's file of the
  same path: the density of a shifted standard Gaussian law, the independence of the radius (chi)
  and the direction, and the density of the law of the direction of `c + Z` with respect to that of
  `Z`. `ForLMLExplore/EValues/SafeTTest.lean`, next to LMLExplore's `EValues/TTest.lean`, defines
  that density for `c = δ v` (`tTestDirectionDensity`), proves the monotone likelihood ratio of the
  laws of the direction, and the safe t-test with minimum effect sizes
  (`isGreatest_iInf_eintegral_log_tTestAlt_dirac`), GROW among all the e-variables.
- R18: proved. `ForLMLExplore/Probability/Distributions/ProdBernoulli.lean` complements
  LMLExplore's file of the same path (where a port would append it): `measurable_prodBernoulli`,
  and the likelihood ratio of two laws of coins as the ratio of the masses of the points
  (`rnDeriv_prodBernoulli_ae_eq`). `ForLMLExplore/EValues/Numeraire/ProdBernoulli.lean` is the
  S4 material, next to LMLExplore's `EValues/Numeraire/ExponentialFamily.lean`: the likelihood
  ratio against the i.i.d. law at the average `θ̄` is an e-variable for all the i.i.d. laws (a
  product of nonnegative factors of sum `card ι`, through
  `lintegral_prodBernoulli_div_prodBernoulli`), the numeraire of every set of i.i.d. laws
  containing `θ̄`, with largest e-power `D(P_θ ‖ P_θ̄)`, and the reverse information projection
  for `θ` in the open cube. The stratified version of S4 is not done.
- R19: (6), (9), Example 3 and (32) are proved. Example 3 and (32) use Tau Ceti's Gaussian
  likelihood ratio (`gaussianPDFReal_mul_exp_div_mgf`) and cumulative distribution function
  (`measureReal_Ici_gaussianReal_eq_cdf`, `strictMono_cdf_gaussianReal`), and R20.
- R20: two complements to LMLExplore's `Probability/Distributions/Gaussian/Real.lean`, where a
  port would append them: `hasLaw_sum_pi_gaussianReal` is the product-measure form of
  `iIndepFun.hasLaw_sum_gaussianReal`, and `integral_exp_mul_sub_mul_sq_gaussianReal` completes
  the square under `𝒩(0, 1)`; S5 asks for both at any mean and variance.

## Proposed targets

### S1. GROW and REGROW e-variables from the joint information projection

For a Markov kernel `κ : Kernel Θ 𝓨` with densities with respect to a σ-finite measure, measurable
`Θ₀, Θ₁ ⊆ Θ`, a measurable offset `f` bounded on `Θ₁` and a convex set `𝒲₁` of priors on `Θ₁`:
if a prior `W₁* ∈ 𝒲₁` attains `inf_{W₁ ∈ 𝒲₁} inf_{W₀} (D(P_{W₁} ‖ P_{W₀}) - f(W₁))`, the members
of the alternative have full support and the Bayes marginals of `𝒲₁` are at finite divergence
from `P_{W₁*}` (for the infimum over `θ ∈ Θ₁` and `𝒲₁` all the priors on `Θ₁`, pairwise finite
divergences between the members of the alternative suffice; they do not in general, see erratum
E6 of the paper project), then the Bayes factor of
`P_{W₁*}` against its reverse information projection on the null is an e-variable attaining
`sup_E inf_{W ∈ 𝒲₁} (E_{P_W} [log E] - f(W))`, essentially uniquely, with the value
`D(P_{W₁*} ‖ P₀*) - f(W₁*)` [GdHK24, Theorem 1, generalisations]; the version with a coarsening
`V = g(Y)` whose infimum is attained on `V` and equal to that on `Y` [GdHK24, Theorem 1, full
generality], without uniqueness. The proof is a direct minimax step along the segments
`(1 - λ) W₁* + λ W` (the divergence of a mixture towards one of its components is `o(λ)`), in place
of the saddle-point theorem of P. D. Grünwald and A. P. Dawid, *Game theory, maximum entropy,
minimum discrepancy and robust Bayesian decision theory*, Ann. Statist. 32 (2004). LMLRoadmaps
lists composite-alternative GROW over finitely additive closures [RLRR26] as outside EValues; this
target is the classical attained case.

### S2. The redundancy–capacity theorem

For a Markov kernel `κ : Kernel Θ 𝓨`, a reference `P₀` and a set `Θ₁` on which `D(P_θ ‖ P₀)` is
bounded: the compensation identity
`D(P_W ‖ P₀) - E_{θ ∼ W} [D(P_θ ‖ P₀)] = -E_{θ ∼ W} [D(P_θ ‖ P_W)]`, and, when a prior attains the
capacity `sup_W E_{θ ∼ W} [D(P_θ ‖ P_W)]`, the equality of the capacity with the minimax redundancy
`inf_P sup_{θ ∈ Θ₁} D(P_θ ‖ P)` over sub-probability measures, attained by the Bayes marginal
(T. M. Cover and J. A. Thomas, *Elements of information theory*, §13.1; Gallager's
redundancy–capacity theorem), and its reading as the REGROW e-variable of a simple null
[GdHK24, (22)].

### S3. Scale families with a general null and the safe t-test

LMLExplore's GROW bound for scale families in log-polar coordinates, for a null that is the family
of the shifts `scaleAlt Q₀ t` of an arbitrary law `Q₀` of (log-radius, direction) instead of
`scaleNull ν π₀ t` with an independent radius, under first moments of the log-radius (for the null,
conditional on the direction, averaged over the law of the direction under the alternative); the
monotone likelihood ratio of the laws of the direction of `N(δ v, I)`, `δ ∈ ℝ`, in `⟨Y / ‖Y‖, v⟩`
(W. Kruskal, *The monotonicity of the ratio of two noncentral t density functions*, Ann. Math.
Statist. 25 (1954)); and the safe t-test with minimum effect sizes: the likelihood ratio of the
direction at `δ⁺` against `δ⁻` is GROW for `{δ ≥ δ⁺}` against `{δ ≤ δ⁻}`, at every scale
[GdHK24, §4.3; PLdHG24]. LMLRoadmaps lists group invariance through amenable groups [PLdHG24] as
outside EValues; this target is the scale group of the t-test.

### S4. E-values for 2 × 2 contingency tables

For independent Bernoulli observations with parameters `θ_i` and the null of the i.i.d. Bernoulli
laws, the reverse information projection of the alternative is the i.i.d. law at the average
`θ̄`, so the numeraire is the likelihood ratio against it [GdHK24, Example 2; R. Turner, A. Ly and
P. Grünwald, *Safe tests and always-valid confidence intervals for contingency tables and beyond*,
arXiv:2106.02693], with the stratified version for several categories.

### S5. Exponential-quadratic moments and sums of Gaussian laws

For `X ∼ 𝒩(μ, v)` and `1 + a v > 0`, the closed form of `𝔼[exp (s X - a X ^ 2 / 2)]`, the
exponential-quadratic moments that give the Bayes factors of the Gaussian location model under a
Gaussian prior on the mean (the normal–normal conjugate model); and, under a product of Gaussian
laws `𝒩(m i, v i)`, the law `𝒩(∑ c i m i, ∑ c i ^ 2 v i)` of every linear combination of the
coordinates [GdHK24, Example 3, (32)].
