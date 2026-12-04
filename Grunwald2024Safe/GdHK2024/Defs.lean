/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.TTest

/-!
# The objects of *Safe testing*

The paper [GdHK24] works with a family `{P_θ : θ ∈ Θ}` of distributions of the data `Y`, all with
densities with respect to a measure `μ`. Here the family is a Markov kernel `κ` from the parameter
space `Θ` to the data space `𝓨`, with `κ θ ≪ μ` for every `θ`, and the Bayes marginal `P_W` of a
prior `W` ([GdHK24, (4)]) is `κ ∘ₘ W`. The e-variables for the null `{P_θ : θ ∈ Θ₀}` are Statlib's
`IsEVar E (κ '' Θ₀)`, the set `𝓔(Θ₀)` of the paper. The expected logarithm of an e-variable `E`
under `P` is the extended integral `∫ᵉ y, ENNReal.log (E y) ∂P`, and the divergence `D(Q ‖ P)` of
[GdHK24, §2], which allows a sub-probability measure `P`, is Statlib's `klIntegral Q P`.

## Main definitions

* `Grunwald2024Safe.priors Θ₀`: the priors on `Θ₀`, the set `𝒲(Θ₀)` of [GdHK24, §2].
* `Grunwald2024Safe.HasMonotoneLikelihoodRatio p t Θ`: the densities `p θ`, `θ ∈ Θ`,
  have a monotone likelihood ratio in the statistic `t` (the hypothesis of Proposition 3 of
  [GdHK24]).
* `Grunwald2024Safe.tTestDensity W v σ`: the density of the alternative
  `ProbabilityTheory.tTestAlt W v σ` of the t-test with respect to the volume, the `p_{W[δ],σ}`
  of [GdHK24, §4.3].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace Grunwald2024Safe

variable {Θ 𝓨 : Type*} [MeasurableSpace Θ]

/-- The priors on `Θ₀`, the set `𝒲(Θ₀)` of [GdHK24, §2]: the probability measures on the
parameter space that put all their mass on `Θ₀`. The Bayes marginal of a prior `W` for a family
`κ` of distributions is `κ ∘ₘ W`. -/
def priors (Θ₀ : Set Θ) : Set (Measure Θ) :=
  {W | IsProbabilityMeasure W ∧ W Θ₀ᶜ = 0}

/-- A family of densities `p θ`, `θ ∈ Θ ⊆ ℝ`, has a *monotone likelihood ratio* in the statistic
`t` if, for `θ < θ'` in `Θ`, the likelihood ratio `p θ' / p θ` is a nondecreasing function of `t`,
written without divisions: `p θ' y * p θ y' ≤ p θ' y' * p θ y` whenever `t y ≤ t y'`. This is the
hypothesis of Proposition 3 of [GdHK24]. -/
def HasMonotoneLikelihoodRatio (p : ℝ → 𝓨 → ℝ≥0∞) (t : 𝓨 → ℝ) (Θ : Set ℝ) : Prop :=
  ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ < θ' → ∀ y y', t y ≤ t y' → p θ' y * p θ y' ≤ p θ' y' * p θ y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The density with respect to the volume of the alternative `tTestAlt W v σ` of the t-test, the
`p_{W[δ],σ}` of [GdHK24, §4.3]: the mixture over the effect size `δ ∼ W` of the Gaussian densities
`(2π σ²)^(-d/2) exp (-‖y / σ - δ v‖² / 2)` of `N(σ δ v, σ² I)`, where `d` is the dimension of
`E`. For `E = ℝⁿ` and `v = (1, …, 1)` it is the density of the paper. With `W` the Dirac mass at
`0` it is the density `p_{0,σ}` of the null `tTestNull E σ`. The constant `2` is written as the cast
of a natural number, so that the definition contains no proof term (comparator compares those by
name). -/
noncomputable def tTestDensity (W : Measure ℝ) (v : E) (σ : ℝ) (y : E) : ℝ≥0∞ :=
  ∫⁻ δ, ENNReal.ofReal ((((2 : ℕ) : ℝ) * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / ((2 : ℕ) : ℝ)) *
    exp (-‖σ⁻¹ • y - δ • v‖ ^ 2 / ((2 : ℕ) : ℝ))) ∂W

end Grunwald2024Safe
