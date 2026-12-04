/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.ForLMLExplore.Probability.Kernel.Posterior
public import Grunwald2024Safe.GdHK2024.Defs

/-!
# Example 1: combining Bayes factors by Bayesian updating

Against a simple null `{P₀}`, a first study gives the Bayes factor `E₁ = p_W(Y₁) / p₀(Y₁)` of a
prior `W`. A second study, on new data `Y₂`, uses the Bayes factor `E₂` of the posterior
`W(· ∣ Y₁)`. Then `E₂` is a conditional e-variable given `Y₁`, and the product `E₁ E₂` is the Bayes
factor of `W` on the whole data `(Y₁, Y₂)`: multiplying e-variables agrees with Bayesian updating.

## Main statements

* `Grunwald2024Safe.example_1`: [GdHK24, Example 1, (8)].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Grunwald2024Safe

variable {Θ 𝓨₁ 𝓨₂ : Type*} {mΘ : MeasurableSpace Θ} {m𝓨₁ : MeasurableSpace 𝓨₁}
  {m𝓨₂ : MeasurableSpace 𝓨₂} [StandardBorelSpace Θ] [Nonempty Θ]
  {μ₁ : Measure 𝓨₁} {μ₂ : Measure 𝓨₂} [SigmaFinite μ₁] [SigmaFinite μ₂]

/-- **Bayesian updating of Bayes factors** [GdHK24, Example 1, (8)]. The two batches of data
`Y₁ ∈ 𝓨₁` and `Y₂ ∈ 𝓨₂` are independent given the parameter `θ`, with densities `p₁ θ` and
`p₂ θ` with respect to `μ₁` and `μ₂`; the simple null is the parameter `θ₀`, whose densities are
positive and finite. For a prior `W`, let `E₁ = p_W(y₁) / p_{θ₀}(y₁)` be the Bayes factor of the
first batch, and `E₂ = p_{W(· ∣ y₁)}(y₂) / p_{θ₀}(y₂)` that of the second batch with the posterior
`W(· ∣ y₁)` as prior. Then `E₂ (y₁, ·)` is an e-variable for the null for every `y₁` (so `E₂` is a
conditional e-variable given the first batch), and `E₁ E₂` is the Bayes factor of `W` on the whole
data, for `μ₁`-almost every `y₁` and every `y₂`.

The batches have fixed sizes, and the posterior is Mathlib's `ProbabilityTheory.posterior`. -/
theorem example_1 {p₁ : Θ → 𝓨₁ → ℝ≥0∞} {p₂ : Θ → 𝓨₂ → ℝ≥0∞}
    (hp₁ : Measurable (Function.uncurry p₁)) (hp₂ : Measurable (Function.uncurry p₂))
    {κ₁ : Kernel Θ 𝓨₁} [IsMarkovKernel κ₁] (hκ₁ : ∀ θ, κ₁ θ = μ₁.withDensity (p₁ θ))
    (hp₂_prob : ∀ θ, IsProbabilityMeasure (μ₂.withDensity (p₂ θ))) {θ₀ : Θ}
    (h₁_pos : ∀ y, p₁ θ₀ y ≠ 0) (h₁_fin : ∀ y, p₁ θ₀ y ≠ ∞)
    (h₂_pos : ∀ y, p₂ θ₀ y ≠ 0) (h₂_fin : ∀ y, p₂ θ₀ y ≠ ∞)
    (W : Measure Θ) [IsProbabilityMeasure W] :
    (∀ y₁, ∫⁻ y₂, (∫⁻ θ, p₂ θ y₂ ∂(κ₁†W) y₁) / p₂ θ₀ y₂ ∂(μ₂.withDensity (p₂ θ₀)) ≤ 1) ∧
    ∀ᵐ y₁ ∂μ₁, ∀ y₂,
      (∫⁻ θ, p₁ θ y₁ ∂W) / p₁ θ₀ y₁ * ((∫⁻ θ, p₂ θ y₂ ∂(κ₁†W) y₁) / p₂ θ₀ y₂) =
        (∫⁻ θ, p₁ θ y₁ * p₂ θ y₂ ∂W) / (p₁ θ₀ y₁ * p₂ θ₀ y₂) := by
  have hp₂θ (θ : Θ) : Measurable (p₂ θ) := hp₂.comp measurable_prodMk_left
  refine ⟨fun y₁ ↦ ?_, ?_⟩
  · -- the posterior predictive density of the second batch is a probability density
    calc ∫⁻ y₂, (∫⁻ θ, p₂ θ y₂ ∂(κ₁†W) y₁) / p₂ θ₀ y₂ ∂(μ₂.withDensity (p₂ θ₀))
    _ ≤ ∫⁻ y₂, p₂ θ₀ y₂ * ((∫⁻ θ, p₂ θ y₂ ∂(κ₁†W) y₁) / p₂ θ₀ y₂) ∂μ₂ :=
      lintegral_withDensity_le_lintegral_mul _ (hp₂θ θ₀) _
    _ = ∫⁻ y₂, ∫⁻ θ, p₂ θ y₂ ∂(κ₁†W) y₁ ∂μ₂ :=
      lintegral_congr fun y₂ ↦ ENNReal.mul_div_cancel (h₂_pos y₂) (h₂_fin y₂)
    _ = ∫⁻ θ, ∫⁻ y₂, p₂ θ y₂ ∂μ₂ ∂(κ₁†W) y₁ :=
      lintegral_lintegral_swap (hp₂.comp measurable_swap).aemeasurable
    _ = ∫⁻ θ, 1 ∂(κ₁†W) y₁ := by
      refine lintegral_congr fun θ ↦ ?_
      have h := (hp₂_prob θ).measure_univ
      rwa [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
    _ = 1 := by simp
  · -- multiplying the Bayes factors is Bayesian updating
    filter_upwards [lintegral_mul_lintegral_posterior hp₁ hκ₁ (π := W)] with y₁ hy₁ y₂
    rw [← hy₁ (fun θ ↦ p₂ θ y₂), ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.div_eq_inv_mul, ENNReal.mul_inv (.inl (h₁_pos y₁)) (.inl (h₁_fin y₁))]
    ring

end Grunwald2024Safe
