/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Mathlib.Probability.Kernel.Posterior

/-!
# Bayes' formula for kernels with densities

Let `κ : Kernel Ω 𝓧` be a kernel whose measures have densities `p ω` with respect to a fixed
s-finite measure `μ`, with `p` jointly measurable, and let `π` be a finite prior on `Ω`. Then the
marginal `κ ∘ₘ π` of the data has the density `p_π x = ∫ p ω x dπ(ω)` with respect to `μ`, and
the posterior `(κ†π) x` has the density `ω ↦ p ω x / p_π x` with respect to the prior, for
`κ ∘ₘ π`-almost every `x`: this is Bayes' formula, in the form used by statisticians.

Mathlib's `ProbabilityTheory.posterior_eq_withDensity` states Bayes' formula with the
Radon-Nikodym derivative of `κ` with respect to the constant kernel of the marginal, which requires
`κ ω ≪ κ ∘ₘ π` and countable or countably generated spaces. With densities, neither is needed.

## Main statements

* `ProbabilityTheory.comp_eq_withDensity_lintegral`: the marginal `κ ∘ₘ π` has the density
  `x ↦ ∫ p ω x dπ(ω)` with respect to `μ`.
* `ProbabilityTheory.ae_lintegral_ne_top_of_eq_withDensity`: that density is finite `μ`-almost
  everywhere.
* `ProbabilityTheory.posterior_eq_withDensity_of_eq_withDensity`: **Bayes' formula with
  densities**, for `κ ∘ₘ π`-almost every `x`.
* `ProbabilityTheory.lintegral_mul_lintegral_posterior`: for `μ`-almost every `x` and every
  function `g`, `p_π x * ∫ g d(κ†π) x = ∫ p ω x g ω dπ(ω)`: the marginal density times a posterior
  expectation is the joint integral. It holds also where `p_π x = 0`, which is why it is stated
  `μ`-almost everywhere.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {π : Measure α} {f : α → ℝ≥0∞}

/-- An integral of `f * g` vanishes when the integral of `f` vanishes. -/
lemma lintegral_mul_eq_zero_of_lintegral_eq_zero (hf : AEMeasurable f π)
    (hf_zero : ∫⁻ a, f a ∂π = 0) (g : α → ℝ≥0∞) :
    ∫⁻ a, f a * g a ∂π = 0 := by
  rw [lintegral_eq_zero_iff' hf] at hf_zero
  rw [lintegral_congr_ae (g := 0) ?_, lintegral_zero_fun]
  filter_upwards [hf_zero] with a ha
  simp [ha]

/-- Normalizing a density by its integral `c`, then integrating `g` against the resulting measure
and multiplying by `c` gives the integral of `f * g`. This holds also when `c = 0`, where both
sides vanish. -/
lemma lintegral_mul_lintegral_withDensity_div (hf : AEMeasurable f π)
    (hf_fin : ∫⁻ a, f a ∂π ≠ ∞) (g : α → ℝ≥0∞) :
    (∫⁻ a, f a ∂π) * ∫⁻ a, g a ∂(π.withDensity fun a ↦ f a / ∫⁻ a', f a' ∂π) =
      ∫⁻ a, f a * g a ∂π := by
  set c := ∫⁻ a, f a ∂π
  rcases eq_or_ne c 0 with hc | hc
  · rw [hc, zero_mul, lintegral_mul_eq_zero_of_lintegral_eq_zero hf hc]
  have h_fin : ∀ᵐ a ∂π, f a < ∞ := ae_lt_top' hf hf_fin
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ (hf.div_const c), ←
    lintegral_const_mul' _ _ hf_fin]
  · refine lintegral_congr fun a ↦ ?_
    simp only [Pi.mul_apply]
    rw [← mul_assoc, ENNReal.mul_div_cancel hc hf_fin]
  · filter_upwards [h_fin] with a ha
    exact ENNReal.div_lt_top ha.ne hc

end MeasureTheory

namespace ProbabilityTheory

variable {Ω 𝓧 : Type*} {mΩ : MeasurableSpace Ω} {m𝓧 : MeasurableSpace 𝓧}
  {κ : Kernel Ω 𝓧} {π : Measure Ω} {μ : Measure 𝓧} {p : Ω → 𝓧 → ℝ≥0∞}

/-- If the measures of the kernel `κ` have the jointly measurable densities `p ω` with respect to
`μ`, then the marginal `κ ∘ₘ π` has the density `x ↦ ∫ p ω x dπ(ω)` with respect to `μ`. -/
lemma comp_eq_withDensity_lintegral [SFinite μ] [SFinite π]
    (hp : Measurable (Function.uncurry p)) (hκ : ∀ ω, κ ω = μ.withDensity (p ω)) :
    κ ∘ₘ π = μ.withDensity (fun x ↦ ∫⁻ ω, p ω x ∂π) := by
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable, withDensity_apply _ hs]
  simp_rw [hκ, withDensity_apply _ hs]
  exact lintegral_lintegral_swap hp.aemeasurable

/-- If the measures of the finite kernel `κ` have the jointly measurable densities `p ω` with
respect to `μ`, then the marginal density `x ↦ ∫ p ω x dπ(ω)` of a finite prior `π` is finite
`μ`-almost everywhere. -/
lemma ae_lintegral_ne_top_of_eq_withDensity [SFinite μ] [IsFiniteMeasure π] [IsFiniteKernel κ]
    (hp : Measurable (Function.uncurry p)) (hκ : ∀ ω, κ ω = μ.withDensity (p ω)) :
    ∀ᵐ x ∂μ, ∫⁻ ω, p ω x ∂π ≠ ∞ := by
  have h := measure_ne_top (κ ∘ₘ π) Set.univ
  rw [comp_eq_withDensity_lintegral hp hκ, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ] at h
  exact (ae_lt_top hp.lintegral_prod_left' h).mono fun x hx ↦ hx.ne

/-- **Bayes' formula with densities.** If the measures of the kernel `κ` have the jointly
measurable densities `p ω` with respect to an s-finite measure `μ`, then for `κ ∘ₘ π`-almost every
`x` the posterior `(κ†π) x` has the density `ω ↦ p ω x / ∫ p ω' x dπ(ω')` with respect to the
prior `π`. -/
lemma posterior_eq_withDensity_of_eq_withDensity [StandardBorelSpace Ω] [Nonempty Ω]
    [IsFiniteMeasure π] [IsFiniteKernel κ] [SFinite μ]
    (hp : Measurable (Function.uncurry p)) (hκ : ∀ ω, κ ω = μ.withDensity (p ω)) :
    ∀ᵐ x ∂(κ ∘ₘ π), (κ†π) x = π.withDensity (fun ω ↦ p ω x / ∫⁻ ω', p ω' x ∂π) := by
  set q : 𝓧 → ℝ≥0∞ := fun x ↦ ∫⁻ ω, p ω x ∂π
  have hq : Measurable q := hp.lintegral_prod_left'
  have hpx (x : 𝓧) : Measurable (fun ω ↦ p ω x) := hp.comp (measurable_id.prodMk measurable_const)
  have hpω (ω : Ω) : Measurable (p ω) := hp.comp measurable_prodMk_left
  have hg : Measurable (Function.uncurry fun (x : 𝓧) (ω : Ω) ↦ p ω x / q x) :=
    (hp.comp measurable_swap).div (hq.comp measurable_fst)
  let η : Kernel 𝓧 Ω := (Kernel.const 𝓧 π).withDensity (fun x ω ↦ p ω x / q x)
  have hη (x : 𝓧) : η x = π.withDensity (fun ω ↦ p ω x / q x) := by
    rw [Kernel.withDensity_apply _ hg, Kernel.const_apply]
  have : IsFiniteKernel η := by
    refine ⟨⟨1, ENNReal.one_lt_top, fun x ↦ ?_⟩⟩
    rw [hη, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const _ (hpx x)]
    exact ENNReal.mul_inv_le_one _
  have hq_fin : ∀ᵐ x ∂μ, q x ≠ ∞ := ae_lintegral_ne_top_of_eq_withDensity hp hκ
  -- both sides integrate a function `f` of (data, parameter) to `∫∫ p ω x f (x, ω) dμ(x) dπ(ω)`
  have h_eq : (κ ∘ₘ π) ⊗ₘ η = (π ⊗ₘ κ).map Prod.swap := by
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    calc ∫⁻ z, f z ∂((κ ∘ₘ π) ⊗ₘ η)
    _ = ∫⁻ x, q x * ∫⁻ ω, f (x, ω) ∂η x ∂μ := by
      rw [Measure.lintegral_compProd hf, comp_eq_withDensity_lintegral hp hκ,
        lintegral_withDensity_eq_lintegral_mul _ hq (hf.lintegral_kernel_prod_right' (κ := η))]
      rfl
    _ = ∫⁻ x, ∫⁻ ω, p ω x * f (x, ω) ∂π ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hq_fin] with x hx
      rw [hη]
      exact lintegral_mul_lintegral_withDensity_div (hpx x).aemeasurable hx _
    _ = ∫⁻ ω, ∫⁻ x, p ω x * f (x, ω) ∂μ ∂π :=
      lintegral_lintegral_swap ((hp.comp measurable_swap).mul hf).aemeasurable
    _ = ∫⁻ ω, ∫⁻ x, f (Prod.swap (ω, x)) ∂κ ω ∂π := by
      refine lintegral_congr fun ω ↦ ?_
      rw [hκ]
      exact (lintegral_withDensity_eq_lintegral_mul _ (hpω ω)
        (hf.comp measurable_prodMk_right)).symm
    _ = ∫⁻ z, f z ∂((π ⊗ₘ κ).map Prod.swap) := by
      rw [lintegral_map hf measurable_swap,
        Measure.lintegral_compProd (f := fun z ↦ f z.swap) (hf.comp measurable_swap)]
  filter_upwards [ae_eq_posterior_of_compProd_eq h_eq] with x hx
  rw [← hx, hη]

/-- **The marginal density times a posterior expectation is a joint integral.** If the measures
of the kernel `κ` have the jointly measurable densities `p ω` with respect to an s-finite measure
`μ`, then for `μ`-almost every `x` and every function `g`,
`(∫ p ω x dπ(ω)) * ∫ g d(κ†π) x = ∫ p ω x g ω dπ(ω)`.

Where the marginal density `∫ p ω x dπ(ω)` vanishes, both sides vanish, so that the identity holds
`μ`-almost everywhere and not only `κ ∘ₘ π`-almost everywhere. -/
lemma lintegral_mul_lintegral_posterior [StandardBorelSpace Ω] [Nonempty Ω]
    [IsFiniteMeasure π] [IsFiniteKernel κ] [SFinite μ]
    (hp : Measurable (Function.uncurry p)) (hκ : ∀ ω, κ ω = μ.withDensity (p ω)) :
    ∀ᵐ x ∂μ, ∀ g : Ω → ℝ≥0∞,
      (∫⁻ ω, p ω x ∂π) * ∫⁻ ω, g ω ∂(κ†π) x = ∫⁻ ω, p ω x * g ω ∂π := by
  have hq : Measurable (fun x ↦ ∫⁻ ω, p ω x ∂π) := hp.lintegral_prod_left'
  have hpx (x : 𝓧) : Measurable (fun ω ↦ p ω x) := hp.comp (measurable_id.prodMk measurable_const)
  have h_post := posterior_eq_withDensity_of_eq_withDensity hp hκ (π := π)
  rw [comp_eq_withDensity_lintegral hp hκ, ae_withDensity_iff hq] at h_post
  filter_upwards [h_post, ae_lintegral_ne_top_of_eq_withDensity (π := π) hp hκ]
    with x hx hx_fin g
  rcases eq_or_ne (∫⁻ ω, p ω x ∂π) 0 with h0 | h0
  · rw [h0, zero_mul, lintegral_mul_eq_zero_of_lintegral_eq_zero (hpx x).aemeasurable h0]
  · rw [hx h0, lintegral_mul_lintegral_withDensity_div (hpx x).aemeasurable hx_fin]

end ProbabilityTheory
