/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.EffectiveSet.Basic
public import LMLExplore.EValues.EffectiveSet.CountableMixture

/-!
# Bayes mixtures over a null

Let `κ` be a kernel from a parameter space `Θ` to the data space `Ω`, and `Θ₀ ⊆ Θ`. The Bayes
mixtures `κ ∘ₘ W` of the probability measures `W` that vanish off `Θ₀` (the priors on `Θ₀`) form a
σ-convex set that contains the null `κ '' Θ₀` (Dirac priors) and lies in its effective null. By
LMLExplore's `maxEPower_eq_iInf_klIntegral_of_isSigmaConvex`, the largest e-power of the null
`κ '' Θ₀` under a probability measure `Q` is then the infimum of the relative entropy
`klIntegral Q (κ ∘ₘ W)` over the priors `W` on `Θ₀`, when the members of the null are dominated
by a σ-finite measure. This is the identity `sup_E E_Q [log E] = inf_W D(Q ‖ P_W)` of
[GdHK24, Theorem 1].

## Main statements

* `MeasureTheory.IsSigmaConvex.image_comp`: the image of a σ-convex set of measures under a
  kernel is σ-convex.
* `MeasureTheory.isSigmaConvex_setOf_isProbabilityMeasure_measure_eq_zero`: the probability
  measures that vanish on a given set form a σ-convex set.
* `ProbabilityTheory.comp_mem_effectiveSet_image`: a Bayes mixture of the null `κ '' Θ₀` over a
  measure of mass at most one that vanishes off `Θ₀` belongs to its effective null.
* `ProbabilityTheory.maxEPower_image_eq_iInf_klIntegral_comp`: **Bayes mixtures suffice for the
  largest e-power** [GdHK24, Theorem 1, (11)].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MeasureTheory

variable {Θ Ω : Type*} {mΘ : MeasurableSpace Θ} {mΩ : MeasurableSpace Ω}

/-- The image of a σ-convex set of measures under the composition with a kernel is σ-convex: the
composition `κ ∘ₘ ·` commutes with countable sums and with scalar multiplication. -/
lemma IsSigmaConvex.image_comp {𝒲 : Set (Measure Θ)} (h𝒲 : IsSigmaConvex 𝒲)
    (κ : Kernel Θ Ω) :
    IsSigmaConvex ((fun W ↦ κ ∘ₘ W) '' 𝒲) := by
  rw [isSigmaConvex_iff]
  intro w Qs hw hQs
  choose Ws hWs hQs_eq using hQs
  refine ⟨Measure.sum fun n ↦ w n • Ws n, h𝒲.sum_smul_mem hw hWs, ?_⟩
  simp only [Measure.bind_sum _ _ κ.aemeasurable, Measure.comp_smul, hQs_eq]

/-- The probability measures that vanish on a set `s` form a σ-convex set. -/
lemma isSigmaConvex_setOf_isProbabilityMeasure_measure_eq_zero (s : Set Θ) :
    IsSigmaConvex {W : Measure Θ | IsProbabilityMeasure W ∧ W s = 0} := by
  rw [isSigmaConvex_iff]
  intro w Ws hw hWs
  refine ⟨⟨?_⟩, ?_⟩
  · simp [(hWs _).1.measure_univ, hw]
  · simp [Measure.sum_apply_of_countable, (hWs _).2]

end MeasureTheory

namespace ProbabilityTheory

variable {Θ Ω : Type*} {mΘ : MeasurableSpace Θ} {mΩ : MeasurableSpace Ω}
  {κ : Kernel Θ Ω} {Θ₀ : Set Θ}

/-- A Bayes mixture `κ ∘ₘ W` of the null `κ '' Θ₀`, over a measure `W` of mass at most one that
vanishes off `Θ₀`, belongs to the effective null of `κ '' Θ₀`: every e-variable `E` has
`∫ E d(κ ∘ₘ W) = ∫ ∫ E dκ_θ dW(θ) ≤ 1`. -/
lemma comp_mem_effectiveSet_image {W : Measure Θ} (hW : W univ ≤ 1) (hWΘ₀ : W Θ₀ᶜ = 0) :
    κ ∘ₘ W ∈ effectiveSet (κ '' Θ₀) := by
  refine comp_mem_effectiveSet hW ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hWΘ₀] with θ hθ
  exact subset_effectiveSet ⟨θ, by simpa using hθ, rfl⟩

variable {Q μ : Measure Ω}

/-- **Bayes mixtures suffice for the largest e-power** [GdHK24, Theorem 1, (11)]. Let `κ` be a
kernel whose values on a measurable set `Θ₀` have mass at most one and are absolutely continuous
with respect to a σ-finite measure `μ`. Under a probability measure `Q`, the largest e-power of the
null `κ '' Θ₀` is the infimum of the relative entropy `klIntegral Q (κ ∘ₘ W)` over the Bayes
mixtures of the priors `W` on `Θ₀`: the probability measures with `W Θ₀ᶜ = 0`. -/
lemma maxEPower_image_eq_iInf_klIntegral_comp [IsProbabilityMeasure Q] [SigmaFinite μ]
    (hκμ : ∀ θ ∈ Θ₀, κ θ ≪ μ) (hκ : ∀ θ ∈ Θ₀, κ θ univ ≤ 1) (hΘ₀ : MeasurableSet Θ₀) :
    maxEPower Q (κ '' Θ₀) =
      ⨅ W ∈ {W : Measure Θ | IsProbabilityMeasure W ∧ W Θ₀ᶜ = 0}, klIntegral Q (κ ∘ₘ W) := by
  have hS : ∀ P ∈ κ '' Θ₀, P univ ≤ 1 := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact hκ θ hθ
  have hSμ : ∀ P ∈ κ '' Θ₀, P ≪ μ := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact hκμ θ hθ
  rw [maxEPower_eq_iInf_klIntegral_of_isSigmaConvex hSμ hS
    ((isSigmaConvex_setOf_isProbabilityMeasure_measure_eq_zero Θ₀ᶜ).image_comp κ) ?_ ?_, iInf_image]
  · rintro _ ⟨θ, hθ, rfl⟩
    refine ⟨Measure.dirac θ, ⟨inferInstance, ?_⟩, Measure.dirac_bind κ.measurable θ⟩
    simp [Measure.dirac_apply' _ hΘ₀.compl, hθ]
  · rintro _ ⟨W, ⟨hW, hWΘ₀⟩, rfl⟩
    exact comp_mem_effectiveSet_image prob_le_one hWΘ₀

end ProbabilityTheory
