/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.ForLMLExplore.Probability.MonotoneLikelihoodRatio
public import LMLExplore.EValues.Numeraire

/-!
# The numeraire and the GROW e-variable under a monotone likelihood ratio

Let `P_i = μ.withDensity (p i)`, `i : ι`, be probability measures whose densities have a monotone
likelihood ratio in a statistic `t`. For a null `{P_i : i ∈ s}` with greatest parameter `i₀`, and
`i₀ ≤ i₁` with `p i₀` positive and finite, the likelihood ratio `p i₁ / p i₀` is an e-variable for
the null, by stochastic dominance, and as a likelihood ratio against a member of the null it is
the numeraire under `P_i₁` [RW, Proposition 2.18]. For an alternative `{P_i : i ∈ u}` with least
parameter `i₁`, it is moreover GROW: its worst-case expected logarithm over the alternative is
attained at `i₁`, where it is the divergence `D(P_i₁ ‖ P_i₀)`, and no e-variable for the null has
a larger worst-case expected logarithm [GdHK24, Proposition 3].

## Main statements

* `ProbabilityTheory.HasMonotoneLikelihoodRatio.isEVar_div`: the likelihood ratio `p i₁ / p i₀`
  is an e-variable for the null.
* `ProbabilityTheory.HasMonotoneLikelihoodRatio.isNumeraire_div`: it is the numeraire under
  `P_i₁` [RW, Proposition 2.18].
* `ProbabilityTheory.HasMonotoneLikelihoodRatio.iInf_eintegral_log_div`: its worst-case expected
  logarithm over the alternative is `D(P_i₁ ‖ P_i₀)`.
* `ProbabilityTheory.HasMonotoneLikelihoodRatio.isGreatest_iInf_eintegral_log`: it is GROW
  [GdHK24, Proposition 3].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
* [RW] A. Ramdas and R. Wang, *Hypothesis Testing with E-values*, Foundations and Trends in
  Statistics 1 (2025), arXiv:2410.23614v6.
-/

@[expose] public section

open MeasureTheory Set InformationTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨} {μ : Measure 𝓨}

/-- A measure with a density that is positive and finite is absolutely continuous with respect to
any other measure with a density, and their likelihood ratio is the ratio of the densities. -/
private lemma rnDeriv_withDensity_ae_eq_div [SigmaFinite μ] {p q : 𝓨 → ℝ≥0∞}
    [IsFiniteMeasure (μ.withDensity q)] (hp : Measurable p) (hq : Measurable q)
    (hp_zero : ∀ y, p y ≠ 0) (hp_top : ∀ y, p y ≠ ∞) :
    (μ.withDensity q).rnDeriv (μ.withDensity p) =ᵐ[μ.withDensity q] fun y ↦ q y / p y := by
  refine (withDensity_absolutelyContinuous μ q).ae_le ?_
  filter_upwards [Measure.rnDeriv_withDensity_right (μ.withDensity q) μ hp.aemeasurable
      (ae_of_all _ hp_zero) (ae_of_all _ hp_top), Measure.rnDeriv_withDensity μ hq] with y h1 h2
  rw [h1, h2, ENNReal.div_eq_inv_mul]

/-- The expected logarithm of the likelihood ratio `q / p` under `μ.withDensity q` is the
divergence `D(μ.withDensity q ‖ μ.withDensity p)`, for probability measures with densities `p`
and `q` such that `p` is positive and finite. -/
lemma eintegral_log_div_eq_klIntegral [SigmaFinite μ] {p q : 𝓨 → ℝ≥0∞}
    [IsProbabilityMeasure (μ.withDensity p)] [IsProbabilityMeasure (μ.withDensity q)]
    (hp : Measurable p) (hq : Measurable q) (hp_zero : ∀ y, p y ≠ 0) (hp_top : ∀ y, p y ≠ ∞) :
    ∫ᵉ y, ENNReal.log (q y / p y) ∂μ.withDensity q =
      klIntegral (μ.withDensity q) (μ.withDensity p) := by
  have h_ac : μ.withDensity q ≪ μ.withDensity p :=
    (withDensity_absolutelyContinuous μ q).trans
      (withDensity_absolutelyContinuous' hp.aemeasurable (ae_of_all _ hp_zero))
  rw [klIntegral_eq_klDiv (by simp), coe_klDiv_eq_eintegral_llr_of_measure_eq h_ac (by simp)]
  refine eintegral_congr_ae ?_
  filter_upwards [rnDeriv_withDensity_ae_eq_div hp hq hp_zero hp_top,
    Measure.rnDeriv_pos h_ac,
    h_ac.ae_le (Measure.rnDeriv_lt_top (μ.withDensity q) (μ.withDensity p))]
    with y h_eq h_pos h_lt_top
  rw [llr, ← h_eq, ENNReal.log_pos_real h_pos.ne' h_lt_top.ne]

namespace HasMonotoneLikelihoodRatio

variable {ι α : Type*} [LinearOrder ι] [LinearOrder α] {p : ι → 𝓨 → ℝ≥0∞} {t : 𝓨 → α}
  {s u : Set ι} {i₀ i₁ : ι}

/-- Under a monotone likelihood ratio, for an upper bound `i₀` of the null parameters `s` and
`i₀ ≤ i₁`, the likelihood ratio `p i₁ / p i₀` is an e-variable for the null
`{μ.withDensity (p i) : i ∈ s}`: its expectation under the members of the null is at most its
expectation `1` under `μ.withDensity (p i₀)`, by stochastic dominance. -/
lemma isEVar_div (h : HasMonotoneLikelihoodRatio p t) (hp : ∀ i, Measurable (p i))
    (h_prob : ∀ i, IsProbabilityMeasure (μ.withDensity (p i))) (hs : i₀ ∈ upperBounds s)
    (h01 : i₀ ≤ i₁) (hp_zero : ∀ y, p i₀ y ≠ 0) (hp_top : ∀ y, p i₀ y ≠ ∞) :
    IsEVar (fun y ↦ p i₁ y / p i₀ y) ((fun i ↦ μ.withDensity (p i)) '' s) := by
  have h_meas : Measurable fun y ↦ p i₁ y / p i₀ y := (hp i₁).div (hp i₀)
  refine ⟨h_meas, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  have := h_prob i
  have := h_prob i₀
  calc ∫⁻ y, p i₁ y / p i₀ y ∂μ.withDensity (p i)
  _ ≤ ∫⁻ y, p i₁ y / p i₀ y ∂μ.withDensity (p i₀) :=
    h.lintegral_le (hp i) (hp i₀) (hs hi) h_meas (h.monovary_div h01 hp_zero hp_top)
  _ = μ.withDensity (p i₁) univ := by
    rw [lintegral_withDensity_eq_lintegral_mul _ (hp i₀) h_meas,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_congr fun y ↦ ENNReal.mul_div_cancel (hp_zero y) (hp_top y)
  _ = 1 := measure_univ

/-- **The numeraire under a monotone likelihood ratio** [RW, Proposition 2.18]. For a null
`{μ.withDensity (p i) : i ∈ s}` with greatest parameter `i₀`, where `p i₀` is positive and finite,
and `i₀ ≤ i₁`, the likelihood ratio `p i₁ / p i₀` is the numeraire under `μ.withDensity (p i₁)`. -/
lemma isNumeraire_div [SigmaFinite μ] (h : HasMonotoneLikelihoodRatio p t)
    (hp : ∀ i, Measurable (p i)) (h_prob : ∀ i, IsProbabilityMeasure (μ.withDensity (p i)))
    (hs : IsGreatest s i₀) (h01 : i₀ ≤ i₁) (hp_zero : ∀ y, p i₀ y ≠ 0)
    (hp_top : ∀ y, p i₀ y ≠ ∞) :
    IsNumeraire (fun y ↦ p i₁ y / p i₀ y) ((fun i ↦ μ.withDensity (p i)) '' s)
      (μ.withDensity (p i₁)) := by
  have := h_prob i₁
  exact isNumeraire_of_ae_eq_rnDeriv (by rintro _ ⟨i, -, rfl⟩; have := h_prob i; exact prob_le_one)
    (h.isEVar_div hp h_prob hs.2 h01 hp_zero hp_top) (subset_effectiveSet ⟨i₀, hs.1, rfl⟩)
    ((withDensity_absolutelyContinuous μ (p i₁)).trans
      (withDensity_absolutelyContinuous' (hp i₀).aemeasurable (ae_of_all _ hp_zero)))
    (rnDeriv_withDensity_ae_eq_div (μ := μ) (hp i₀) (hp i₁) hp_zero hp_top).symm

/-- Under a monotone likelihood ratio, the worst-case expected logarithm of the likelihood ratio
`p i₁ / p i₀` over an alternative `{μ.withDensity (p i) : i ∈ u}` with least parameter `i₁ ≥ i₀`
is attained at `i₁`, where it is the divergence
`D(μ.withDensity (p i₁) ‖ μ.withDensity (p i₀))` ([GdHK24, (42)]). -/
lemma iInf_eintegral_log_div [SigmaFinite μ] (h : HasMonotoneLikelihoodRatio p t)
    (hp : ∀ i, Measurable (p i)) (h_prob : ∀ i, IsProbabilityMeasure (μ.withDensity (p i)))
    (hu : IsLeast u i₁) (h01 : i₀ ≤ i₁) (hp_zero : ∀ y, p i₀ y ≠ 0)
    (hp_top : ∀ y, p i₀ y ≠ ∞) :
    ⨅ i ∈ u, ∫ᵉ y, ENNReal.log (p i₁ y / p i₀ y) ∂μ.withDensity (p i) =
      klIntegral (μ.withDensity (p i₁)) (μ.withDensity (p i₀)) := by
  have := h_prob i₀
  have := h_prob i₁
  rw [← eintegral_log_div_eq_klIntegral (hp i₀) (hp i₁) hp_zero hp_top]
  refine le_antisymm (iInf₂_le i₁ hu.1) (le_iInf₂ fun i hi ↦ ?_)
  have := h_prob i
  exact h.eintegral_le (hp i₁) (hp i) (hu.2 hi) (by fun_prop)
    ((h.monovary_div h01 hp_zero hp_top).comp_monotone_left ENNReal.log_monotone)

/-- **GROW under a monotone likelihood ratio** [GdHK24, Proposition 3]. Let the densities `p i`
of the probability measures `μ.withDensity (p i)` have a monotone likelihood ratio, and let `i₀`
be the greatest parameter of the null `s` and `i₁ ≥ i₀` the least parameter of the alternative
`u`, with `p i₀` positive and finite. The largest worst-case expected logarithm
`inf_{i ∈ u} E_i [log X]` of an e-variable `X` for the null is
`D(μ.withDensity (p i₁) ‖ μ.withDensity (p i₀))`, attained by the likelihood ratio
`p i₁ / p i₀` (`iInf_eintegral_log_div`). -/
lemma isGreatest_iInf_eintegral_log [SigmaFinite μ] (h : HasMonotoneLikelihoodRatio p t)
    (hp : ∀ i, Measurable (p i)) (h_prob : ∀ i, IsProbabilityMeasure (μ.withDensity (p i)))
    (hs : IsGreatest s i₀) (hu : IsLeast u i₁) (h01 : i₀ ≤ i₁) (hp_zero : ∀ y, p i₀ y ≠ 0)
    (hp_top : ∀ y, p i₀ y ≠ ∞) :
    IsGreatest {r | ∃ X, IsEVar X ((fun i ↦ μ.withDensity (p i)) '' s) ∧
        r = ⨅ i ∈ u, ∫ᵉ y, ENNReal.log (X y) ∂μ.withDensity (p i)}
      (klIntegral (μ.withDensity (p i₁)) (μ.withDensity (p i₀))) := by
  have := h_prob i₀
  have := h_prob i₁
  refine ⟨⟨_, h.isEVar_div hp h_prob hs.2 h01 hp_zero hp_top,
    (h.iInf_eintegral_log_div hp h_prob hu h01 hp_zero hp_top).symm⟩, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  calc ⨅ i ∈ u, ∫ᵉ y, ENNReal.log (X y) ∂μ.withDensity (p i)
  _ ≤ ∫ᵉ y, ENNReal.log (X y) ∂μ.withDensity (p i₁) := iInf₂_le i₁ hu.1
  _ ≤ ∫ᵉ y, ENNReal.log (p i₁ y / p i₀ y) ∂μ.withDensity (p i₁) :=
    (h.isNumeraire_div hp h_prob hs h01 hp_zero hp_top).eintegral_log_le hX
  _ = klIntegral (μ.withDensity (p i₁)) (μ.withDensity (p i₀)) :=
    eintegral_log_div_eq_klIntegral (hp i₀) (hp i₁) hp_zero hp_top

end HasMonotoneLikelihoodRatio

end ProbabilityTheory
