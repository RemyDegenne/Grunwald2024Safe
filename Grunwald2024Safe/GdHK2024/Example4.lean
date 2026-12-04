/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Proposition3
public import LMLExplore.EValues.Numeraire.ExponentialFamily
public import LMLExplore.Probability.Distributions.ExponentialFamily.Basic
public import Statlib.Divergence.KullbackLeibler.CondKL
public import Statlib.ForMathlib.MeasureTheory.Measure.Decomposition.RNDerivProd

/-!
# Example 4: GROW for one-parameter exponential families

For `n` i.i.d. observations from a one-parameter exponential family, testing `η ≤ η⁻` against
`η ≥ η⁺`, the GROW e-variable is the likelihood ratio between the two boundary parameters, as
Proposition 3 gives through the monotone likelihood ratio of the family in its sufficient
statistic.

The `n`-samples have densities `y ↦ exp (η ∑ T(y_i) - n ψ(η))` with respect to `ρ^n`, positive and
finite, with a monotone likelihood ratio in `∑ T(y_i)`
(`ProbabilityTheory.hasMonotoneLikelihoodRatio_ofReal_exp`), so Proposition 3 applies; the value
`D(ρ_{η⁺}^n ‖ ρ_{η⁻}^n)` is `n D(ρ_{η⁺} ‖ ρ_{η⁻})` by tensorization. The zero measure `ρ`, for
which the family is not one of probability measures, is a junk case treated apart.

For one observation, LMLExplore proves directly, by the convexity of `ψ`, that the likelihood ratio
is an e-variable and the numeraire of the one-sided null
(`ProbabilityTheory.isEVar_expFamily_image`, `ProbabilityTheory.isNumeraire_expFamily_image`);
this file imports them for the blueprint, which cites them, but the proof of `example_4` goes
through Proposition 3 and does not use them.

## Main statements

* `Grunwald2024Safe.example_4`: [GdHK24, Example 4].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal

namespace Grunwald2024Safe

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {ρ : Measure 𝓧} [SigmaFinite ρ] {T : 𝓧 → ℝ}

/-- **GROW for exponential families** [GdHK24, Example 4]. Let `ρ_η = ρ.expFamily T η` be the
exponential family of a measure `ρ` and a statistic `T`, with log-partition function
`ψ = cgf T ρ`, and let `Θ` be a set of natural parameters in the interior of the natural parameter
space. For `η⁻ < η⁺` in `Θ` and `n` i.i.d. observations, the null `{η ∈ Θ : η ≤ η⁻}` and the
alternative `{η ∈ Θ : η ≥ η⁺}`, the likelihood ratio
`E*(y) = ∏ exp ((η⁺ - η⁻) T(y_i) + ψ(η⁻) - ψ(η⁺))` of `ρ_{η⁺}^n` to `ρ_{η⁻}^n` is an e-variable for
the null, and it is GROW, with value `n D(ρ_{η⁺} ‖ ρ_{η⁻})`.

The paper uses the mean-value parametrization, in which the parameter is the mean of `T`; the mean
is an increasing function of the natural parameter, so the two problems are the same. -/
theorem example_4 (hT : Measurable T) (n : ℕ) {Θ : Set ℝ}
    (hΘ : Θ ⊆ interior (integrableExpSet T ρ)) {ηm ηp : ℝ} (hηm : ηm ∈ Θ) (hηp : ηp ∈ Θ)
    (hη : ηm < ηp) :
    IsEVar (fun y : Fin n → 𝓧 ↦ ∏ i, ENNReal.ofReal (exp ((ηp - ηm) * T (y i) + cgf T ρ ηm -
        cgf T ρ ηp)))
      ((fun η ↦ Measure.pi fun _ : Fin n ↦ ρ.expFamily T η) '' {η ∈ Θ | η ≤ ηm}) ∧
    ⨅ η ∈ {η ∈ Θ | ηp ≤ η}, ∫ᵉ y, ENNReal.log (∏ i, ENNReal.ofReal (exp ((ηp - ηm) * T (y i) +
        cgf T ρ ηm - cgf T ρ ηp))) ∂(Measure.pi fun _ : Fin n ↦ ρ.expFamily T η) =
      ⨆ (E : (Fin n → 𝓧) → ℝ≥0∞) (_ : IsEVar E
          ((fun η ↦ Measure.pi fun _ : Fin n ↦ ρ.expFamily T η) '' {η ∈ Θ | η ≤ ηm})),
        ⨅ η ∈ {η ∈ Θ | ηp ≤ η},
          ∫ᵉ y, ENNReal.log (E y) ∂(Measure.pi fun _ : Fin n ↦ ρ.expFamily T η) ∧
    ⨅ η ∈ {η ∈ Θ | ηp ≤ η}, ∫ᵉ y, ENNReal.log (∏ i, ENNReal.ofReal (exp ((ηp - ηm) * T (y i) +
        cgf T ρ ηm - cgf T ρ ηp))) ∂(Measure.pi fun _ : Fin n ↦ ρ.expFamily T η) =
      (n : EReal) * (klDiv (ρ.expFamily T ηp) (ρ.expFamily T ηm) : EReal) := by
  -- The densities of the `n`-samples with respect to `ρ^n`, and their statistic `∑ T(y_i)`.
  let μ : Measure (Fin n → 𝓧) := Measure.pi fun _ ↦ ρ
  let t : (Fin n → 𝓧) → ℝ := fun y ↦ ∑ i, T (y i)
  let p : ℝ → (Fin n → 𝓧) → ℝ≥0∞ := fun η y ↦ ENNReal.ofReal (exp (η * t y - n * cgf T ρ η))
  have ht : Measurable t := Finset.measurable_sum _ fun i _ ↦ hT.comp (measurable_pi_apply i)
  have hp : ∀ η, Measurable (p η) := fun η ↦ by fun_prop
  have h_prod (a : Fin n → ℝ) :
      ∏ i, ENNReal.ofReal (exp (a i)) = ENNReal.ofReal (exp (∑ i, a i)) := by
    rw [exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (exp_pos _).le]
  have hP (η : ℝ) (hη : η ∈ Θ) :
      (Measure.pi fun _ : Fin n ↦ ρ.expFamily T η) = μ.withDensity (p η) := by
    have h_density : ρ.expFamily T η =
        ρ.withDensity fun x ↦ ENNReal.ofReal (exp (η * T x - cgf T ρ η)) := by
      ext s hs
      rw [Measure.expFamily_apply (interior_subset (hΘ hη)), withDensity_apply _ hs]
    rw [h_density, Measure.pi_withDensity fun _ ↦ by fun_prop]
    congr 1 with y
    rw [h_prod]
    congr 2
    simp [t, Finset.mul_sum, Finset.sum_sub_distrib]
  have hE (y : Fin n → 𝓧) :
      ∏ i, ENNReal.ofReal (exp ((ηp - ηm) * T (y i) + cgf T ρ ηm - cgf T ρ ηp)) =
        p ηp y / p ηm y := by
    rw [h_prod, ← ENNReal.ofReal_div_of_pos (exp_pos _), ← exp_sub]
    congr 2
    simp only [t, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hB : {η ∈ Θ | ηp ≤ η}.Nonempty := ⟨ηp, hηp, le_rfl⟩
  have himg : (fun η ↦ Measure.pi fun _ : Fin n ↦ ρ.expFamily T η) '' {η ∈ Θ | η ≤ ηm} =
      (fun η ↦ μ.withDensity (p η)) '' {η ∈ Θ | η ≤ ηm} :=
    image_congr fun η hη ↦ hP η hη.1
  have hinf (E : (Fin n → 𝓧) → ℝ≥0∞) :
      ⨅ η ∈ {η ∈ Θ | ηp ≤ η},
        ∫ᵉ y, ENNReal.log (E y) ∂(Measure.pi fun _ : Fin n ↦ ρ.expFamily T η) =
      ⨅ η ∈ {η ∈ Θ | ηp ≤ η}, ∫ᵉ y, ENNReal.log (E y) ∂(μ.withDensity (p η)) :=
    iInf_congr fun η ↦ iInf_congr fun hη ↦ by rw [hP η hη.1]
  simp only [hE]
  rw [himg]
  simp only [hinf]
  by_cases h_prob : ∀ η ∈ Θ, IsProbabilityMeasure (μ.withDensity (p η))
  · -- Proposition 3 applies.
    have h3 := proposition_3 hp (fun η _ y ↦ (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')
      (fun η _ y ↦ ENNReal.ofReal_ne_top) h_prob ht
      (fun θ _ θ' _ hθθ' ↦ hasMonotoneLikelihoodRatio_ofReal_exp t (fun η ↦ n * cgf T ρ η) hθθ')
      hηm hηp hη
    refine ⟨h3.1, h3.2.1, h3.2.2.trans ?_⟩
    rw [← hP ηp hηp, ← hP ηm hηm]
    rcases eq_zero_or_neZero ρ with rfl | hρ
    · -- For the zero measure `ρ`, the probability measures are the `0`-samples.
      obtain rfl : n = 0 := by
        by_contra hn
        have h := (h_prob ηp hηp).measure_univ
        rw [← hP ηp hηp, Measure.pi_univ] at h
        simp [zero_pow hn] at h
      rw [klIntegral_eq_klDiv (by simp)]
      simp [Measure.expFamily_zero_measure]
    · have := Measure.isProbabilityMeasure_expFamily (T := T) (interior_subset (hΘ hηp))
      have := Measure.isProbabilityMeasure_expFamily (T := T) (interior_subset (hΘ hηm))
      rw [klIntegral_eq_klDiv (by simp), klDiv_pi_const, Fintype.card_fin]
      simp
  · -- Otherwise `ρ = 0` and `n ≥ 1`, and all the measures vanish.
    obtain rfl : ρ = 0 := by
      by_contra hρ
      have : NeZero ρ := ⟨hρ⟩
      refine h_prob fun η hη ↦ ?_
      have := Measure.isProbabilityMeasure_expFamily (T := T) (interior_subset (hΘ hη))
      rw [← hP η hη]
      infer_instance
    have hn : n ≠ 0 := by
      rintro rfl
      refine h_prob fun η hη ↦ ?_
      have : ∀ i : Fin 0, IsProbabilityMeasure ((0 : Measure 𝓧).expFamily T η) := fun i ↦ i.elim0
      rw [← hP η hη]
      infer_instance
    have h0 (η : ℝ) (hη : η ∈ Θ) : μ.withDensity (p η) = 0 := by
      rw [← hP η hη, ← Measure.measure_univ_eq_zero, Measure.pi_univ]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, Nat.pos_of_ne_zero hn⟩) (by simp)
    have himg0 (A : Set ℝ) (hA : A ⊆ Θ) :
        (fun η ↦ μ.withDensity (p η)) '' A = (fun _ ↦ (0 : Measure (Fin n → 𝓧))) '' A :=
      image_congr fun η hη ↦ h0 η (hA hη)
    have hinf0 (E : (Fin n → 𝓧) → ℝ≥0∞) :
        ⨅ η ∈ {η ∈ Θ | ηp ≤ η}, ∫ᵉ y, ENNReal.log (E y) ∂(μ.withDensity (p η)) = 0 := by
      calc _ = ⨅ η ∈ {η ∈ Θ | ηp ≤ η}, (0 : EReal) := by
            refine iInf_congr fun η ↦ iInf_congr fun (hη : η ∈ {η ∈ Θ | ηp ≤ η}) ↦ ?_
            rw [h0 η hη.1, eintegral_zero_measure]
      _ = 0 := biInf_const hB
    have h_evar : IsEVar (fun y ↦ p ηp y / p ηm y)
        ((fun η ↦ μ.withDensity (p η)) '' {η ∈ Θ | η ≤ ηm}) := by
      rw [himg0 {η ∈ Θ | η ≤ ηm} fun η hη ↦ hη.1]
      exact ⟨(hp ηp).div (hp ηm), by rintro _ ⟨η, -, rfl⟩; simp⟩
    simp_rw [hinf0]
    refine ⟨h_evar, le_antisymm (le_iSup₂_of_le _ h_evar le_rfl) (iSup₂_le fun _ _ ↦ le_rfl), ?_⟩
    simp [Measure.expFamily_zero_measure]

end Grunwald2024Safe
