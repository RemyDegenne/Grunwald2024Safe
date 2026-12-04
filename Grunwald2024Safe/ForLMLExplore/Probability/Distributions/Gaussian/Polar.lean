/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Distributions.Chi.Basic
import LMLExplore.Probability.Distributions.Gaussian.Polar
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# The direction of a shifted standard Gaussian vector

For a standard Gaussian vector `Z` in a finite-dimensional real inner product space `E` of dimension
`d` and a shift `c ∈ E`, the law of the direction `(c + Z) / ‖c + Z‖` has the density
`m ↦ exp (-‖c‖² / 2) M (⟪m, c⟫)` with respect to the law of the direction of `Z`, where `M` is the
moment generating function of the chi law with `d` degrees of freedom. For `c = δ v` these are the
laws of the direction under the alternatives of the t-test, the laws of the noncentral t-statistic,
and the density shows that they have a monotone likelihood ratio in `⟪m, v⟫`
(`TauCeti.Probability.mgf_chiMeasure_mul_mul_le`).

## Main statements

* `LMLExplore.map_add_stdGaussian_eq_withDensity`: the law of `c + Z` has density
  `y ↦ exp (⟪y, c⟫ - ‖c‖² / 2)` with respect to the law of `Z` (the Cameron–Martin formula in finite
  dimension).
* `LMLExplore.map_norm_prod_normalize_stdGaussian`: the radius `‖Z‖`, of chi law, and the direction
  `Z / ‖Z‖` are independent.
* `LMLExplore.map_normalize_map_add_stdGaussian`: the density of the law of the direction of
  `c + Z` with respect to the law of the direction of `Z`.

## Implementation notes

The density of `c + Z` is a function of `(‖y‖, y / ‖y‖)`, namely
`exp (‖y‖ ⟪y / ‖y‖, c⟫ - ‖c‖² / 2)`. Under the law of `Z` the radius and the direction are
independent, so the law of the direction of `c + Z` has the density obtained by integrating out
the radius against its chi law, which is a value of the moment generating function of that law.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Real
open scoped ENNReal RealInnerProductSpace

namespace LMLExplore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The density of a shifted standard Gaussian law** (the Cameron–Martin formula in finite
dimension): the law of `c + Z` has density `y ↦ exp (⟪y, c⟫ - ‖c‖² / 2)` with respect to the law of
the standard Gaussian vector `Z`. -/
lemma map_add_stdGaussian_eq_withDensity (c : E) :
    (stdGaussian E).map (fun z ↦ c + z) =
      (stdGaussian E).withDensity fun y ↦ ENNReal.ofReal (rexp (⟪y, c⟫ - ‖c‖ ^ 2 / 2)) := by
  set K := (2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have hK : 0 ≤ K := by positivity
  rw [stdGaussian_eq_withDensity_norm E]
  have h := MeasurableEquiv.map_withDensity (MeasurableEquiv.addLeft c) volume
    (fun x ↦ ENNReal.ofReal (K * rexp (-‖x‖ ^ 2 / 2)))
  rw [MeasurableEquiv.coe_addLeft, map_add_left_eq_self (volume : Measure E) c] at h
  have hsymm (y : E) : (MeasurableEquiv.addLeft c).symm y = y - c := by
    rw [MeasurableEquiv.symm_apply_eq]
    simp
  rw [h, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1 with y
  rw [hsymm, Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add,
    norm_sub_sq_real]
  congr 3
  ring


variable (E) in
/-- **The radius and the direction of a standard Gaussian vector are independent**, the radius
having the chi law with `d` degrees of freedom, `d` the dimension. -/
lemma map_norm_prod_normalize_stdGaussian :
    (stdGaussian E).map (fun z ↦ (‖z‖, NormedSpace.normalize z)) =
      (chiMeasure (Module.finrank ℝ E) 1).prod ((stdGaussian E).map NormedSpace.normalize) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h0 (z : E) : z = 0 := Subsingleton.elim z 0
    have hG : stdGaussian E = Measure.dirac 0 := by
      ext s hs
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by rwa [h0 y, ← h0 x]
        simp [this]
    have hd : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    rw [hG, hd, Nat.cast_zero, chiMeasure_zero one_pos,
      Measure.map_dirac' (f := fun z : E ↦ (‖z‖, NormedSpace.normalize z)) (by fun_prop),
      Measure.map_dirac' (f := NormedSpace.normalize) measurable_normalize,
      Measure.dirac_prod_dirac]
    simp
  have h0 : ∀ᵐ x ∂stdGaussian E, x ≠ 0 := measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
  have h := congrArg (Measure.map (Prod.map rexp id))
    (map_log_norm_prod_normalize_stdGaussian (E := E))
  rw [Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_prod_map _ _ (by fun_prop)
    measurable_id, Measure.map_id, Measure.map_map (by fun_prop) (by fun_prop)] at h
  have h1 : (stdGaussian E).map
      (Prod.map rexp id ∘ fun z ↦ (Real.log ‖z‖, NormedSpace.normalize z)) =
      (stdGaussian E).map (fun z ↦ (‖z‖, NormedSpace.normalize z)) := by
    refine Measure.map_congr ?_
    filter_upwards [h0] with z hz
    simp [Real.exp_log (norm_pos_iff.mpr hz)]
  have h2 : (stdGaussian E).map (rexp ∘ fun z ↦ Real.log ‖z‖) =
      (stdGaussian E).map (fun z ↦ ‖z‖) := by
    refine Measure.map_congr ?_
    filter_upwards [h0] with z hz
    simp [Real.exp_log (norm_pos_iff.mpr hz)]
  rw [h1, h2, stdGaussian_map_norm] at h
  exact h

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The law of the second coordinate under a measure with a density with respect to a product. -/
private lemma snd_withDensity_prod {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    (μ : Measure α) [SFinite μ] (ν : Measure β) [SFinite ν] {f : α × β → ℝ≥0∞}
    (hf : Measurable f) :
    ((μ.prod ν).withDensity f).snd = ν.withDensity fun b ↦ ∫⁻ a, f (a, b) ∂μ := by
  ext s hs
  rw [Measure.snd_apply hs, withDensity_apply _ (measurable_snd hs), withDensity_apply _ hs,
    ← lintegral_indicator (measurable_snd hs),
    lintegral_prod_symm _ (hf.indicator (measurable_snd hs)).aemeasurable,
    ← lintegral_indicator hs]
  congr 1 with b
  by_cases hb : b ∈ s
  · simp [Set.indicator_of_mem, hb]
  · simp [Set.indicator_of_notMem, hb]

/-- **The law of the direction of a shifted standard Gaussian vector.** The law of the direction
`(c + Z) / ‖c + Z‖` has density `m ↦ exp (-‖c‖² / 2) M (⟪m, c⟫)` with respect to the law of the
direction of `Z`, where `M` is the moment generating function of the chi law with `d` degrees of
freedom, `d` the dimension. -/
lemma map_normalize_map_add_stdGaussian (c : E) :
    ((stdGaussian E).map (fun z ↦ c + z)).map NormedSpace.normalize =
      ((stdGaussian E).map NormedSpace.normalize).withDensity fun m ↦ ENNReal.ofReal
        (rexp (-(‖c‖ ^ 2 / 2)) * mgf id (chiMeasure (Module.finrank ℝ E) 1) ⟪m, c⟫) := by
  set χ := chiMeasure (Module.finrank ℝ E) 1
  have := isProbabilityMeasure_chiMeasure (Nat.cast_nonneg (Module.finrank ℝ E)) one_pos
  set F : ℝ × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (rexp (p.1 * ⟪p.2, c⟫ - ‖c‖ ^ 2 / 2))
  have hF : Measurable F := by fun_prop
  have hΦ : Measurable fun z : E ↦ (‖z‖, NormedSpace.normalize z) := by fun_prop
  have hFΦ : (fun y ↦ ENNReal.ofReal (rexp (⟪y, c⟫ - ‖c‖ ^ 2 / 2))) =
      F ∘ fun z ↦ (‖z‖, NormedSpace.normalize z) := by
    ext y
    simp only [Function.comp_apply, F]
    congr 3
    conv_lhs => rw [← NormedSpace.norm_smul_normalize y]
    rw [real_inner_smul_left]
  have hmap : ((stdGaussian E).withDensity (F ∘ fun z ↦ (‖z‖, NormedSpace.normalize z))).map
      (fun z ↦ (‖z‖, NormedSpace.normalize z)) =
      ((stdGaussian E).map fun z ↦ (‖z‖, NormedSpace.normalize z)).withDensity F := by
    ext s hs
    rw [Measure.map_apply hΦ hs, withDensity_apply _ (hΦ hs), withDensity_apply _ hs,
      setLIntegral_map hs hF hΦ]
    rfl
  calc ((stdGaussian E).map (fun z ↦ c + z)).map NormedSpace.normalize
      = ((stdGaussian E).withDensity (F ∘ fun z ↦ (‖z‖, NormedSpace.normalize z))).map
          NormedSpace.normalize := by rw [map_add_stdGaussian_eq_withDensity, hFΦ]
  _ = (((stdGaussian E).withDensity (F ∘ fun z ↦ (‖z‖, NormedSpace.normalize z))).map
          fun z ↦ (‖z‖, NormedSpace.normalize z)).snd := by
        rw [Measure.snd, Measure.map_map measurable_snd hΦ]
        rfl
  _ = ((χ.prod ((stdGaussian E).map NormedSpace.normalize)).withDensity F).snd := by
        rw [hmap, map_norm_prod_normalize_stdGaussian]
  _ = ((stdGaussian E).map NormedSpace.normalize).withDensity fun m ↦ ∫⁻ r, F (r, m) ∂χ :=
        snd_withDensity_prod _ _ hF
  _ = _ := by
    congr 1 with m
    simp only [F]
    rw [← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun r ↦ (Real.exp_pos _).le), mgf,
      ← integral_const_mul]
    · congr 1
      refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
      simp only [id]
      rw [← Real.exp_add]
      ring_nf
    · simpa [sub_eq_add_neg, Real.exp_add, mul_comm] using
        (integrable_exp_mul_id_chiMeasure (Module.finrank ℝ E) 1 ⟪m, c⟫).mul_const
          (rexp (-(‖c‖ ^ 2 / 2)))

end LMLExplore
