/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs
import Grunwald2024Safe.ForLMLExplore.EValues.TTest
import Grunwald2024Safe.ForLMLExplore.MeasureTheory.Constructions.HaarToSphere
import LMLExplore.Probability.Distributions.Gaussian.Polar
import TauCeti.Analysis.Normed.Module.Normalize.Measurable

/-!
# Equation (29): the Bayes factor of the t-test with the right Haar prior

The Bayesian t-test of Jeffreys mixes the alternative and the null over the scale `σ` with the
improper right Haar prior `dσ / σ`. Although the prior is improper, the resulting Bayes factor is
the likelihood ratio of the scale-free coarsening `V` of the data (28), hence an e-variable (29).
Here the coarsening is the direction `Y / ‖Y‖` of the data, which carries the same information as
the `V = Y / |Y_1|` of the paper.

## Main statements

* `Grunwald2024Safe.tTestAlt_eq_withDensity_tTestDensity`: `tTestDensity W v σ` is the density of
  the alternative at the scale `σ ≠ 0`.
* `Grunwald2024Safe.equation_29`: [GdHK24, (28), (29)].

## Implementation notes

Appendix B.3 of [GdHK24] computes in the coordinates `(Y_1, V)`. Here, the substitution
`r = ‖y‖ / σ` turns both integrals over the scale into `‖y‖^(-d)` times the radial integrals
`∫_0^∞ r^(d-1) p_{·,1}(r y / ‖y‖) dr` (`LMLExplore.lintegral_Ioi_rpow_neg_mul_inv_smul_div`), which
are the densities of the laws of the direction with respect to the measure on the unit sphere of
Mathlib's polar decomposition of the volume (`LMLExplore.map_normalize_withDensity`). The density of
the direction under the null is constant on the sphere, which makes it positive and finite.

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace Grunwald2024Safe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `tTestDensity W v σ` is the density of the alternative `tTestAlt W v σ` of the t-test with
respect to the volume, at every scale `σ ≠ 0`. -/
lemma tTestAlt_eq_withDensity_tTestDensity (W : Measure ℝ) [SFinite W] (v : E) {σ : ℝ}
    (hσ : σ ≠ 0) :
    tTestAlt W v σ = volume.withDensity (tTestDensity W v σ) := by
  rw [ProbabilityTheory.tTestAlt_eq_withDensity W v hσ]
  congr with y

/-- The density of the alternative of the t-test is measurable. -/
lemma measurable_tTestDensity (W : Measure ℝ) [SFinite W] (v : E) (σ : ℝ) :
    Measurable (tTestDensity W v σ) :=
  Measurable.lintegral_prod_right' (f := fun p : E × ℝ ↦ ENNReal.ofReal
    ((((2 : ℕ) : ℝ) * π * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / ((2 : ℕ) : ℝ)) *
      exp (-‖σ⁻¹ • p.1 - p.2 • v‖ ^ 2 / ((2 : ℕ) : ℝ)))) (by fun_prop)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The density of the alternative of the t-test at the scale `σ > 0` is that at the scale `1`,
rescaled: `p_{W,σ}(y) = σ^(-d) p_{W,1}(y / σ)`. -/
lemma tTestDensity_eq_rpow_mul (W : Measure ℝ) (v : E) {σ : ℝ} (hσ : 0 < σ) (y : E) :
    tTestDensity W v σ y =
      ENNReal.ofReal (σ ^ (-(Module.finrank ℝ E : ℝ))) * tTestDensity W v 1 (σ⁻¹ • y) := by
  simp only [tTestDensity, one_pow, mul_one, inv_one, one_smul]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun δ ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  congr 2
  rw [Real.mul_rpow (by positivity) (sq_nonneg σ), mul_comm]
  congr 1
  rw [← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ.le]
  congr 1
  push_cast
  ring

variable [Nontrivial E]

/-- **The right Haar Bayes factor of the t-test is a likelihood ratio of the direction**
[GdHK24, (28), (29)]. For a prior `W` on the effect size and a mean direction `v`, the density
`p_{W,σ}` of the alternative `tTestAlt W v σ` with respect to the volume is `tTestDensity W v σ`,
and the Bayes factor of the alternative against the null `p_{0,σ}`, both mixed over the scale with
the right Haar prior `dσ / σ`, is for almost every `y` the likelihood ratio
`p'_W(V) / p'_0(V)` of the laws of the direction `V = y / ‖y‖` under the alternative and under the
null, which do not depend on the scale.

The data space is any nontrivial finite-dimensional inner product space; the t-test of the paper is
`E = ℝⁿ` with `v = (1, …, 1)`, and its coarsening `Y / |Y_1|` is a function of the direction and
determines it. -/
theorem equation_29 (W : Measure ℝ) [IsProbabilityMeasure W] (v : E) :
    (∀ σ > 0, tTestAlt W v σ = volume.withDensity (tTestDensity W v σ)) ∧
    ∀ᵐ y ∂(volume : Measure E),
      (∫⁻ σ in Ioi 0, tTestDensity W v σ y / ENNReal.ofReal σ) /
          (∫⁻ σ in Ioi 0, tTestDensity (Measure.dirac 0) v σ y / ENNReal.ofReal σ) =
        ((tTestAlt W v 1).map NormedSpace.normalize).rnDeriv
          ((stdGaussian E).map NormedSpace.normalize) (NormedSpace.normalize y) := by
  refine ⟨fun σ hσ ↦ tTestAlt_eq_withDensity_tTestDensity W v hσ.ne', ?_⟩
  -- the radial integrals, densities of the laws of the direction
  set G : Measure ℝ → E → ℝ≥0∞ := fun W' x ↦ ∫⁻ r in Ioi (0 : ℝ),
    ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * tTestDensity W' v 1 (r • x)
  set ν : Measure E := (volume : Measure E).toSphere.map (↑) with hν
  have hG_meas (W' : Measure ℝ) [SFinite W'] : Measurable (G W') :=
    LMLExplore.measurable_lintegral_Ioi_pow_mul_smul (measurable_tTestDensity W' v 1)
  -- the integrals over the scale
  have hint (W' : Measure ℝ) {y : E} (hy : y ≠ 0) :
      ∫⁻ σ in Ioi 0, tTestDensity W' v σ y / ENNReal.ofReal σ =
        ENNReal.ofReal (‖y‖ ^ (-(Module.finrank ℝ E : ℝ))) * G W' (NormedSpace.normalize y) := by
    rw [← LMLExplore.lintegral_Ioi_rpow_neg_mul_inv_smul_div hy]
    exact setLIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ by
      rw [tTestDensity_eq_rpow_mul W' v hσ]
  -- the laws of the direction
  have hdir (W' : Measure ℝ) [SFinite W'] :
      (tTestAlt W' v 1).map NormedSpace.normalize = ν.withDensity (G W') := by
    rw [tTestAlt_eq_withDensity_tTestDensity W' v one_ne_zero,
      LMLExplore.map_normalize_withDensity (measurable_tTestDensity W' v 1)]
  have hdir0 : (stdGaussian E).map NormedSpace.normalize =
      ν.withDensity (G (Measure.dirac 0)) := by
    rw [← hdir, tTestAlt_dirac_zero, tTestNull_one]
  -- the density of the direction under the null is constant on the sphere
  set M : ℝ≥0∞ := ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
    ENNReal.ofReal ((2 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-r ^ 2 / 2))
  have hsphere : ∀ᵐ x ∂ν, ‖x‖ = 1 := by
    rw [hν, ae_map_iff measurable_subtypeVal.aemeasurable
      (measurableSet_eq_fun measurable_norm measurable_const)]
    exact ae_of_all _ fun u ↦ norm_eq_of_mem_sphere u
  have hG0 : ∀ᵐ x ∂ν, G (Measure.dirac 0) x = M := hsphere.mono fun x hx ↦
    setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
      simp [tTestDensity, norm_smul, hx, abs_of_pos hr]
  have hM : M * ν univ = 1 := by
    have h := congrArg (fun μ : Measure E ↦ μ univ) hdir0
    simp only [measure_univ] at h
    rw [h, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_congr_ae hG0,
      lintegral_const]
  have hM0 : M ≠ 0 := left_ne_zero_of_mul_eq_one hM
  have hMtop : M ≠ ∞ := fun h ↦ by
    rw [h, ENNReal.top_mul (right_ne_zero_of_mul_eq_one hM)] at hM
    exact ENNReal.top_ne_one hM
  -- the likelihood ratio of the direction
  have : IsProbabilityMeasure (ν.withDensity (G W)) := by
    rw [← hdir]
    infer_instance
  have hrn : ∀ᵐ x ∂ν, ((tTestAlt W v 1).map NormedSpace.normalize).rnDeriv
      ((stdGaussian E).map NormedSpace.normalize) x = G W x / G (Measure.dirac 0) x := by
    rw [hdir, hdir0]
    filter_upwards [Measure.rnDeriv_withDensity_right (ν.withDensity (G W)) ν
      (hG_meas _).aemeasurable (hG0.mono fun x hx ↦ hx ▸ hM0) (hG0.mono fun x hx ↦ hx ▸ hMtop),
      Measure.rnDeriv_withDensity ν (hG_meas W)] with x h1 h2
    rw [h1, h2, div_eq_mul_inv, mul_comm]
  -- from the sphere to the data
  have hrn' : ∀ᵐ y ∂(volume : Measure E), ((tTestAlt W v 1).map NormedSpace.normalize).rnDeriv
      ((stdGaussian E).map NormedSpace.normalize) (NormedSpace.normalize y) =
        G W (NormedSpace.normalize y) / G (Measure.dirac 0) (NormedSpace.normalize y) := by
    have h := (withDensity_absolutelyContinuous ν (G (Measure.dirac 0))).ae_le hrn
    rw [← hdir0] at h
    exact (LMLExplore.volume_absolutelyContinuous_stdGaussian E).ae_le
      (ae_of_ae_map TauCeti.measurable_normalize.aemeasurable h)
  have h0 : ∀ᵐ y ∂(volume : Measure E), y ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.mp (measure_singleton 0)
  filter_upwards [hrn', h0] with y hy hy0
  rw [hint W hy0, hint (Measure.dirac 0) hy0,
    ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top,
    hy]

end Grunwald2024Safe
