/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.ForLMLExplore.EValues.ScaleFamily
public import LMLExplore.EValues.TTest
import LMLExplore.Probability.Distributions.Gaussian.Polar
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# The smallest relative entropy between mixtures of the t-test

For the t-test of `LMLExplore.EValues.TTest`, with a prior `W` on the effect size and a mean
direction `v`, let `D = KL(Q^M ‖ P^M)` be the relative entropy between the laws of the direction
`Y / ‖Y‖` under the alternative and under the null. Mixing the alternative over the scale with a
prior `W[σ]` on `(0, ∞)`, and the null with a prior `W'[σ]`, the relative entropy between the two
mixtures is at least `D`, by the data-processing inequality along the direction, whose law does
not depend on the scale. Under a logarithmic moment of `W`, the bound is sharp, and `D` is the
infimum over the pairs of priors on the scale [GdHK24, Theorem 2, (30)].

The upper bound reads the t-test in the log-polar coordinates `y ↦ (log ‖y‖, y / ‖y‖)`, where it
is the scale family of `LMLExplore.EValues.ScaleFamily`, and applies
`ProbabilityTheory.exists_klDiv_bind_scaleAlt_le`, with Laplace priors on the log-scale. Those
coordinates are private in `LMLExplore.EValues.TTest`; this file makes the reduction public.

The file also gives the density of the alternative with respect to the volume, a mixture of
Gaussian densities.

## Main definitions

* `ProbabilityTheory.logPolar`: the log-polar coordinates `y ↦ (log ‖y‖, y / ‖y‖)`.
* `ProbabilityTheory.expPolar`: their left inverse `(u, m) ↦ e^u m`.

## Main statements

* `ProbabilityTheory.map_logPolar_tTestNull`, `ProbabilityTheory.map_logPolar_tTestAlt`: in
  log-polar coordinates, the null and the alternative at scale `σ` are the null and the alternative
  of a scale family at log-scale `log σ`.
* `ProbabilityTheory.klDiv_map_logPolar`: the log-polar coordinates preserve the relative entropy.
* `ProbabilityTheory.klDiv_map_normalize_le_klDiv_bind_tTestAlt`: `D` is at most the relative
  entropy between any mixtures over the scale of the alternative and of the null.
* `ProbabilityTheory.exists_klDiv_bind_tTestAlt_le`: under a logarithmic moment of `W`, for every
  `ε > 0` some mixture over the scale has relative entropy at most `D + ε`.
* `ProbabilityTheory.iInf_klDiv_bind_tTestAlt`: `D` is the infimum of the relative entropy
  between the mixtures [GdHK24, Theorem 2, (30)].
* `ProbabilityTheory.tTestAlt_eq_withDensity`: at a nonzero scale `σ`, the alternative has
  density `y ↦ ∫ (2π σ²)^(-d/2) exp (-‖y / σ - δ v‖² / 2) dW(δ)` with respect to the volume, the
  density `p_{W,σ}` of [GdHK24, §4.3].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

public section

open MeasureTheory InformationTheory TauCeti
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Log-polar coordinates -/

section LogPolar

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The log-polar coordinates `y ↦ (log ‖y‖, y / ‖y‖)` of a real normed space. They send `0` to
`(0, 0)`. -/
noncomputable def logPolar (y : F) : ℝ × F := (Real.log ‖y‖, NormedSpace.normalize y)

/-- The left inverse `(u, m) ↦ e^u m` of the log-polar coordinates. -/
noncomputable def expPolar (x : ℝ × F) : F := Real.exp x.1 • x.2

lemma logPolar_def :
    (logPolar : F → ℝ × F) = fun y ↦ (Real.log ‖y‖, NormedSpace.normalize y) := (rfl)

lemma expPolar_def : (expPolar : ℝ × F → F) = fun x ↦ Real.exp x.1 • x.2 := (rfl)

@[simp]
lemma expPolar_logPolar (y : F) : expPolar (logPolar y) = y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [expPolar, logPolar]
  · rw [expPolar, logPolar, Real.exp_log (norm_pos_iff.mpr hy), NormedSpace.norm_smul_normalize]

@[simp]
lemma expPolar_comp_logPolar : (expPolar ∘ logPolar : F → F) = id :=
  funext expPolar_logPolar

lemma logPolar_injective : Function.Injective (logPolar : F → ℝ × F) :=
  Function.LeftInverse.injective expPolar_logPolar

lemma logPolar_smul {σ : ℝ} (hσ : 0 < σ) {y : F} (hy : y ≠ 0) :
    logPolar (σ • y) = ((logPolar y).1 + Real.log σ, (logPolar y).2) := by
  rw [logPolar, logPolar, norm_smul, Real.norm_of_nonneg hσ.le,
    Real.log_mul hσ.ne' (norm_ne_zero_iff.mpr hy), add_comm, NormedSpace.normalize_smul_of_pos hσ]

variable [MeasurableSpace F] [BorelSpace F]

@[fun_prop]
lemma measurable_logPolar : Measurable (logPolar : F → ℝ × F) := by
  unfold logPolar
  fun_prop

@[fun_prop]
lemma measurable_expPolar [SecondCountableTopology F] : Measurable (expPolar : ℝ × F → F) := by
  unfold expPolar
  fun_prop

/-- The second log-polar coordinate is the direction. -/
lemma snd_map_logPolar (μ : Measure F) :
    (μ.map logPolar).snd = μ.map NormedSpace.normalize := by
  rw [Measure.snd, Measure.map_map measurable_snd measurable_logPolar, logPolar_def,
    Function.comp_def]

/-- The log-polar coordinates preserve the relative entropy: they have a measurable left
inverse. -/
lemma klDiv_map_logPolar [SecondCountableTopology F] (μ ν : Measure F) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] : klDiv (μ.map logPolar) (ν.map logPolar) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν measurable_logPolar) ?_
  have h := klDiv_map_le (μ.map logPolar) (ν.map logPolar) measurable_expPolar
  rwa [Measure.map_map measurable_expPolar measurable_logPolar,
    Measure.map_map measurable_expPolar measurable_logPolar, expPolar_comp_logPolar,
    Measure.map_id, Measure.map_id] at h

end LogPolar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Mixtures over the scale -/

/-- The alternative of the t-test depends measurably on the scale. -/
@[fun_prop]
lemma measurable_tTestAlt (W : Measure ℝ) [SFinite W] (v : E) : Measurable (tTestAlt W v) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hF : Measurable fun q : ℝ × (ℝ × E) ↦ q.1 • (q.2.1 • v + q.2.2) := by fun_prop
  convert measurable_measure_prodMk_left (ν := W.prod (stdGaussian E)) (hF hs) using 1
  funext σ
  rw [tTestAlt_def, Measure.map_apply (by fun_prop) hs]
  rfl

variable (E) in
/-- The null of the t-test is the alternative with the effect size `0`, for any mean direction. -/
lemma tTestNull_eq_tTestAlt : tTestNull E = tTestAlt (Measure.dirac 0) (0 : E) :=
  funext fun σ ↦ (tTestAlt_dirac_zero 0 σ).symm

variable (E) in
/-- The null of the t-test depends measurably on the scale. -/
@[fun_prop]
lemma measurable_tTestNull : Measurable (tTestNull E) := by
  rw [tTestNull_eq_tTestAlt]
  exact measurable_tTestAlt _ _

instance (W : Measure ℝ) [IsProbabilityMeasure W] (v : E) (Wσ : Measure ℝ)
    [IsProbabilityMeasure Wσ] : IsProbabilityMeasure (Wσ.bind (tTestAlt W v)) :=
  ⟨by simp [Measure.bind_apply MeasurableSet.univ (measurable_tTestAlt W v).aemeasurable]⟩

instance (Wσ : Measure ℝ) [IsProbabilityMeasure Wσ] :
    IsProbabilityMeasure (Wσ.bind (tTestNull E)) := by
  rw [tTestNull_eq_tTestAlt]
  infer_instance

/-- The law of the direction under a mixture over the scale of the alternative is its law at
scale `1`. -/
lemma map_normalize_bind_tTestAlt (W : Measure ℝ) [IsProbabilityMeasure W] (v : E)
    {Wσ : Measure ℝ} [IsProbabilityMeasure Wσ] (hWσ : ∀ᵐ σ ∂Wσ, 0 < σ) :
    (Wσ.bind (tTestAlt W v)).map NormedSpace.normalize =
      (tTestAlt W v 1).map NormedSpace.normalize := by
  ext s hs
  rw [Measure.map_apply measurable_normalize hs,
    Measure.bind_apply (measurable_normalize hs) (measurable_tTestAlt W v).aemeasurable]
  have h_ae : ∀ᵐ σ ∂Wσ, tTestAlt W v σ (NormedSpace.normalize ⁻¹' s) =
      (tTestAlt W v 1).map NormedSpace.normalize s := by
    filter_upwards [hWσ] with σ hσ
    rw [← Measure.map_apply measurable_normalize hs, map_normalize_tTestAlt W v hσ]
  rw [lintegral_congr_ae h_ae, lintegral_const, measure_univ, mul_one]

/-- The law of the direction under a mixture over the scale of the null is the law of the direction
of a standard Gaussian vector. -/
lemma map_normalize_bind_tTestNull {Wσ : Measure ℝ} [IsProbabilityMeasure Wσ]
    (hWσ : ∀ᵐ σ ∂Wσ, 0 < σ) :
    (Wσ.bind (tTestNull E)).map NormedSpace.normalize =
      (stdGaussian E).map NormedSpace.normalize := by
  rw [tTestNull_eq_tTestAlt, map_normalize_bind_tTestAlt _ _ hWσ, tTestAlt_dirac_zero,
    tTestNull_one]

/-- **The relative entropy between mixtures over the scale is at least that of the directions.**
For all priors `W[σ]`, `W'[σ]` on `(0, ∞)`, the relative entropy from the `W[σ]`-mixture of the
alternative to the `W'[σ]`-mixture of the null is at least the relative entropy
`D = KL(Q^M ‖ P^M)` of the laws of the direction, by the data-processing inequality.
[GdHK24, Theorem 2, (30)] -/
lemma klDiv_map_normalize_le_klDiv_bind_tTestAlt (W : Measure ℝ) [IsProbabilityMeasure W]
    (v : E) {Wσ Wσ' : Measure ℝ} [IsProbabilityMeasure Wσ] [IsProbabilityMeasure Wσ']
    (hWσ : ∀ᵐ σ ∂Wσ, 0 < σ) (hWσ' : ∀ᵐ σ ∂Wσ', 0 < σ) :
    klDiv ((tTestAlt W v 1).map NormedSpace.normalize)
        ((stdGaussian E).map NormedSpace.normalize) ≤
      klDiv (Wσ.bind (tTestAlt W v)) (Wσ'.bind (tTestNull E)) := by
  rw [← map_normalize_bind_tTestAlt W v hWσ, ← map_normalize_bind_tTestNull hWσ']
  exact klDiv_map_le _ _ measurable_normalize

/-! ### The reduction to a scale family in log-polar coordinates -/

/-- The log-radius of a standard Gaussian vector has a first moment. -/
lemma integrable_id_map_log_norm_stdGaussian :
    Integrable id ((stdGaussian E).map fun z ↦ Real.log ‖z‖) :=
  (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).mpr
    LMLExplore.integrable_log_norm_stdGaussian

/-- Under a logarithmic moment of `W`, the log-radius, the first log-polar coordinate, has a first
moment under the alternative at scale `1`. -/
lemma integrable_fst_map_logPolar_tTestAlt (W : Measure ℝ) [IsProbabilityMeasure W] (v : E)
    (hW : Integrable (fun δ ↦ Real.log (1 + |δ|)) W) :
    Integrable Prod.fst ((tTestAlt W v 1).map logPolar) :=
  (integrable_map_measure measurable_fst.aestronglyMeasurable
    measurable_logPolar.aemeasurable).mpr (integrable_log_norm_tTestAlt W v hW)

variable [Nontrivial E]

/-- In log-polar coordinates, the null at scale `σ` is `scaleNull ν π₀ (log σ)`, with `ν` the law
of `log ‖Z‖` and `π₀` the law of the direction of a standard Gaussian vector `Z`. -/
lemma map_logPolar_tTestNull {σ : ℝ} (hσ : 0 < σ) :
    (tTestNull E σ).map logPolar = scaleNull ((stdGaussian E).map fun z ↦ Real.log ‖z‖)
      ((stdGaussian E).map NormedSpace.normalize) (Real.log σ) := by
  have h_ae : (logPolar ∘ (σ • ·)) =ᵐ[stdGaussian E]
      (fun x : ℝ × E ↦ (x.1 + Real.log σ, x.2)) ∘ logPolar := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (0 : E))] with z hz
    exact logPolar_smul hσ hz
  have h_map : (fun x : ℝ × E ↦ (x.1 + Real.log σ, x.2)) = Prod.map (· + Real.log σ) id := by
    ext x <;> simp
  rw [tTestNull_def, Measure.map_map measurable_logPolar (measurable_const_smul σ),
    Measure.map_congr h_ae, ← Measure.map_map (by fun_prop) measurable_logPolar, logPolar_def,
    LMLExplore.map_log_norm_prod_normalize_stdGaussian, scaleNull_def,
    ← Measure.map_id (μ := (stdGaussian E).map NormedSpace.normalize),
    Measure.map_prod_map _ _ (measurable_add_const _) measurable_id, Measure.map_id, h_map]

/-- In log-polar coordinates, the alternative at scale `σ` is `scaleAlt Q (log σ)`, with `Q` the
image of the alternative at scale `1`. -/
lemma map_logPolar_tTestAlt (W : Measure ℝ) (v : E) {σ : ℝ} (hσ : 0 < σ) :
    (tTestAlt W v σ).map logPolar = scaleAlt ((tTestAlt W v 1).map logPolar) (Real.log σ) := by
  have h_ae : (logPolar ∘ (σ • ·)) =ᵐ[tTestAlt W v 1]
      (fun x : ℝ × E ↦ (x.1 + Real.log σ, x.2)) ∘ logPolar := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (tTestAlt_singleton W v one_ne_zero 0)]
      with y hy
    exact logPolar_smul hσ hy
  rw [tTestAlt_eq_map, Measure.map_map measurable_logPolar (measurable_const_smul σ),
    Measure.map_congr h_ae, ← Measure.map_map (by fun_prop) measurable_logPolar, scaleAlt_def]

/-- In log-polar coordinates, the mixture of the null over the scale `e^t`, `t ∼ ρ`, is the
`ρ`-mixture of the nulls of the scale family. -/
lemma map_logPolar_bind_tTestNull (ρ : Measure ℝ) :
    ((ρ.map Real.exp).bind (tTestNull E)).map logPolar =
      ρ.bind (scaleNull ((stdGaussian E).map fun z ↦ Real.log ‖z‖)
        ((stdGaussian E).map NormedSpace.normalize)) := by
  rw [Measure.bind_map Real.measurable_exp.aemeasurable (measurable_tTestNull E).aemeasurable,
    Measure.map_bind (f := fun t ↦ tTestNull E (Real.exp t)) (by fun_prop) (by fun_prop)]
  congr 1
  funext t
  rw [map_logPolar_tTestNull (Real.exp_pos t), Real.log_exp]

/-- In log-polar coordinates, the mixture of the alternative over the scale `e^t`, `t ∼ ρ`, is the
`ρ`-mixture of the alternatives of the scale family. -/
lemma map_logPolar_bind_tTestAlt (W : Measure ℝ) [SFinite W] (v : E) (ρ : Measure ℝ) :
    ((ρ.map Real.exp).bind (tTestAlt W v)).map logPolar =
      ρ.bind (scaleAlt ((tTestAlt W v 1).map logPolar)) := by
  rw [Measure.bind_map Real.measurable_exp.aemeasurable (measurable_tTestAlt W v).aemeasurable,
    Measure.map_bind (f := fun t ↦ tTestAlt W v (Real.exp t)) (by fun_prop) (by fun_prop)]
  congr 1
  funext t
  rw [map_logPolar_tTestAlt W v (Real.exp_pos t), Real.log_exp]

omit [Nontrivial E]

/-! ### The smallest relative entropy between the mixtures -/

/-- **Mixtures over the scale with relative entropy close to that of the directions.** Let `W` be
a prior on the effect size with a logarithmic moment. For every `ε > 0` there is a prior `W[σ]` on
`(0, ∞)`, the image of a Laplace law of small rate by the exponential, such that the relative
entropy from the `W[σ]`-mixture of the alternative to the `W[σ]`-mixture of the null is at most
`D + ε`, where `D = KL(Q^M ‖ P^M)` is the relative entropy of the laws of the direction.
[GdHK24, Theorem 2, (30)] -/
lemma exists_klDiv_bind_tTestAlt_le (W : Measure ℝ) [IsProbabilityMeasure W] (v : E)
    (hW : Integrable (fun δ ↦ Real.log (1 + |δ|)) W) {ε : ℝ} (hε : 0 < ε) :
    ∃ Wσ : Measure ℝ, IsProbabilityMeasure Wσ ∧ (∀ᵐ σ ∂Wσ, 0 < σ) ∧
      klDiv (Wσ.bind (tTestAlt W v)) (Wσ.bind (tTestNull E)) ≤
        klDiv ((tTestAlt W v 1).map NormedSpace.normalize)
          ((stdGaussian E).map NormedSpace.normalize) + ENNReal.ofReal ε := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- in dimension zero, the mean direction is `0` and the alternative is the null
    refine ⟨Measure.dirac 1, inferInstance, (ae_dirac_iff measurableSet_Ioi).mpr one_pos, ?_⟩
    rw [Measure.dirac_bind (measurable_tTestAlt W v), Measure.dirac_bind (measurable_tTestNull E),
      Subsingleton.elim v 0, tTestAlt_zero_right, klDiv_self]
    exact zero_le
  obtain ⟨ρ, hρ, h⟩ := exists_klDiv_bind_scaleAlt_le _
    ((stdGaussian E).map NormedSpace.normalize) _ (integrable_id_map_log_norm_stdGaussian (E := E))
    (integrable_fst_map_logPolar_tTestAlt W v hW) hε
  refine ⟨ρ.map Real.exp, inferInstance,
    (ae_map_iff Real.measurable_exp.aemeasurable measurableSet_Ioi).mpr
      (ae_of_all _ Real.exp_pos), ?_⟩
  rw [snd_map_logPolar] at h
  rwa [← klDiv_map_logPolar, map_logPolar_bind_tTestAlt, map_logPolar_bind_tTestNull]

/-- **The smallest relative entropy between mixtures of the t-test** [GdHK24, Theorem 2, (30)].
Let `W` be a prior on the effect size with a logarithmic moment. The infimum, over the pairs of
priors `W[σ]`, `W'[σ]` on `(0, ∞)`, of the relative entropy from the `W[σ]`-mixture of the
alternative to the `W'[σ]`-mixture of the null is the relative entropy `D = KL(Q^M ‖ P^M)` of the
laws of the direction. -/
lemma iInf_klDiv_bind_tTestAlt (W : Measure ℝ) [IsProbabilityMeasure W] (v : E)
    (hW : Integrable (fun δ ↦ Real.log (1 + |δ|)) W) :
    ⨅ Wσ ∈ {Wσ : Measure ℝ | IsProbabilityMeasure Wσ ∧ ∀ᵐ σ ∂Wσ, 0 < σ},
      ⨅ Wσ' ∈ {Wσ : Measure ℝ | IsProbabilityMeasure Wσ ∧ ∀ᵐ σ ∂Wσ, 0 < σ},
        klDiv (Wσ.bind (tTestAlt W v)) (Wσ'.bind (tTestNull E)) =
      klDiv ((tTestAlt W v 1).map NormedSpace.normalize)
        ((stdGaussian E).map NormedSpace.normalize) := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    (le_iInf₂ fun Wσ ⟨_, hWσ⟩ ↦ le_iInf₂ fun Wσ' ⟨_, hWσ'⟩ ↦
      klDiv_map_normalize_le_klDiv_bind_tTestAlt W v hWσ hWσ')
  obtain ⟨Wσ, hWσ, hpos, h⟩ := exists_klDiv_bind_tTestAlt_le W v hW (NNReal.coe_pos.mpr hε)
  refine (iInf₂_le Wσ ⟨hWσ, hpos⟩).trans ((iInf₂_le Wσ ⟨hWσ, hpos⟩).trans (h.trans_eq ?_))
  rw [ENNReal.ofReal_coe_nnreal]

/-! ### The density of the alternative -/

/-- The law of `σ (c + Z)`, for a standard Gaussian vector `Z` and `σ ≠ 0`, is the Gaussian law
`N(σ c, σ² I)`, of density `(2π σ²)^(-d/2) exp (-‖y / σ - c‖² / 2)` with respect to the volume. -/
lemma map_smul_add_stdGaussian_eq_withDensity {σ : ℝ} (hσ : σ ≠ 0) (c : E) :
    (stdGaussian E).map (fun z ↦ σ • (c + z)) =
      volume.withDensity fun y ↦ ENNReal.ofReal
        ((2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖σ⁻¹ • y - c‖ ^ 2 / 2)) := by
  have h : (fun z : E ↦ σ • (c + z)) =
      (fun y ↦ σ • c + ContinuousLinearEquiv.refl ℝ E y) ∘ (σ • ·) := by
    ext z
    simp [smul_add]
  rw [h, ← Measure.map_map (by fun_prop) (by fun_prop),
    Probability.map_smul_stdGaussian_eq_withDensity_norm E hσ, Measure.map_affine_withDensity]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  have hy : σ⁻¹ • y - c = σ⁻¹ • (y - σ • c) := by
    rw [smul_sub, inv_smul_smul₀ hσ]
  have hA : ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.id :=
    LinearMap.ext fun _ ↦ rfl
  dsimp only
  rw [hA, LinearMap.det_id, inv_one, abs_one, ENNReal.ofReal_one, one_mul,
    ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl', id_eq, hy, norm_smul,
    mul_pow, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs]
  congr 3
  field_simp

/-- **The density of the alternative of the t-test.** At a scale `σ ≠ 0`, the alternative with
prior `W` on the effect size has density `y ↦ ∫ (2π σ²)^(-d/2) exp (-‖y / σ - δ v‖² / 2) dW(δ)`
with respect to the volume, the mixture of the densities of the Gaussian laws `N(σ δ v, σ² I)`. -/
lemma tTestAlt_eq_withDensity (W : Measure ℝ) [SFinite W] (v : E) {σ : ℝ} (hσ : σ ≠ 0) :
    tTestAlt W v σ = volume.withDensity fun y ↦ ∫⁻ δ, ENNReal.ofReal
      ((2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖σ⁻¹ • y - δ • v‖ ^ 2 / 2)) ∂W := by
  ext s hs
  have hF : Measurable fun p : ℝ × E ↦ σ • (p.1 • v + p.2) := by fun_prop
  rw [tTestAlt_def, Measure.map_apply hF hs, Measure.prod_apply (hF hs), withDensity_apply _ hs]
  have h (δ : ℝ) : stdGaussian E (Prod.mk δ ⁻¹' ((fun p : ℝ × E ↦ σ • (p.1 • v + p.2)) ⁻¹' s)) =
      ∫⁻ y in s, ENNReal.ofReal ((2 * Real.pi * σ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖σ⁻¹ • y - δ • v‖ ^ 2 / 2)) := by
    rw [← withDensity_apply _ hs, ← map_smul_add_stdGaussian_eq_withDensity hσ,
      Measure.map_apply (by fun_prop) hs]
    rfl
  simp_rw [h]
  exact lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))

end ProbabilityTheory
