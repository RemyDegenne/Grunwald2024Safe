/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.ForLMLExplore.Probability.MonotoneLikelihoodRatio
public import LMLExplore.EValues.TTest
public import TauCeti.Probability.Distributions.Chi.Basic
import Grunwald2024Safe.ForLMLExplore.EValues.Numeraire.MonotoneLikelihoodRatio
import Grunwald2024Safe.ForLMLExplore.EValues.ScaleFamily
import Grunwald2024Safe.ForLMLExplore.EValues.TTest
import Grunwald2024Safe.ForLMLExplore.Probability.Distributions.Chi
import Grunwald2024Safe.ForLMLExplore.Probability.Distributions.Gaussian.Polar
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.Probability.Distributions.Chi.Moments

/-!
# The safe t-test with minimum effect sizes

For the t-test of `LMLExplore.EValues.TTest`, with mean direction `v` and the effect sizes
`δm < δp`, [GdHK24, §4.3] tests the null `{P_{δ,σ} : δ ≤ δm, σ > 0}` against the alternative
`{P_{δ,σ} : δ ≥ δp, σ > 0}`, where `P_{δ,σ} = tTestAlt (dirac δ) v σ` is the law of `σ (δ v + Z)`
for a standard Gaussian vector `Z`. The scale is removed by the direction `V = Y / ‖Y‖`, whose law
`P_δ^[V]` does not depend on `σ`, and the e-variable is the likelihood ratio
`p'_{δp}(V) / p'_{δm}(V)` of the laws of the direction at the two boundary effect sizes. This file
proves that it is an e-variable for the null and that it is GROW for the alternative among all the
e-variables, with the value `D(P_{δp}^[V] ‖ P_{δm}^[V])`.

## Main definitions

* `ProbabilityTheory.tTestDirectionDensity v δ`: the density `m ↦ exp (-δ² ‖v‖² / 2) M (δ ⟪m, v⟫)`
  of the law of the direction at the effect size `δ` with respect to its law at `δ = 0`, with `M`
  the moment generating function of the chi law.

## Main statements

* `ProbabilityTheory.map_normalize_tTestAlt_dirac`: the law of the direction under
  `tTestAlt (dirac δ) v σ` has density `tTestDirectionDensity v δ`.
* `ProbabilityTheory.hasMonotoneLikelihoodRatio_tTestDirectionDensity`: these densities have a
  monotone likelihood ratio in `⟪m, v⟫` (W. Kruskal, 1954, for the noncentral t-distributions).
* `ProbabilityTheory.isEVar_rnDeriv_map_normalize_tTestAlt_dirac`: the likelihood ratio of the
  directions is an e-variable for the null.
* `ProbabilityTheory.iInf_eintegral_log_rnDeriv_map_normalize_tTestAlt_dirac`: its worst-case
  expected logarithm over the alternative is `D(P_{δp}^[V] ‖ P_{δm}^[V])`.
* `ProbabilityTheory.iInf_eintegral_log_tTestAlt_dirac_le`: no e-variable for the null has a larger
  worst-case expected logarithm.
* `ProbabilityTheory.isGreatest_iInf_eintegral_log_tTestAlt_dirac`: the GROW statement.

## Implementation notes

The e-variable property and the value follow from the monotone likelihood ratio by stochastic
dominance (`ProbabilityTheory.HasMonotoneLikelihoodRatio.isEVar_div`,
`ProbabilityTheory.HasMonotoneLikelihoodRatio.iInf_eintegral_log_div`). The upper bound is the GROW
bound of a scale family whose null is the scale family of the law of the log-polar coordinates
under `P_{δm,1}`; its log-radius depends on the direction when `δm ≠ 0`, so the bound needs
`ProbabilityTheory.iInf_eintegral_log_scaleAlt_le_of_isEVar_scaleAlt` rather than LMLExplore's
`ProbabilityTheory.iInf_eintegral_log_scaleAlt_le`. Its moment condition holds because the
likelihood ratio of the laws of the direction at `δp` and `δm` is bounded.

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
* W. Kruskal, *The monotonicity of the ratio of two noncentral t density functions*, Ann. Math.
  Statist. 25 (1954), 162–165.
-/

public section

open MeasureTheory InformationTheory TauCeti TauCeti.Probability Real Set
open scoped ENNReal RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The density of the law of the direction of `δ v + Z`, for a standard Gaussian vector `Z`, with
respect to the law of the direction of `Z`: `m ↦ exp (-δ² ‖v‖² / 2) M (δ ⟪m, v⟫)`, where `M` is the
moment generating function of the chi law with `d` degrees of freedom, `d` the dimension
(`ProbabilityTheory.map_normalize_tTestAlt_dirac`). These are the laws of the direction under the
alternatives `tTestAlt (dirac δ) v σ` of the t-test, at every scale. -/
noncomputable def tTestDirectionDensity (v : E) (δ : ℝ) (m : E) : ℝ≥0∞ :=
  ENNReal.ofReal (rexp (-(δ ^ 2 * ‖v‖ ^ 2 / 2)) *
    mgf id (chiMeasure (Module.finrank ℝ E) 1) (δ * ⟪m, v⟫))

/-- The defining formula of `ProbabilityTheory.tTestDirectionDensity`. -/
lemma tTestDirectionDensity_def (v : E) (δ : ℝ) (m : E) :
    tTestDirectionDensity v δ m = ENNReal.ofReal (rexp (-(δ ^ 2 * ‖v‖ ^ 2 / 2)) *
      mgf id (chiMeasure (Module.finrank ℝ E) 1) (δ * ⟪m, v⟫)) := (rfl)

variable [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- The density of the law of the direction is measurable. -/
lemma measurable_tTestDirectionDensity (v : E) (δ : ℝ) :
    Measurable (tTestDirectionDensity v δ) := by
  have hc := continuous_mgf (X := id) (μ := chiMeasure (Module.finrank ℝ E) 1)
    (integrable_exp_mul_id_chiMeasure _ 1)
  unfold tTestDirectionDensity
  refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
  exact hc.measurable.comp (by fun_prop)

/-- The density of the law of the direction is positive. -/
lemma tTestDirectionDensity_pos (v : E) (δ : ℝ) (m : E) :
    0 < tTestDirectionDensity v δ m :=
  ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _)
    (mgf_chiMeasure_pos (Nat.cast_nonneg _) _))

/-- The density of the law of the direction does not vanish. -/
lemma tTestDirectionDensity_ne_zero (v : E) (δ : ℝ) (m : E) : tTestDirectionDensity v δ m ≠ 0 :=
  (tTestDirectionDensity_pos v δ m).ne'

/-- The density of the law of the direction is finite. -/
lemma tTestDirectionDensity_ne_top (v : E) (δ : ℝ) (m : E) : tTestDirectionDensity v δ m ≠ ∞ :=
  ENNReal.ofReal_ne_top

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The alternative with the effect size `δ` at scale `1` is the law of `δ v + Z`. -/
lemma tTestAlt_dirac_one (δ : ℝ) (v : E) :
    tTestAlt (Measure.dirac δ) v 1 = (stdGaussian E).map fun z ↦ δ • v + z := by
  rw [tTestAlt_def, Measure.dirac_prod, Measure.map_map (by fun_prop) measurable_prodMk_left]
  congr 1
  ext z
  simp

/-- **The law of the direction under the t-test alternative with effect size `δ`**, at any scale
`σ > 0`, has the density `ProbabilityTheory.tTestDirectionDensity v δ` with respect to the law of
the direction of a standard Gaussian vector. -/
lemma map_normalize_tTestAlt_dirac (v : E) (δ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    (tTestAlt (Measure.dirac δ) v σ).map NormedSpace.normalize =
      ((stdGaussian E).map NormedSpace.normalize).withDensity (tTestDirectionDensity v δ) := by
  rw [map_normalize_tTestAlt _ v hσ, tTestAlt_dirac_one,
    LMLExplore.map_normalize_map_add_stdGaussian]
  congr 1 with m
  rw [tTestDirectionDensity, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right]

/-- The law of the direction with density `ProbabilityTheory.tTestDirectionDensity v δ` is a
probability measure. -/
instance (v : E) (δ : ℝ) : IsProbabilityMeasure
    (((stdGaussian E).map NormedSpace.normalize).withDensity (tTestDirectionDensity v δ)) := by
  rw [← map_normalize_tTestAlt_dirac v δ one_pos]
  exact (Measure.isProbabilityMeasure_map_iff measurable_normalize.aemeasurable).mpr inferInstance

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The laws of the direction have a monotone likelihood ratio** in `⟪m, v⟫`: they are the laws
of the noncentral t-statistic, and this is the theorem of W. Kruskal (1954), through the total
positivity of the moment generating function of the chi law
(`TauCeti.Probability.mgf_chiMeasure_mul_mul_le`). -/
lemma hasMonotoneLikelihoodRatio_tTestDirectionDensity (v : E) :
    HasMonotoneLikelihoodRatio (tTestDirectionDensity v) fun m ↦ ⟪m, v⟫ := by
  intro δ δ' hδ m m' hm
  simp only [tTestDirectionDensity]
  have hM := mgf_chiMeasure_mul_mul_le (Nat.cast_nonneg (Module.finrank ℝ E)) hδ.le hm
  have h0 (t : ℝ) := mgf_chiMeasure_pos (k := Module.finrank ℝ E) (Nat.cast_nonneg _) t
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (h0 _).le),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (h0 _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc rexp (-(δ' ^ 2 * ‖v‖ ^ 2 / 2)) * mgf id (chiMeasure (Module.finrank ℝ E) 1) (δ' * ⟪m, v⟫) *
        (rexp (-(δ ^ 2 * ‖v‖ ^ 2 / 2)) * mgf id (chiMeasure (Module.finrank ℝ E) 1) (δ * ⟪m', v⟫))
      = (rexp (-(δ' ^ 2 * ‖v‖ ^ 2 / 2)) * rexp (-(δ ^ 2 * ‖v‖ ^ 2 / 2))) *
        (mgf id (chiMeasure (Module.finrank ℝ E) 1) (δ' * ⟪m, v⟫) *
          mgf id (chiMeasure (Module.finrank ℝ E) 1) (δ * ⟪m', v⟫)) := by ring
  _ ≤ (rexp (-(δ' ^ 2 * ‖v‖ ^ 2 / 2)) * rexp (-(δ ^ 2 * ‖v‖ ^ 2 / 2))) *
        (mgf id (chiMeasure (Module.finrank ℝ E) 1) (δ' * ⟪m', v⟫) *
          mgf id (chiMeasure (Module.finrank ℝ E) 1) (δ * ⟪m, v⟫)) := by gcongr
  _ = _ := by ring

/-- The direction of a vector has norm at most `1`. -/
lemma ae_norm_le_one_map_normalize_stdGaussian :
    ∀ᵐ m ∂(stdGaussian E).map NormedSpace.normalize, ‖m‖ ≤ 1 := by
  rw [ae_map_iff measurable_normalize.aemeasurable (measurableSet_le (by fun_prop) (by fun_prop))]
  refine ae_of_all _ fun z ↦ ?_
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · exact (NormedSpace.norm_normalize_eq_one_iff.mpr hz).le

/-- The likelihood ratio of the laws of the direction at two effect sizes is bounded: the density
is between two positive constants on the unit ball. -/
lemma exists_map_normalize_tTestAlt_dirac_le_smul (v : E) (δ₀ δ₁ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ (tTestAlt (Measure.dirac δ₁) v 1).map NormedSpace.normalize ≤
      C • (tTestAlt (Measure.dirac δ₀) v 1).map NormedSpace.normalize := by
  set M := mgf id (chiMeasure (Module.finrank ℝ E) 1)
  have hM := monotone_mgf_chiMeasure (Module.finrank ℝ E) 1
  have h0 (t : ℝ) : 0 < M t := mgf_chiMeasure_pos (Nat.cast_nonneg _) t
  set U := rexp (-(δ₁ ^ 2 * ‖v‖ ^ 2 / 2)) * M (|δ₁| * ‖v‖)
  set L := rexp (-(δ₀ ^ 2 * ‖v‖ ^ 2 / 2)) * M (-(|δ₀| * ‖v‖))
  have hL : 0 < L := mul_pos (Real.exp_pos _) (h0 _)
  refine ⟨ENNReal.ofReal (U / L), ENNReal.ofReal_ne_top, ?_⟩
  rw [map_normalize_tTestAlt_dirac v δ₁ one_pos, map_normalize_tTestAlt_dirac v δ₀ one_pos,
    ← withDensity_smul _ (measurable_tTestDirectionDensity v δ₀)]
  refine withDensity_mono ?_
  filter_upwards [ae_norm_le_one_map_normalize_stdGaussian] with m hm
  have hinner : |⟪m, v⟫| ≤ ‖v‖ :=
    (abs_real_inner_le_norm m v).trans (mul_le_of_le_one_left (norm_nonneg v) hm)
  have hb (δ : ℝ) : |δ * ⟪m, v⟫| ≤ |δ| * ‖v‖ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hinner (abs_nonneg δ)
  simp only [Pi.smul_apply, smul_eq_mul, tTestDirectionDensity]
  rw [← ENNReal.ofReal_mul (div_nonneg (mul_pos (Real.exp_pos _) (h0 _)).le hL.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc rexp (-(δ₁ ^ 2 * ‖v‖ ^ 2 / 2)) * M (δ₁ * ⟪m, v⟫) ≤ U :=
        mul_le_mul_of_nonneg_left (hM ((le_abs_self _).trans (hb δ₁))) (Real.exp_pos _).le
  _ = U / L * L := (div_mul_cancel₀ U hL.ne').symm
  _ ≤ U / L * (rexp (-(δ₀ ^ 2 * ‖v‖ ^ 2 / 2)) * M (δ₀ * ⟪m, v⟫)) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_pos (Real.exp_pos _) (h0 _)).le hL.le)
        exact mul_le_mul_of_nonneg_left (hM (neg_le_of_abs_le (hb δ₀))) (Real.exp_pos _).le


/-- The likelihood ratio of the laws of the direction at the effect sizes `δ₁` and `δ₀` is the
ratio of their densities. -/
lemma rnDeriv_map_normalize_tTestAlt_dirac_ae_eq (v : E) (δ₀ δ₁ : ℝ) :
    ((tTestAlt (Measure.dirac δ₁) v 1).map NormedSpace.normalize).rnDeriv
        ((tTestAlt (Measure.dirac δ₀) v 1).map NormedSpace.normalize)
      =ᵐ[(stdGaussian E).map NormedSpace.normalize]
      fun m ↦ tTestDirectionDensity v δ₁ m / tTestDirectionDensity v δ₀ m := by
  rw [map_normalize_tTestAlt_dirac v δ₁ one_pos, map_normalize_tTestAlt_dirac v δ₀ one_pos]
  filter_upwards [Measure.rnDeriv_withDensity_right
      (((stdGaussian E).map NormedSpace.normalize).withDensity (tTestDirectionDensity v δ₁))
      ((stdGaussian E).map NormedSpace.normalize)
      (measurable_tTestDirectionDensity v δ₀).aemeasurable
      (ae_of_all _ (tTestDirectionDensity_ne_zero v δ₀))
      (ae_of_all _ (tTestDirectionDensity_ne_top v δ₀)),
    Measure.rnDeriv_withDensity _ (measurable_tTestDirectionDensity v δ₁)] with m h1 h2
  rw [h1, h2, ENNReal.div_eq_inv_mul]

/-- **The safe t-test is an e-variable** [GdHK24, §4.3]. For `δm ≤ δp`, the likelihood ratio
`p'_{δp}(V) / p'_{δm}(V)` of the laws of the direction `V = Y / ‖Y‖` at the effect sizes `δp` and
`δm` is an e-variable for the null `{tTestAlt (dirac δ) v σ : δ ≤ δm, σ > 0}`, by stochastic
dominance under the monotone likelihood ratio of the laws of the direction. -/
lemma isEVar_rnDeriv_map_normalize_tTestAlt_dirac (v : E) {δm δp : ℝ} (hδ : δm ≤ δp) :
    IsEVar (fun y ↦ ((tTestAlt (Measure.dirac δp) v 1).map NormedSpace.normalize).rnDeriv
        ((tTestAlt (Measure.dirac δm) v 1).map NormedSpace.normalize) (NormedSpace.normalize y))
      ((fun p : ℝ × ℝ ↦ tTestAlt (Measure.dirac p.1) v p.2) '' (Iic δm ×ˢ Ioi 0)) := by
  have hr := Measure.measurable_rnDeriv
    ((tTestAlt (Measure.dirac δp) v 1).map NormedSpace.normalize)
    ((tTestAlt (Measure.dirac δm) v 1).map NormedSpace.normalize)
  have hE := (hasMonotoneLikelihoodRatio_tTestDirectionDensity v).isEVar_div
    (μ := (stdGaussian E).map NormedSpace.normalize) (measurable_tTestDirectionDensity v)
    (fun _ ↦ inferInstance) (s := Iic δm) (fun _ h ↦ h) hδ (tTestDirectionDensity_ne_zero v δm)
    (tTestDirectionDensity_ne_top v δm)
  refine ⟨hr.comp measurable_normalize, ?_⟩
  rintro μ ⟨⟨δ, σ⟩, ⟨hδ' : δ ≤ δm, hσ : 0 < σ⟩, rfl⟩
  rw [← lintegral_map hr measurable_normalize, map_normalize_tTestAlt_dirac v δ hσ,
    lintegral_congr_ae ((withDensity_absolutelyContinuous _ _).ae_le
      (rnDeriv_map_normalize_tTestAlt_dirac_ae_eq v δm δp))]
  exact hE.lintegral_le_one ⟨δ, hδ', rfl⟩

/-- **The worst-case growth of the safe t-test** [GdHK24, §4.3]. For `δm ≤ δp`, the expected
logarithm of the likelihood ratio `p'_{δp}(V) / p'_{δm}(V)` of the laws of the direction under
`tTestAlt (dirac δ) v σ`, `δ ≥ δp`, `σ > 0`, is smallest at `δ = δp`, where it is the relative
entropy `D(P_{δp}^[V] ‖ P_{δm}^[V])` of the laws of the direction, at every scale. -/
lemma iInf_eintegral_log_rnDeriv_map_normalize_tTestAlt_dirac (v : E) {δm δp : ℝ}
    (hδ : δm ≤ δp) :
    ⨅ δ ∈ Ici δp, ⨅ σ ∈ Ioi (0 : ℝ), ∫ᵉ y, ENNReal.log
        (((tTestAlt (Measure.dirac δp) v 1).map NormedSpace.normalize).rnDeriv
          ((tTestAlt (Measure.dirac δm) v 1).map NormedSpace.normalize) (NormedSpace.normalize y))
        ∂(tTestAlt (Measure.dirac δ) v σ) =
      (klDiv ((tTestAlt (Measure.dirac δp) v 1).map NormedSpace.normalize)
        ((tTestAlt (Measure.dirac δm) v 1).map NormedSpace.normalize) : EReal) := by
  set π₀ := (stdGaussian E).map NormedSpace.normalize
  set p := tTestDirectionDensity v
  have hr := Measure.measurable_rnDeriv
    ((tTestAlt (Measure.dirac δp) v 1).map NormedSpace.normalize)
    ((tTestAlt (Measure.dirac δm) v 1).map NormedSpace.normalize)
  have h_each (δ σ : ℝ) (hσ : 0 < σ) : ∫ᵉ y, ENNReal.log
        (((tTestAlt (Measure.dirac δp) v 1).map NormedSpace.normalize).rnDeriv
          ((tTestAlt (Measure.dirac δm) v 1).map NormedSpace.normalize) (NormedSpace.normalize y))
        ∂(tTestAlt (Measure.dirac δ) v σ) =
      ∫ᵉ m, ENNReal.log (p δp m / p δm m) ∂π₀.withDensity (p δ) := by
    rw [← eintegral_map hr.ennreal_log measurable_normalize, map_normalize_tTestAlt_dirac v δ hσ]
    refine eintegral_congr_ae ?_
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
      (rnDeriv_map_normalize_tTestAlt_dirac_ae_eq v δm δp)] with m hm
    rw [hm]
  have h_σ (δ : ℝ) : ⨅ σ ∈ Ioi (0 : ℝ), ∫ᵉ y, ENNReal.log
        (((tTestAlt (Measure.dirac δp) v 1).map NormedSpace.normalize).rnDeriv
          ((tTestAlt (Measure.dirac δm) v 1).map NormedSpace.normalize) (NormedSpace.normalize y))
        ∂(tTestAlt (Measure.dirac δ) v σ) =
      ∫ᵉ m, ENNReal.log (p δp m / p δm m) ∂π₀.withDensity (p δ) := by
    rw [iInf_congr fun σ ↦ iInf_congr fun (hσ : σ ∈ Ioi (0 : ℝ)) ↦ h_each δ σ hσ]
    exact biInf_const nonempty_Ioi
  simp_rw [h_σ]
  rw [(hasMonotoneLikelihoodRatio_tTestDirectionDensity v).iInf_eintegral_log_div
    (μ := π₀) (measurable_tTestDirectionDensity v) (fun _ ↦ inferInstance) isLeast_Ici hδ
    (tTestDirectionDensity_ne_zero v δm) (tTestDirectionDensity_ne_top v δm),
    klIntegral_eq_klDiv_add_sub, map_normalize_tTestAlt_dirac v δp one_pos,
    map_normalize_tTestAlt_dirac v δm one_pos, probReal_univ, probReal_univ]
  exact EReal.add_sub_cancel_right


/-- **No e-variable grows faster than the safe t-test** [GdHK24, §4.3]. Every e-variable `X` for the
null `{tTestAlt (dirac δ) v σ : δ ≤ δm, σ > 0}` has
`inf_{δ ≥ δp, σ > 0} E_{δ,σ} [log X] ≤ D(P_{δp}^[V] ‖ P_{δm}^[V])`, already when the infimum is over
the scales at `δ = δp`. In log-polar coordinates the alternatives and the nulls at `δm` are scale
families, and `ProbabilityTheory.iInf_eintegral_log_scaleAlt_le_of_isEVar_scaleAlt` applies, the
null having a log-radius that depends on the direction when `δm ≠ 0`. -/
lemma iInf_eintegral_log_tTestAlt_dirac_le (v : E) {δm δp : ℝ} {X : E → ℝ≥0∞}
    (hX : IsEVar X ((fun p : ℝ × ℝ ↦ tTestAlt (Measure.dirac p.1) v p.2) '' (Iic δm ×ˢ Ioi 0))) :
    ⨅ δ ∈ Ici δp, ⨅ σ ∈ Ioi (0 : ℝ), ∫ᵉ y, ENNReal.log (X y) ∂(tTestAlt (Measure.dirac δ) v σ) ≤
      (klDiv ((tTestAlt (Measure.dirac δp) v 1).map NormedSpace.normalize)
        ((tTestAlt (Measure.dirac δm) v 1).map NormedSpace.normalize) : EReal) := by
  have hX_mem (σ : ℝ) (hσ : 0 < σ) : ∫⁻ y, X y ∂(tTestAlt (Measure.dirac δm) v σ) ≤ 1 :=
    hX.lintegral_le_one ⟨(δm, σ), ⟨Set.mem_Iic.mpr le_rfl, Set.mem_Ioi.mpr hσ⟩, rfl⟩
  refine (biInf_le _ (Set.mem_Ici.mpr le_rfl : δp ∈ Ici δp)).trans ?_
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- in dimension zero, the mean direction is `0` and every member is the null at scale `1`
    have hv : v = 0 := Subsingleton.elim v 0
    subst hv
    have hX' : IsEVar X {tTestNull E 1} :=
      ⟨hX.measurable, by rintro μ rfl; simpa using hX_mem 1 one_pos⟩
    refine (biInf_le _ (Set.mem_Ioi.mpr one_pos : (1 : ℝ) ∈ Ioi 0)).trans ?_
    simp only [tTestAlt_zero_right, klDiv_self, EReal.coe_ennreal_zero]
    calc ∫ᵉ y, ENNReal.log (X y) ∂tTestNull E 1 ≤ maxEPower (tTestNull E 1) {tTestNull E 1} :=
          hX'.eintegral_log_le_maxEPower _
    _ = 0 := by rw [maxEPower_singleton_eq_klDiv, klDiv_self, EReal.coe_ennreal_zero]
  set Q := (tTestAlt (Measure.dirac δp) v 1).map logPolar
  set Q₀ := (tTestAlt (Measure.dirac δm) v 1).map logPolar
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
    measurable_logPolar.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure Q₀ := (Measure.isProbabilityMeasure_map_iff
    measurable_logPolar.aemeasurable).mpr inferInstance
  have hlog : Integrable (fun δ ↦ Real.log (1 + |δ|)) (Measure.dirac δp) :=
    integrable_dirac (by simp)
  have hlog₀ : Integrable (fun δ ↦ Real.log (1 + |δ|)) (Measure.dirac δm) :=
    integrable_dirac (by simp)
  have hQ : Integrable Prod.fst Q := integrable_fst_map_logPolar_tTestAlt _ v hlog
  have hQ₀_int : Integrable Prod.fst Q₀ := integrable_fst_map_logPolar_tTestAlt _ v hlog₀
  obtain ⟨C, hC, hle⟩ := exists_map_normalize_tTestAlt_dirac_le_smul v δm δp
  have hQ₀ : ∫⁻ m, ∫⁻ u, ‖u‖ₑ ∂(Q₀.map Prod.swap).condKernel m ∂Q.snd ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hC hQ₀_int.2.ne)
      (lintegral_lintegral_enorm_condKernel_le Q Q₀ ?_)
    rwa [snd_map_logPolar, snd_map_logPolar]
  have hXe : Measurable (X ∘ expPolar : ℝ × E → ℝ≥0∞) := hX.measurable.comp measurable_expPolar
  have h_scale (δ t : ℝ) : scaleAlt ((tTestAlt (Measure.dirac δ) v 1).map logPolar) t =
      (tTestAlt (Measure.dirac δ) v (rexp t)).map logPolar := by
    rw [map_logPolar_tTestAlt _ v (Real.exp_pos t), Real.log_exp]
  have hX' : IsEVar (X ∘ expPolar) (Set.range (scaleAlt Q₀)) := by
    refine ⟨hXe, ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [h_scale, lintegral_map hXe measurable_logPolar]
    simpa using hX_mem _ (Real.exp_pos t)
  calc ⨅ σ ∈ Ioi (0 : ℝ), ∫ᵉ y, ENNReal.log (X y) ∂(tTestAlt (Measure.dirac δp) v σ)
      ≤ ⨅ t, ∫ᵉ x, ENNReal.log ((X ∘ expPolar) x) ∂(scaleAlt Q t) := by
        refine le_iInf fun t ↦ (biInf_le _ (Set.mem_Ioi.mpr (Real.exp_pos t))).trans_eq ?_
        rw [h_scale, eintegral_map hXe.ennreal_log measurable_logPolar]
        simp only [Function.comp_apply, expPolar_logPolar]
  _ ≤ (klDiv Q.snd Q₀.snd : EReal) :=
        iInf_eintegral_log_scaleAlt_le_of_isEVar_scaleAlt Q Q₀ hQ hQ₀ hX'
  _ = _ := by rw [snd_map_logPolar, snd_map_logPolar]

/-- **The safe t-test with minimum effect sizes is GROW** [GdHK24, §4.3]. For `δm ≤ δp`, the
largest worst-case expected logarithm `inf_{δ ≥ δp, σ > 0} E_{δ,σ} [log X]` of an e-variable `X`
for the null `{tTestAlt (dirac δ) v σ : δ ≤ δm, σ > 0}` is `D(P_{δp}^[V] ‖ P_{δm}^[V])`, attained
by the likelihood ratio of the laws of the direction at `δp` and `δm`. -/
lemma isGreatest_iInf_eintegral_log_tTestAlt_dirac (v : E) {δm δp : ℝ} (hδ : δm ≤ δp) :
    IsGreatest {r | ∃ X, IsEVar X
        ((fun p : ℝ × ℝ ↦ tTestAlt (Measure.dirac p.1) v p.2) '' (Iic δm ×ˢ Ioi 0)) ∧
        r = ⨅ δ ∈ Ici δp, ⨅ σ ∈ Ioi (0 : ℝ),
          ∫ᵉ y, ENNReal.log (X y) ∂(tTestAlt (Measure.dirac δ) v σ)}
      (klDiv ((tTestAlt (Measure.dirac δp) v 1).map NormedSpace.normalize)
        ((tTestAlt (Measure.dirac δm) v 1).map NormedSpace.normalize) : EReal) :=
  ⟨⟨_, isEVar_rnDeriv_map_normalize_tTestAlt_dirac v hδ,
      (iInf_eintegral_log_rnDeriv_map_normalize_tTestAlt_dirac v hδ).symm⟩,
    by rintro r ⟨X, hX, rfl⟩; exact iInf_eintegral_log_tTestAlt_dirac_le v hX⟩

end ProbabilityTheory
