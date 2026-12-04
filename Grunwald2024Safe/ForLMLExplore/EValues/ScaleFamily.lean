/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.ScaleFamily
import LMLExplore.Probability.Distributions.Laplace
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# The smallest relative entropy between mixtures of a scale family

For the scale family of `LMLExplore.EValues.ScaleFamily`, in log-polar coordinates, the relative
entropy from a mixture over the log-scale of the alternatives `scaleAlt Q t` to a mixture of the
nulls `scaleNull ν π₀ t` is at least the relative entropy `D = KL(Q.snd ‖ π₀)` of the laws of the
direction, by the data-processing inequality along the direction, since the direction has law
`Q.snd` under every mixture of the alternatives and `π₀` under every mixture of the nulls. If the
log-radius has a first moment under `ν` and under `Q`, the bound is sharp: Laplace priors of small
rate on the log-scale give mixtures with relative entropy at most `D + ε`
(`ProbabilityTheory.klDiv_bind_scaleAlt_le`). So `D` is the infimum, over pairs of priors on the
log-scale, of the relative entropy between the mixtures: the scale-invariant form of [GdHK24,
Theorem 2, (30)], which is the case of the t-test.

## Main statements

* `ProbabilityTheory.klDiv_snd_le_klDiv_bind_scaleAlt`: `D ≤ KL(Q_ρ ‖ P_ρ')` for all priors `ρ`,
  `ρ'` on the log-scale.
* `ProbabilityTheory.exists_klDiv_bind_scaleAlt_le`: for every `ε > 0` there is a prior `ρ` with
  `KL(Q_ρ ‖ P_ρ) ≤ D + ε`.
* `ProbabilityTheory.iInf_klDiv_bind_scaleAlt`: `D` is the infimum of `KL(Q_ρ ‖ P_ρ')` over the
  pairs of priors on the log-scale.

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {M : Type*} {mM : MeasurableSpace M}

/-- The direction has law `π₀` under every mixture of the nulls. -/
@[simp]
lemma snd_bind_scaleNull (ν : Measure ℝ) [IsProbabilityMeasure ν] (π₀ : Measure M) [SFinite π₀]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : (ρ.bind (scaleNull ν π₀)).snd = π₀ := by
  rw [bind_scaleNull, Measure.snd_prod]

/-- **The relative entropy between mixtures is at least that of the directions.** For all priors
`ρ`, `ρ'` on the log-scale, the relative entropy from the `ρ`-mixture of the alternatives to the
`ρ'`-mixture of the nulls is at least `D = KL(Q.snd ‖ π₀)`, by the data-processing inequality
along the direction. -/
lemma klDiv_snd_le_klDiv_bind_scaleAlt (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (π₀ : Measure M) [IsProbabilityMeasure π₀] (Q : Measure (ℝ × M)) [IsProbabilityMeasure Q]
    (ρ ρ' : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] :
    klDiv Q.snd π₀ ≤ klDiv (ρ.bind (scaleAlt Q)) (ρ'.bind (scaleNull ν π₀)) := by
  have : IsProbabilityMeasure (ρ.bind (scaleAlt Q)) := by
    rw [bind_scaleAlt]; infer_instance
  have : IsProbabilityMeasure (ρ'.bind (scaleNull ν π₀)) := by
    rw [bind_scaleNull]; infer_instance
  have h := klDiv_map_le (ρ.bind (scaleAlt Q)) (ρ'.bind (scaleNull ν π₀)) measurable_snd
  rwa [← Measure.snd, ← Measure.snd, snd_bind_scaleAlt, snd_bind_scaleNull] at h

/-- **Mixtures with relative entropy close to that of the directions.** If the log-radius has a
first moment under `ν` and under `Q`, then for every `ε > 0` there is a prior `ρ` on the log-scale,
a Laplace law of small rate, such that the relative entropy from the `ρ`-mixture of the
alternatives to the `ρ`-mixture of the nulls is at most `D + ε`, where `D = KL(Q.snd ‖ π₀)`. -/
lemma exists_klDiv_bind_scaleAlt_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (π₀ : Measure M) [IsFiniteMeasure π₀] (Q : Measure (ℝ × M)) [IsProbabilityMeasure Q]
    (hν : Integrable id ν) (hQ : Integrable Prod.fst Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      klDiv (ρ.bind (scaleAlt Q)) (ρ.bind (scaleNull ν π₀)) ≤
        klDiv Q.snd π₀ + ENNReal.ofReal ε := by
  set S := (∫⁻ x, ‖x.1‖ₑ ∂Q + ∫⁻ u, ‖u‖ₑ ∂ν).toReal with hS
  have hS_ne : ∫⁻ x, ‖x.1‖ₑ ∂Q + ∫⁻ u, ‖u‖ₑ ∂ν ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hQ.2.ne, hν.2.ne⟩
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  -- the Laplace prior of scale `(S + 1) / ε`, that is of rate `ε / (S + 1)`
  set s := (S + 1) / ε with hs_def
  have hs : 0 < s := div_pos (by linarith) hε
  have hbS : ENNReal.ofReal s⁻¹ * (∫⁻ x, ‖x.1‖ₑ ∂Q + ∫⁻ u, ‖u‖ₑ ∂ν) ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal hS_ne, ← ENNReal.ofReal_mul (inv_pos.mpr hs).le, ← hS]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hs_def, inv_div, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hρ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 s) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hs 0
  exact ⟨_, hρ, (klDiv_bind_scaleAlt_le ν π₀ Q
    (TauCeti.Probability.laplaceMeasure_map_add_le 0 s)).trans (by gcongr)⟩

/-- **The smallest relative entropy between mixtures of a scale family.** If the log-radius has a
first moment under `ν` and under `Q`, the infimum over the pairs of priors `ρ`, `ρ'` on the
log-scale of the relative entropy from the `ρ`-mixture of the alternatives to the `ρ'`-mixture of
the nulls is the relative entropy `D = KL(Q.snd ‖ π₀)` of the laws of the direction. This is the
form for scale families of [GdHK24, Theorem 2, (30)]. -/
lemma iInf_klDiv_bind_scaleAlt (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (π₀ : Measure M) [IsProbabilityMeasure π₀] (Q : Measure (ℝ × M)) [IsProbabilityMeasure Q]
    (hν : Integrable id ν) (hQ : Integrable Prod.fst Q) :
    ⨅ (ρ : Measure ℝ) (_ : IsProbabilityMeasure ρ) (ρ' : Measure ℝ) (_ : IsProbabilityMeasure ρ'),
      klDiv (ρ.bind (scaleAlt Q)) (ρ'.bind (scaleNull ν π₀)) = klDiv Q.snd π₀ := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    (le_iInf₂ fun ρ _ ↦ le_iInf₂ fun ρ' _ ↦ klDiv_snd_le_klDiv_bind_scaleAlt ν π₀ Q ρ ρ')
  obtain ⟨ρ, hρ, h⟩ := exists_klDiv_bind_scaleAlt_le ν π₀ Q hν hQ (NNReal.coe_pos.mpr hε)
  refine (iInf₂_le ρ hρ).trans ((iInf₂_le ρ hρ).trans (h.trans_eq ?_))
  rw [ENNReal.ofReal_coe_nnreal]

end ProbabilityTheory
