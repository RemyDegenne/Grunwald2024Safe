/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs
import TauCeti.Analysis.Normed.Module.Normalize.Measurable

/-!
# Theorem 2: the t-test e-variable is GROW

The smallest divergence between the alternative of the t-test mixed over the scale with any prior
and the null mixed over the scale with any prior is the divergence between the laws of the
scale-free coarsening `V` of the data under the alternative and under the null (30). With the
full version of Theorem 1, this makes the Bayes factor `E* = p'_W(V) / p'_0(V)` of (28) GROW
relative to the priors on `(δ, σ)` whose marginal on the effect size `δ` is `W`.

The paper restates Theorem 2 from Pérez-Ortiz, Lardy, de Heide and Grünwald (Theorem 4.2,
Corollary 8.3), under a moment of order `2 + ε` of `W`; here a logarithmic moment suffices, as in
LMLExplore's `ProbabilityTheory.isGreatest_iInf_eintegral_log_tTestAlt`. The coarsening is the
direction `Y / ‖Y‖`, which carries the same information as the `V = Y / |Y_1|` of the paper.

## Main statements

* `Grunwald2024Safe.theorem_2`: [GdHK24, Theorem 2, (30)].
* `Grunwald2024Safe.theorem_2_grow`: the GROW property of `E*` that [GdHK24, §4.3]
  derives from Theorem 2 and the full version of Theorem 1, with (28).

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set Real
open scoped ENNReal

namespace Grunwald2024Safe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The divergence of the t-test** [GdHK24, Theorem 2, (30)]. For a prior `W` on the effect size
with a logarithmic moment and a mean direction `v`, the smallest divergence
`inf_{W[σ], W'[σ]} D(P_{W, W[σ]} ‖ P_{0, W'[σ]})` between the alternative mixed over the scale with
a prior `W[σ]` and the null mixed over the scale with a prior `W'[σ]` is the divergence
`D(P_W^[V] ‖ P_0^[V])` between the laws of the direction `V = Y / ‖Y‖` under the alternative and
under the null.

The first expression of (30), the infimum over the priors on `(δ, σ)` with marginal `W` on `δ` and
independent coordinates, is the same infimum. The paper assumes a moment of order `2 + ε` of `W`;
the data space is any finite-dimensional inner product space and `v` any vector. -/
theorem theorem_2 (W : Measure ℝ) [IsProbabilityMeasure W] (v : E)
    (hW : Integrable (fun δ ↦ log (1 + |δ|)) W) :
    ⨅ Wσ ∈ priors (Ioi (0 : ℝ)), ⨅ Wσ' ∈ priors (Ioi (0 : ℝ)),
        klDiv (Wσ.bind (tTestAlt W v)) (Wσ'.bind (tTestNull E)) =
      klDiv ((tTestAlt W v 1).map NormedSpace.normalize)
        ((stdGaussian E).map NormedSpace.normalize) := by
  sorry

/-- **The t-test e-variable is GROW** [GdHK24, §4.3, (28)]. For a prior `W` on the effect size with
a logarithmic moment and a mean direction `v`, the likelihood ratio
`E* = p'_W(V) / p'_0(V)` of the direction `V = Y / ‖Y‖` (28) is an e-variable for the null
`{P_{0,σ} : σ > 0}`, with expectation exactly one under each `P_{0,σ}`, and it is GROW relative to
the priors on `(δ, σ)` with marginal `W` on `δ`:
`inf_{W[σ]} E_{P_{W, W[σ]}} [log E*] = sup_E inf_{W[σ]} E_{P_{W, W[σ]}} [log E]
  = D(P_W^[V] ‖ P_0^[V])`,
the supremum being over all the e-variables for the null. The paper deduces this from Theorem 2 and
the full version of Theorem 1, under a moment of order `2 + ε` of `W`. -/
theorem theorem_2_grow (W : Measure ℝ) [IsProbabilityMeasure W] (v : E)
    (hW : Integrable (fun δ ↦ log (1 + |δ|)) W) :
    IsEVar (fun y ↦ ((tTestAlt W v 1).map NormedSpace.normalize).rnDeriv
        ((stdGaussian E).map NormedSpace.normalize) (NormedSpace.normalize y))
      (tTestNull E '' Ioi 0) ∧
    (∀ σ > 0, ∫⁻ y, ((tTestAlt W v 1).map NormedSpace.normalize).rnDeriv
        ((stdGaussian E).map NormedSpace.normalize) (NormedSpace.normalize y)
        ∂(tTestNull E σ) = 1) ∧
    ⨅ Wσ ∈ priors (Ioi (0 : ℝ)), ∫ᵉ y, ENNReal.log (((tTestAlt W v 1).map
        NormedSpace.normalize).rnDeriv ((stdGaussian E).map NormedSpace.normalize)
        (NormedSpace.normalize y)) ∂(Wσ.bind (tTestAlt W v)) =
      (klDiv ((tTestAlt W v 1).map NormedSpace.normalize)
        ((stdGaussian E).map NormedSpace.normalize) : EReal) ∧
    (⨆ (X : E → ℝ≥0∞) (_ : IsEVar X (tTestNull E '' Ioi 0)),
        ⨅ Wσ ∈ priors (Ioi (0 : ℝ)), ∫ᵉ y, ENNReal.log (X y) ∂(Wσ.bind (tTestAlt W v))) =
      (klDiv ((tTestAlt W v 1).map NormedSpace.normalize)
        ((stdGaussian E).map NormedSpace.normalize) : EReal) := by
  set QM := (tTestAlt W v 1).map NormedSpace.normalize
  set PM := (stdGaussian E).map NormedSpace.normalize
  have hac : QM ≪ PM := map_normalize_tTestAlt_absolutelyContinuous W v
  have hQ : Measurable (tTestAlt W v) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hF : Measurable fun q : ℝ × (ℝ × E) ↦ q.1 • (q.2.1 • v + q.2.2) := by fun_prop
    convert measurable_measure_prodMk_left (ν := W.prod (stdGaussian E)) (hF hs) using 1
    funext σ
    rw [tTestAlt_def, Measure.map_apply (by fun_prop) hs]
    rfl
  have h_dirac : ∀ σ ∈ Ioi (0 : ℝ), Measure.dirac σ ∈ priors (Ioi (0 : ℝ)) := fun σ hσ ↦
    ⟨inferInstance, by
      rw [Measure.dirac_apply' _ measurableSet_Ioi.compl,
        Set.indicator_of_notMem (show σ ∉ (Ioi (0 : ℝ))ᶜ from fun h ↦ h hσ)]⟩
  have h_map : ∀ Wσ ∈ priors (Ioi (0 : ℝ)),
      (Wσ.bind (tTestAlt W v)).map NormedSpace.normalize = QM := by
    rintro Wσ ⟨hprob, hW0⟩
    ext s hs
    rw [Measure.map_apply TauCeti.measurable_normalize hs,
      Measure.bind_apply (TauCeti.measurable_normalize hs) hQ.aemeasurable]
    have h_ae : ∀ᵐ σ ∂Wσ, tTestAlt W v σ (NormedSpace.normalize ⁻¹' s) = QM s := by
      filter_upwards [ae_iff.2 hW0] with σ hσ
      rw [← Measure.map_apply TauCeti.measurable_normalize hs, map_normalize_tTestAlt W v hσ]
    rw [lintegral_congr_ae h_ae, lintegral_const, measure_univ, mul_one]
  have hr' : Measurable fun m ↦ ENNReal.log (QM.rnDeriv PM m) :=
    (Measure.measurable_rnDeriv _ _).ennreal_log
  have h_val : ∀ Wσ ∈ priors (Ioi (0 : ℝ)), ∫ᵉ y, ENNReal.log (QM.rnDeriv PM
      (NormedSpace.normalize y)) ∂(Wσ.bind (tTestAlt W v)) = (klDiv QM PM : EReal) := by
    intro Wσ hWσ
    rw [← eintegral_map hr' TauCeti.measurable_normalize, h_map Wσ hWσ]
    exact (eintegral_map hr' TauCeti.measurable_normalize).trans
      (eintegral_log_rnDeriv_normalize_tTestAlt W v one_pos)
  have h_inf : ⨅ Wσ ∈ priors (Ioi (0 : ℝ)), ∫ᵉ y, ENNReal.log (QM.rnDeriv PM
      (NormedSpace.normalize y)) ∂(Wσ.bind (tTestAlt W v)) = (klDiv QM PM : EReal) := by
    rw [iInf_congr fun Wσ ↦ iInf_congr fun h ↦ h_val Wσ h]
    exact le_antisymm (iInf₂_le _ (h_dirac 1 one_pos)) (le_iInf₂ fun _ _ ↦ le_rfl)
  refine ⟨isEVar_rnDeriv_normalize_tTestNull W v, fun σ hσ ↦ ?_, h_inf, ?_⟩
  · rw [← lintegral_map (Measure.measurable_rnDeriv _ _) TauCeti.measurable_normalize,
      map_normalize_tTestNull hσ, Measure.lintegral_rnDeriv hac, measure_univ]
  · refine le_antisymm (iSup₂_le fun X hX ↦ ?_) ?_
    · calc ⨅ Wσ ∈ priors (Ioi (0 : ℝ)), ∫ᵉ y, ENNReal.log (X y) ∂(Wσ.bind (tTestAlt W v))
          ≤ ⨅ σ > 0, ∫ᵉ y, ENNReal.log (X y) ∂(tTestAlt W v σ) := by
            refine le_iInf₂ fun σ hσ ↦ (iInf₂_le _ (h_dirac σ hσ)).trans_eq ?_
            rw [Measure.dirac_bind hQ]
        _ ≤ _ := iInf_eintegral_log_tTestAlt_le W v hW hX
    · exact h_inf.symm.le.trans (le_iSup₂_of_le _ (isEVar_rnDeriv_normalize_tTestNull W v) le_rfl)

end Grunwald2024Safe
