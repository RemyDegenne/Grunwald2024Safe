/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs
public import Grunwald2024Safe.ForLMLExplore.EValues.Numeraire.MonotoneLikelihoodRatio

/-!
# Proposition 3: GROW for one-sided tests with a monotone likelihood ratio

For a one-parameter family with a monotone likelihood ratio, testing `θ ≤ δ⁻` against a minimum
relevant effect `θ ≥ δ⁺`, the GROW e-variable is the likelihood ratio `p_{δ⁺} / p_{δ⁻}` between the
two boundary parameters.

The proof restricts the family to `Θ` and follows the general result for families with a monotone
likelihood ratio, `ProbabilityTheory.HasMonotoneLikelihoodRatio.isGreatest_iInf_eintegral_log`:
the likelihood ratio is an e-variable by stochastic dominance, it is the numeraire under
`P_{δ⁺}` as a likelihood ratio against the member `P_{δ⁻}` of the null, and its expected logarithm
is smallest at `δ⁺` over the alternative, again by stochastic dominance.

## Main statements

* `Grunwald2024Safe.hasMonotoneLikelihoodRatio_iff`: the monotone likelihood ratio on a set `Θ`
  is that of the family restricted to `Θ`.
* `Grunwald2024Safe.proposition_3`: [GdHK24, Proposition 3, (18)].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Grunwald2024Safe

variable {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨} {μ : Measure 𝓨} [SigmaFinite μ]

omit [SigmaFinite μ] in
/-- The monotone likelihood ratio of the densities `p θ` on a set `Θ` of parameters, the hypothesis
of Proposition 3 of [GdHK24], is the monotone likelihood ratio of the family `p` restricted to
`Θ`. -/
lemma hasMonotoneLikelihoodRatio_iff {p : ℝ → 𝓨 → ℝ≥0∞} {t : 𝓨 → ℝ} {Θ : Set ℝ} :
    HasMonotoneLikelihoodRatio p t Θ ↔
      ProbabilityTheory.HasMonotoneLikelihoodRatio (fun θ : Θ ↦ p θ) t :=
  ⟨fun h θ θ' hθθ' _ _ hy ↦ h θ θ.property θ' θ'.property hθθ' _ _ hy,
    fun h θ hθ θ' hθ' hθθ' _ _ hy ↦ h (i := ⟨θ, hθ⟩) (j := ⟨θ', hθ'⟩) hθθ' hy⟩

/-- **GROW under a monotone likelihood ratio** [GdHK24, Proposition 3, (18)]. Let `P_θ`,
`θ ∈ Θ ⊆ ℝ`, be probability measures with positive finite densities `p θ` with respect to `μ`, with
a monotone likelihood ratio in a statistic `t`. For `δ⁻ < δ⁺` in `Θ`, the null
`Θ₀ = {θ ∈ Θ : θ ≤ δ⁻}` and the alternative `Θ₁ = {θ ∈ Θ : θ ≥ δ⁺}` (18), the likelihood ratio
`E* = p_{δ⁺} / p_{δ⁻}` is an e-variable for the null, and it is GROW:
`inf_{θ ∈ Θ₁} E_θ [log E*] = sup_E inf_{θ ∈ Θ₁} E_θ [log E] = D(P_{δ⁺} ‖ P_{δ⁻})`.

The paper takes `Θ` connected; the densities are positive and finite here so that the likelihood
ratio is defined everywhere. The value `D(P_{δ⁺} ‖ P_{δ⁻})` is (42) of the proof. The proof does
not use the measurability of the statistic `t`. -/
theorem proposition_3 {p : ℝ → 𝓨 → ℝ≥0∞} (hp : ∀ θ, Measurable (p θ)) {Θ : Set ℝ}
    (hp_pos : ∀ θ ∈ Θ, ∀ y, p θ y ≠ 0) (hp_fin : ∀ θ ∈ Θ, ∀ y, p θ y ≠ ∞)
    (h_prob : ∀ θ ∈ Θ, IsProbabilityMeasure (μ.withDensity (p θ))) {t : 𝓨 → ℝ}
    (ht : Measurable t) (h_mlr : HasMonotoneLikelihoodRatio p t Θ) {δm δp : ℝ} (hδm : δm ∈ Θ)
    (hδp : δp ∈ Θ) (hδ : δm < δp) :
    IsEVar (fun y ↦ p δp y / p δm y)
      ((fun θ ↦ μ.withDensity (p θ)) '' {θ ∈ Θ | θ ≤ δm}) ∧
    ⨅ θ ∈ {θ ∈ Θ | δp ≤ θ}, ∫ᵉ y, ENNReal.log (p δp y / p δm y) ∂(μ.withDensity (p θ)) =
      ⨆ (E : 𝓨 → ℝ≥0∞) (_ : IsEVar E ((fun θ ↦ μ.withDensity (p θ)) '' {θ ∈ Θ | θ ≤ δm})),
        ⨅ θ ∈ {θ ∈ Θ | δp ≤ θ}, ∫ᵉ y, ENNReal.log (E y) ∂(μ.withDensity (p θ)) ∧
    ⨅ θ ∈ {θ ∈ Θ | δp ≤ θ}, ∫ᵉ y, ENNReal.log (p δp y / p δm y) ∂(μ.withDensity (p θ)) =
      klIntegral (μ.withDensity (p δp)) (μ.withDensity (p δm)) := by
  -- Stochastic dominance holds for any statistic: the measurability of `t` is not needed.
  have _ := ht
  -- The family restricted to `Θ`, with the boundary parameters `m = δ⁻` and `M = δ⁺`.
  have hq_mlr := hasMonotoneLikelihoodRatio_iff.mp h_mlr
  have hq_prob : ∀ θ : Θ, IsProbabilityMeasure (μ.withDensity (p θ)) := fun θ ↦ h_prob θ θ.property
  have hq : ∀ θ : Θ, Measurable (p θ) := fun θ ↦ hp θ
  let m : Θ := ⟨δm, hδm⟩
  let M : Θ := ⟨δp, hδp⟩
  have hmM : m ≤ M := hδ.le
  have h_null : (fun θ ↦ μ.withDensity (p θ)) '' {θ ∈ Θ | θ ≤ δm} =
      (fun θ : Θ ↦ μ.withDensity (p θ)) '' Iic m := by
    ext P
    simp only [mem_image, mem_ofPred_eq, mem_Iic, Subtype.exists]
    exact ⟨fun ⟨θ, ⟨hθ, hθm⟩, hP⟩ ↦ ⟨θ, hθ, hθm, hP⟩, fun ⟨θ, hθ, hθm, hP⟩ ↦ ⟨θ, ⟨hθ, hθm⟩, hP⟩⟩
  have := h_prob δm hδm
  have := h_prob δp hδp
  have h_kl := eintegral_log_div_eq_klIntegral (μ := μ) (hp δm) (hp δp) (hp_pos δm hδm)
    (hp_fin δm hδm)
  have h_inf : ⨅ θ ∈ {θ ∈ Θ | δp ≤ θ},
      ∫ᵉ y, ENNReal.log (p δp y / p δm y) ∂(μ.withDensity (p θ)) =
        klIntegral (μ.withDensity (p δp)) (μ.withDensity (p δm)) := by
    rw [← h_kl]
    refine le_antisymm (iInf₂_le δp ⟨hδp, le_rfl⟩) (le_iInf₂ fun θ hθ ↦ ?_)
    have := h_prob θ hθ.1
    exact hq_mlr.eintegral_le (i := M) (j := ⟨θ, hθ.1⟩) (hp δp) (hp θ) hθ.2 (by fun_prop)
      ((hq_mlr.monovary_div hmM (hp_pos δm hδm) (hp_fin δm hδm)).comp_monotone_left
        ENNReal.log_monotone)
  have h_evar := hq_mlr.isEVar_div hq hq_prob isGreatest_Iic.2 hmM (hp_pos δm hδm)
    (hp_fin δm hδm)
  have h_num := hq_mlr.isNumeraire_div hq hq_prob isGreatest_Iic hmM (hp_pos δm hδm)
    (hp_fin δm hδm)
  rw [h_null]
  refine ⟨h_evar, le_antisymm (le_iSup₂_of_le _ h_evar le_rfl) (iSup₂_le fun E hE ↦ ?_), h_inf⟩
  calc ⨅ θ ∈ {θ ∈ Θ | δp ≤ θ}, ∫ᵉ y, ENNReal.log (E y) ∂(μ.withDensity (p θ))
  _ ≤ ∫ᵉ y, ENNReal.log (E y) ∂(μ.withDensity (p δp)) := iInf₂_le δp ⟨hδp, le_rfl⟩
  _ ≤ ∫ᵉ y, ENNReal.log (p δp y / p δm y) ∂(μ.withDensity (p δp)) := h_num.eintegral_log_le hE
  _ = ⨅ θ ∈ {θ ∈ Θ | δp ≤ θ}, ∫ᵉ y, ENNReal.log (p δp y / p δm y) ∂(μ.withDensity (p θ)) := by
    rw [h_kl, h_inf]

end Grunwald2024Safe
