/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs
import Grunwald2024Safe.GdHK2024.Theorem1
import Grunwald2024Safe.ForLMLExplore.EValues.Numeraire.Minimax
import Grunwald2024Safe.ForLMLExplore.InformationTheory.KullbackLeibler.MixtureSegment

/-!
# Theorem 1, further generalisation: the REGROW e-variable

The REGROW e-variable relative to a bounded offset `f` maximizes the worst-case growth relative to
the offset, `inf_{θ ∈ Θ₁} (E_θ [log E] - f(θ))`. If the prior `W₁*` on the alternative attains
`inf_{W₁, W₀} (D(P_{W₁} ‖ P_{W₀}) - f(W₁))`, then the REGROW e-variable is the Bayes factor
`p_{W₁*} / p₀*` (19), with `P₀*` the reverse information projection of `P_{W₁*}` on the null. With
`f` constant this is the GROW e-variable.

## Main statements

* `Grunwald2024Safe.theorem_1_regrow`: [GdHK24, Theorem 1, further generalisation,
  (19), (20)].

## Implementation notes

The proof does not use the saddle-point theorem of Grünwald and Dawid. The upper bound averages
the worst case over `Θ₁` under `W₁*`. The lower bound at `θ ∈ Θ₁` is the first-order condition
of the minimality of `W₁*` along the segment from `W₁*` to the Dirac mass at `θ`
(`ProbabilityTheory.le_eintegral_log_numeraire_of_le_maxEPower`): the divergence from `P_{W₁*}`
along that segment is `o(t)`, since `D(P_θ ‖ P_{W₁*}) < ∞` follows from the finite divergences
between the members of the alternative (`InformationTheory.klDiv_comp_ne_top`).

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace Grunwald2024Safe

variable {Θ 𝓨 : Type*} {mΘ : MeasurableSpace Θ} {m𝓨 : MeasurableSpace 𝓨}
  [MeasurableSpace.CountablyGenerated 𝓨]
  {κ : Kernel Θ 𝓨} [IsMarkovKernel κ] {μ : Measure 𝓨} [SigmaFinite μ] {Θ₀ Θ₁ : Set Θ}

/-- **The REGROW e-variable** [GdHK24, Theorem 1, further generalisation, (19), (20)]. Let the
family `κ` have densities with respect to `μ`, let the members `P_θ`, `θ ∈ Θ₁`, of the alternative
have full support and finite divergences `D(P_θ ‖ P_θ')` between them, let the offset `f` be
measurable and bounded on `Θ₁`, `f(W) = ∫ f dW`, and let the prior `W₁*` on `Θ₁` attain
`inf_{W₁, W₀} (D(P_{W₁} ‖ P_{W₀}) - f(W₁)) = inf_{W₀} D(P_{W₁*} ‖ P_{W₀}) - f(W₁*)`, which is
finite. Then there is a sub-probability measure `P₀*` with density `p₀*` and
`D(P_{W₁*} ‖ P₀*) = inf_{W₀} D(P_{W₁*} ‖ P_{W₀})` such that

* `E^f = p_{W₁*} / p₀*` (19) is an e-variable for the null `{P_θ : θ ∈ Θ₀}`;
* `E^f` is REGROW (20): `inf_{θ ∈ Θ₁} (E_θ [log E^f] - f(θ)) =
  sup_E inf_{θ ∈ Θ₁} (E_θ [log E] - f(θ)) = D(P_{W₁*} ‖ P₀*) - f(W₁*)`;
* every REGROW e-variable is equal to `E^f` almost everywhere;
* if `D(P_{W₁*} ‖ P₀*) = D(P_{W₁*} ‖ P_{W₀*})` for a prior `W₀*` on `Θ₀`, then `P₀* = P_{W₀*}`.

The data space is countably generated, and essential uniqueness is stated `μ`-almost
everywhere. -/
theorem theorem_1_regrow (hκ : ∀ θ, κ θ ≪ μ) (hΘ₀ : MeasurableSet Θ₀) (hΘ₁ : MeasurableSet Θ₁)
    (h_kl : ∀ θ ∈ Θ₁, ∀ θ' ∈ Θ₁, klDiv (κ θ) (κ θ') ≠ ∞) (h_supp : ∀ θ ∈ Θ₁, μ ≪ κ θ)
    {f : Θ → ℝ} (hf : Measurable f) (hf_bdd : ∃ C, ∀ θ ∈ Θ₁, |f θ| ≤ C)
    {W₁ : Measure Θ} (hW₁ : W₁ ∈ priors Θ₁)
    (h_min : ⨅ W ∈ priors Θ₁, ⨅ W₀ ∈ priors Θ₀,
        (klIntegral (κ ∘ₘ W) (κ ∘ₘ W₀) - ((∫ θ, f θ ∂W : ℝ) : EReal)) =
      (⨅ W₀ ∈ priors Θ₀, klIntegral (κ ∘ₘ W₁) (κ ∘ₘ W₀)) - ((∫ θ, f θ ∂W₁ : ℝ) : EReal))
    (h_fin : ⨅ W₀ ∈ priors Θ₀, klIntegral (κ ∘ₘ W₁) (κ ∘ₘ W₀) ≠ ⊤) :
    ∃ P₀ : Measure 𝓨, P₀ ≪ μ ∧ P₀ Set.univ ≤ 1 ∧
      klIntegral (κ ∘ₘ W₁) P₀ = ⨅ W₀ ∈ priors Θ₀, klIntegral (κ ∘ₘ W₁) (κ ∘ₘ W₀) ∧
      IsEVar (fun y ↦ (κ ∘ₘ W₁).rnDeriv μ y / P₀.rnDeriv μ y) (κ '' Θ₀) ∧
      ⨅ θ ∈ Θ₁, (∫ᵉ y, ENNReal.log ((κ ∘ₘ W₁).rnDeriv μ y / P₀.rnDeriv μ y) ∂(κ θ) -
          (f θ : EReal)) =
        ⨆ (E : 𝓨 → ℝ≥0∞) (_ : IsEVar E (κ '' Θ₀)),
          ⨅ θ ∈ Θ₁, (∫ᵉ y, ENNReal.log (E y) ∂(κ θ) - (f θ : EReal)) ∧
      (⨆ (E : 𝓨 → ℝ≥0∞) (_ : IsEVar E (κ '' Θ₀)),
          ⨅ θ ∈ Θ₁, (∫ᵉ y, ENNReal.log (E y) ∂(κ θ) - (f θ : EReal))) =
        klIntegral (κ ∘ₘ W₁) P₀ - ((∫ θ, f θ ∂W₁ : ℝ) : EReal) ∧
      (∀ E : 𝓨 → ℝ≥0∞, IsEVar E (κ '' Θ₀) →
        ⨅ θ ∈ Θ₁, (∫ᵉ y, ENNReal.log (E y) ∂(κ θ) - (f θ : EReal)) =
          ⨆ (E' : 𝓨 → ℝ≥0∞) (_ : IsEVar E' (κ '' Θ₀)),
            ⨅ θ ∈ Θ₁, (∫ᵉ y, ENNReal.log (E' y) ∂(κ θ) - (f θ : EReal)) →
        E =ᵐ[μ] fun y ↦ (κ ∘ₘ W₁).rnDeriv μ y / P₀.rnDeriv μ y) ∧
      ∀ W₀ ∈ priors Θ₀, klIntegral (κ ∘ₘ W₁) P₀ = klIntegral (κ ∘ₘ W₁) (κ ∘ₘ W₀) →
        P₀ = κ ∘ₘ W₀ := by
  set S := κ '' Θ₀
  have hS : ∀ P ∈ S, P Set.univ ≤ 1 := by
    rintro _ ⟨θ, -, rfl⟩
    exact prob_le_one
  obtain ⟨hW₁_prob, hW₁Θ₁⟩ := hW₁
  have hW₁_ae : ∀ᵐ θ ∂W₁, θ ∈ Θ₁ := mem_ae_iff.2 hW₁Θ₁
  set Q := κ ∘ₘ W₁ with hQ
  -- `Q` has full support: it is equivalent to `μ`
  have hQμ : Q ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_
    have h0 : ∀ θ, κ θ s = 0 := fun θ ↦ hκ θ hμs
    simp [hQ, Measure.bind_apply hs κ.aemeasurable, h0]
  have hμQ : μ ≪ Q := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ ?_
    rw [hQ, Measure.bind_apply hs κ.aemeasurable, lintegral_eq_zero_iff (κ.measurable_coe hs)]
      at hQs
    obtain ⟨θ, hθ, hθs⟩ := (hW₁_ae.and hQs).exists
    exact h_supp θ hθ hθs
  -- the largest e-power of a Bayes marginal is the infimum of the divergences to the null
  have h_dual : ∀ (Q' : Measure 𝓨) [IsProbabilityMeasure Q'],
      maxEPower Q' S = ⨅ W₀ ∈ priors Θ₀, klIntegral Q' (κ ∘ₘ W₀) := fun Q' _ ↦
    maxEPower_image_eq_iInf_klIntegral_comp (fun θ _ ↦ hκ θ) (fun θ _ ↦ prob_le_one) hΘ₀
  have h_top : maxEPower Q S ≠ ⊤ := (h_dual Q).symm ▸ h_fin
  obtain ⟨d, hd⟩ : ∃ d : ℝ, ⨅ W₀ ∈ priors Θ₀, klIntegral Q (κ ∘ₘ W₀) = d := by
    refine ⟨(⨅ W₀ ∈ priors Θ₀, klIntegral Q (κ ∘ₘ W₀)).toReal, (EReal.coe_toReal h_fin ?_).symm⟩
    rw [← h_dual Q]
    exact ne_bot_of_le_ne_bot (by simp) (maxEPower_nonneg Q hS)
  -- the GRO e-variable of `Q` (Theorem 1), which is the numeraire of `Q`
  obtain ⟨P₀, hP₀μ, hP₀1, hE, -, h_log, h_inf, h_uniq, h_last⟩ :=
    theorem_1 hκ hΘ₀ hQμ hμQ h_fin
  set Ef : 𝓨 → ℝ≥0∞ := fun y ↦ Q.rnDeriv μ y / P₀.rnDeriv μ y with hEf
  have hE_num : Ef =ᵐ[μ] numeraire Q S :=
    hμQ.ae_le (hE.ae_eq_numeraire_of_maxEPower_le hS ((h_dual Q).trans h_log.symm).le h_top)
  have hE_log : ∫ᵉ y, ENNReal.log (Ef y) ∂Q = d := h_log.trans hd
  -- the offset is integrable under the priors on `Θ₁`
  obtain ⟨C, hC⟩ := hf_bdd
  have hf_int : ∀ (W : Measure Θ) [IsFiniteMeasure W], W Θ₁ᶜ = 0 → Integrable f W :=
    fun W _ hW ↦ Integrable.of_bound hf.aestronglyMeasurable C
      (by filter_upwards [mem_ae_iff.2 hW] with θ hθ using (Real.norm_eq_abs _).le.trans (hC θ hθ))
  set f₁ := ∫ θ, f θ ∂W₁
  -- the worst case over `Θ₁` is at most the value of `W₁*`
  have h_upper : ∀ E : 𝓨 → ℝ≥0∞, IsEVar E S →
      ⨅ θ ∈ Θ₁, (∫ᵉ y, ENNReal.log (E y) ∂(κ θ) - (f θ : EReal)) ≤
        ∫ᵉ y, ENNReal.log (E y) ∂Q - (f₁ : EReal) := by
    intro E hE'
    have hEm := hE'.measurable
    exact iInf_eintegral_sub_le_eintegral_comp_sub hW₁_ae (hf_int W₁ hW₁Θ₁) (by fun_prop)
      (hE'.eintegrable_log hS h_top)
  -- the lower bound: the minimality of `W₁*` along the segments towards the Dirac masses
  have h_lower : ∀ θ ∈ Θ₁, (d : EReal) - f₁ ≤ ∫ᵉ y, ENNReal.log (Ef y) ∂(κ θ) - (f θ : EReal) := by
    intro θ hθ
    have hPQ : klDiv (κ θ) Q ≠ ∞ :=
      klDiv_comp_ne_top (by filter_upwards [hW₁_ae] with θ' hθ' using h_kl θ hθ θ' hθ')
    have h_fo := le_eintegral_log_numeraire_of_le_maxEPower (P := κ θ) hS h_top hPQ
      (c := f θ - f₁) fun t ht0 ht1 ↦ ?_
    · have h_ae : ∀ᵐ y ∂(κ θ), (ENNReal.log (Ef y) : EReal) = ENNReal.log (numeraire Q S y) :=
        (hκ θ).ae_le (by filter_upwards [hE_num] with y hy using by rw [hy])
      rw [eintegral_congr_ae h_ae, EReal.le_sub_iff_add_le
        (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
      rw [h_dual Q, hd] at h_fo
      refine le_of_eq_of_le ?_ h_fo
      rw [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add]
      ring_nf
    -- the prior `(1 - t) W₁* + t δ_θ` on `Θ₁`
    set Wt : Measure Θ := (1 - t) • W₁ + t • Measure.dirac θ with hWt
    have hδ : Measure.dirac θ Θ₁ᶜ = 0 := by
      rw [Measure.dirac_apply' _ hΘ₁.compl, Set.indicator_of_notMem (by simpa using hθ)]
    have hWt_prob : IsProbabilityMeasure Wt := by
      constructor
      simp only [hWt, add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
        ← ENNReal.coe_add, tsub_add_cancel_of_le ht1.le, ENNReal.coe_one]
    have hWt_Θ₁ : Wt Θ₁ᶜ = 0 := by
      simp only [hWt, add_apply, Measure.coe_nnreal_smul_apply, hW₁Θ₁, hδ, mul_zero, add_zero]
    have h_comp : κ ∘ₘ Wt = (1 - t) • Q + t • κ θ := by
      rw [hWt, Measure.comp_add, ENNReal.smul_def, Measure.comp_smul, ENNReal.smul_def,
        Measure.comp_smul, Measure.dirac_bind κ.measurable, ← ENNReal.smul_def,
        ← ENNReal.smul_def]
    have h_int : ∫ θ', f θ' ∂Wt = ((1 - t : NNReal) : ℝ) * f₁ + t * f θ := by
      have : IsFiniteMeasure ((1 - t) • W₁) := inferInstance
      rw [hWt, integral_add_measure (hf_int _ (by simp [hW₁Θ₁])) (hf_int _ (by simp [hδ])),
        integral_smul_nnreal_measure, integral_smul_nnreal_measure,
        integral_dirac' _ _ hf.stronglyMeasurable, NNReal.smul_def, NNReal.smul_def, smul_eq_mul,
        smul_eq_mul]
    -- the minimality of `W₁*` at `Wt`
    have h1 : (d : EReal) - f₁ ≤
        ⨅ W₀ ∈ priors Θ₀, (klIntegral (κ ∘ₘ Wt) (κ ∘ₘ W₀) - ((∫ θ', f θ' ∂Wt : ℝ) : EReal)) := by
      calc (d : EReal) - f₁
      _ = _ := by rw [← hd]
      _ = _ := h_min.symm
      _ ≤ _ := iInf₂_le Wt ⟨hWt_prob, hWt_Θ₁⟩
    have h2 : (d : EReal) - f₁ + ((∫ θ', f θ' ∂Wt : ℝ) : EReal) ≤ maxEPower (κ ∘ₘ Wt) S := by
      rw [h_dual (κ ∘ₘ Wt)]
      refine le_iInf₂ fun W₀ hW₀ ↦ ?_
      rw [← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
      exact h1.trans (iInf₂_le W₀ hW₀)
    rw [h_comp] at h2
    refine le_of_eq_of_le ?_ h2
    rw [h_int, h_dual Q, hd, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add,
      NNReal.coe_sub ht1.le, NNReal.coe_one]
    ring_nf
  -- the value of the REGROW criterion
  have h_val : ⨅ θ ∈ Θ₁, (∫ᵉ y, ENNReal.log (Ef y) ∂(κ θ) - (f θ : EReal)) = (d : EReal) - f₁ :=
    le_antisymm ((h_upper Ef hE).trans (by rw [hE_log])) (le_iInf₂ h_lower)
  have h_sup : ⨆ (E : 𝓨 → ℝ≥0∞) (_ : IsEVar E S),
      ⨅ θ ∈ Θ₁, (∫ᵉ y, ENNReal.log (E y) ∂(κ θ) - (f θ : EReal)) = (d : EReal) - f₁ := by
    refine le_antisymm (iSup₂_le fun E hE' ↦ (h_upper E hE').trans ?_)
      (h_val ▸ le_iSup₂_of_le Ef hE le_rfl)
    refine EReal.sub_le_sub ?_ le_rfl
    rw [← hd, ← h_dual Q]
    exact hE'.eintegral_log_le_maxEPower Q
  refine ⟨P₀, hP₀μ, hP₀1, h_inf.symm, hE, h_val.trans h_sup.symm, ?_, ?_, h_last⟩
  · rw [h_sup, ← h_inf, hd]
  · intro E hE' hE_val
    refine h_uniq E hE' (le_antisymm ?_ ?_)
    · rw [hE_log, ← hd, ← h_dual Q]
      exact hE'.eintegral_log_le_maxEPower Q
    · have h := (hE_val.trans h_sup).symm.le.trans (h_upper E hE')
      rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
        ← EReal.coe_sub, ← EReal.coe_add, sub_add_cancel] at h
      rwa [hE_log]

end Grunwald2024Safe
