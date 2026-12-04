/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs
import Grunwald2024Safe.ForLMLExplore.InformationTheory.KullbackLeibler.MixtureSegment
import Grunwald2024Safe.ForLMLExplore.InformationTheory.KullbackLeibler.RedundancyCapacity
import LMLExplore.Data.EReal.Operations
import LMLExplore.EValues.KLInf

/-!
# Equation (22): REGROW for a simple null is the redundancy–capacity theorem

For a simple null `{P₀}` and the offset `f(θ) = D(P_θ ‖ P₀)`, the growth of the GRO e-variable of
`θ`, the REGROW e-variable is `p_{W₁*} / p₀`, and its optimality is the redundancy–capacity theorem
of information theory: `p_{W₁*}` minimizes the worst-case redundancy `sup_θ D(P_θ ‖ P)` over the
sub-probability measures `P`, and the minimax redundancy is the capacity
`sup_{W₁} E_{θ ∼ W₁} [D(P_θ ‖ P_{W₁})]`.

## Main statements

* `Grunwald2024Safe.equation_22`: [GdHK24, (22)].

## Implementation notes

The proof does not go through the REGROW theorem (`Grunwald2024Safe.theorem_1_regrow`) and the
e-variables `q / p₀` of (9), as the paper does: it is the redundancy–capacity theorem of
`InformationTheory.iInf_iSup_klDiv_eq_lintegral`. By the compensation identity
(`InformationTheory.lintegral_klDiv_eq_lintegral_klDiv_comp_add`), the criterion
`D(P_{W₁} ‖ P_θ₀) - E_{θ ∼ W₁} [D(P_θ ‖ P_θ₀)]` that `W₁*` minimizes is minus the mutual
information `E_{θ ∼ W₁} [D(P_θ ‖ P_{W₁})]`, so `W₁*` attains the capacity. The divergences
`D(P_θ ‖ P)` to a sub-probability measure `P` are at least Mathlib's `klDiv`, which carries the mass
correction, so the minimax redundancy over sub-probability measures is that over probability
measures.

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

namespace Grunwald2024Safe

variable {Θ 𝓨 : Type*} {mΘ : MeasurableSpace Θ} {m𝓨 : MeasurableSpace 𝓨}
  [MeasurableSpace.CountablyGenerated 𝓨]
  {κ : Kernel Θ 𝓨} [IsMarkovKernel κ] {μ : Measure 𝓨} [SigmaFinite μ] {Θ₁ : Set Θ}

/-- **The redundancy–capacity theorem** [GdHK24, (22)]. In the setting of `theorem_1_regrow` with
the simple null `{P_θ₀}` and the offset `f(θ) = D(P_θ ‖ P_θ₀)`, bounded on `Θ₁`: if the prior `W₁*`
on `Θ₁` attains `inf_{W₁} (D(P_{W₁} ‖ P_θ₀) - E_{θ ∼ W₁} [D(P_θ ‖ P_θ₀)])`, which is finite, then

`sup_{θ ∈ Θ₁} D(P_θ ‖ P_{W₁*}) = inf_P sup_{θ ∈ Θ₁} D(P_θ ‖ P)
  = sup_{W₁} E_{θ ∼ W₁} [D(P_θ ‖ P_{W₁})]`,

where `P` ranges over the sub-probability measures with a density with respect to `μ`, the `q` of
the paper, and `W₁` over the priors on `Θ₁`. The expectation `E_θ [-log (q / p_θ)]` of the paper
is the divergence `D(P_θ ‖ P)`.

The proof does not use the full support of the `P_θ`, `θ ∈ Θ₁` (`h_supp`), the finiteness of
`D(P_{W₁*} ‖ P_θ₀)` (`h_fin`, which follows from `hf_bdd`) or the σ-finiteness of `μ`; they are
kept since the statement is frozen. -/
theorem equation_22 (hκ : ∀ θ, κ θ ≪ μ) (hΘ₁ : MeasurableSet Θ₁)
    (h_kl : ∀ θ ∈ Θ₁, ∀ θ' ∈ Θ₁, klDiv (κ θ) (κ θ') ≠ ∞) (h_supp : ∀ θ ∈ Θ₁, μ ≪ κ θ)
    {θ₀ : Θ} (hf_bdd : ∃ C, ∀ θ ∈ Θ₁, klDiv (κ θ) (κ θ₀) ≤ C ∧ C ≠ ∞)
    {W₁ : Measure Θ} (hW₁ : W₁ ∈ priors Θ₁)
    (h_min : ⨅ W ∈ priors Θ₁,
        (klIntegral (κ ∘ₘ W) (κ θ₀) - ((∫⁻ θ, klDiv (κ θ) (κ θ₀) ∂W : ℝ≥0∞) : EReal)) =
      klIntegral (κ ∘ₘ W₁) (κ θ₀) - ((∫⁻ θ, klDiv (κ θ) (κ θ₀) ∂W₁ : ℝ≥0∞) : EReal))
    (h_fin : klIntegral (κ ∘ₘ W₁) (κ θ₀) ≠ ⊤) :
    ⨆ θ ∈ Θ₁, klIntegral (κ θ) (κ ∘ₘ W₁) =
      ⨅ (P : Measure 𝓨) (_ : P ≪ μ) (_ : P Set.univ ≤ 1), ⨆ θ ∈ Θ₁, klIntegral (κ θ) P ∧
    ⨅ (P : Measure 𝓨) (_ : P ≪ μ) (_ : P Set.univ ≤ 1), ⨆ θ ∈ Θ₁, klIntegral (κ θ) P =
      ⨆ W ∈ priors Θ₁, ((∫⁻ θ, klDiv (κ θ) (κ ∘ₘ W) ∂W : ℝ≥0∞) : EReal) := by
  -- The statement is frozen: the full support of the `P_θ`, the finiteness of `D(P_{W₁*} ‖ P_θ₀)`
  -- (a consequence of `hf_bdd`) and the σ-finiteness of `μ` are not needed.
  have _ := h_supp
  have _ := h_fin
  have _ := ‹SigmaFinite μ›
  obtain ⟨hW₁_prob, hW₁Θ₁⟩ := hW₁
  obtain ⟨Cb, hCb⟩ := hf_bdd
  have hΘ₁_ne : Θ₁.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [h] at hW₁Θ₁
  have hCb_top : Cb ≠ ∞ := (hCb _ hΘ₁_ne.some_mem).2
  set Q := κ ∘ₘ W₁ with hQ
  set C := ∫⁻ θ, klDiv (κ θ) Q ∂W₁ with hC
  -- by the compensation identity, the criterion of `h_min` is minus the mutual information
  have h_val : ∀ W ∈ priors Θ₁, klIntegral (κ ∘ₘ W) (κ θ₀) -
      ((∫⁻ θ, klDiv (κ θ) (κ θ₀) ∂W : ℝ≥0∞) : EReal) =
      -((∫⁻ θ, klDiv (κ θ) (κ ∘ₘ W) ∂W : ℝ≥0∞) : EReal) := by
    rintro W ⟨hW_prob, hWΘ₁⟩
    have h_le : ∫⁻ θ, klDiv (κ θ) (κ θ₀) ∂W ≤ Cb := by
      calc ∫⁻ θ, klDiv (κ θ) (κ θ₀) ∂W
      _ ≤ ∫⁻ _, Cb ∂W := by
        refine lintegral_mono_ae ?_
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hWΘ₁] with θ hθ
        exact (hCb θ (by simpa using hθ)).1
      _ = Cb := by simp
    have h_comp := lintegral_klDiv_eq_lintegral_klDiv_comp_add (κ := κ) W (κ θ₀)
    have h_top := ne_top_of_le_ne_top hCb_top h_le
    rw [h_comp] at h_top
    obtain ⟨hI, hK⟩ := ENNReal.add_ne_top.1 h_top
    rw [klIntegral_eq_klDiv (by simp), h_comp]
    generalize ∫⁻ θ, klDiv (κ θ) (κ ∘ₘ W) ∂W = I at hI ⊢
    generalize klDiv (κ ∘ₘ W) (κ θ₀) = K at hK ⊢
    lift I to ℝ≥0 using hI
    lift K to ℝ≥0 using hK
    simp only [← ENNReal.coe_add, EReal.coe_nnreal_eq_coe_real]
    rw [← EReal.coe_sub, ← EReal.coe_neg, EReal.coe_eq_coe_iff]
    push_cast
    ring
  -- `W₁*` maximizes the mutual information over the priors on `Θ₁`
  have h_max : ∀ W : Measure Θ, IsProbabilityMeasure W → W Θ₁ᶜ = 0 →
      ∫⁻ θ, klDiv (κ θ) (κ ∘ₘ W) ∂W ≤ C := by
    intro W hW_prob hWΘ₁
    have h := iInf₂_le (f := fun W (_ : W ∈ priors Θ₁) ↦ klIntegral (κ ∘ₘ W) (κ θ₀) -
      ((∫⁻ θ, klDiv (κ θ) (κ θ₀) ∂W : ℝ≥0∞) : EReal)) W ⟨hW_prob, hWΘ₁⟩
    rw [h_min, h_val W₁ ⟨hW₁_prob, hW₁Θ₁⟩, h_val W ⟨hW_prob, hWΘ₁⟩, EReal.neg_le_neg_iff] at h
    exact_mod_cast h
  -- the divergences to the Bayes marginal of `W₁*` are finite
  have h_kl' : ∀ θ ∈ Θ₁, klDiv (κ θ) Q ≠ ∞ := fun θ hθ ↦ klDiv_comp_ne_top <| by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hW₁Θ₁] with θ' hθ'
    exact h_kl θ hθ θ' (by simpa using hθ')
  -- the redundancy of `P_{W₁*}` is the capacity
  have h_sup : ⨆ θ ∈ Θ₁, klIntegral (κ θ) Q = (C : EReal) := by
    calc ⨆ θ ∈ Θ₁, klIntegral (κ θ) Q
    _ = ⨆ θ ∈ Θ₁, ((klDiv (κ θ) Q : ℝ≥0∞) : EReal) :=
      biSup_congr fun θ _ ↦ klIntegral_eq_klDiv (by simp)
    _ = ((⨆ θ ∈ Θ₁, klDiv (κ θ) Q : ℝ≥0∞) : EReal) := (EReal.coe_ennreal_biSup hΘ₁_ne _).symm
    _ = C := by rw [iSup_klDiv_comp_eq_lintegral hΘ₁ hW₁Θ₁ h_max h_kl']
  -- the redundancy of every sub-probability measure is at least the capacity
  have h_lower : ∀ P : Measure 𝓨, P Set.univ ≤ 1 → (C : EReal) ≤ ⨆ θ ∈ Θ₁, klIntegral (κ θ) P := by
    intro P hP1
    have : IsFiniteMeasure P := ⟨hP1.trans_lt ENNReal.one_lt_top⟩
    have h_le : ∀ θ, ((klDiv (κ θ) P : ℝ≥0∞) : EReal) ≤ klIntegral (κ θ) P := by
      intro θ
      rw [coe_klDiv_eq_klIntegral_add_sub, probReal_univ (μ := κ θ)]
      have hP1' : P.real Set.univ ≤ 1 := by
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hP1)
      induction klIntegral (κ θ) P using EReal.rec with
      | bot => simp
      | top => simp
      | coe x =>
        rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
    calc (C : EReal)
    _ ≤ ((⨆ θ ∈ Θ₁, klDiv (κ θ) P : ℝ≥0∞) : EReal) :=
      EReal.coe_ennreal_le_coe_ennreal_iff.2 (lintegral_klDiv_comp_le_iSup_klDiv W₁ hW₁Θ₁ P)
    _ = ⨆ θ ∈ Θ₁, ((klDiv (κ θ) P : ℝ≥0∞) : EReal) := EReal.coe_ennreal_biSup hΘ₁_ne _
    _ ≤ ⨆ θ ∈ Θ₁, klIntegral (κ θ) P := iSup₂_mono fun θ _ ↦ h_le θ
  have hQμ : Q ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_
    have h0 : ∀ θ, κ θ s = 0 := fun θ ↦ hκ θ hμs
    simp [hQ, Measure.bind_apply hs κ.aemeasurable, h0]
  have h_inf : ⨅ (P : Measure 𝓨) (_ : P ≪ μ) (_ : P Set.univ ≤ 1), ⨆ θ ∈ Θ₁,
      klIntegral (κ θ) P = (C : EReal) := by
    refine le_antisymm ?_ (le_iInf₂ fun P _ ↦ le_iInf fun hP1 ↦ h_lower P hP1)
    exact (iInf₂_le_of_le Q hQμ (iInf_le_of_le (by simp) le_rfl)).trans h_sup.le
  refine ⟨h_sup.trans h_inf.symm, h_inf.trans (le_antisymm ?_ ?_)⟩
  · exact le_iSup₂_of_le (f := fun W (_ : W ∈ priors Θ₁) ↦
      ((∫⁻ θ, klDiv (κ θ) (κ ∘ₘ W) ∂W : ℝ≥0∞) : EReal)) W₁ ⟨hW₁_prob, hW₁Θ₁⟩ le_rfl
  · exact iSup₂_le fun W hW ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 (h_max W hW.1 hW.2)

end Grunwald2024Safe
