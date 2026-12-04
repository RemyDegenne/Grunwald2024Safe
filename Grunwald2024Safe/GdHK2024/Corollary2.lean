/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs
public import Grunwald2024Safe.ForLMLExplore.EValues.EffectiveSet.BayesMixture
public import Grunwald2024Safe.ForLMLExplore.EValues.Numeraire.Minimizer

/-!
# Corollary 2: the GRO e-variable is the only Bayes factor with numerator `q`

In the setting of Theorem 1, a Bayes factor `q / p_{W₀}` against a prior `W₀` on the null is an
e-variable only if `P_{W₀}` is the reverse information projection: `W₀` then attains the smallest
divergence `inf_W D(Q ‖ P_W)`, essentially uniquely, and it is essentially the only prior whose
Bayes factor is an e-variable.

## Main statements

* `Grunwald2024Safe.corollary_2`: [GdHK24, Corollary 2].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Grunwald2024Safe

variable {Θ 𝓨 : Type*} {mΘ : MeasurableSpace Θ} {m𝓨 : MeasurableSpace 𝓨}
  {κ : Kernel Θ 𝓨} [IsMarkovKernel κ] {μ : Measure 𝓨} [SigmaFinite μ] {Θ₀ : Set Θ}
  {Q : Measure 𝓨} [IsProbabilityMeasure Q]

/-- **The GRO e-variable is the only Bayes factor with numerator `q`** [GdHK24, Corollary 2]. In
the setting of `theorem_1`, let `W₀` be a prior on `Θ₀` whose Bayes factor `q / p_{W₀}` is an
e-variable. Then

* `P_{W₀}` is the measure `P₀*` of Theorem 1: every sub-probability measure `P₀ ≪ μ` whose
  likelihood ratio `q / p₀` is an e-variable and with `D(Q ‖ P₀) = inf_W D(Q ‖ P_W)` is `P_{W₀}`;
  so if `P_{W₀}` is not `P₀*`, then `q / p_{W₀}` is not an e-variable;
* (a) `W₀` attains `min_W D(Q ‖ P_W)`, essentially uniquely: every prior `W` attaining it has
  `P_W = P_{W₀}`;
* (b) every prior `W` on `Θ₀` whose Bayes factor `q / p_W` is an e-variable has `P_W = P_{W₀}`. -/
theorem corollary_2 (hκ : ∀ θ, κ θ ≪ μ) (hΘ₀ : MeasurableSet Θ₀) (hQμ : Q ≪ μ) (hμQ : μ ≪ Q)
    (h_fin : ⨅ W ∈ priors Θ₀, klIntegral Q (κ ∘ₘ W) ≠ ⊤) {W₀ : Measure Θ} (hW₀ : W₀ ∈ priors Θ₀)
    (hE : IsEVar (fun y ↦ Q.rnDeriv μ y / (κ ∘ₘ W₀).rnDeriv μ y) (κ '' Θ₀)) :
    (∀ P₀ : Measure 𝓨, P₀ ≪ μ → P₀ Set.univ ≤ 1 →
      IsEVar (fun y ↦ Q.rnDeriv μ y / P₀.rnDeriv μ y) (κ '' Θ₀) →
      klIntegral Q P₀ = ⨅ W ∈ priors Θ₀, klIntegral Q (κ ∘ₘ W) → P₀ = κ ∘ₘ W₀) ∧
    klIntegral Q (κ ∘ₘ W₀) = ⨅ W ∈ priors Θ₀, klIntegral Q (κ ∘ₘ W) ∧
    (∀ W ∈ priors Θ₀, klIntegral Q (κ ∘ₘ W) = ⨅ W' ∈ priors Θ₀, klIntegral Q (κ ∘ₘ W') →
      κ ∘ₘ W = κ ∘ₘ W₀) ∧
    ∀ W ∈ priors Θ₀, IsEVar (fun y ↦ Q.rnDeriv μ y / (κ ∘ₘ W).rnDeriv μ y) (κ '' Θ₀) →
      κ ∘ₘ W = κ ∘ₘ W₀ := by
  set S := κ '' Θ₀
  have hS : ∀ P ∈ S, P Set.univ ≤ 1 := by
    rintro _ ⟨θ, -, rfl⟩
    exact prob_le_one
  have hSμ : ∀ P ∈ S, P ≪ μ := by
    rintro _ ⟨θ, -, rfl⟩
    exact hκ θ
  have h_dual : maxEPower Q S = ⨅ W ∈ priors Θ₀, klIntegral Q (κ ∘ₘ W) :=
    maxEPower_image_eq_iInf_klIntegral_comp (fun θ _ ↦ hκ θ) (fun θ _ ↦ prob_le_one) hΘ₀
  have h_top : maxEPower Q S ≠ ⊤ := h_dual ▸ h_fin
  have hR_kl : maxEPower Q S = klIntegral Q (ripr Q S) := by
    rw [maxEPower_def]
    exact maxUtility_eq_klIntegral_ripr hS
  -- a Bayes marginal is the reverse information projection as soon as its Bayes factor is an
  -- e-variable
  have h_ripr (W : Measure Θ) (hW : W ∈ priors Θ₀)
      (hEW : IsEVar (fun y ↦ Q.rnDeriv μ y / (κ ∘ₘ W).rnDeriv μ y) S) : ripr Q S = κ ∘ₘ W := by
    obtain ⟨hW, hWΘ₀⟩ := hW
    have hW_mem : κ ∘ₘ W ∈ effectiveSet S := comp_mem_effectiveSet_image prob_le_one hWΘ₀
    refine ripr_eq_of_isEVar_div_rnDeriv hS hQμ hμQ
      (absolutelyContinuous_of_mem_effectiveSet hW_mem hSμ) hEW ?_ h_top
    rw [maxEPower_def]
    exact maxUtility_le_klIntegral_of_mem_effectiveSet hS hW_mem
  have hR₀ : ripr Q S = κ ∘ₘ W₀ := h_ripr W₀ hW₀ hE
  refine ⟨fun P₀ hP₀μ hP₀ hEP₀ h_kl ↦ ?_, ?_, fun W hW h_kl ↦ ?_, fun W hW hEW ↦ ?_⟩
  · have : IsFiniteMeasure P₀ := ⟨hP₀.trans_lt ENNReal.one_lt_top⟩
    rw [← hR₀]
    exact (ripr_eq_of_isEVar_div_rnDeriv hS hQμ hμQ hP₀μ hEP₀ (h_dual.trans h_kl.symm).le
      h_top).symm
  · rw [← hR₀, ← hR_kl, h_dual]
  · obtain ⟨hW, hWΘ₀⟩ := hW
    have hW_mem : κ ∘ₘ W ∈ effectiveSet S := comp_mem_effectiveSet_image prob_le_one hWΘ₀
    rw [← hR₀]
    exact (ripr_eq_of_klIntegral_le_maxEPower hS hW_mem
      ((absolutelyContinuous_of_mem_effectiveSet hW_mem hSμ).trans hμQ)
      (h_kl.trans h_dual.symm).le h_top).symm
  · rw [← hR₀, h_ripr W hW hEW]

end Grunwald2024Safe
