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
# Theorem 1, simplest version: the GRO e-variable

For an alternative `Q` with full support and a composite null `{P_θ : θ ∈ Θ₀}` at finite
divergence from `Q`, the reverse information projection `P₀*` of `Q` on the Bayes marginals of
the null gives the e-variable `E* = q / p₀*`, which maximizes the expected logarithm under `Q`
among all e-variables, essentially uniquely, with value `inf_W D(Q ‖ P_W) = D(Q ‖ P₀*)`.

## Main statements

* `Grunwald2024Safe.theorem_1`: [GdHK24, Theorem 1].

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

/-- **The GRO e-variable** [GdHK24, Theorem 1, (10), (11)]. Let the family `κ` have densities
with respect to `μ`, and let `Q` be a probability measure with full support: its density `q` with
respect to `μ` is positive `μ`-almost everywhere (`μ ≪ Q`). If the smallest divergence
`inf_W D(Q ‖ P_W)` from `Q` to the Bayes marginals `P_W = κ ∘ₘ W` of the priors `W` on `Θ₀` is
finite, then there is a sub-probability measure `P₀*` with density `p₀*` such that

* `E* = q / p₀*` is an e-variable for the null `{P_θ : θ ∈ Θ₀}` (10);
* `sup_E E_Q [log E] = E_Q [log E*] = inf_W D(Q ‖ P_W) = D(Q ‖ P₀*)` (11);
* every e-variable `E` with `E_Q [log E] = E_Q [log E*]` is equal to `E*` almost everywhere;
* if the infimum is attained at a prior `W₀*`, `D(Q ‖ P₀*) = D(Q ‖ P_{W₀*})`, then
  `P₀* = P_{W₀*}`.

Essential uniqueness is stated `μ`-almost everywhere, which implies the paper's `P_θ`-almost
surely for every `θ`. -/
theorem theorem_1 (hκ : ∀ θ, κ θ ≪ μ) (hΘ₀ : MeasurableSet Θ₀) (hQμ : Q ≪ μ) (hμQ : μ ≪ Q)
    (h_fin : ⨅ W ∈ priors Θ₀, klIntegral Q (κ ∘ₘ W) ≠ ⊤) :
    ∃ P₀ : Measure 𝓨, P₀ ≪ μ ∧ P₀ Set.univ ≤ 1 ∧
      IsEVar (fun y ↦ Q.rnDeriv μ y / P₀.rnDeriv μ y) (κ '' Θ₀) ∧
      (⨆ (E : 𝓨 → ℝ≥0∞) (_ : IsEVar E (κ '' Θ₀)), ∫ᵉ y, ENNReal.log (E y) ∂Q) =
        ∫ᵉ y, ENNReal.log (Q.rnDeriv μ y / P₀.rnDeriv μ y) ∂Q ∧
      ∫ᵉ y, ENNReal.log (Q.rnDeriv μ y / P₀.rnDeriv μ y) ∂Q =
        ⨅ W ∈ priors Θ₀, klIntegral Q (κ ∘ₘ W) ∧
      ⨅ W ∈ priors Θ₀, klIntegral Q (κ ∘ₘ W) = klIntegral Q P₀ ∧
      (∀ E : 𝓨 → ℝ≥0∞, IsEVar E (κ '' Θ₀) →
        ∫ᵉ y, ENNReal.log (E y) ∂Q = ∫ᵉ y, ENNReal.log (Q.rnDeriv μ y / P₀.rnDeriv μ y) ∂Q →
        E =ᵐ[μ] fun y ↦ Q.rnDeriv μ y / P₀.rnDeriv μ y) ∧
      ∀ W ∈ priors Θ₀, klIntegral Q P₀ = klIntegral Q (κ ∘ₘ W) → P₀ = κ ∘ₘ W := by
  set S := κ '' Θ₀
  have hS : ∀ P ∈ S, P Set.univ ≤ 1 := by
    rintro _ ⟨θ, -, rfl⟩
    exact prob_le_one
  have hSμ : ∀ P ∈ S, P ≪ μ := by
    rintro _ ⟨θ, -, rfl⟩
    exact hκ θ
  -- the largest e-power is the infimum of the divergence over the Bayes marginals
  have h_dual : maxEPower Q S = ⨅ W ∈ priors Θ₀, klIntegral Q (κ ∘ₘ W) :=
    maxEPower_image_eq_iInf_klIntegral_comp (fun θ _ ↦ hκ θ) (fun θ _ ↦ prob_le_one) hΘ₀
  have h_top : maxEPower Q S ≠ ⊤ := h_dual ▸ h_fin
  -- `P₀*` is the reverse information projection, whose divergence is the largest e-power
  set R := ripr Q S
  have hR : R ∈ effectiveSet S := ripr_mem_effectiveSet Q hS
  have hRμ : R ≪ μ := absolutelyContinuous_of_mem_effectiveSet hR hSμ
  have hR_kl : maxEPower Q S = klIntegral Q R := by
    rw [maxEPower_def]
    exact maxUtility_eq_klIntegral_ripr hS
  have hQR : Q ≪ R := absolutelyContinuous_of_klIntegral_ne_top (hR_kl ▸ h_top)
  -- `E* = q / p₀*` is the numeraire, `Q`-almost surely and so `μ`-almost everywhere
  have hN := isNumeraire_numeraire Q hS
  have h_div : (fun y ↦ Q.rnDeriv μ y / R.rnDeriv μ y) =ᵐ[Q] Q.rnDeriv R :=
    hQR.ae_le (Measure.rnDeriv_eq_div hQμ hRμ).symm
  have hE_eq : (fun y ↦ Q.rnDeriv μ y / R.rnDeriv μ y) =ᵐ[Q] numeraire Q S :=
    h_div.trans (rnDeriv_ripr hS ((isEVar_numeraire Q hS).ae_ne_top_of_maxEPower_ne_top hS h_top))
  have hE_eqμ : numeraire Q S =ᵐ[μ] fun y ↦ Q.rnDeriv μ y / R.rnDeriv μ y := hμQ.ae_le hE_eq.symm
  have hE : IsEVar (fun y ↦ Q.rnDeriv μ y / R.rnDeriv μ y) S :=
    hN.isEVar.congr (by fun_prop) fun P hP ↦ (hSμ P hP).ae_le hE_eqμ
  have h_log : ∫ᵉ y, ENNReal.log (Q.rnDeriv μ y / R.rnDeriv μ y) ∂Q = maxEPower Q S := by
    rw [maxEPower_eq_eintegral_numeraire hS]
    refine eintegral_congr_ae ?_
    filter_upwards [hE_eq] with y hy
    rw [hy]
  refine ⟨R, hRμ, ripr_univ_le_one Q, hE, ?_, h_log.trans h_dual, h_dual.symm.trans hR_kl, ?_, ?_⟩
  · refine le_antisymm (iSup₂_le fun E hE' ↦ ?_) (le_iSup₂_of_le _ hE le_rfl)
    rw [h_log]
    exact hE'.eintegral_log_le_maxEPower Q
  · intro E hE' hE_log
    have h := hE'.ae_eq_numeraire_of_maxEPower_le hS (by rw [hE_log, h_log]) h_top
    exact hμQ.ae_le (h.trans hE_eq.symm :)
  · intro W ⟨hW, hWΘ₀⟩ h_kl
    have hW_mem : κ ∘ₘ W ∈ effectiveSet S := comp_mem_effectiveSet_image prob_le_one hWΘ₀
    exact ripr_eq_of_klIntegral_le_maxEPower hS hW_mem
      ((absolutelyContinuous_of_mem_effectiveSet hW_mem hSμ).trans hμQ) (by rw [← h_kl, hR_kl])
      h_top

end Grunwald2024Safe
