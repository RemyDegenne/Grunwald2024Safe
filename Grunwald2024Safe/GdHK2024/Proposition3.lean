/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs

/-!
# Proposition 3: GROW for one-sided tests with a monotone likelihood ratio

For a one-parameter family with a monotone likelihood ratio, testing `θ ≤ δ⁻` against a minimum
relevant effect `θ ≥ δ⁺`, the GROW e-variable is the likelihood ratio `p_{δ⁺} / p_{δ⁻}` between the
two boundary parameters.

## Main statements

* `Grunwald2024Safe.proposition_3`: [GdHK24, Proposition 3, (18)].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Grunwald2024Safe

variable {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨} {μ : Measure 𝓨} [SigmaFinite μ]

/-- **GROW under a monotone likelihood ratio** [GdHK24, Proposition 3, (18)]. Let `P_θ`,
`θ ∈ Θ ⊆ ℝ`, be probability measures with positive finite densities `p θ` with respect to `μ`, with
a monotone likelihood ratio in a statistic `t`. For `δ⁻ < δ⁺` in `Θ`, the null
`Θ₀ = {θ ∈ Θ : θ ≤ δ⁻}` and the alternative `Θ₁ = {θ ∈ Θ : θ ≥ δ⁺}` (18), the likelihood ratio
`E* = p_{δ⁺} / p_{δ⁻}` is an e-variable for the null, and it is GROW:
`inf_{θ ∈ Θ₁} E_θ [log E*] = sup_E inf_{θ ∈ Θ₁} E_θ [log E] = D(P_{δ⁺} ‖ P_{δ⁻})`.

The paper takes `Θ` connected; the densities are positive and finite here so that the likelihood
ratio is defined everywhere. The value `D(P_{δ⁺} ‖ P_{δ⁻})` is (42) of the proof. -/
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
  sorry

end Grunwald2024Safe
