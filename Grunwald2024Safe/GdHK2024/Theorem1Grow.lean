/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs
import Grunwald2024Safe.GdHK2024.Theorem1Regrow

/-!
# Theorem 1, first generalisation: the GROW e-variable

For a composite alternative `{P_θ : θ ∈ Θ₁}` and no prior on it, the GROW e-variable maximizes the
worst-case growth `inf_{θ ∈ Θ₁} E_θ [log E]` (16). If the smallest divergence between the Bayes
marginals of the alternative and of the null, the joint information projection, is attained at a
prior `W₁*` on the alternative, then the GROW e-variable is the Bayes factor `p_{W₁*} / p₀*`, with
`P₀*` the reverse information projection of `P_{W₁*}` on the null.

## Main statements

* `Grunwald2024Safe.theorem_1_grow`: [GdHK24, Theorem 1, first generalisation, (16)].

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

/-- **The GROW e-variable** [GdHK24, Theorem 1, first generalisation, (16)]. Let the family `κ`
have densities with respect to `μ`, let the members `P_θ`, `θ ∈ Θ₁`, of the alternative have full
support and finite divergences `D(P_θ ‖ P_θ')` between them, and let the prior `W₁*` on `Θ₁`
attain the smallest divergence between the Bayes marginals of the alternative and of the null,
`inf_{W₁, W₀} D(P_{W₁} ‖ P_{W₀}) = inf_{W₀} D(P_{W₁*} ‖ P_{W₀})`, which is finite. Then there is a
sub-probability measure `P₀*` with density `p₀*` and
`D(P_{W₁*} ‖ P₀*) = inf_{W₀} D(P_{W₁*} ‖ P_{W₀})` such that

* `E* = p_{W₁*} / p₀*` is an e-variable for the null `{P_θ : θ ∈ Θ₀}`;
* `E*` is GROW: `inf_{θ ∈ Θ₁} E_θ [log E*] = sup_E inf_{θ ∈ Θ₁} E_θ [log E] = D(P_{W₁*} ‖ P₀*)`;
* every GROW e-variable is equal to `E*` almost everywhere;
* if `D(P_{W₁*} ‖ P₀*) = D(P_{W₁*} ‖ P_{W₀*})` for a prior `W₀*` on `Θ₀`, then `P₀* = P_{W₀*}`.

The data space is countably generated, and essential uniqueness is stated `μ`-almost
everywhere. -/
theorem theorem_1_grow (hκ : ∀ θ, κ θ ≪ μ) (hΘ₀ : MeasurableSet Θ₀) (hΘ₁ : MeasurableSet Θ₁)
    (h_kl : ∀ θ ∈ Θ₁, ∀ θ' ∈ Θ₁, klDiv (κ θ) (κ θ') ≠ ∞) (h_supp : ∀ θ ∈ Θ₁, μ ≪ κ θ)
    {W₁ : Measure Θ} (hW₁ : W₁ ∈ priors Θ₁)
    (h_min : ⨅ W ∈ priors Θ₁, ⨅ W₀ ∈ priors Θ₀, klIntegral (κ ∘ₘ W) (κ ∘ₘ W₀) =
      ⨅ W₀ ∈ priors Θ₀, klIntegral (κ ∘ₘ W₁) (κ ∘ₘ W₀))
    (h_fin : ⨅ W₀ ∈ priors Θ₀, klIntegral (κ ∘ₘ W₁) (κ ∘ₘ W₀) ≠ ⊤) :
    ∃ P₀ : Measure 𝓨, P₀ ≪ μ ∧ P₀ Set.univ ≤ 1 ∧
      klIntegral (κ ∘ₘ W₁) P₀ = ⨅ W₀ ∈ priors Θ₀, klIntegral (κ ∘ₘ W₁) (κ ∘ₘ W₀) ∧
      IsEVar (fun y ↦ (κ ∘ₘ W₁).rnDeriv μ y / P₀.rnDeriv μ y) (κ '' Θ₀) ∧
      ⨅ θ ∈ Θ₁, ∫ᵉ y, ENNReal.log ((κ ∘ₘ W₁).rnDeriv μ y / P₀.rnDeriv μ y) ∂(κ θ) =
        ⨆ (E : 𝓨 → ℝ≥0∞) (_ : IsEVar E (κ '' Θ₀)), ⨅ θ ∈ Θ₁, ∫ᵉ y, ENNReal.log (E y) ∂(κ θ) ∧
      (⨆ (E : 𝓨 → ℝ≥0∞) (_ : IsEVar E (κ '' Θ₀)), ⨅ θ ∈ Θ₁, ∫ᵉ y, ENNReal.log (E y) ∂(κ θ)) =
        klIntegral (κ ∘ₘ W₁) P₀ ∧
      (∀ E : 𝓨 → ℝ≥0∞, IsEVar E (κ '' Θ₀) →
        ⨅ θ ∈ Θ₁, ∫ᵉ y, ENNReal.log (E y) ∂(κ θ) =
          ⨆ (E' : 𝓨 → ℝ≥0∞) (_ : IsEVar E' (κ '' Θ₀)), ⨅ θ ∈ Θ₁, ∫ᵉ y, ENNReal.log (E' y) ∂(κ θ) →
        E =ᵐ[μ] fun y ↦ (κ ∘ₘ W₁).rnDeriv μ y / P₀.rnDeriv μ y) ∧
      ∀ W₀ ∈ priors Θ₀, klIntegral (κ ∘ₘ W₁) P₀ = klIntegral (κ ∘ₘ W₁) (κ ∘ₘ W₀) →
        P₀ = κ ∘ₘ W₀ := by
  have h := theorem_1_regrow hκ hΘ₀ hΘ₁ h_kl h_supp (f := fun _ ↦ 0) measurable_const
    ⟨0, fun _ _ ↦ by simp⟩ hW₁ (by simpa using h_min) h_fin
  simpa using h

end Grunwald2024Safe
