/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs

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
  sorry

end Grunwald2024Safe
