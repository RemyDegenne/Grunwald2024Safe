/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs

/-!
# Theorem 1 in full generality: coarsenings and convex sets of priors

The full version of Theorem 1 allows the e-variable to depend on the data `Y` only through a
coarsening `V = g(Y)`, and replaces the priors on the alternative by a convex set `𝒲₁` of priors.
If the smallest relative growth gap is the same for the data and for the coarsening, and is attained
on the coarsening at a prior `W₁*` of `𝒲₁` (25), then the REGROW e-variable relative to the offset
`f` and to `𝒲₁` is the Bayes factor `p'_{W₁*}(V) / p'₀*(V)` of the coarsened data (26), (27). This
is the version that applies to the t-test, where the infimum over the data is not attained.

## Main statements

* `Grunwald2024Safe.theorem_1_full`: [GdHK24, Theorem 1, full generality, (25)–(27)].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace Grunwald2024Safe

variable {Θ 𝓨 𝓥 : Type*} {mΘ : MeasurableSpace Θ} {m𝓨 : MeasurableSpace 𝓨}
  {m𝓥 : MeasurableSpace 𝓥} [MeasurableSpace.CountablyGenerated 𝓥]
  {κ : Kernel Θ 𝓨} [IsMarkovKernel κ] {ν : Measure 𝓥} [SigmaFinite ν] {Θ₀ Θ₁ : Set Θ}

/-- **Theorem 1 in full generality** [GdHK24, Theorem 1, full generality, (25)–(27)]. Let the
members `P_θ`, `θ ∈ Θ₁`, of the alternative
have finite divergences `D(P_θ ‖ P_θ')` between them, let `V = g(Y)` be a coarsening of the data
whose laws `P_θ^[V]` have densities with respect to `ν`, with full support for `θ ∈ Θ₁`, let the
offset `f` be measurable and bounded on `Θ₁`, `f(W) = ∫ f dW`, and let `𝒲₁` be a convex set of
priors on `Θ₁`. Assume (25): the prior `W₁*` of `𝒲₁` satisfies
`inf_{W₁ ∈ 𝒲₁} inf_{W₀} (D(P_{W₁} ‖ P_{W₀}) - f(W₁))
  = inf_{W₁ ∈ 𝒲₁} inf_{W₀} (D(P_{W₁}^[V] ‖ P_{W₀}^[V]) - f(W₁))
  = inf_{W₀} D(P_{W₁*}^[V] ‖ P_{W₀}^[V]) - f(W₁*)`, which is finite.
Then there is a sub-probability measure `P₀*^[V]` on the coarsening, with density `p'₀*` and
`D(P_{W₁*}^[V] ‖ P₀*^[V]) = inf_{W₀} D(P_{W₁*}^[V] ‖ P_{W₀}^[V])` (see erratum E3), such that

* `E^f = p'_{W₁*}(V) / p'₀*(V)` (26) is an e-variable for the null `{P_θ : θ ∈ Θ₀}`;
* `E^f` is REGROW relative to `f` and `𝒲₁` (27): `inf_{W ∈ 𝒲₁} (E_{P_W} [log E^f] - f(W)) =
  sup_E inf_{W ∈ 𝒲₁} (E_{P_W} [log E] - f(W)) = D(P_{W₁*}^[V] ‖ P₀*^[V]) - f(W₁*)`, the supremum
  being over all the e-variables for the null, functions of the data `Y`;
* if `D(P_{W₁*}^[V] ‖ P₀*^[V]) = D(P_{W₁*}^[V] ‖ P_{W₀*}^[V])` for a prior `W₀*` on `Θ₀`, then
  `P₀*^[V] = P_{W₀*}^[V]`.

The essential uniqueness of `E^f` claimed in the paper is not part of the statement, see erratum
E4. The space of the coarsening is countably generated, the full support is that of the laws of
the coarsening, and only the coarsened laws need densities. -/
theorem theorem_1_full (hΘ₀ : MeasurableSet Θ₀) (hΘ₁ : MeasurableSet Θ₁)
    (h_kl : ∀ θ ∈ Θ₁, ∀ θ' ∈ Θ₁, klDiv (κ θ) (κ θ') ≠ ∞)
    {g : 𝓨 → 𝓥} (hg : Measurable g) (hκν : ∀ θ, (κ θ).map g ≪ ν)
    (h_supp : ∀ θ ∈ Θ₁, ν ≪ (κ θ).map g)
    {f : Θ → ℝ} (hf : Measurable f) (hf_bdd : ∃ C, ∀ θ ∈ Θ₁, |f θ| ≤ C)
    {𝒲₁ : Set (Measure Θ)} (h𝒲₁ : 𝒲₁ ⊆ priors Θ₁) (h𝒲₁_conv : Convex ℝ≥0∞ 𝒲₁)
    {W₁ : Measure Θ} (hW₁ : W₁ ∈ 𝒲₁)
    (h_coarse : ⨅ W ∈ 𝒲₁, ⨅ W₀ ∈ priors Θ₀,
        (klIntegral (κ ∘ₘ W) (κ ∘ₘ W₀) - ((∫ θ, f θ ∂W : ℝ) : EReal)) =
      ⨅ W ∈ 𝒲₁, ⨅ W₀ ∈ priors Θ₀,
        (klIntegral ((κ ∘ₘ W).map g) ((κ ∘ₘ W₀).map g) - ((∫ θ, f θ ∂W : ℝ) : EReal)))
    (h_min : ⨅ W ∈ 𝒲₁, ⨅ W₀ ∈ priors Θ₀,
        (klIntegral ((κ ∘ₘ W).map g) ((κ ∘ₘ W₀).map g) - ((∫ θ, f θ ∂W : ℝ) : EReal)) =
      (⨅ W₀ ∈ priors Θ₀, klIntegral ((κ ∘ₘ W₁).map g) ((κ ∘ₘ W₀).map g)) -
        ((∫ θ, f θ ∂W₁ : ℝ) : EReal))
    (h_fin : ⨅ W₀ ∈ priors Θ₀, klIntegral ((κ ∘ₘ W₁).map g) ((κ ∘ₘ W₀).map g) ≠ ⊤) :
    ∃ P₀ : Measure 𝓥, P₀ ≪ ν ∧ P₀ Set.univ ≤ 1 ∧
      klIntegral ((κ ∘ₘ W₁).map g) P₀ =
        ⨅ W₀ ∈ priors Θ₀, klIntegral ((κ ∘ₘ W₁).map g) ((κ ∘ₘ W₀).map g) ∧
      IsEVar (fun y ↦ ((κ ∘ₘ W₁).map g).rnDeriv ν (g y) / P₀.rnDeriv ν (g y)) (κ '' Θ₀) ∧
      ⨅ W ∈ 𝒲₁, (∫ᵉ y, ENNReal.log (((κ ∘ₘ W₁).map g).rnDeriv ν (g y) / P₀.rnDeriv ν (g y))
          ∂(κ ∘ₘ W) - ((∫ θ, f θ ∂W : ℝ) : EReal)) =
        ⨆ (E : 𝓨 → ℝ≥0∞) (_ : IsEVar E (κ '' Θ₀)),
          ⨅ W ∈ 𝒲₁, (∫ᵉ y, ENNReal.log (E y) ∂(κ ∘ₘ W) - ((∫ θ, f θ ∂W : ℝ) : EReal)) ∧
      (⨆ (E : 𝓨 → ℝ≥0∞) (_ : IsEVar E (κ '' Θ₀)),
          ⨅ W ∈ 𝒲₁, (∫ᵉ y, ENNReal.log (E y) ∂(κ ∘ₘ W) - ((∫ θ, f θ ∂W : ℝ) : EReal))) =
        klIntegral ((κ ∘ₘ W₁).map g) P₀ - ((∫ θ, f θ ∂W₁ : ℝ) : EReal) ∧
      ∀ W₀ ∈ priors Θ₀, klIntegral ((κ ∘ₘ W₁).map g) P₀ =
          klIntegral ((κ ∘ₘ W₁).map g) ((κ ∘ₘ W₀).map g) →
        P₀ = (κ ∘ₘ W₀).map g := by
  sorry

end Grunwald2024Safe
