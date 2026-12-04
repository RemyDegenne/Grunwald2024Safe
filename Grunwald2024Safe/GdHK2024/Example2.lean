/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs
public import LMLExplore.Probability.Distributions.ProdBernoulli

/-!
# Example 2: the GRO e-variable of a 2 × 2 contingency table

The observations `Y_i ∈ {0, 1}` are independent, `Y_i` a Bernoulli variable of parameter `θ_i`. In
the 2 × 2 table of [GdHK24] the parameter is `μ_{1|a}` or `μ_{1|b}`, according to the category
`x_i ∈ {a, b}` of the observation, which is fixed in advance. The null is that the `Y_i` are
i.i.d. Bernoulli variables, of some parameter `μ ∈ [0, 1]`. The reverse information projection of
the alternative on the null is the i.i.d. law of parameter `θ̄`, the average of the `θ_i`
([GdHK24] cites Turner, Ly and Grünwald for it), so the GRO e-variable is the likelihood ratio of
the alternative to that i.i.d. law (14).

## Main statements

* `Grunwald2024Safe.example_2`: [GdHK24, Example 2, (14)].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Grunwald2024Safe

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **The GRO e-variable of the 2 × 2 table** [GdHK24, Example 2, (14)]. Let the observations
`Y_i ∈ {0, 1}`, `i ∈ ι`, be independent with `P(Y_i = 1) = θ_i`, and let `θ̄` be the average of
the `θ_i`, assumed in `(0, 1)`. Against the null of the i.i.d. Bernoulli laws of parameter
`m ∈ [0, 1]`, the likelihood ratio `E*` of the alternative to the i.i.d. law of parameter `θ̄` is
an e-variable; it is the GRO e-variable, attaining `sup_E E_θ [log E]`, with value
`D(P_θ ‖ P_θ̄)`; and the Bayes marginal of the Dirac mass at `θ̄` attains the smallest divergence
from the alternative to the Bayes marginals of the priors on `[0, 1]`.

For the 2 × 2 table, `θ_i` is `μ_{1|a}` or `μ_{1|b}` according to the category of the observation
`i`, and `θ̄` is the `μ°` of the paper. -/
theorem example_2 (θ : ι → ℝ) (hθ : ∀ i, θ i ∈ Icc 0 1)
    (h₀ : 0 < (∑ i, θ i) / Fintype.card ι) (h₁ : (∑ i, θ i) / Fintype.card ι < 1) :
    IsEVar (fun y ↦ ∏ i, ENNReal.ofReal (if y i then θ i / ((∑ j, θ j) / Fintype.card ι)
        else (1 - θ i) / (1 - (∑ j, θ j) / Fintype.card ι)))
      ((fun m : ℝ ↦ prodBernoulli fun _ : ι ↦ m) '' Icc 0 1) ∧
    ∫ᵉ y, ENNReal.log (∏ i, ENNReal.ofReal (if y i then θ i / ((∑ j, θ j) / Fintype.card ι)
        else (1 - θ i) / (1 - (∑ j, θ j) / Fintype.card ι))) ∂(prodBernoulli θ) =
      ⨆ (E : (ι → Bool) → ℝ≥0∞) (_ : IsEVar E ((fun m : ℝ ↦ prodBernoulli fun _ : ι ↦ m) ''
        Icc 0 1)), ∫ᵉ y, ENNReal.log (E y) ∂(prodBernoulli θ) ∧
    ∫ᵉ y, ENNReal.log (∏ i, ENNReal.ofReal (if y i then θ i / ((∑ j, θ j) / Fintype.card ι)
        else (1 - θ i) / (1 - (∑ j, θ j) / Fintype.card ι))) ∂(prodBernoulli θ) =
      klIntegral (prodBernoulli θ) (prodBernoulli fun _ ↦ (∑ j, θ j) / Fintype.card ι) ∧
    klIntegral (prodBernoulli θ) (prodBernoulli fun _ ↦ (∑ j, θ j) / Fintype.card ι) =
      ⨅ W ∈ priors (Icc (0 : ℝ) 1),
        klIntegral (prodBernoulli θ) (W.bind fun m ↦ prodBernoulli fun _ : ι ↦ m) := by
  sorry

end Grunwald2024Safe
