/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs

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
  sorry

end Grunwald2024Safe
