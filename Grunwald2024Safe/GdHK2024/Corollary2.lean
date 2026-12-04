/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs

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
  sorry

end Grunwald2024Safe
