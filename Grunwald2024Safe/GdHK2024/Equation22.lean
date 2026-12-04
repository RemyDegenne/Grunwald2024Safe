/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs

/-!
# Equation (22): REGROW for a simple null is the redundancy–capacity theorem

For a simple null `{P₀}` and the offset `f(θ) = D(P_θ ‖ P₀)`, the growth of the GRO e-variable of
`θ`, the REGROW e-variable is `p_{W₁*} / p₀`, and its optimality is the redundancy–capacity theorem
of information theory: `p_{W₁*}` minimizes the worst-case redundancy `sup_θ D(P_θ ‖ P)` over the
sub-probability measures `P`, and the minimax redundancy is the capacity
`sup_{W₁} E_{θ ∼ W₁} [D(P_θ ‖ P_{W₁})]`.

## Main statements

* `Grunwald2024Safe.equation_22`: [GdHK24, (22)].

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
  {κ : Kernel Θ 𝓨} [IsMarkovKernel κ] {μ : Measure 𝓨} [SigmaFinite μ] {Θ₁ : Set Θ}

/-- **The redundancy–capacity theorem** [GdHK24, (22)]. In the setting of `theorem_1_regrow` with
the simple null `{P_θ₀}` and the offset `f(θ) = D(P_θ ‖ P_θ₀)`, bounded on `Θ₁`: if the prior `W₁*`
on `Θ₁` attains `inf_{W₁} (D(P_{W₁} ‖ P_θ₀) - E_{θ ∼ W₁} [D(P_θ ‖ P_θ₀)])`, which is finite, then

`sup_{θ ∈ Θ₁} D(P_θ ‖ P_{W₁*}) = inf_P sup_{θ ∈ Θ₁} D(P_θ ‖ P)
  = sup_{W₁} E_{θ ∼ W₁} [D(P_θ ‖ P_{W₁})]`,

where `P` ranges over the sub-probability measures with a density with respect to `μ`, the `q` of
the paper, and `W₁` over the priors on `Θ₁`. The expectation `E_θ [-log (q / p_θ)]` of the paper
is the divergence `D(P_θ ‖ P)`. -/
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
  sorry

end Grunwald2024Safe
