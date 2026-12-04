/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs

/-!
# Equation (6): Bayes factors against a simple null are e-variables

Against a simple null `{P₀}` whose density is positive, the Bayes factor `p_W / p₀` of any prior `W`
has expectation exactly one under `P₀`: it is an e-variable, and a sharp one.

## Main statements

* `Grunwald2024Safe.equation_6`: [GdHK24, (6)].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Grunwald2024Safe

variable {Θ 𝓨 : Type*} {mΘ : MeasurableSpace Θ} {m𝓨 : MeasurableSpace 𝓨}
  {κ : Kernel Θ 𝓨} [IsMarkovKernel κ] {μ : Measure 𝓨} [SigmaFinite μ]

/-- **A Bayes factor against a simple null is a sharp e-variable** [GdHK24, (6)]. If the family
`κ` and the simple null `P₀` have densities with respect to `μ`, and the density `p₀` of `P₀` is
positive `μ`-almost everywhere (`μ ≪ P₀`), then for every prior `W` the Bayes factor
`p_W / p₀`, with `p_W` the density of the Bayes marginal `κ ∘ₘ W`, has expectation one under
`P₀`. -/
theorem equation_6 (hκ : ∀ θ, κ θ ≪ μ) {P₀ : Measure 𝓨} [IsProbabilityMeasure P₀]
    (hP₀μ : P₀ ≪ μ) (hμP₀ : μ ≪ P₀) (W : Measure Θ) [IsProbabilityMeasure W] :
    ∫⁻ y, (κ ∘ₘ W).rnDeriv μ y / P₀.rnDeriv μ y ∂P₀ = 1 := by
  have hac : κ ∘ₘ W ≪ μ := Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ by
    rw [Measure.bind_apply hs κ.aemeasurable]
    simp [(hκ _) hs0]
  have h_pos : ∀ᵐ y ∂μ, P₀.rnDeriv μ y ≠ 0 :=
    hμP₀.ae_le ((Measure.rnDeriv_pos hP₀μ).mono fun _ hy ↦ hy.ne')
  calc ∫⁻ y, (κ ∘ₘ W).rnDeriv μ y / P₀.rnDeriv μ y ∂P₀
      = ∫⁻ y, P₀.rnDeriv μ y * ((κ ∘ₘ W).rnDeriv μ y / P₀.rnDeriv μ y) ∂μ :=
        (lintegral_rnDeriv_mul hP₀μ ((Measure.measurable_rnDeriv _ _).div
          (Measure.measurable_rnDeriv _ _)).aemeasurable).symm
    _ = ∫⁻ y, (κ ∘ₘ W).rnDeriv μ y ∂μ := lintegral_congr_ae <| by
        filter_upwards [h_pos, Measure.rnDeriv_ne_top P₀ μ] with y h0 htop
        exact ENNReal.mul_div_cancel' (fun h ↦ absurd h h0) (fun h ↦ absurd h htop)
    _ = 1 := by rw [Measure.lintegral_rnDeriv hac, measure_univ]

end Grunwald2024Safe
