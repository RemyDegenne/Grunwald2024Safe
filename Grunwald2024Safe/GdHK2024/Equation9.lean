/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs

/-!
# Equation (9): the e-variables of a simple null are likelihood ratios

For a simple null `{P₀}` with density `p₀` with respect to `μ`, the e-variables are exactly the
likelihood ratios `q / p₀` of the sub-probability densities `q`.

## Main statements

* `Grunwald2024Safe.equation_9`: [GdHK24, (9)].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Grunwald2024Safe

variable {𝓨 : Type*} {m𝓨 : MeasurableSpace 𝓨} {μ : Measure 𝓨} [SigmaFinite μ]

/-- **The e-variables of a simple null are the likelihood ratios** [GdHK24, (9)]. For a measure
`P₀` with density `p₀` with respect to `μ`, a measurable `E` is an e-variable for `{P₀}` exactly
when `E = q / p₀` almost surely under `P₀` for a sub-probability density `q`, that is a measurable
`q` with `∫ q dμ ≤ 1`. -/
theorem equation_9 {P₀ : Measure 𝓨} [SigmaFinite P₀] (hP₀ : P₀ ≪ μ) {E : 𝓨 → ℝ≥0∞}
    (hE : Measurable E) :
    IsEVar E {P₀} ↔ ∃ q : 𝓨 → ℝ≥0∞, Measurable q ∧ ∫⁻ y, q y ∂μ ≤ 1 ∧
      ∀ᵐ y ∂P₀, E y = q y / P₀.rnDeriv μ y := by
  constructor
  · intro h
    refine ⟨fun y ↦ E y * P₀.rnDeriv μ y, hE.mul (Measure.measurable_rnDeriv _ _), ?_, ?_⟩
    · calc ∫⁻ y, E y * P₀.rnDeriv μ y ∂μ = ∫⁻ y, E y ∂P₀ := by
            rw [← lintegral_rnDeriv_mul hP₀ hE.aemeasurable]
            simp_rw [mul_comm]
        _ ≤ 1 := h.lintegral_le_one rfl
    · filter_upwards [Measure.rnDeriv_pos hP₀, hP₀.ae_le (Measure.rnDeriv_ne_top P₀ μ)]
        with y h0 htop
      rw [ENNReal.mul_div_cancel_right h0.ne' htop]
  · rintro ⟨q, hq, hq1, hEq⟩
    refine ⟨hE, ?_⟩
    intro P hP
    rw [Set.mem_singleton_iff.1 hP]
    calc ∫⁻ y, E y ∂P₀ = ∫⁻ y, q y / P₀.rnDeriv μ y ∂P₀ := lintegral_congr_ae hEq
      _ = ∫⁻ y, P₀.rnDeriv μ y * (q y / P₀.rnDeriv μ y) ∂μ :=
          (lintegral_rnDeriv_mul hP₀
            (hq.div (Measure.measurable_rnDeriv _ _)).aemeasurable).symm
      _ ≤ ∫⁻ y, q y ∂μ := lintegral_mono fun _ ↦ ENNReal.mul_div_le
      _ ≤ 1 := hq1

end Grunwald2024Safe
