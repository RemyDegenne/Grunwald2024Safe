/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs

/-!
# Equation (32): the sample size of the fixed-sample GROW test

For the Gaussian location model with variance one, the GROW e-variable for the minimum effect size
`δ > 0` against the null `μ = 0` is the likelihood ratio `p_δ(Y) / p_0(Y)`. The test that rejects at
level `α` when it exceeds `1 / α`, with a fixed sample size `n`, has power at least `1 - β` under
the effect `δ` exactly when `√n δ ≥ z_β + √(z_β² + 2 log (1 / α))`, where `z_β` is the upper
`β`-quantile of the standard Gaussian. The paper's (32) gives another formula, see erratum E5.

## Main statements

* `Grunwald2024Safe.equation_32`: [GdHK24, (32)], corrected.

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Grunwald2024Safe

/-- **The sample size of the fixed-sample GROW test** [GdHK24, (32)], corrected (erratum E5). For
`n` i.i.d. observations `N(δ, 1)` with `δ > 0`, a level `α ∈ (0, 1)`, a type II error
`β ∈ (0, 1)` and the upper `β`-quantile `z_β` of the standard Gaussian, the test rejecting when the
likelihood ratio `p_δ(y) / p_0(y)` is at least `1 / α` has power at least `1 - β` exactly when
`(z_β + √(z_β² + 2 log (1 / α)))² ≤ n δ²`. The smallest such `n` is therefore
`⌈(z_β + √(z_β² + 2 log (1 / α)))² / δ²⌉`, not the `2 log (1 / α) (1 + z_β / z_α)² / δ²` of (32). -/
theorem equation_32 {δ α β z : ℝ} (hδ : 0 < δ) (hα : α ∈ Ioo 0 1) (hβ : β ∈ Ioo 0 1)
    (hz : gaussianReal 0 1 (Ici z) = ENNReal.ofReal β) (n : ℕ) :
    ENNReal.ofReal (1 - β) ≤ (Measure.pi fun _ : Fin n ↦ gaussianReal δ 1)
        {y | α⁻¹ ≤ ∏ i, gaussianPDFReal δ 1 (y i) / gaussianPDFReal 0 1 (y i)} ↔
      (z + √(z ^ 2 + 2 * log α⁻¹)) ^ 2 ≤ n * δ ^ 2 := by
  sorry

end Grunwald2024Safe
