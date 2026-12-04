/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs

/-!
# Example 3: the Bayes factor of the z-test with a Gaussian prior

The observations `Y_1, …, Y_n` are i.i.d. `N(μ, 1)`, the null is `μ = 0` and the prior on the
alternative is `N(0, 1)`. The Bayes factor `E = p_W(Y) / p_0(Y)` is an e-variable, its logarithm
is `-(1/2) log (n + 1) + (1/2) (n + 1) μ̆²` with `μ̆ = (∑ Y_i) / (n + 1)` the Bayes estimator, and
the test rejecting when `E ≥ 20` rejects when `|μ̆| ≥ √((2 log 20 + log (n + 1)) / (n + 1))` (15).

## Main statements

* `Grunwald2024Safe.example_3`: [GdHK24, Example 3, (15)].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Grunwald2024Safe

/-- **The z-test with a Gaussian prior** [GdHK24, Example 3, (15)]. For `n` i.i.d. observations
`N(μ, 1)`, the null `μ = 0` and the prior `N(0, 1)` on `μ`, the Bayes factor
`E(y) = ∫ ∏ φ(y_i - μ) dN(0, 1)(μ) / ∏ φ(y_i)` is an e-variable for the null; with
`μ̆ = (∑ y_i) / (n + 1)`,
`log E(y) = -(1/2) log (n + 1) + (1/2) (n + 1) μ̆²`;
the test rejecting when `E ≥ 20` rejects exactly when
`|μ̆| ≥ √((2 log 20 + log (n + 1)) / (n + 1))`, where the paper rounds `2 log 20` to `5.99`; and for
`n ≥ 1` the Bayes estimator differs from the maximum likelihood estimator `μ̂ = (∑ y_i) / n` by
`μ̆ - μ̂ = -μ̂ / (n + 1)`, see erratum E2. -/
theorem example_3 (n : ℕ) :
    IsEVar (fun y : Fin n → ℝ ↦ ENNReal.ofReal
        ((∫ m, ∏ i, gaussianPDFReal m 1 (y i) ∂(gaussianReal 0 1)) /
          ∏ i, gaussianPDFReal 0 1 (y i)))
      {Measure.pi fun _ : Fin n ↦ gaussianReal 0 1} ∧
    ∀ y : Fin n → ℝ,
      log ((∫ m, ∏ i, gaussianPDFReal m 1 (y i) ∂(gaussianReal 0 1)) /
          ∏ i, gaussianPDFReal 0 1 (y i)) =
        -(1 / 2) * log (n + 1) + (1 / 2) * (n + 1) * ((∑ i, y i) / (n + 1)) ^ 2 ∧
      (20 ≤ (∫ m, ∏ i, gaussianPDFReal m 1 (y i) ∂(gaussianReal 0 1)) /
          ∏ i, gaussianPDFReal 0 1 (y i) ↔
        √((2 * log 20 + log (n + 1)) / (n + 1)) ≤ |(∑ i, y i) / (n + 1)|) ∧
      (1 ≤ n → (∑ i, y i) / (n + 1) - (∑ i, y i) / n = -((∑ i, y i) / n) / (n + 1)) := by
  sorry

end Grunwald2024Safe
