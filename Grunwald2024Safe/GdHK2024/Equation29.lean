/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs

/-!
# Equation (29): the Bayes factor of the t-test with the right Haar prior

The Bayesian t-test of Jeffreys mixes the alternative and the null over the scale `σ` with the
improper right Haar prior `dσ / σ`. Although the prior is improper, the resulting Bayes factor is
the likelihood ratio of the scale-free coarsening `V` of the data (28), hence an e-variable (29).
Here the coarsening is the direction `Y / ‖Y‖` of the data, which carries the same information as
the `V = Y / |Y_1|` of the paper.

## Main statements

* `Grunwald2024Safe.equation_29`: [GdHK24, (28), (29)].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Grunwald2024Safe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **The right Haar Bayes factor of the t-test is a likelihood ratio of the direction**
[GdHK24, (28), (29)]. For a prior `W` on the effect size and a mean direction `v`, the density
`p_{W,σ}` of the alternative `tTestAlt W v σ` with respect to the volume is `tTestDensity W v σ`,
and the Bayes factor of the alternative against the null `p_{0,σ}`, both mixed over the scale with
the right Haar prior `dσ / σ`, is for almost every `y` the likelihood ratio
`p'_W(V) / p'_0(V)` of the laws of the direction `V = y / ‖y‖` under the alternative and under the
null, which do not depend on the scale.

The data space is any nontrivial finite-dimensional inner product space; the t-test of the paper is
`E = ℝⁿ` with `v = (1, …, 1)`, and its coarsening `Y / |Y_1|` is a function of the direction and
determines it. -/
theorem equation_29 (W : Measure ℝ) [IsProbabilityMeasure W] (v : E) :
    (∀ σ > 0, tTestAlt W v σ = volume.withDensity (tTestDensity W v σ)) ∧
    ∀ᵐ y ∂(volume : Measure E),
      (∫⁻ σ in Ioi 0, tTestDensity W v σ y / ENNReal.ofReal σ) /
          (∫⁻ σ in Ioi 0, tTestDensity (Measure.dirac 0) v σ y / ENNReal.ofReal σ) =
        ((tTestAlt W v 1).map NormedSpace.normalize).rnDeriv
          ((stdGaussian E).map NormedSpace.normalize) (NormedSpace.normalize y) := by
  sorry

end Grunwald2024Safe
