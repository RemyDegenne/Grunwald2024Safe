/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs
import Grunwald2024Safe.ForLMLExplore.EValues.SafeTTest

/-!
# The safe t-test with a minimum effect size

To test `δ ≤ δ⁻` against `δ ≥ δ⁺`, for any scale `σ`, [GdHK24, §4.3] first removes the scale, as
nuisance parameter, by the coarsening `V` of the data, then applies GROW to the effect size: the
e-variable is the likelihood ratio `p'_{δ⁺}(V) / p'_{δ⁻}(V)` of the laws of `V` at the two boundary
effect sizes. Proposition 3 applies to the laws of `V`, which have a monotone likelihood ratio in
the t-statistic (they are noncentral t-distributions).

## Main statements

* `Grunwald2024Safe.safe_tTest`: [GdHK24, §4.3], *REGROW-GROW safe t-test with minimum
  effect sizes*.

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

namespace Grunwald2024Safe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The safe t-test with a minimum effect size** [GdHK24, §4.3]. For a mean direction `v` and
effect sizes `δ⁻ < δ⁺`, the likelihood ratio `E*_{δ⁺} = p'_{δ⁺}(V) / p'_{δ⁻}(V)` of the laws of the
direction `V = Y / ‖Y‖` at the effect sizes `δ⁺` and `δ⁻` (at any scale) is an e-variable for the
null `{P_{δ,σ} : δ ≤ δ⁻, σ > 0}`, and it is GROW for the alternative
`{P_{δ,σ} : δ ≥ δ⁺, σ > 0}`:
`inf_{δ ≥ δ⁺, σ > 0} E_{δ,σ} [log E*_{δ⁺}] = sup_E inf_{δ ≥ δ⁺, σ > 0} E_{δ,σ} [log E]
  = D(P_{δ⁺}^[V] ‖ P_{δ⁻}^[V])`,
the supremum being over all the e-variables for the null. Here `P_{δ,σ}` is `tTestAlt (δ_δ) v σ`,
the law of `σ (δ v + Z)` for a standard Gaussian vector `Z`.

The paper shows that `E*_{δ⁺}` is GROW among its REGROW e-variables `E*_δ`, `δ ≥ δ⁻`; the
supremum here is over all the e-variables for the null. -/
theorem safe_tTest (v : E) {δm δp : ℝ} (hδ : δm < δp) :
    IsEVar (fun y ↦ ((tTestAlt (Measure.dirac δp) v 1).map NormedSpace.normalize).rnDeriv
        ((tTestAlt (Measure.dirac δm) v 1).map NormedSpace.normalize) (NormedSpace.normalize y))
      ((fun p : ℝ × ℝ ↦ tTestAlt (Measure.dirac p.1) v p.2) '' (Iic δm ×ˢ Ioi 0)) ∧
    ⨅ δ ∈ Ici δp, ⨅ σ ∈ Ioi (0 : ℝ), ∫ᵉ y, ENNReal.log
        (((tTestAlt (Measure.dirac δp) v 1).map NormedSpace.normalize).rnDeriv
          ((tTestAlt (Measure.dirac δm) v 1).map NormedSpace.normalize) (NormedSpace.normalize y))
        ∂(tTestAlt (Measure.dirac δ) v σ) =
      (klDiv ((tTestAlt (Measure.dirac δp) v 1).map NormedSpace.normalize)
        ((tTestAlt (Measure.dirac δm) v 1).map NormedSpace.normalize) : EReal) ∧
    (⨆ (X : E → ℝ≥0∞) (_ : IsEVar X ((fun p : ℝ × ℝ ↦ tTestAlt (Measure.dirac p.1) v p.2) ''
        (Iic δm ×ˢ Ioi 0))),
      ⨅ δ ∈ Ici δp, ⨅ σ ∈ Ioi (0 : ℝ), ∫ᵉ y, ENNReal.log (X y) ∂(tTestAlt (Measure.dirac δ) v σ)) =
      (klDiv ((tTestAlt (Measure.dirac δp) v 1).map NormedSpace.normalize)
        ((tTestAlt (Measure.dirac δm) v 1).map NormedSpace.normalize) : EReal) := by
  refine ⟨isEVar_rnDeriv_map_normalize_tTestAlt_dirac v hδ.le,
    iInf_eintegral_log_rnDeriv_map_normalize_tTestAlt_dirac v hδ.le,
    le_antisymm (iSup₂_le fun X hX ↦ iInf_eintegral_log_tTestAlt_dirac_le v hX) ?_⟩
  rw [← iInf_eintegral_log_rnDeriv_map_normalize_tTestAlt_dirac v hδ.le]
  exact le_iSup₂_of_le _ (isEVar_rnDeriv_map_normalize_tTestAlt_dirac v hδ.le) le_rfl

end Grunwald2024Safe
