/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs
public import LMLExplore.Probability.Martingale.ExactVille

/-!
# Corollary 1: Ville–Robbins

The threshold test based on the running product of conditional e-variables is safe under optional
continuation: under every member of the null, the probability that the running product ever exceeds
`1 / α` is at most `α`.

## Main statements

* `Grunwald2024Safe.corollary_1`: [GdHK24, Corollary 1].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Grunwald2024Safe

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {S : Set (Measure Ω)}

/-- **Ville–Robbins for products of conditional e-variables** [GdHK24, Corollary 1]. If `E k` is
measurable for `ℱ (k + 1)` and is a conditional e-variable given `ℱ k` for every member of the null,
then under every member `P` of the null and for every level `α`, the probability that the running
product `∏ k < m, E k` reaches `1 / α` for some `m` is at most `α`.

The members of the null are measures of mass at most one. -/
theorem corollary_1 (hS : ∀ P ∈ S, P Set.univ ≤ 1) {E : ℕ → Ω → ℝ≥0∞}
    (hE_meas : ∀ k, Measurable[ℱ (k + 1)] (E k)) (hE : ∀ k, IsCondEVar (E k) (ℱ k) S)
    {P : Measure Ω} (hP : P ∈ S) (α : ℝ≥0∞) :
    P {ω | ∃ m, α⁻¹ ≤ ∏ k ∈ Finset.range m, E k ω} ≤ α :=
  (isTestSupermartingale_prod hS hE_meas hE).measure_exists_inv_le_le hP α

end Grunwald2024Safe
