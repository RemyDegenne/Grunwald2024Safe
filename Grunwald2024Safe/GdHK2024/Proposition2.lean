/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs
public import LMLExplore.Probability.Martingale.OptionalStopping

/-!
# Proposition 2: optional continuation

The running product of conditional e-variables is a test supermartingale under every member of the
null, and the value of a test supermartingale at any stopping time, finite or not, is an
e-variable. A conditional e-variable (Definition 1 of [GdHK24]) is LMLExplore's
`ProbabilityTheory.IsCondEVar`, written with integrals over the events of the past instead of a
conditional expectation.

## Main statements

* `Grunwald2024Safe.proposition_2_1`: [GdHK24, Proposition 2 (1)].
* `Grunwald2024Safe.proposition_2_2`: [GdHK24, Proposition 2 (2)].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Grunwald2024Safe

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ} {S : Set (Measure Ω)}

/-- **Running products of conditional e-variables are test supermartingales**
[GdHK24, Proposition 2 (1)]. If `E k`, the e-variable of the study `k + 1`, is measurable for
`ℱ (k + 1)` and is a conditional e-variable given `ℱ k` for every member of the null, then the
running product `E^(n) = ∏ k < n, E k` is a test supermartingale for the null.

The members of the null are measures of mass at most one. -/
theorem proposition_2_1 (hS : ∀ P ∈ S, P Set.univ ≤ 1) {E : ℕ → Ω → ℝ≥0∞}
    (hE_meas : ∀ k, Measurable[ℱ (k + 1)] (E k)) (hE : ∀ k, IsCondEVar (E k) (ℱ k) S) :
    IsTestSupermartingale (fun n ω ↦ ∏ k ∈ Finset.range n, E k ω) ℱ S :=
  isTestSupermartingale_prod hS hE_meas hE

/-- **Test supermartingales are e-processes** [GdHK24, Proposition 2 (2)]. The value of a test
supermartingale `M` at a stopping time `τ`, which may be infinite, is an e-variable for the null.
At `τ = ∞` the value is the upper limit of `M n`, which is almost surely its limit. -/
theorem proposition_2_2 (hS : ∀ P ∈ S, IsFiniteMeasure P) {M : ℕ → Ω → ℝ≥0∞}
    (hM : IsTestSupermartingale M ℱ S) {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    IsEVar (stoppedValueLimsup M τ) S :=
  hM.isEVar_stoppedValueLimsup hS hτ

end Grunwald2024Safe
