/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs
public import LMLExplore.EValues.PVariable

/-!
# Proposition 1: e-values are conservative p-values

The reciprocal of an e-variable is a conservative p-variable, and the threshold test that rejects
when the e-variable exceeds `1 / α` has type I error at most `α`, by Markov's inequality.

## Main statements

* `Grunwald2024Safe.proposition_1`: [GdHK24, Proposition 1].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Grunwald2024Safe

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {S : Set (Measure Ω)} {E : Ω → ℝ≥0∞}

/-- **E-values are conservative p-values** [GdHK24, Proposition 1]. For an e-variable `E` for a
null `S`, `1 / E` is a p-variable for `S`, and the threshold test that rejects when `E ≥ 1 / α`
has type I error at most `α` under every member of the null, for every level `α`.

The members of the null need not be probability measures. -/
theorem proposition_1 (hE : IsEVar E S) :
    IsPVar (fun ω ↦ (E ω)⁻¹) S ∧ ∀ P ∈ S, ∀ α : ℝ≥0∞, P {ω | α⁻¹ ≤ E ω} ≤ α :=
  ⟨hE.isPVar_inv, fun _ hP α ↦ hE.measure_inv_le_le hP α⟩

end Grunwald2024Safe
