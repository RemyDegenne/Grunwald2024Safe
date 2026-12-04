/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.EffectiveSet.Basic
public import LMLExplore.EValues.Numeraire
public import LMLExplore.EValues.Numeraire.LogOptimal
import LMLExplore.MeasureTheory.Integral.EReal

/-!
# The reverse information projection as the minimizer of the relative entropy

Let `S` be a null of measures of mass at most one and `Q` a probability measure under which the
largest e-power `maxEPower Q S` is finite. By duality, `maxEPower Q S` is the smallest relative
entropy `klIntegral Q R` over the members `R` of the effective null, attained by Statlib's reverse
information projection `ripr Q S`. This file proves that the minimizer is unique among the members
absolutely continuous with respect to `Q`, and that a measure `R` whose likelihood ratio `q / r`
(of densities with respect to a measure `μ` equivalent to `Q`) is an e-variable, with
`klIntegral Q R` at least the largest e-power, is the reverse information projection. These are
the uniqueness statements of Theorem 1 and Corollary 2 of [GdHK24].

## Main statements

* `ProbabilityTheory.eintegral_log_rnDeriv_eq_klIntegral`: the expected logarithm of the
  likelihood ratio `dQ/dR` is `klIntegral Q R`.
* `ProbabilityTheory.IsEVar.ae_ne_top_of_maxEPower_ne_top`: when the largest e-power is finite,
  every e-variable is almost surely finite.
* `ProbabilityTheory.ripr_eq_of_klIntegral_le_maxEPower`: **uniqueness of the reverse information
  projection**: a member of the effective null, absolutely continuous with respect to `Q`, at which
  `klIntegral Q ·` attains the largest e-power is the reverse information projection.
* `ProbabilityTheory.absolutelyContinuous_of_isEVar_div_rnDeriv`: if `Q` has full support and the
  likelihood ratio `q / r` is an e-variable, then `Q ≪ R`.
* `ProbabilityTheory.ripr_eq_of_isEVar_div_rnDeriv`: **a likelihood ratio that is an e-variable
  identifies the reverse information projection** [GdHK24, Corollary 2].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q R μ : Measure Ω} {S : Set (Measure Ω)}
  {X : Ω → ℝ≥0∞}

/-- The expected logarithm under `Q` of the likelihood ratio `dQ/dR` is the relative entropy
`klIntegral Q R`, for finite measures with `Q ≪ R`. -/
lemma eintegral_log_rnDeriv_eq_klIntegral [IsFiniteMeasure Q] [IsFiniteMeasure R] (hQR : Q ≪ R) :
    ∫ᵉ ω, ENNReal.log (Q.rnDeriv R ω) ∂Q = klIntegral Q R := by
  rw [klIntegral_eq_eintegral_llr hQR]
  refine eintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_pos hQR, hQR.ae_le (Measure.rnDeriv_lt_top Q R)]
    with ω h_pos h_lt_top
  rw [ENNReal.log_pos_real h_pos.ne' h_lt_top.ne, llr]

/-- **E-variables are almost surely finite under a finite largest e-power.** For a null `S` of
measures of mass at most one and a finite measure `Q` under which the largest e-power is finite,
every e-variable for `S` is `Q`-almost surely finite: the numeraire `N` is almost surely finite,
and `∫⁻ X / N ∂Q ≤ Q univ`. -/
lemma IsEVar.ae_ne_top_of_maxEPower_ne_top [IsFiniteMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hX : IsEVar X S) (h_top : maxEPower Q S ≠ ⊤) : ∀ᵐ ω ∂Q, X ω ≠ ∞ := by
  have hN := isNumeraire_numeraire Q hS
  rw [maxEPower_eq_eintegral_numeraire hS] at h_top
  have h_div : ∫⁻ ω, X ω / numeraire Q S ω ∂Q ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top Q univ) (hN.lintegral_div_le_measure_univ hX)
  filter_upwards [ae_ne_zero_ne_top_of_eintegral_log_ne_bot_of_ne_top
      (measurable_numeraire Q S).aemeasurable (hN.eintegral_log_ne_bot hS) h_top,
    MeasureTheory.ae_lt_top (hX.measurable.div (measurable_numeraire Q S)) h_div]
    with ω hN_fin h_lt hX_top
  rw [Pi.div_apply, hX_top, ENNReal.top_div_of_ne_top hN_fin.2] at h_lt
  exact lt_irrefl _ h_lt

/-- **Uniqueness of the reverse information projection** [GdHK24, proof of Theorem 1]. Let `S` be
a null of measures of mass at most one and `Q` a probability measure under which the largest
e-power is finite. A member `R` of the effective null of `S`, absolutely continuous with respect
to `Q`, with `klIntegral Q R ≤ maxEPower Q S` (so that `R` attains the smallest relative entropy
over the effective null) is the reverse information projection of `Q` on `S`.

The numeraire `N` of `S` is an e-variable for the simple null `{R}`, with expected logarithm
`maxEPower Q S ≥ klIntegral Q R`, the largest e-power of `{R}`: it is the numeraire `dQ/dR` of
`{R}`, so that `ripr Q S = Q.withDensity N⁻¹ = Q.withDensity (dR/dQ) = R`. -/
lemma ripr_eq_of_klIntegral_le_maxEPower [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hR : R ∈ effectiveSet S) (hRQ : R ≪ Q) (h : klIntegral Q R ≤ maxEPower Q S)
    (h_top : maxEPower Q S ≠ ⊤) : ripr Q S = R := by
  have : IsFiniteMeasure R := isFiniteMeasure_of_mem_effectiveSet hS hR
  have hkl_top : klIntegral Q R ≠ ⊤ := ne_top_of_le_ne_top h_top h
  have hQR : Q ≪ R := absolutelyContinuous_of_klIntegral_ne_top hkl_top
  have hN := isNumeraire_numeraire Q hS
  -- the likelihood ratio `dQ/dR` is the numeraire of the simple null `{R}`
  have hR1 : ∀ P ∈ ({R} : Set (Measure Ω)), P univ ≤ 1 := by
    rintro _ rfl
    exact measure_univ_le_one_of_mem_effectiveSet hS hR
  have hX : IsEVar (Q.rnDeriv R) {R} := ⟨by fun_prop, fun P hP ↦ by
    obtain rfl : P = R := hP
    exact Measure.lintegral_rnDeriv_le.trans_eq measure_univ⟩
  have hXN : IsNumeraire (Q.rnDeriv R) {R} Q :=
    isNumeraire_of_ae_eq_rnDeriv hR1 hX (subset_effectiveSet rfl) hQR .rfl
  -- the numeraire of `S` is an e-variable for `{R}` with at least the same expected logarithm
  have hNR : IsEVar (numeraire Q S) {R} := ⟨measurable_numeraire Q S, fun P hP ↦ by
    obtain rfl : P = R := hP
    exact mem_effectiveSet_iff.mp hR _ hN.isEVar⟩
  have h_log := eintegral_log_rnDeriv_eq_klIntegral hQR
  have h_eq : numeraire Q S =ᵐ[Q] Q.rnDeriv R := by
    refine hXN.ae_eq_of_eintegral_log_le hNR ?_ (h_log ▸ klIntegral_ne_bot Q R) (h_log ▸ hkl_top)
    rw [h_log, ← maxEPower_eq_eintegral_numeraire hS]
    exact h
  rw [hN.ripr_eq hS]
  calc Q.withDensity (fun ω ↦ (numeraire Q S ω)⁻¹)
  _ = Q.withDensity (fun ω ↦ (Q.rnDeriv R ω)⁻¹) := by
    refine withDensity_congr_ae ?_
    filter_upwards [h_eq] with ω hω
    rw [hω]
  _ = Q.withDensity (R.rnDeriv Q) := withDensity_congr_ae (Measure.inv_rnDeriv hQR)
  _ = R := Measure.withDensity_rnDeriv_eq R Q hRQ

/-- Let `Q` be a finite measure with full support with respect to a σ-finite measure `μ`
(`Q ≪ μ` and `μ ≪ Q`), under which the largest e-power of a null `S` of measures of mass at most
one is finite. If the likelihood ratio `q / r` of the densities of `Q` and of `R` with respect to
`μ` is an e-variable for `S`, then `Q ≪ R`: the e-variable is `Q`-almost surely finite, so `r` is
`Q`-almost surely positive. -/
lemma absolutelyContinuous_of_isEVar_div_rnDeriv [IsFiniteMeasure Q] [SigmaFinite μ]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hQμ : Q ≪ μ) (hμQ : μ ≪ Q)
    (hX : IsEVar (fun ω ↦ Q.rnDeriv μ ω / R.rnDeriv μ ω) S) (h_top : maxEPower Q S ≠ ⊤) :
    Q ≪ R := by
  have h_ne : ∀ᵐ ω ∂μ, R.rnDeriv μ ω ≠ 0 := by
    refine hμQ.ae_le ?_
    filter_upwards [hX.ae_ne_top_of_maxEPower_ne_top hS h_top, Measure.rnDeriv_pos hQμ]
      with ω h_fin h_pos h_zero
    rw [h_zero, ENNReal.div_zero h_pos.ne'] at h_fin
    exact h_fin rfl
  exact hQμ.trans ((withDensity_absolutelyContinuous' (by fun_prop) h_ne).trans
    (Measure.absolutelyContinuous_of_le (Measure.withDensity_rnDeriv_le R μ)))

/-- **A likelihood ratio that is an e-variable identifies the reverse information projection**
[GdHK24, Corollary 2]. Let `Q` be a probability measure with full support with respect to a
σ-finite measure `μ` (`Q ≪ μ` and `μ ≪ Q`), under which the largest e-power of a null `S` of
measures of mass at most one is finite. Let `R ≪ μ` be a finite measure with
`maxEPower Q S ≤ klIntegral Q R`, which holds when `R` belongs to the effective null of `S`
(Statlib's `maxUtility_le_klIntegral_of_mem_effectiveSet`). If the likelihood ratio `q / r` of the
densities of `Q` and `R` with respect to `μ` is an e-variable for `S`, then `R` is the reverse
information projection of `Q` on `S`. -/
lemma ripr_eq_of_isEVar_div_rnDeriv [IsProbabilityMeasure Q] [SigmaFinite μ] [IsFiniteMeasure R]
    (hS : ∀ P ∈ S, P univ ≤ 1) (hQμ : Q ≪ μ) (hμQ : μ ≪ Q) (hRμ : R ≪ μ)
    (hX : IsEVar (fun ω ↦ Q.rnDeriv μ ω / R.rnDeriv μ ω) S) (hR : maxEPower Q S ≤ klIntegral Q R)
    (h_top : maxEPower Q S ≠ ⊤) : ripr Q S = R := by
  have hQR := absolutelyContinuous_of_isEVar_div_rnDeriv hS hQμ hμQ hX h_top
  have h_eq : (fun ω ↦ Q.rnDeriv μ ω / R.rnDeriv μ ω) =ᵐ[Q] Q.rnDeriv R :=
    hQR.ae_le (Measure.rnDeriv_eq_div hQμ hRμ).symm
  have hXN : IsNumeraire (fun ω ↦ Q.rnDeriv μ ω / R.rnDeriv μ ω) S Q := by
    refine hX.isNumeraire_of_maxEPower_le hS ?_ h_top
    have h_log : ∫ᵉ ω, ENNReal.log (Q.rnDeriv μ ω / R.rnDeriv μ ω) ∂Q =
        ∫ᵉ ω, ENNReal.log (Q.rnDeriv R ω) ∂Q := by
      refine eintegral_congr_ae ?_
      filter_upwards [h_eq] with ω hω
      rw [hω]
    rwa [h_log, eintegral_log_rnDeriv_eq_klIntegral hQR]
  rw [hXN.ripr_eq hS]
  calc Q.withDensity (fun ω ↦ (Q.rnDeriv μ ω / R.rnDeriv μ ω)⁻¹)
  _ = Q.withDensity (fun ω ↦ (Q.rnDeriv R ω)⁻¹) := by
    refine withDensity_congr_ae ?_
    filter_upwards [h_eq] with ω hω
    rw [hω]
  _ = Q.withDensity (R.rnDeriv Q) := withDensity_congr_ae (Measure.inv_rnDeriv hQR)
  _ = R := Measure.withDensity_rnDeriv_eq R Q (hRμ.trans hμQ)

end ProbabilityTheory
