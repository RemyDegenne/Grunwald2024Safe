/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs
public import Grunwald2024Safe.ForLMLExplore.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Tilted

/-!
# Equation (32): the sample size of the fixed-sample GROW test

For the Gaussian location model with variance one, the GROW e-variable for the minimum effect size
`δ > 0` against the null `μ = 0` is the likelihood ratio `p_δ(Y) / p_0(Y)`. The test that rejects at
level `α` when it exceeds `1 / α`, with a fixed sample size `n`, has power at least `1 - β` under
the effect `δ` exactly when `√n δ ≥ z_β + √(z_β² + 2 log (1 / α))`, where `z_β` is the upper
`β`-quantile of the standard Gaussian. The paper's (32) gives another formula, see erratum E5.

The proof: the logarithm of the likelihood ratio is `δ S - n δ ^ 2 / 2`, with `S ∼ 𝒩(n δ, n)` the
sum of the observations, so the power is `Φ ((n δ ^ 2 / 2 - log (1 / α)) / (√n δ))`, with `Φ` the
standard Gaussian cumulative distribution function. Since `Φ (z_β) = 1 - β` and `Φ` is strictly
increasing, the power is at least `1 - β` exactly when `z_β ≤ (n δ ^ 2 / 2 - log (1 / α)) / (√n δ)`,
a quadratic inequality in `√n δ`.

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

/-- The quadratic inequality of (32): for `x, L > 0`, `z ≤ (x ^ 2 / 2 - L) / x` exactly when `x` is
at least the positive root `z + √(z ^ 2 + 2 L)` of `x ^ 2 - 2 z x - 2 L`. -/
private lemma le_div_iff_sq_le {x z L : ℝ} (hx : 0 < x) (hL : 0 < L) :
    z ≤ (x ^ 2 / 2 - L) / x ↔ (z + √(z ^ 2 + 2 * L)) ^ 2 ≤ x ^ 2 := by
  have hs : √(z ^ 2 + 2 * L) ^ 2 = z ^ 2 + 2 * L := sq_sqrt (by positivity)
  have hs0 : 0 ≤ √(z ^ 2 + 2 * L) := sqrt_nonneg _
  have hzs : z < √(z ^ 2 + 2 * L) := by nlinarith
  rw [le_div_iff₀ hx, pow_le_pow_iff_left₀ (by nlinarith) hx.le two_ne_zero]
  constructor
  · intro h
    by_contra! h'
    nlinarith [mul_pos (show 0 < x - z + √(z ^ 2 + 2 * L) by linarith) (sub_pos.2 h')]
  · intro h
    nlinarith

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
  obtain ⟨hα0, hα1⟩ := hα
  have hL : 0 < log α⁻¹ := log_pos ((one_lt_inv₀ hα0).mpr hα1)
  set L := log α⁻¹
  -- the rejection region is a half-line for the sum `S` of the observations
  have h_set : {y : Fin n → ℝ | α⁻¹ ≤ ∏ i, gaussianPDFReal δ 1 (y i) / gaussianPDFReal 0 1 (y i)} =
      (fun y ↦ ∑ i, y i) ⁻¹' Ici ((L + n * δ ^ 2 / 2) / δ) := by
    ext y
    have h_ratio (x : ℝ) :
        gaussianPDFReal δ 1 x / gaussianPDFReal 0 1 x = exp (δ * x - δ ^ 2 / 2) := by
      have h := TauCeti.Probability.gaussianPDFReal_mul_exp_div_mgf 0 1 δ x
      simp only [NNReal.coe_one, one_mul, zero_add, zero_mul] at h
      rw [← h, mul_div_cancel_left₀ _ (gaussianPDFReal_pos 0 1 x one_ne_zero).ne', exp_sub,
        mul_comm]
    simp only [h_ratio, ← exp_sum, mem_ofPred_eq, mem_preimage, mem_Ici]
    rw [← log_le_iff_le_exp (inv_pos.mpr hα0), Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_le_iff₀ hδ]
    constructor <;> intro h <;> linarith
  -- `S ∼ 𝒩(n δ, n)`
  have h_law := LMLExplore.hasLaw_sum_pi_gaussianReal (fun _ : Fin n ↦ δ) (fun _ ↦ 1)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h_law
  rw [h_set, ← Measure.map_apply (by fun_prop) measurableSet_Ici, h_law.map_eq]
  have hzs : 0 < z + √(z ^ 2 + 2 * L) := by
    have hs : √(z ^ 2 + 2 * L) ^ 2 = z ^ 2 + 2 * L := sq_sqrt (by positivity)
    nlinarith [sqrt_nonneg (z ^ 2 + 2 * L)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- with no observation, the test never rejects
    simp only [Nat.cast_zero, zero_mul, gaussianReal_zero_var, add_zero, zero_div]
    rw [Measure.dirac_apply' _ measurableSet_Ici,
      Set.indicator_of_notMem (by simp only [mem_Ici, not_le]; positivity)]
    simp only [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, tsub_le_iff_right, zero_add]
    constructor <;> intro h
    · linarith [hβ.2]
    · nlinarith
  -- standardize: with `Φ` the standard Gaussian cumulative distribution function and `c` the
  -- threshold on `S`, the power is `Φ ((n δ - c) / √n)`, and `Φ z = 1 - β`
  have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn.ne'
  have hΦz : cdf (gaussianReal 0 1) z = 1 - β := by
    have h := TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf 0 one_ne_zero z
    rw [measureReal_def, hz, ENNReal.toReal_ofReal hβ.1.le, zero_sub, NNReal.coe_one, sqrt_one,
      div_one, TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at h
    linarith
  have hx : 0 < √(n : ℝ) * δ := by positivity
  have hsq : (√(n : ℝ) * δ) ^ 2 = n * δ ^ 2 := by
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg n)]
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), ← measureReal_def,
    TauCeti.Probability.measureReal_Ici_gaussianReal_eq_cdf _ hn', NNReal.coe_natCast, ← hΦz,
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le, ← hsq,
    ← le_div_iff_sq_le hx hL, hsq]
  congr! 1
  field_simp
  ring

end Grunwald2024Safe
