/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Distributions.Chi.Basic
import Grunwald2024Safe.ForLMLExplore.Probability.MonotoneLikelihoodRatio
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.Distributions.Chi.Moments

/-!
# Total positivity of the moment generating function of the chi law

Let `ψ` be the cumulant generating function of the chi law with `k > 0` degrees of freedom, the law
of the norm of a standard Gaussian vector of dimension `k`, and `M = exp ∘ ψ` its moment generating
function. W. Kruskal (1954) proved that the noncentral t-distributions have a monotone likelihood
ratio in the noncentrality parameter. Its key step is that `(δ, x) ↦ M (δ x)` is totally positive
of order two:
`M (δ' x) M (δ x') ≤ M (δ' x') M (δ x)` for `δ ≤ δ'` and `x ≤ x'`. This is what makes the laws of
the direction `Y / ‖Y‖` of a Gaussian vector `Y ∼ N(δ v, I)` have a monotone likelihood ratio in
`⟪Y / ‖Y‖, v⟫`, since their densities with respect to the law of the direction of a standard
Gaussian vector are `m ↦ exp (-δ² ‖v‖² / 2) M (δ ⟪m, v⟫)`.

## Main statements

* `TauCeti.Probability.monotone_mgf_chiMeasure`: `M` is nondecreasing.
* `TauCeti.Probability.monotone_mul_deriv_cgf_chiMeasure`: `y ↦ y ψ'(y)` is nondecreasing.
* `TauCeti.Probability.cgf_chiMeasure_mul_add_le`: `(δ, x) ↦ ψ (δ x)` is supermodular,
  `ψ (δ' x) + ψ (δ x') ≤ ψ (δ' x') + ψ (δ x)` for `δ ≤ δ'` and `x ≤ x'`.
* `TauCeti.Probability.mgf_chiMeasure_mul_mul_le`: the same for the moment generating function,
  `M (δ' x) M (δ x') ≤ M (δ' x') M (δ x)`.

## Implementation notes

For `δ < δ'`, the derivative of `x ↦ ψ (δ' x) - ψ (δ x)` is `(h (δ' x) - h (δ x)) / x` with
`h y = y ψ'(y)`, so the supermodularity follows from the monotonicity of `h`. On `[0, ∞)`, `h` is
the product of two nonnegative nondecreasing functions, `ψ'` being nondecreasing by convexity and
nonnegative because the chi law lives on `[0, ∞)`. On `(-∞, 0]`, the monotonicity of `h` is
Kruskal's inequality, proved here by a change of scale rather than by Kruskal's computation: with
`R` of chi law, `s ψ'(-s) = E [s R e^{-s R}] / E [e^{-s R}]` is the mean of `w e^{-w}` against
`w e^{-w}`-tilted chi law of scale `s`, `w ↦ e^{-w}` times the chi density
`w ↦ C w^{k-1} e^{-w² / (2 s²)} / s^k`. The ratio of these densities at the scales `s ≤ s'` is
`w ↦ (s / s')^k e^{w² (1 / s² - 1 / s'²) / 2}`, nondecreasing on `(0, ∞)`
(`TauCeti.Probability.chiPDF_mul_chiPDF_le`), so the mean of `w` increases with the scale, by
stochastic dominance under a monotone likelihood ratio
(`ProbabilityTheory.lintegral_mul_mul_lintegral_le_of_monovary`).

## References

* W. Kruskal, *The monotonicity of the ratio of two noncentral t density functions*, Ann. Math.
  Statist. 25 (1954), 162–165.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace TauCeti.Probability

variable {k s s' : ℝ}

/-- The chi densities at the scales `s ≤ s'` have a likelihood ratio nondecreasing on `ℝ`: in the
cross-product form, `f_{s'} (y) f_s (y') ≤ f_{s'} (y') f_s (y)` for `y ≤ y'`. -/
lemma chiPDF_mul_chiPDF_le (hk : 0 < k) (hs : 0 < s) (hss' : s ≤ s') {y y' : ℝ}
    (hyy' : y ≤ y') :
    chiPDF k s' y * chiPDF k s y' ≤ chiPDF k s' y' * chiPDF k s y := by
  have hs' : 0 < s' := hs.trans_le hss'
  rcases le_or_gt y 0 with hy | hy
  · simp [chiPDF_of_nonpos hy]
  have hy' : 0 < y' := hy.trans_le hyy'
  rw [chiPDF_of_pos hk hs' hy, chiPDF_of_pos hk hs hy', chiPDF_of_pos hk hs' hy',
    chiPDF_of_pos hk hs hy, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set C := (2 : ℝ) ^ (1 - k / 2) / Real.Gamma (k / 2)
  have hC : 0 ≤ C := div_nonneg (by positivity) (Real.Gamma_pos_of_pos (by linarith)).le
  have hpow : (y / s') ^ (k - 1) * (y' / s) ^ (k - 1) =
      (y' / s') ^ (k - 1) * (y / s) ^ (k - 1) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  have hexp : rexp (-(y / s') ^ 2 / 2) * rexp (-(y' / s) ^ 2 / 2) ≤
      rexp (-(y' / s') ^ 2 / 2) * rexp (-(y / s) ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have hu : 1 / s' ≤ 1 / s := one_div_le_one_div_of_le hs hss'
    have hu' : 0 < 1 / s' := by positivity
    have h1 : y ^ 2 ≤ y' ^ 2 := pow_le_pow_left₀ hy.le hyy' 2
    have h2 : (1 / s') ^ 2 ≤ (1 / s) ^ 2 := pow_le_pow_left₀ hu'.le hu 2
    have key : (y' ^ 2 - y ^ 2) * ((1 / s) ^ 2 - (1 / s') ^ 2) ≥ 0 :=
      mul_nonneg (by linarith) (by linarith)
    have e1 : (y / s') ^ 2 = y ^ 2 * (1 / s') ^ 2 := by ring
    have e2 : (y' / s) ^ 2 = y' ^ 2 * (1 / s) ^ 2 := by ring
    have e3 : (y' / s') ^ 2 = y' ^ 2 * (1 / s') ^ 2 := by ring
    have e4 : (y / s) ^ 2 = y ^ 2 * (1 / s) ^ 2 := by ring
    rw [e1, e2, e3, e4]
    nlinarith
  calc C * (y / s') ^ (k - 1) * rexp (-(y / s') ^ 2 / 2) / s' *
        (C * (y' / s) ^ (k - 1) * rexp (-(y' / s) ^ 2 / 2) / s)
      = C ^ 2 / (s * s') * ((y / s') ^ (k - 1) * (y' / s) ^ (k - 1)) *
          (rexp (-(y / s') ^ 2 / 2) * rexp (-(y' / s) ^ 2 / 2)) := by
        field_simp
  _ ≤ C ^ 2 / (s * s') * ((y' / s') ^ (k - 1) * (y / s) ^ (k - 1)) *
          (rexp (-(y' / s') ^ 2 / 2) * rexp (-(y / s) ^ 2 / 2)) := by
        rw [hpow]
        gcongr
  _ = C * (y' / s') ^ (k - 1) * rexp (-(y' / s') ^ 2 / 2) / s' *
        (C * (y / s) ^ (k - 1) * rexp (-(y / s) ^ 2 / 2) / s) := by
        field_simp


/-- The chi law lives on `[0, ∞)`, in every parameter regime. -/
lemma ae_nonneg_chiMeasure (k s : ℝ) : ∀ᵐ x ∂chiMeasure k s, 0 ≤ x := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [chiMeasure_of_neg hk]
  · by_cases hs : 0 < s
    · simp [chiMeasure_zero hs]
    · simp [chiMeasure_of_scale_nonpos (not_lt.mp hs)]
  · filter_upwards [ae_pos_chiMeasure (s := s) hk] with x hx using hx.le

/-- Every exponential moment of the chi law is finite, so the interior of the set where they are
is the whole line. -/
lemma interior_integrableExpSet_chiMeasure (k s : ℝ) :
    interior (integrableExpSet id (chiMeasure k s)) = Set.univ := by
  simp

/-- The cumulant generating function of the chi law is analytic on `ℝ`. -/
lemma analyticOnNhd_cgf_chiMeasure (k s : ℝ) :
    AnalyticOnNhd ℝ (cgf id (chiMeasure k s)) Set.univ := by
  simpa using analyticOnNhd_cgf (X := id) (μ := chiMeasure k s)

/-- The cumulant generating function of the chi law is differentiable. -/
lemma differentiable_cgf_chiMeasure (k s : ℝ) : Differentiable ℝ (cgf id (chiMeasure k s)) :=
  fun y ↦ (analyticOnNhd_cgf_chiMeasure k s y (Set.mem_univ y)).differentiableAt

/-- The derivative of the cumulant generating function of the chi law is differentiable. -/
lemma differentiable_deriv_cgf_chiMeasure (k s : ℝ) :
    Differentiable ℝ (deriv (cgf id (chiMeasure k s))) :=
  fun y ↦ ((analyticOnNhd_cgf_chiMeasure k s).deriv y (Set.mem_univ y)).differentiableAt

/-- The derivative `ψ'(y)` of the cumulant generating function of the chi law, the mean of the
tilted law, is nonnegative, since the chi law lives on `[0, ∞)`. -/
lemma deriv_cgf_chiMeasure_nonneg (k s y : ℝ) : 0 ≤ deriv (cgf id (chiMeasure k s)) y := by
  rw [deriv_cgf (by simp)]
  refine div_nonneg (integral_nonneg_of_ae ?_) (mgf_nonneg)
  filter_upwards [ae_nonneg_chiMeasure k s] with x hx
  exact mul_nonneg hx (Real.exp_pos _).le

/-- The derivative of the cumulant generating function of the chi law is nondecreasing: its own
derivative is the variance of the tilted law. -/
lemma monotone_deriv_cgf_chiMeasure (k s : ℝ) : Monotone (deriv (cgf id (chiMeasure k s))) := by
  refine monotone_of_deriv_nonneg (differentiable_deriv_cgf_chiMeasure k s) fun y ↦ ?_
  have h := iteratedDeriv_two_cgf_eq_integral (X := id) (μ := chiMeasure k s) (v := y) (by simp)
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h
  rw [h]
  exact div_nonneg (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    mgf_nonneg

/-- The moment generating function of the chi law is nondecreasing, since the law lives on
`[0, ∞)`. -/
lemma monotone_mgf_chiMeasure (k s : ℝ) : Monotone (mgf id (chiMeasure k s)) := by
  intro t t' ht
  refine integral_mono_ae (integrable_exp_mul_id_chiMeasure k s t)
    (integrable_exp_mul_id_chiMeasure k s t') ?_
  filter_upwards [ae_nonneg_chiMeasure k s] with r hr
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht hr)

/-- The moment generating function of the chi law with `k ≥ 0` degrees of freedom is positive. -/
lemma mgf_chiMeasure_pos (hk : 0 ≤ k) (t : ℝ) : 0 < mgf id (chiMeasure k 1) t := by
  have := isProbabilityMeasure_chiMeasure hk one_pos
  exact mgf_pos (integrable_exp_mul_id_chiMeasure k 1 t)

/-- The expectation of `w e^{-w}` under the chi law of scale `s` is `s E[R e^{-s R}]`, for `R` of
chi law of scale `1`. -/
lemma integral_mul_exp_neg_chiMeasure (k : ℝ) (hs : 0 < s) :
    ∫ w, w * rexp (-w) ∂chiMeasure k s = s * ∫ r, r * rexp (-s * r) ∂chiMeasure k 1 := by
  have h := chiMeasure_map_const_mul (k := k) (s := 1) hs
  rw [mul_one] at h
  rw [← h, integral_map (by fun_prop) (by fun_prop), ← integral_const_mul]
  congr 1 with r
  ring_nf

/-- The expectation of `e^{-w}` under the chi law of scale `s` is `E[e^{-s R}]`, for `R` of chi law
of scale `1`. -/
lemma integral_exp_neg_chiMeasure (k : ℝ) (hs : 0 < s) :
    ∫ w, rexp (-w) ∂chiMeasure k s = mgf id (chiMeasure k 1) (-s) := by
  have h := chiMeasure_map_const_mul (k := k) (s := 1) hs
  rw [mul_one] at h
  rw [← h, integral_map (by fun_prop) (by fun_prop), mgf]
  congr 1 with r
  simp

/-- An integral against the `e^{-w}`-tilted Lebesgue measure with the chi density is an expectation
under the chi law. -/
private lemma lintegral_chiPDF_mul_ofReal (hk : 0 < k) (s : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (hf_int : Integrable (fun w ↦ f w * rexp (-w)) (chiMeasure k s))
    (hf_nonneg : ∀ w, 0 ≤ w → 0 ≤ f w) :
    ∫⁻ y, chiPDF k s y * ENNReal.ofReal (f y)
        ∂(volume.withDensity fun y ↦ ENNReal.ofReal (rexp (-y))) =
      ENNReal.ofReal (∫ w, f w * rexp (-w) ∂chiMeasure k s) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf_int, chiMeasure_eq_withDensity hk,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  · refine lintegral_congr fun y ↦ ?_
    rcases le_or_gt y 0 with hy | hy
    · simp [chiPDF_of_nonpos hy]
    · simp only [Pi.mul_apply]
      rw [ENNReal.ofReal_mul (hf_nonneg y hy.le)]
      ring
  · filter_upwards [ae_nonneg_chiMeasure k s] with w hw
    exact mul_nonneg (hf_nonneg w hw) (Real.exp_pos _).le

/-- **Kruskal's inequality for the chi law**: `s ↦ s ψ'(-s)` is nondecreasing on `(0, ∞)`, where
`ψ` is the cumulant generating function of the chi law. -/
lemma mul_deriv_cgf_chiMeasure_neg_le (hk : 0 < k) (hs : 0 < s) (hss' : s ≤ s') :
    s * deriv (cgf id (chiMeasure k 1)) (-s) ≤ s' * deriv (cgf id (chiMeasure k 1)) (-s') := by
  have hs' : 0 < s' := hs.trans_le hss'
  have h_eq (s : ℝ) (hs : 0 < s) : s * deriv (cgf id (chiMeasure k 1)) (-s) =
      (∫ w, w * rexp (-w) ∂chiMeasure k s) / ∫ w, rexp (-w) ∂chiMeasure k s := by
    rw [deriv_cgf (by simp), integral_mul_exp_neg_chiMeasure k hs,
      integral_exp_neg_chiMeasure k hs, mul_div_assoc]
    rfl
  have hD (s : ℝ) (hs : 0 < s) : 0 < ∫ w, rexp (-w) ∂chiMeasure k s := by
    have := isProbabilityMeasure_chiMeasure hk.le hs
    exact integral_exp_pos (μ := chiMeasure k s) (f := fun w ↦ -w)
      (by simpa using integrable_exp_mul_id_chiMeasure k s (-1))
  have hint (s : ℝ) : Integrable (fun w ↦ w * rexp (-w)) (chiMeasure k s) := by
    have := integrable_pow_mul_exp_of_mem_interior_integrableExpSet (X := id)
      (μ := chiMeasure k s) (v := -1) (by simp) 1
    simpa using this
  have hint' (s : ℝ) : Integrable (fun w ↦ 1 * rexp (-w)) (chiMeasure k s) := by
    simpa using integrable_exp_mul_id_chiMeasure k s (-1)
  set μ : Measure ℝ := volume.withDensity fun y ↦ ENNReal.ofReal (rexp (-y))
  have key := lintegral_mul_mul_lintegral_le_of_monovary (μ := μ) (t := id)
    (measurable_chiPDF k s) (measurable_chiPDF k s')
    (fun y y' hyy' ↦ chiPDF_mul_chiPDF_le hk hs hss' hyy') ENNReal.measurable_ofReal
    (fun y y' h ↦ ENNReal.ofReal_le_ofReal h.le)
  have e1 := lintegral_chiPDF_mul_ofReal hk s id measurable_id (hint s) fun w hw ↦ hw
  have e2 := lintegral_chiPDF_mul_ofReal hk s' id measurable_id (hint s') fun w hw ↦ hw
  have e3 := lintegral_chiPDF_mul_ofReal hk s (fun _ ↦ 1) measurable_const (hint' s)
    fun _ _ ↦ zero_le_one
  have e4 := lintegral_chiPDF_mul_ofReal hk s' (fun _ ↦ 1) measurable_const (hint' s')
    fun _ _ ↦ zero_le_one
  simp only [id, ENNReal.ofReal_one, mul_one, one_mul] at e1 e2 e3 e4
  have hN (s : ℝ) : 0 ≤ ∫ w, w * rexp (-w) ∂chiMeasure k s := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_nonneg_chiMeasure k s] with w hw
    exact mul_nonneg hw (Real.exp_pos _).le
  rw [e1, e2, e3, e4, ← ENNReal.ofReal_mul (hN s), ← ENNReal.ofReal_mul (hN s'),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (hN s') (hD s hs).le)] at key
  rw [h_eq s hs, h_eq s' hs', div_le_div_iff₀ (hD s hs) (hD s' hs')]
  linarith


/-- **Kruskal's inequality for the chi law**, in derivative form: `y ↦ y ψ'(y)` is nondecreasing on
`ℝ`, where `ψ` is the cumulant generating function of the chi law. -/
lemma monotone_mul_deriv_cgf_chiMeasure (hk : 0 < k) :
    Monotone fun y ↦ y * deriv (cgf id (chiMeasure k 1)) y := by
  set ψ' := deriv (cgf id (chiMeasure k 1))
  intro a b hab
  simp only
  rcases le_or_gt 0 a with ha | ha
  · exact mul_le_mul hab (monotone_deriv_cgf_chiMeasure k 1 hab)
      (deriv_cgf_chiMeasure_nonneg k 1 a) (ha.trans hab)
  rcases le_or_gt 0 b with hb | hb
  · exact (mul_nonpos_of_nonpos_of_nonneg ha.le (deriv_cgf_chiMeasure_nonneg k 1 a)).trans
      (mul_nonneg hb (deriv_cgf_chiMeasure_nonneg k 1 b))
  have h := mul_deriv_cgf_chiMeasure_neg_le hk (neg_pos.mpr hb) (neg_le_neg hab)
  simp only [neg_neg] at h
  linarith

/-- **Total positivity of the moment generating function of the chi law** (W. Kruskal, 1954):
`(δ, x) ↦ ψ(δ x)` is supermodular, `ψ(δ' x) + ψ(δ x') ≤ ψ(δ' x') + ψ(δ x)` for `δ ≤ δ'` and
`x ≤ x'`, where `ψ` is the cumulant generating function of the chi law. -/
lemma cgf_chiMeasure_mul_add_le (hk : 0 ≤ k) {δ δ' x x' : ℝ} (hδ : δ ≤ δ') (hx : x ≤ x') :
    cgf id (chiMeasure k 1) (δ' * x) + cgf id (chiMeasure k 1) (δ * x') ≤
      cgf id (chiMeasure k 1) (δ' * x') + cgf id (chiMeasure k 1) (δ * x) := by
  rcases hk.eq_or_lt with rfl | hk
  · simp [chiMeasure_zero one_pos, cgf, mgf]
  set ψ := cgf id (chiMeasure k 1)
  set g : ℝ → ℝ := fun x ↦ ψ (δ' * x) - ψ (δ * x)
  have hψ := differentiable_cgf_chiMeasure k 1
  have hg_deriv (x : ℝ) : HasDerivAt g (δ' * deriv ψ (δ' * x) - δ * deriv ψ (δ * x)) x := by
    have h1 := ((hψ (δ' * x)).hasDerivAt.comp x ((hasDerivAt_id x).const_mul δ'))
    have h2 := ((hψ (δ * x)).hasDerivAt.comp x ((hasDerivAt_id x).const_mul δ))
    convert h1.sub h2 using 1
    · rfl
    · simp only [ψ]
      ring
  have hg : Monotone g := by
    refine monotone_of_deriv_nonneg (fun x ↦ (hg_deriv x).differentiableAt) fun x ↦ ?_
    rw [(hg_deriv x).deriv]
    have hmono := monotone_mul_deriv_cgf_chiMeasure hk
    have hx_eq : x * (δ' * deriv ψ (δ' * x) - δ * deriv ψ (δ * x)) =
        (δ' * x) * deriv ψ (δ' * x) - (δ * x) * deriv ψ (δ * x) := by ring
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · have h := hmono (mul_le_mul_of_nonpos_right hδ hx0.le)
      simp only at h
      nlinarith
    · simp only [mul_zero]
      nlinarith [deriv_cgf_chiMeasure_nonneg k 1 0]
    · have h := hmono (mul_le_mul_of_nonneg_right hδ hx0.le)
      simp only at h
      nlinarith
  have := hg hx
  simp only [g] at this
  linarith

/-- **Total positivity of the moment generating function of the chi law** (W. Kruskal, 1954):
`M (δ' x) M (δ x') ≤ M (δ' x') M (δ x)` for `δ ≤ δ'` and `x ≤ x'`, where `M` is the moment
generating function of the chi law. -/
theorem mgf_chiMeasure_mul_mul_le (hk : 0 ≤ k) {δ δ' x x' : ℝ} (hδ : δ ≤ δ') (hx : x ≤ x') :
    mgf id (chiMeasure k 1) (δ' * x) * mgf id (chiMeasure k 1) (δ * x') ≤
      mgf id (chiMeasure k 1) (δ' * x') * mgf id (chiMeasure k 1) (δ * x) := by
  have := isProbabilityMeasure_chiMeasure hk one_pos
  have h (t : ℝ) : mgf id (chiMeasure k 1) t = rexp (cgf id (chiMeasure k 1) t) :=
    (exp_cgf (integrable_exp_mul_id_chiMeasure k 1 t)).symm
  simp_rw [h, ← Real.exp_add, Real.exp_le_exp]
  exact cgf_chiMeasure_mul_add_le hk hδ hx

end TauCeti.Probability
