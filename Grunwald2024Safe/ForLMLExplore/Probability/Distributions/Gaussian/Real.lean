/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.Probability.Distributions.Gaussian.Real

/-!
# Real Gaussian distributions: sums of coordinates, a Gaussian integral

Complements to `LMLExplore.Probability.Distributions.Gaussian.Real`:

* `LMLExplore.hasLaw_sum_pi_gaussianReal`: under the product of the laws `𝒩(m i, v i)`, the sum of
  the coordinates has the law `𝒩(∑ m i, ∑ v i)`.
* `LMLExplore.integral_exp_mul_sub_mul_sq_gaussianReal`: for `X ∼ 𝒩(0, 1)` and `a > -1`,
  `𝔼[exp (s X - a X ^ 2 / 2)] = (√(1 + a))⁻¹ exp (s ^ 2 / (2 (1 + a)))`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace LMLExplore

/-- Under the product of the Gaussian laws `𝒩(m i, v i)`, the sum of the coordinates has the
Gaussian law `𝒩(∑ m i, ∑ v i)`. -/
lemma hasLaw_sum_pi_gaussianReal {ι : Type*} [Fintype ι] (m : ι → ℝ) (v : ι → ℝ≥0) :
    HasLaw (fun y : ι → ℝ ↦ ∑ i, y i) (gaussianReal (∑ i, m i) (∑ i, v i))
      (Measure.pi fun i ↦ gaussianReal (m i) (v i)) :=
  (iIndepFun_pi (μ := fun i ↦ gaussianReal (m i) (v i)) (X := fun _ ↦ id)
    fun _ ↦ aemeasurable_id).hasLaw_sum_gaussianReal
    (fun i ↦ (measurePreserving_eval (fun i ↦ gaussianReal (m i) (v i)) i).hasLaw) Finset.univ

/-- **A Gaussian integral**: for `X ∼ 𝒩(0, 1)` and `a > -1`,
`𝔼[exp (s X - a X ^ 2 / 2)] = (√(1 + a))⁻¹ exp (s ^ 2 / (2 (1 + a)))`. It gives the Bayes factors
of the Gaussian location model under a Gaussian prior on the mean. -/
lemma integral_exp_mul_sub_mul_sq_gaussianReal {a : ℝ} (ha : -1 < a) (s : ℝ) :
    ∫ x, exp (x * s - a * x ^ 2 / 2) ∂(gaussianReal 0 1) =
      (√(1 + a))⁻¹ * exp (s ^ 2 / (2 * (1 + a))) := by
  have ha' : 0 < 1 + a := by linarith
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  -- complete the square: `-x² / 2 + s x - a x² / 2 = s² / (2 (1 + a)) - (1 + a) / 2 (x - c)²`
  have h (x : ℝ) : gaussianPDFReal 0 1 x • exp (x * s - a * x ^ 2 / 2) =
      (√(2 * π))⁻¹ * exp (s ^ 2 / (2 * (1 + a))) *
        exp (-((1 + a) / 2) * (x - s / (1 + a)) ^ 2) := by
    rw [smul_eq_mul, gaussianPDFReal_def, NNReal.coe_one, mul_one, mul_one, mul_assoc,
      ← exp_add, mul_assoc, ← exp_add]
    congr 2
    field_simp
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x ↦ exp (-((1 + a) / 2) * x ^ 2)),
    integral_gaussian, show π / ((1 + a) / 2) = 2 * π / (1 + a) by field_simp,
    sqrt_div' _ ha'.le]
  have : 0 < √(2 * π) := by positivity
  field_simp

end LMLExplore
