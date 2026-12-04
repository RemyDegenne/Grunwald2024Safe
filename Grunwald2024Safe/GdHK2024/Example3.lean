/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs
public import Grunwald2024Safe.ForLMLExplore.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Tilted

/-!
# Example 3: the Bayes factor of the z-test with a Gaussian prior

The observations `Y_1, …, Y_n` are i.i.d. `N(μ, 1)`, the null is `μ = 0` and the prior on the
alternative is `N(0, 1)`. The Bayes factor `E = p_W(Y) / p_0(Y)` is an e-variable, its logarithm
is `-(1/2) log (n + 1) + (1/2) (n + 1) μ̆²` with `μ̆ = (∑ Y_i) / (n + 1)` the Bayes estimator, and
the test rejecting when `E ≥ 20` rejects when `|μ̆| ≥ √((2 log 20 + log (n + 1)) / (n + 1))` (15).

The proof: `∏ φ(y_i - m) = ∏ φ(y_i) exp (m S - n m ^ 2 / 2)` with `S = ∑ y_i`, and the Gaussian
integral `𝔼[exp (S X - n X ^ 2 / 2)] = (√(n + 1))⁻¹ exp (S ^ 2 / (2 (n + 1)))` for `X ∼ 𝒩(0, 1)`
gives `E = (√(n + 1))⁻¹ exp (S ^ 2 / (2 (n + 1)))`. Under the null `S ∼ 𝒩(0, n)`, and the moment
generating function of `S ^ 2` gives `𝔼[E] = 1`.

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

/-- The likelihood of `n` observations in the Gaussian location model with variance one, relative to
that of the mean `0`. -/
private lemma prod_gaussianPDFReal_one_eq {n : ℕ} (m : ℝ) (y : Fin n → ℝ) :
    ∏ i, gaussianPDFReal m 1 (y i) =
      (∏ i, gaussianPDFReal 0 1 (y i)) * exp (m * ∑ i, y i - n * m ^ 2 / 2) := by
  have h (x : ℝ) : gaussianPDFReal m 1 x = gaussianPDFReal 0 1 x * exp (m * x - m ^ 2 / 2) := by
    have h := TauCeti.Probability.gaussianPDFReal_mul_exp_div_mgf 0 1 m x
    simp only [NNReal.coe_one, one_mul, zero_add, zero_mul] at h
    rw [← h, exp_sub, mul_comm m x]
  rw [Finset.prod_congr rfl fun i _ ↦ h (y i), Finset.prod_mul_distrib, ← exp_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring_nf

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
  have hn : (0 : ℝ) < n + 1 := by positivity
  -- the closed form `E = (√(n + 1))⁻¹ exp (S ^ 2 / (2 (n + 1)))` of the Bayes factor
  have h_BF (y : Fin n → ℝ) : (∫ m, ∏ i, gaussianPDFReal m 1 (y i) ∂(gaussianReal 0 1)) /
      ∏ i, gaussianPDFReal 0 1 (y i) = (√(n + 1))⁻¹ * exp ((∑ i, y i) ^ 2 / (2 * (n + 1))) := by
    have h : (fun m ↦ ∏ i, gaussianPDFReal m 1 (y i)) = fun m ↦
        (∏ i, gaussianPDFReal 0 1 (y i)) * exp (m * ∑ i, y i - n * m ^ 2 / 2) :=
      funext fun m ↦ prod_gaussianPDFReal_one_eq m y
    rw [h, integral_const_mul, mul_div_cancel_left₀ _ (Finset.prod_pos fun i _ ↦
        gaussianPDFReal_pos 0 1 (y i) one_ne_zero).ne',
      LMLExplore.integral_exp_mul_sub_mul_sq_gaussianReal (by linarith [n.cast_nonneg (α := ℝ)]),
      add_comm 1 (n : ℝ)]
  have h_log (y : Fin n → ℝ) : log ((√(n + 1))⁻¹ * exp ((∑ i, y i) ^ 2 / (2 * (n + 1)))) =
      -(1 / 2) * log (n + 1) + (1 / 2) * (n + 1) * ((∑ i, y i) / (n + 1)) ^ 2 := by
    rw [log_mul (by positivity) (exp_pos _).ne', log_inv, log_sqrt hn.le, log_exp]
    field_simp
  simp_rw [h_BF]
  refine ⟨⟨by fun_prop, fun P hP ↦ ?_⟩, fun y ↦ ⟨h_log y, ?_, fun h1 ↦ ?_⟩⟩
  · -- under the null, `S ∼ 𝒩(0, n)`, and the moment generating function of `S ^ 2` gives
    -- `𝔼[E] = 1`
    rw [Set.mem_singleton_iff] at hP
    subst hP
    have h_law := LMLExplore.hasLaw_sum_pi_gaussianReal (fun _ : Fin n ↦ (0 : ℝ)) (fun _ ↦ 1)
    simp only [Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h_law
    set t : ℝ := 1 / (2 * (n + 1))
    have ht : 2 * ((n : ℝ≥0) : ℝ) * t < 1 := by
      rw [NNReal.coe_natCast, ← sub_pos]
      simp only [t]
      field_simp
      linarith
    have h_eq (s : ℝ) : (√(n + 1))⁻¹ * exp (s ^ 2 / (2 * (n + 1))) =
        (√(n + 1))⁻¹ * exp (t * (s - 0) ^ 2) := by
      simp only [t, sub_zero]
      congr 2
      field_simp
    rw [h_law.lintegral_comp (f := fun s ↦ ENNReal.ofReal ((√(n + 1))⁻¹ *
      exp (s ^ 2 / (2 * (n + 1))))) (by fun_prop)]
    simp_rw [h_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (((LMLExplore.integrable_exp_mul_sub_sq_gaussianReal_iff 0 n t).2 ht).const_mul _)
      (ae_of_all _ fun _ ↦ by positivity), integral_const_mul]
    have h_mgf := LMLExplore.mgf_sub_sq_gaussianReal 0 (n : ℝ≥0) ht
    rw [mgf] at h_mgf
    rw [h_mgf, NNReal.coe_natCast, show 1 - 2 * (n : ℝ) * t = ((n : ℝ) + 1)⁻¹ by
      simp only [t]; field_simp; ring, sqrt_inv, inv_inv, inv_mul_cancel₀ (by positivity),
      ENNReal.ofReal_one]
  · -- the threshold `E ≥ 20`
    rw [← log_le_log_iff (by norm_num) (by positivity), h_log, ← sqrt_sq_eq_abs,
      sqrt_le_sqrt_iff (sq_nonneg _), div_le_iff₀ hn]
    constructor <;> intro h <;> nlinarith
  · -- the Bayes estimator against the maximum likelihood estimator
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring

end Grunwald2024Safe
