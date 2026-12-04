/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.ForLMLExplore.EValues.Numeraire.Minimizer
public import Grunwald2024Safe.ForLMLExplore.Probability.Distributions.ProdBernoulli

/-!
# The numeraire of i.i.d. coins against independent coins

Let `θ : ι → ℝ` be the parameters of independent coins, in the cube `[0, 1] ^ ι`, whose average
`θ̄ = (∑ i, θ i) / card ι` lies in `(0, 1)`. Against the null of the laws of i.i.d. coins, the
likelihood ratio of `prodBernoulli θ` to the i.i.d. law of parameter `θ̄` is an e-variable: under
the i.i.d. law of parameter `m`, its expectation is the product of the nonnegative factors
`θ i / θ̄ * m + (1 - θ i) / (1 - θ̄) * (1 - m)`, whose sum is the number of coins, hence at most
one. It is then the numeraire of every set of i.i.d. laws that contains the one of parameter `θ̄`,
the largest e-power of that set is the relative entropy from `prodBernoulli θ` to the i.i.d. law
of parameter `θ̄`, and that law is the reverse information projection when no coin of `θ` is
degenerate. For two categories of coins, this is the GRO e-variable of the 2 × 2 contingency table
[GdHK24, Example 2], which [GdHK24] attributes to [TLG21].

## Main statements

* `ProbabilityTheory.lintegral_prodBernoulli_div_prodBernoulli_average_le_one`,
  `ProbabilityTheory.isEVar_prodBernoulli_div_prodBernoulli_average`: the likelihood ratio against
  the i.i.d. law at the average is an e-variable for the i.i.d. laws.
* `ProbabilityTheory.isNumeraire_prodBernoulli_div_prodBernoulli_average`: it is the numeraire.
* `ProbabilityTheory.maxEPower_prodBernoulli_average`: the largest e-power is the relative entropy
  to the i.i.d. law at the average.
* `ProbabilityTheory.ripr_prodBernoulli_average`: that law is the reverse information projection,
  for parameters in the open cube.

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
* [TLG21] R. Turner, A. Ly and P. Grünwald, *Safe tests and always-valid confidence intervals for
  contingency tables and beyond*, arXiv:2106.02693.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] {θ : ι → ℝ}

/-- Nonnegative reals whose sum is their number have a product at most one, as `z ≤ exp (z - 1)`
(AM-GM). -/
private lemma prod_le_one_of_sum_eq_card {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i)
    (h : ∑ i, z i = Fintype.card ι) : ∏ i, z i ≤ 1 := by
  calc ∏ i, z i
  _ ≤ ∏ i, Real.exp (z i - 1) :=
    Finset.prod_le_prod₀ (fun i _ ↦ hz i) fun i _ ↦ by linarith [Real.add_one_le_exp (z i - 1)]
  _ = 1 := by simp [← Real.exp_sum, Finset.sum_sub_distrib, h]

/-- The i.i.d. law whose parameter is the average of the parameters of `θ`, when that average is
in `(0, 1)`, has its parameters in the open cube. -/
private lemma average_mem_pi_Ioo (h₀ : 0 < (∑ i, θ i) / Fintype.card ι)
    (h₁ : (∑ i, θ i) / Fintype.card ι < 1) :
    (fun _ : ι ↦ (∑ i, θ i) / Fintype.card ι) ∈ univ.pi fun _ ↦ Ioo 0 1 :=
  fun _ _ ↦ ⟨h₀, h₁⟩

/-- **The likelihood ratio against the i.i.d. law at the average is an e-variable**
[GdHK24, Example 2]. For independent coins with parameters `θ` in `[0, 1] ^ ι`, whose average `θ̄`
lies in `(0, 1)`, and every `m`, the likelihood ratio of `prodBernoulli θ` to the i.i.d. law of
parameter `θ̄` has expectation at most one under the i.i.d. law of parameter `m`: the expectation is
the product of the nonnegative factors `θ i / θ̄ * m + (1 - θ i) / (1 - θ̄) * (1 - m)` (`m`
clamped to `[0, 1]`), whose sum is `card ι`. -/
lemma lintegral_prodBernoulli_div_prodBernoulli_average_le_one
    (hθ : θ ∈ univ.pi fun _ ↦ Icc 0 1) (h₀ : 0 < (∑ i, θ i) / Fintype.card ι)
    (h₁ : (∑ i, θ i) / Fintype.card ι < 1) (m : ℝ) :
    ∫⁻ x, prodBernoulli θ {x} / prodBernoulli (fun _ ↦ (∑ i, θ i) / Fintype.card ι) {x}
      ∂(prodBernoulli fun _ : ι ↦ m) ≤ 1 := by
  set a := (∑ i, θ i) / Fintype.card ι with ha
  set m' : ℝ := ↑(projIcc (0 : ℝ) 1 zero_le_one m)
  have hm' : m' ∈ Icc (0 : ℝ) 1 := (projIcc 0 1 zero_le_one m).prop
  rw [← prodBernoulli_projIcc (fun _ : ι ↦ m),
    lintegral_prodBernoulli_div_prodBernoulli hθ (average_mem_pi_Ioo h₀ h₁) fun _ _ ↦ hm',
    ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ ?_]
  · refine ENNReal.ofReal_le_one.2 (prod_le_one_of_sum_eq_card (fun i ↦ ?_) ?_)
    · have h := hθ i (mem_univ i)
      exact add_nonneg (mul_nonneg (div_nonneg h.1 h₀.le) hm'.1)
        (mul_nonneg (div_nonneg (by linarith [h.2]) (by linarith)) (by linarith [hm'.2]))
    · have hn : (0 : ℝ) < Fintype.card ι := by
        rcases (Fintype.card ι).eq_zero_or_pos with h | h
        · simp [ha, h] at h₀
        · exact_mod_cast h
      have hsum : ∑ i, θ i = a * Fintype.card ι := by rw [ha]; field_simp
      have h1a : 1 - a ≠ 0 := by linarith
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div,
        ← Finset.sum_div, Finset.sum_sub_distrib, hsum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp
      ring
  · have h := hθ i (mem_univ i)
    exact add_nonneg (mul_nonneg (div_nonneg h.1 h₀.le) hm'.1)
      (mul_nonneg (div_nonneg (by linarith [h.2]) (by linarith)) (by linarith [hm'.2]))

/-- **The likelihood ratio against the i.i.d. law at the average is an e-variable for the i.i.d.
laws** [GdHK24, Example 2, (14)]. For independent coins with parameters `θ` in `[0, 1] ^ ι`, whose
average `θ̄` lies in `(0, 1)`, the likelihood ratio of `prodBernoulli θ` to the i.i.d. law of
parameter `θ̄` is an e-variable for the laws of i.i.d. coins. -/
lemma isEVar_prodBernoulli_div_prodBernoulli_average (hθ : θ ∈ univ.pi fun _ ↦ Icc 0 1)
    (h₀ : 0 < (∑ i, θ i) / Fintype.card ι) (h₁ : (∑ i, θ i) / Fintype.card ι < 1) :
    IsEVar (fun x ↦ prodBernoulli θ {x} /
        prodBernoulli (fun _ ↦ (∑ i, θ i) / Fintype.card ι) {x})
      (range fun m : ℝ ↦ prodBernoulli fun _ : ι ↦ m) where
  measurable := .of_discrete
  lintegral_le_one := by
    rintro _ ⟨m, rfl⟩
    exact lintegral_prodBernoulli_div_prodBernoulli_average_le_one hθ h₀ h₁ m

/-- **The numeraire of i.i.d. coins against independent coins** [GdHK24, Example 2, (14)]. For
independent coins with parameters `θ` in `[0, 1] ^ ι`, whose average `θ̄` lies in `(0, 1)`, and a
set `C` of parameters that contains `θ̄`, the likelihood ratio of `prodBernoulli θ` to the i.i.d.
law of parameter `θ̄` is the numeraire of the laws of i.i.d. coins with parameters in `C`. -/
lemma isNumeraire_prodBernoulli_div_prodBernoulli_average (hθ : θ ∈ univ.pi fun _ ↦ Icc 0 1)
    (h₀ : 0 < (∑ i, θ i) / Fintype.card ι) (h₁ : (∑ i, θ i) / Fintype.card ι < 1) {C : Set ℝ}
    (hC : (∑ i, θ i) / Fintype.card ι ∈ C) :
    IsNumeraire (fun x ↦ prodBernoulli θ {x} /
        prodBernoulli (fun _ ↦ (∑ i, θ i) / Fintype.card ι) {x})
      ((fun m : ℝ ↦ prodBernoulli fun _ : ι ↦ m) '' C) (prodBernoulli θ) := by
  have hη := average_mem_pi_Ioo h₀ h₁
  refine isNumeraire_of_ae_eq_rnDeriv ?_
    ((isEVar_prodBernoulli_div_prodBernoulli_average hθ h₀ h₁).anti_set (image_subset_range _ _))
    (subset_effectiveSet ⟨_, hC, rfl⟩) (prodBernoulli_absolutelyContinuous θ hη)
    ((prodBernoulli_absolutelyContinuous θ hη).ae_le (rnDeriv_prodBernoulli_ae_eq θ hη).symm)
  rintro _ ⟨m, -, rfl⟩
  exact prob_le_one

/-- **The largest e-power of i.i.d. coins against independent coins** [GdHK24, Example 2]. For
independent coins with parameters `θ` in `[0, 1] ^ ι`, whose average `θ̄` lies in `(0, 1)`, and a
set `C` of parameters that contains `θ̄`, the largest e-power of the laws of i.i.d. coins with
parameters in `C` under `prodBernoulli θ` is the relative entropy from `prodBernoulli θ` to the
i.i.d. law of parameter `θ̄`, the expected logarithm of the likelihood ratio. -/
lemma maxEPower_prodBernoulli_average (hθ : θ ∈ univ.pi fun _ ↦ Icc 0 1)
    (h₀ : 0 < (∑ i, θ i) / Fintype.card ι) (h₁ : (∑ i, θ i) / Fintype.card ι < 1) {C : Set ℝ}
    (hC : (∑ i, θ i) / Fintype.card ι ∈ C) :
    maxEPower (prodBernoulli θ) ((fun m : ℝ ↦ prodBernoulli fun _ : ι ↦ m) '' C) =
        ∫ᵉ x, ENNReal.log (prodBernoulli θ {x} /
          prodBernoulli (fun _ ↦ (∑ i, θ i) / Fintype.card ι) {x}) ∂(prodBernoulli θ) ∧
      ∫ᵉ x, ENNReal.log (prodBernoulli θ {x} /
          prodBernoulli (fun _ ↦ (∑ i, θ i) / Fintype.card ι) {x}) ∂(prodBernoulli θ) =
        klIntegral (prodBernoulli θ) (prodBernoulli fun _ ↦ (∑ i, θ i) / Fintype.card ι) := by
  have hη := average_mem_pi_Ioo h₀ h₁
  have hQR := prodBernoulli_absolutelyContinuous θ hη
  have hS : ∀ P ∈ (fun m : ℝ ↦ prodBernoulli fun _ : ι ↦ m) '' C, P univ ≤ 1 := by
    rintro _ ⟨m, -, rfl⟩
    exact prob_le_one
  have h_log : ∫ᵉ x, ENNReal.log (prodBernoulli θ {x} /
      prodBernoulli (fun _ ↦ (∑ i, θ i) / Fintype.card ι) {x}) ∂(prodBernoulli θ) =
      klIntegral (prodBernoulli θ) (prodBernoulli fun _ ↦ (∑ i, θ i) / Fintype.card ι) := by
    rw [← eintegral_log_rnDeriv_eq_klIntegral hQR]
    refine eintegral_congr_ae ?_
    filter_upwards [hQR.ae_le (rnDeriv_prodBernoulli_ae_eq θ hη)] with x hx
    rw [hx]
  refine ⟨le_antisymm ?_ ?_, h_log⟩
  · rw [h_log, maxEPower_def]
    exact maxUtility_le_klIntegral_of_mem_effectiveSet hS (subset_effectiveSet ⟨_, hC, rfl⟩)
  · exact ((isEVar_prodBernoulli_div_prodBernoulli_average hθ h₀ h₁).anti_set
      (image_subset_range _ _)).eintegral_log_le_maxEPower _

/-- **The reverse information projection of independent coins on i.i.d. coins**
[GdHK24, Example 2]. For independent coins with parameters `θ` in the open cube `(0, 1) ^ ι`, `ι`
nonempty, and a set `C` of parameters that contains their average `θ̄`, the reverse information
projection of `prodBernoulli θ` on the laws of i.i.d. coins with parameters in `C` is the i.i.d. law
of parameter `θ̄`. -/
lemma ripr_prodBernoulli_average [Nonempty ι] (hθ : θ ∈ univ.pi fun _ ↦ Ioo 0 1) {C : Set ℝ}
    (hC : (∑ i, θ i) / Fintype.card ι ∈ C) :
    ripr (prodBernoulli θ) ((fun m : ℝ ↦ prodBernoulli fun _ : ι ↦ m) '' C) =
      prodBernoulli fun _ ↦ (∑ i, θ i) / Fintype.card ι := by
  have hθ' : θ ∈ univ.pi fun _ ↦ Icc 0 1 := fun i _ ↦ Ioo_subset_Icc_self (hθ i trivial)
  -- the average of parameters in `(0, 1)` is in `(0, 1)`
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h₀ : 0 < (∑ i, θ i) / Fintype.card ι :=
    div_pos (Finset.sum_pos (fun i _ ↦ (hθ i trivial).1) Finset.univ_nonempty) hn
  have h₁ : (∑ i, θ i) / Fintype.card ι < 1 := by
    rw [div_lt_one hn]
    calc ∑ i, θ i
    _ < ∑ _ : ι, (1 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ (hθ i trivial).2
    _ = Fintype.card ι := by simp
  have hη := average_mem_pi_Ioo h₀ h₁
  have hS : ∀ P ∈ (fun m : ℝ ↦ prodBernoulli fun _ : ι ↦ m) '' C, P univ ≤ 1 := by
    rintro _ ⟨m, -, rfl⟩
    exact prob_le_one
  refine ripr_eq_of_isEVar_rnDeriv hS (subset_effectiveSet ⟨_, hC, rfl⟩)
    (prodBernoulli_absolutelyContinuous θ hη) (prodBernoulli_absolutelyContinuous _ hθ) ?_
  refine ((isEVar_prodBernoulli_div_prodBernoulli_average hθ' h₀ h₁).anti_set
    (image_subset_range _ _)).congr (Measure.measurable_rnDeriv _ _) ?_
  rintro _ ⟨m, -, rfl⟩
  exact (prodBernoulli_absolutelyContinuous _ hη).ae_le (rnDeriv_prodBernoulli_ae_eq θ hη).symm

end ProbabilityTheory
