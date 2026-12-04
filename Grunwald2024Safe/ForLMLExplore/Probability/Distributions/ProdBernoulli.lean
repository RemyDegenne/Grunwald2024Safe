/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.Probability.Distributions.ProdBernoulli

/-!
# Independent coins: measurability and likelihood ratios

Complements to `LMLExplore.Probability.Distributions.ProdBernoulli`: the law `prodBernoulli θ` of
independent coins depends measurably on the parameters, and the likelihood ratio of two laws of
coins, the second with parameters in the open cube, is the ratio of the masses of the points, a
product over the coins of `ψ i / η i` or `(1 - ψ i) / (1 - η i)`.

## Main statements

* `ProbabilityTheory.measurable_prodBernoulli`: `θ ↦ prodBernoulli θ` is measurable.
* `ProbabilityTheory.prodBernoulli_singleton_div_prodBernoulli_singleton`: the ratio of the masses
  of a point is the product of the ratios of the coins.
* `ProbabilityTheory.withDensity_prodBernoulli_div`,
  `ProbabilityTheory.rnDeriv_prodBernoulli_ae_eq`: the ratio of the masses of the points is the
  density of `prodBernoulli ψ` with respect to `prodBernoulli η`, for `η` in the open cube.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- The law `prodBernoulli θ` of independent coins depends measurably on the parameters `θ`: the
mass of each point is a continuous function of the clamped parameters. -/
lemma measurable_prodBernoulli :
    Measurable (prodBernoulli : (ι → ℝ) → Measure (ι → Bool)) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  have h (θ : ι → ℝ) : prodBernoulli θ s = ∑ x ∈ s.toFinset, ENNReal.ofReal
      (∏ i, if x i then (projIcc 0 1 zero_le_one (θ i) : ℝ)
        else 1 - projIcc 0 1 zero_le_one (θ i)) := by
    rw [← prodBernoulli_projIcc θ]
    conv_lhs => rw [← Set.coe_toFinset s, ← sum_measure_singleton]
    exact Finset.sum_congr rfl fun x _ ↦
      prodBernoulli_singleton (fun i _ ↦ (projIcc 0 1 zero_le_one (θ i)).prop) x
  simp_rw [h]
  refine Finset.measurable_sum _ fun x _ ↦
    ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
  refine continuous_finsetProd _ fun i _ ↦ ?_
  have : Continuous fun θ : ι → ℝ ↦ (projIcc 0 1 zero_le_one (θ i) : ℝ) :=
    continuous_subtypeVal.comp (continuous_projIcc.comp (continuous_apply i))
  split_ifs
  · exact this
  · exact continuous_const.sub this

/-- The ratio of the masses of a point `x` under two laws of coins, `ψ` in the closed cube and `η`
in the open cube, is the product over the coins of `ψ i / η i` or `(1 - ψ i) / (1 - η i)`
according to the value of the coin. -/
lemma prodBernoulli_singleton_div_prodBernoulli_singleton {ψ η : ι → ℝ}
    (hψ : ψ ∈ univ.pi fun _ ↦ Icc 0 1) (hη : η ∈ univ.pi fun _ ↦ Ioo 0 1) (x : ι → Bool) :
    prodBernoulli ψ {x} / prodBernoulli η {x} =
      ∏ i, ENNReal.ofReal (if x i then ψ i / η i else (1 - ψ i) / (1 - η i)) := by
  have hη' : η ∈ univ.pi fun _ ↦ Icc 0 1 := fun i _ ↦ Ioo_subset_Icc_self (hη i trivial)
  have h_pos : 0 < ∏ i, if x i then η i else 1 - η i := by
    refine Finset.prod_pos fun i _ ↦ ?_
    have := hη i (mem_univ i)
    split_ifs <;> linarith [this.1, this.2]
  rw [prodBernoulli_singleton hψ, prodBernoulli_singleton hη', ← ENNReal.ofReal_div_of_pos h_pos,
    ← Finset.prod_div_distrib, ENNReal.ofReal_prod_of_nonneg fun i _ ↦ ?_]
  · exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> rfl
  · have h1 := hψ i (mem_univ i)
    have h2 := hη i (mem_univ i)
    split_ifs
    · exact div_nonneg h1.1 h2.1.le
    · exact div_nonneg (by linarith [h1.2]) (by linarith [h2.2])

/-- For `η` in the open cube, `prodBernoulli ψ` has the density `x ↦ P_ψ {x} / P_η {x}` with
respect to `prodBernoulli η`. -/
lemma withDensity_prodBernoulli_div (ψ : ι → ℝ) {η : ι → ℝ}
    (hη : η ∈ univ.pi fun _ ↦ Ioo 0 1) :
    (prodBernoulli η).withDensity (fun x ↦ prodBernoulli ψ {x} / prodBernoulli η {x}) =
      prodBernoulli ψ := by
  refine Measure.ext_of_singleton fun x ↦ ?_
  rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton,
    ENNReal.div_mul_cancel (prodBernoulli_singleton_ne_zero hη x) (measure_ne_top _ _)]

/-- For `η` in the open cube, the likelihood ratio of `prodBernoulli ψ` against `prodBernoulli η`
is the ratio `x ↦ P_ψ {x} / P_η {x}` of the masses of the points. -/
lemma rnDeriv_prodBernoulli_ae_eq (ψ : ι → ℝ) {η : ι → ℝ} (hη : η ∈ univ.pi fun _ ↦ Ioo 0 1) :
    (prodBernoulli ψ).rnDeriv (prodBernoulli η) =ᵐ[prodBernoulli η]
      fun x ↦ prodBernoulli ψ {x} / prodBernoulli η {x} := by
  conv_lhs => rw [← withDensity_prodBernoulli_div ψ hη]
  exact Measure.rnDeriv_withDensity _ (.of_discrete)

end ProbabilityTheory
