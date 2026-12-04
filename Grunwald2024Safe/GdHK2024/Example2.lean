/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs
public import Grunwald2024Safe.ForLMLExplore.EValues.Numeraire.ProdBernoulli

/-!
# Example 2: the GRO e-variable of a 2 × 2 contingency table

The observations `Y_i ∈ {0, 1}` are independent, `Y_i` a Bernoulli variable of parameter `θ_i`. In
the 2 × 2 table of [GdHK24] the parameter is `μ_{1|a}` or `μ_{1|b}`, according to the category
`x_i ∈ {a, b}` of the observation, which is fixed in advance. The null is that the `Y_i` are
i.i.d. Bernoulli variables, of some parameter `μ ∈ [0, 1]`. The reverse information projection of
the alternative on the null is the i.i.d. law of parameter `θ̄`, the average of the `θ_i`
([GdHK24] cites Turner, Ly and Grünwald for it), so the GRO e-variable is the likelihood ratio of
the alternative to that i.i.d. law (14).

The proof does not go through the reverse information projection: under the i.i.d. law of
parameter `m`, the expectation of the likelihood ratio is a product of nonnegative factors whose
sum is the number of observations, hence at most one
(`ProbabilityTheory.isEVar_prodBernoulli_div_prodBernoulli_average`), and an e-variable that is a
likelihood ratio against a member of the null has the largest expected logarithm, the relative
entropy to that member, which is then the smallest over the effective null
(`ProbabilityTheory.maxEPower_prodBernoulli_average`).

## Main statements

* `Grunwald2024Safe.example_2`: [GdHK24, Example 2, (14)].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Grunwald2024Safe

/-- **The GRO e-variable of the 2 × 2 table** [GdHK24, Example 2, (14)]. Let the observations
`Y_i ∈ {0, 1}`, `i ∈ ι`, be independent with `P(Y_i = 1) = θ_i`, and let `θ̄` be the average of
the `θ_i`, assumed in `(0, 1)`. Against the null of the i.i.d. Bernoulli laws of parameter
`m ∈ [0, 1]`, the likelihood ratio `E*` of the alternative to the i.i.d. law of parameter `θ̄` is
an e-variable; it is the GRO e-variable, attaining `sup_E E_θ [log E]`, with value
`D(P_θ ‖ P_θ̄)`; and the Bayes marginal of the Dirac mass at `θ̄` attains the smallest divergence
from the alternative to the Bayes marginals of the priors on `[0, 1]`.

For the 2 × 2 table, `θ_i` is `μ_{1|a}` or `μ_{1|b}` according to the category of the observation
`i`, and `θ̄` is the `μ°` of the paper.

The proof does not use `[Nonempty ι]`, which follows from `h₀`; it is kept since the statement is
frozen. -/
@[nolint unusedArguments]
theorem example_2 {ι : Type*} [Fintype ι] [Nonempty ι] (θ : ι → ℝ) (hθ : ∀ i, θ i ∈ Icc 0 1)
    (h₀ : 0 < (∑ i, θ i) / Fintype.card ι) (h₁ : (∑ i, θ i) / Fintype.card ι < 1) :
    IsEVar (fun y ↦ ∏ i, ENNReal.ofReal (if y i then θ i / ((∑ j, θ j) / Fintype.card ι)
        else (1 - θ i) / (1 - (∑ j, θ j) / Fintype.card ι)))
      ((fun m : ℝ ↦ prodBernoulli fun _ : ι ↦ m) '' Icc 0 1) ∧
    ∫ᵉ y, ENNReal.log (∏ i, ENNReal.ofReal (if y i then θ i / ((∑ j, θ j) / Fintype.card ι)
        else (1 - θ i) / (1 - (∑ j, θ j) / Fintype.card ι))) ∂(prodBernoulli θ) =
      ⨆ (E : (ι → Bool) → ℝ≥0∞) (_ : IsEVar E ((fun m : ℝ ↦ prodBernoulli fun _ : ι ↦ m) ''
        Icc 0 1)), ∫ᵉ y, ENNReal.log (E y) ∂(prodBernoulli θ) ∧
    ∫ᵉ y, ENNReal.log (∏ i, ENNReal.ofReal (if y i then θ i / ((∑ j, θ j) / Fintype.card ι)
        else (1 - θ i) / (1 - (∑ j, θ j) / Fintype.card ι))) ∂(prodBernoulli θ) =
      klIntegral (prodBernoulli θ) (prodBernoulli fun _ ↦ (∑ j, θ j) / Fintype.card ι) ∧
    klIntegral (prodBernoulli θ) (prodBernoulli fun _ ↦ (∑ j, θ j) / Fintype.card ι) =
      ⨅ W ∈ priors (Icc (0 : ℝ) 1),
        klIntegral (prodBernoulli θ) (W.bind fun m ↦ prodBernoulli fun _ : ι ↦ m) := by
  have hθ' : θ ∈ univ.pi fun _ ↦ Icc 0 1 := fun i _ ↦ hθ i
  have hC : (∑ i, θ i) / Fintype.card ι ∈ Icc (0 : ℝ) 1 := ⟨h₀.le, h₁.le⟩
  -- `E*` is the ratio of the masses of the points
  have hE (y : ι → Bool) : ∏ i, ENNReal.ofReal (if y i then θ i / ((∑ j, θ j) / Fintype.card ι)
      else (1 - θ i) / (1 - (∑ j, θ j) / Fintype.card ι)) =
      prodBernoulli θ {y} / prodBernoulli (fun _ ↦ (∑ j, θ j) / Fintype.card ι) {y} :=
    (prodBernoulli_singleton_div_prodBernoulli_singleton hθ' (fun _ _ ↦ ⟨h₀, h₁⟩) y).symm
  simp only [hE]
  have hX := (isEVar_prodBernoulli_div_prodBernoulli_average hθ' h₀ h₁).anti_set
    (image_subset_range (fun m : ℝ ↦ prodBernoulli fun _ : ι ↦ m) (Icc 0 1))
  obtain ⟨h_max, h_log⟩ := maxEPower_prodBernoulli_average hθ' h₀ h₁ hC
  have hf : Measurable fun m : ℝ ↦ prodBernoulli fun _ : ι ↦ m :=
    measurable_prodBernoulli.comp (Measurable.of_eval fun _ ↦ measurable_id)
  refine ⟨hX, le_antisymm (le_iSup₂_of_le _ hX le_rfl) (iSup₂_le fun E hE ↦ ?_), h_log,
    le_antisymm (le_iInf₂ fun W hW ↦ ?_) ?_⟩
  · exact (hE.eintegral_log_le_maxEPower _).trans h_max.le
  · -- the Bayes marginals of the priors on `[0, 1]` are in the effective null
    have hW_mem : W.bind (fun m : ℝ ↦ prodBernoulli fun _ : ι ↦ m) ∈
        effectiveSet ((fun m : ℝ ↦ prodBernoulli fun _ : ι ↦ m) '' Icc 0 1) := by
      have := hW.1
      refine comp_mem_effectiveSet (κ := ⟨_, hf⟩) prob_le_one ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hW.2] with m hm
      exact subset_effectiveSet ⟨m, by simpa using hm, rfl⟩
    rw [← h_log, ← h_max, maxEPower_def]
    refine maxUtility_le_klIntegral_of_mem_effectiveSet ?_ hW_mem
    rintro _ ⟨m, -, rfl⟩
    exact prob_le_one
  · -- the Dirac mass at the average attains the infimum
    refine iInf₂_le_of_le (Measure.dirac ((∑ j, θ j) / Fintype.card ι)) ⟨inferInstance, ?_⟩ ?_
    · simp [Measure.dirac_apply' _ measurableSet_Icc.compl, hC]
    · rw [Measure.dirac_bind hf]

end Grunwald2024Safe
