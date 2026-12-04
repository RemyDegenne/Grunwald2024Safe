/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import LMLExplore.InformationTheory.KullbackLeibler.Convex
import LMLExplore.InformationTheory.KullbackLeibler.Mixture
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# The relative entropy along a segment, and to a mixture

Two facts about the relative entropy of mixtures, used in the minimax step of the GROW theorem of
[GdHK24].

* For finite measures with `KL(P ‖ R) < ∞`, the relative entropy from the point
  `(1 - t) R + t P` of the segment from `R` to `P` back to `R` is `o(t)` as `t → 0`. With
  `r = dP/dR`, it is the integral of `klFun (1 + t (r - 1))` under `R`, which is at most
  `t klFun r` by convexity and is `o(t)` pointwise since `klFun` has derivative `log 1 = 0` at
  `1`; dominated convergence concludes.
* The relative entropy from a finite measure `μ` to a mixture `κ ∘ₘ π` is finite as soon as the
  relative entropies to the components `κ a` are finite for `π`-almost every `a`, even when their
  average is infinite: on a set `A` of positive `π`-measure the relative entropy to `κ a` is at
  most some `n`, so that the relative entropy to the mixture is at most
  `n + log (1 / π A) * μ univ`.

## Main statements

* `InformationTheory.tendsto_klDiv_smul_add_smul_div`: for `KL(P ‖ R) < ∞`,
  `KL((1 - t) R + t P ‖ R) / t → 0` as `t → 0⁺`.
* `InformationTheory.klDiv_comp_ne_top`: if `KL(μ ‖ κ a) < ∞` for `π`-almost every `a`, then
  `KL(μ ‖ κ ∘ₘ π) < ∞`.

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace InformationTheory

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-- `klFun` along a segment from `1`: `klFun (1 + t (s - 1)) ≤ t klFun s` for `t ∈ [0, 1]` and
`s ≥ 0`, by convexity and `klFun 1 = 0`. -/
lemma klFun_one_add_mul_sub_one_le {s t : ℝ} (hs : 0 ≤ s) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    klFun (1 + t * (s - 1)) ≤ t * klFun s := by
  have h := convexOn_klFun.2 (mem_Ici.2 zero_le_one) (mem_Ici.2 hs) (sub_nonneg.2 ht1) ht0
    (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_one, klFun_one, mul_zero, zero_add] at h
  convert h using 2
  ring

/-- `klFun (1 + t (s - 1)) / t → 0` as `t → 0⁺`: the derivative of `klFun` at `1` is `log 1 = 0`. -/
lemma tendsto_klFun_one_add_mul_sub_one_div (s : ℝ) :
    Tendsto (fun t : ℝ ↦ klFun (1 + t * (s - 1)) / t) (𝓝[>] 0) (𝓝 0) := by
  have h : HasDerivAt (fun t : ℝ ↦ klFun (1 + t * (s - 1))) (Real.log 1 * (s - 1)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t * (s - 1)) (s - 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (s - 1)).const_add 1
    have h2 : HasDerivAt klFun (Real.log 1) (1 + 0 * (s - 1)) := by
      simpa using hasDerivAt_klFun one_ne_zero
    exact h2.comp 0 h1
  have h' := h.tendsto_slope_zero_right
  simp only [Real.log_one, zero_mul, zero_add, add_zero, klFun_one, sub_zero, smul_eq_mul] at h'
  refine h'.congr fun t ↦ ?_
  rw [inv_mul_eq_div]

/-- **The relative entropy along a segment is `o(t)`.** For finite measures `P` and `R` with
`KL(P ‖ R) < ∞`, `KL((1 - t) R + t P ‖ R) / t → 0` as `t → 0⁺`. This is the step of the minimax
argument for the GROW e-variable [GdHK24, proof of Theorem 1, further generalisation] that
replaces the saddle-point theorem of Grünwald and Dawid. -/
lemma tendsto_klDiv_smul_add_smul_div {P R : Measure α} [IsFiniteMeasure P] [IsFiniteMeasure R]
    (h : klDiv P R ≠ ∞) :
    Tendsto (fun t : ℝ≥0 ↦ klDiv ((1 - t) • R + t • P) R / t) (𝓝[>] 0) (𝓝 0) := by
  have hPR : P ≪ R := (klDiv_ne_top_iff.mp h).1
  -- the integrand, divided by `t`
  let F : ℝ≥0 → α → ℝ≥0∞ :=
    fun t x ↦ ENNReal.ofReal (klFun (1 + (t : ℝ) * ((P.rnDeriv R x).toReal - 1)) / t)
  have h_lt_one : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have h_pos : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  -- the relative entropy along the segment is the integral of `F`
  have h_eq : ∀ t : ℝ≥0, 0 < t → t < 1 →
      klDiv ((1 - t) • R + t • P) R / t = ∫⁻ x, F t x ∂R := by
    intro t ht0 ht1
    have hac : (1 - t) • R + t • P ≪ R :=
      (Measure.AbsolutelyContinuous.add_left (Measure.AbsolutelyContinuous.smul_left
        Measure.AbsolutelyContinuous.rfl _) (hPR.smul_left _))
    rw [klDiv_eq_lintegral_klFun_of_ac hac, ENNReal.div_eq_inv_mul,
      ← lintegral_const_mul' _ _ (by simpa using ht0.ne')]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_add ((1 - t) • R) (t • P) R,
      Measure.rnDeriv_smul_left R R (1 - t), Measure.rnDeriv_smul_left P R t,
      Measure.rnDeriv_self R, Measure.rnDeriv_lt_top P R] with x h_add h_smul₁ h_smul₂ h_self h_top
    rw [h_add, Pi.add_apply, h_smul₁, h_smul₂, Pi.smul_apply, Pi.smul_apply, h_self]
    simp only [F]
    rw [ENNReal.ofReal_div_of_pos (NNReal.coe_pos.2 ht0), ENNReal.div_eq_inv_mul,
      ENNReal.ofReal_coe_nnreal]
    congr 3
    simp only [ENNReal.smul_def, smul_eq_mul, mul_one]
    rw [ENNReal.toReal_add (by simp) (ENNReal.mul_ne_top (by simp) h_top.ne),
      ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, NNReal.coe_sub ht1.le,
      NNReal.coe_one]
    ring
  have h_coe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [h_pos] with t ht using NNReal.coe_pos.2 ht
  have h_lim : Tendsto (fun t : ℝ≥0 ↦ ∫⁻ x, F t x ∂R) (𝓝[>] 0) (𝓝 (∫⁻ _, 0 ∂R)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun x ↦ ENNReal.ofReal (klFun (P.rnDeriv R x).toReal))
      (Eventually.of_forall fun t ↦ by fun_prop) ?_ ?_ ?_
    · filter_upwards [h_pos, h_lt_one] with t ht0 ht1
      refine ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀' (NNReal.coe_pos.2 ht0)]
      exact klFun_one_add_mul_sub_one_le ENNReal.toReal_nonneg t.property (by exact_mod_cast ht1.le)
    · rw [← klDiv_eq_lintegral_klFun_of_ac hPR]
      exact h
    · refine ae_of_all _ fun x ↦ ?_
      have h_x := (ENNReal.continuous_ofReal.tendsto 0).comp
        ((tendsto_klFun_one_add_mul_sub_one_div (P.rnDeriv R x).toReal).comp h_coe)
      rw [ENNReal.ofReal_zero] at h_x
      exact h_x
  rw [lintegral_zero] at h_lim
  refine h_lim.congr' ?_
  filter_upwards [h_pos, h_lt_one] with t ht0 ht1 using (h_eq t ht0 ht1).symm

/-- **The relative entropy to a mixture is finite when it is finite to almost every component.**
For a finite measure `μ`, a Markov kernel `κ` and a probability measure `π`, if `KL(μ ‖ κ a) < ∞`
for `π`-almost every `a`, then `KL(μ ‖ κ ∘ₘ π) < ∞`, although `∫ KL(μ ‖ κ a) dπ(a)` may be
infinite: on a set `A` of positive `π`-measure, `KL(μ ‖ κ a) ≤ n`, and the mixture dominates
`π A` times the mixture of the normalized restriction of `π` to `A`. -/
lemma klDiv_comp_ne_top {μ : Measure β} [IsFiniteMeasure μ] {π : Measure α}
    [IsProbabilityMeasure π] {κ : Kernel α β} [IsMarkovKernel κ]
    [MeasurableSpace.CountableOrCountablyGenerated α β] (h : ∀ᵐ a ∂π, klDiv μ (κ a) ≠ ∞) :
    klDiv μ (κ ∘ₘ π) ≠ ∞ := by
  have h_meas : Measurable fun a ↦ klDiv μ (κ a) :=
    Kernel.measurable_klDiv (Kernel.const α μ) κ
  set A : ℕ → Set α := fun n ↦ {a | klDiv μ (κ a) ≤ n}
  have hA : ∀ n, MeasurableSet (A n) := fun n ↦ measurableSet_le h_meas measurable_const
  -- some `A n` has positive measure
  obtain ⟨n, hn⟩ : ∃ n, π (A n) ≠ 0 := by
    by_contra! h0
    have h_null : π (⋃ n, A n) = 0 := measure_iUnion_null h0
    have h_ae : ∀ᵐ a ∂π, a ∈ ⋃ n, A n := by
      filter_upwards [h] with a ha
      obtain ⟨n, hn⟩ := exists_nat_ge (klDiv μ (κ a)).toReal
      refine mem_iUnion.2 ⟨n, ?_⟩
      change klDiv μ (κ a) ≤ n
      rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hn
    have h_false : ∀ᵐ a ∂π, False := by
      filter_upwards [h_ae, measure_eq_zero_iff_ae_notMem.mp h_null] with a h1 h2 using h2 h1
    exact (IsProbabilityMeasure.ne_zero π) (ae_eq_bot.1 (eventually_false_iff_eq_bot.1 h_false))
  set c : ℝ≥0 := (π (A n)).toNNReal with hc_def
  have hc_ne : π (A n) ≠ ∞ := measure_ne_top π _
  have hc : (c : ℝ≥0∞) = π (A n) := ENNReal.coe_toNNReal hc_ne
  have hc0 : c ≠ 0 := by
    intro h0
    apply hn
    rw [← hc, h0, ENNReal.coe_zero]
  -- the normalized restriction of `π` to `A n`
  set π' : Measure α := (c⁻¹ : ℝ≥0) • π.restrict (A n) with hπ'
  have : IsProbabilityMeasure π' := by
    constructor
    rw [hπ', smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      ENNReal.smul_def, smul_eq_mul, ← hc, ENNReal.coe_inv hc0, ENNReal.inv_mul_cancel
      (by simpa using hc0) ENNReal.coe_ne_top]
  have h_π' : klDiv μ (κ ∘ₘ π') ≤ n := by
    refine (klDiv_bind_le_lintegral κ.aemeasurable).trans ?_
    calc ∫⁻ a, klDiv μ (κ a) ∂π'
    _ ≤ ∫⁻ _, (n : ℝ≥0∞) ∂π' := by
      refine lintegral_mono_ae ?_
      rw [hπ', Measure.ae_smul_measure_eq (by simpa using hc0)]
      exact (ae_restrict_iff' (hA n)).2 (ae_of_all _ fun a ha ↦ ha)
    _ = n := by simp
  have h_le : c • (κ ∘ₘ π') ≤ κ ∘ₘ π := by
    rw [ENNReal.smul_def, ← Measure.comp_smul, hπ', ENNReal.smul_def, smul_smul,
      ← ENNReal.coe_mul, mul_inv_cancel₀ hc0, ENNReal.coe_one, one_smul]
    refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [Measure.bind_apply hs κ.aemeasurable, Measure.bind_apply hs κ.aemeasurable]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have h_mass : (κ ∘ₘ π) univ ≤ (κ ∘ₘ π') univ := by simp
  refine ne_top_of_le_ne_top ?_ (klDiv_le_klDiv_add_log_inv_mul_of_smul_le hc0 h_le h_mass)
  exact ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (by simp) h_π',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)⟩

end InformationTheory
