/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Grunwald2024Safe.ForLMLExplore.InformationTheory.KullbackLeibler.MixtureSegment
import Statlib.ForMathlib.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# The compensation identity and the redundancy–capacity theorem

For a Markov kernel `κ : Kernel α β`, a prior `W` on `α` and its Bayes marginal `κ ∘ₘ W`, the
average divergence `∫ KL(κ a ‖ κ ∘ₘ W) dW(a)` is the mutual information between the parameter and
the data, and its supremum over the priors `W` on a set `s` is the capacity of the channel `κ`
restricted to `s`. The **compensation identity** decomposes the average divergence to any finite
measure `ξ`:

`∫ KL(κ a ‖ ξ) dW(a) = ∫ KL(κ a ‖ κ ∘ₘ W) dW(a) + KL(κ ∘ₘ W ‖ ξ)`,

so that the Bayes marginal minimizes the average divergence. The **redundancy–capacity theorem**
says that, when a prior `W` on `s` attains the capacity, its Bayes marginal minimizes the
worst-case divergence `sup_{a ∈ s} KL(κ a ‖ ξ)` (the minimax redundancy of universal coding), and
that the minimax redundancy is the capacity. The upper bound on `sup_{a ∈ s} KL(κ a ‖ κ ∘ₘ W)` is
the first-order condition of the maximality of `W` along the segment from `W` to a Dirac mass,
through the compensation identity and the fact that the divergence along a segment is `o(t)`.

## Main statements

* `InformationTheory.lintegral_klDiv_eq_lintegral_klDiv_comp_add`: the compensation identity.
* `InformationTheory.lintegral_klDiv_comp_le_lintegral_klDiv`: the Bayes marginal minimizes the
  average divergence.
* `InformationTheory.lintegral_klDiv_comp_le_iSup_klDiv`: the mutual information of a prior on `s`
  is at most the worst-case divergence `sup_{a ∈ s} KL(κ a ‖ ξ)` to any finite measure `ξ`.
* `InformationTheory.lintegral_klDiv_comp_le_of_forall_le`,
  `InformationTheory.klDiv_comp_le_lintegral_of_forall_le`: the first-order condition of a
  maximizer of the mutual information along a segment.
* `InformationTheory.iSup_klDiv_comp_eq_lintegral`: a prior on `s` that attains the capacity
  equalizes the divergences `KL(κ a ‖ κ ∘ₘ W)`, `a ∈ s`, at the capacity.
* `InformationTheory.iInf_iSup_klDiv_eq_lintegral`: the redundancy–capacity theorem
  [CT, Theorem 13.1.1].

## Implementation notes

The mutual information `∫ KL(κ a ‖ κ ∘ₘ W) dW(a)` is written as an integral, not as Statlib's
`ProbabilityTheory.mutualInfo (W ⊗ₘ κ)`, to which it is equal when `β` is countably generated
(`ProbabilityTheory.mutualInfo_compProd` and `TauCeti.klDiv_compProd_right`). The compensation
identity is Statlib's `InformationTheory.klDiv_prod_eq_klDiv_snd_add` for `W ⊗ₘ κ`, with both
divergences of composition-products written as integrals.

## References

* [CT] T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace InformationTheory

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  [MeasurableSpace.CountableOrCountablyGenerated α β] {κ : Kernel α β} [IsMarkovKernel κ]

/-- **The compensation identity.** For a Markov kernel `κ`, a probability measure `W` and a finite
measure `ξ`, the average divergence from the `κ a` to `ξ` is the average divergence to the Bayes
marginal `κ ∘ₘ W` plus the divergence from the Bayes marginal to `ξ`:
`∫ KL(κ a ‖ ξ) dW(a) = ∫ KL(κ a ‖ κ ∘ₘ W) dW(a) + KL(κ ∘ₘ W ‖ ξ)`. -/
lemma lintegral_klDiv_eq_lintegral_klDiv_comp_add (W : Measure α) [IsProbabilityMeasure W]
    (ξ : Measure β) [IsFiniteMeasure ξ] :
    ∫⁻ a, klDiv (κ a) ξ ∂W = ∫⁻ a, klDiv (κ a) (κ ∘ₘ W) ∂W + klDiv (κ ∘ₘ W) ξ := by
  have h := klDiv_prod_eq_klDiv_snd_add (W ⊗ₘ κ) W ξ
  rw [Measure.snd_compProd, ← Measure.compProd_const, ← Measure.compProd_const,
    TauCeti.klDiv_compProd_right, TauCeti.klDiv_compProd_right] at h
  simpa [add_comm] using h

/-- **The Bayes marginal minimizes the average divergence**: for a probability measure `W` and a
finite measure `ξ`, `∫ KL(κ a ‖ κ ∘ₘ W) dW(a) ≤ ∫ KL(κ a ‖ ξ) dW(a)`. -/
lemma lintegral_klDiv_comp_le_lintegral_klDiv (W : Measure α) [IsProbabilityMeasure W]
    (ξ : Measure β) [IsFiniteMeasure ξ] :
    ∫⁻ a, klDiv (κ a) (κ ∘ₘ W) ∂W ≤ ∫⁻ a, klDiv (κ a) ξ ∂W := by
  rw [lintegral_klDiv_eq_lintegral_klDiv_comp_add W ξ]
  exact le_self_add

/-- The mutual information of a prior `W` on `s` is at most the worst-case divergence
`sup_{a ∈ s} KL(κ a ‖ ξ)` to any finite measure `ξ`: the easy inequality of the
redundancy–capacity theorem. -/
lemma lintegral_klDiv_comp_le_iSup_klDiv {s : Set α} (W : Measure α) [IsProbabilityMeasure W]
    (hW : W sᶜ = 0) (ξ : Measure β) [IsFiniteMeasure ξ] :
    ∫⁻ a, klDiv (κ a) (κ ∘ₘ W) ∂W ≤ ⨆ a ∈ s, klDiv (κ a) ξ := by
  refine (lintegral_klDiv_comp_le_lintegral_klDiv W ξ).trans ?_
  calc ∫⁻ a, klDiv (κ a) ξ ∂W
  _ ≤ ∫⁻ _, ⨆ a ∈ s, klDiv (κ a) ξ ∂W := by
    refine lintegral_mono_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hW] with a ha
    exact le_iSup₂ (f := fun a _ ↦ klDiv (κ a) ξ) a (by simpa using ha)
  _ = ⨆ a ∈ s, klDiv (κ a) ξ := by simp

/-- **The first-order condition of a maximizer of the mutual information**, along the segment from
`W` to another probability measure `W'`. If the mutual information
`I(W) = ∫ KL(κ a ‖ κ ∘ₘ W) dW(a)` is at least `I((1 - t) W + t W')` for `t ∈ (0, 1)`, and
`∫ KL(κ a ‖ κ ∘ₘ W) dW'(a)` is finite, then it is at most `I(W)`.

By the compensation identity at `ξ = κ ∘ₘ W`, `(1 - t) I(W) + t ∫ KL(κ a ‖ κ ∘ₘ W) dW'(a)` is
`I((1 - t) W + t W')` plus the divergence from `(1 - t) κ ∘ₘ W + t κ ∘ₘ W'` to `κ ∘ₘ W`, which is
`o(t)` (`InformationTheory.tendsto_klDiv_smul_add_smul_div`). -/
lemma lintegral_klDiv_comp_le_of_forall_le {W W' : Measure α} [IsProbabilityMeasure W]
    [IsProbabilityMeasure W'] (h_ne_top : ∫⁻ a, klDiv (κ a) (κ ∘ₘ W) ∂W' ≠ ∞)
    (h_le : ∀ t : ℝ≥0, 0 < t → t < 1 →
      ∫⁻ a, klDiv (κ a) (κ ∘ₘ ((1 - t) • W + t • W')) ∂((1 - t) • W + t • W') ≤
        ∫⁻ a, klDiv (κ a) (κ ∘ₘ W) ∂W) :
    ∫⁻ a, klDiv (κ a) (κ ∘ₘ W) ∂W' ≤ ∫⁻ a, klDiv (κ a) (κ ∘ₘ W) ∂W := by
  set Q := κ ∘ₘ W with hQ
  set C := ∫⁻ a, klDiv (κ a) Q ∂W with hC
  set D := ∫⁻ a, klDiv (κ a) Q ∂W' with hD
  rcases eq_or_ne C ∞ with hC_top | hC_top
  · rw [hC_top]
    exact le_top
  -- the divergence from the Bayes marginal of `W'` to `Q` is finite
  have hQ' : klDiv (κ ∘ₘ W') Q ≠ ∞ := by
    refine ne_top_of_le_ne_top h_ne_top ?_
    rw [hD, lintegral_klDiv_eq_lintegral_klDiv_comp_add W' Q]
    exact le_add_self
  -- for `t ∈ (0, 1)`, `D ≤ C + KL((1 - t) Q + t (κ ∘ₘ W') ‖ Q) / t`
  have h_bound : ∀ t : ℝ≥0, 0 < t → t < 1 →
      D ≤ C + klDiv ((1 - t) • Q + t • (κ ∘ₘ W')) Q / t := by
    intro t ht0 ht1
    set Wt : Measure α := (1 - t) • W + t • W' with hWt
    have : IsProbabilityMeasure Wt := by
      constructor
      simp only [hWt, add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
        ← ENNReal.coe_add, tsub_add_cancel_of_le ht1.le, ENNReal.coe_one]
    have h_comp : κ ∘ₘ Wt = (1 - t) • Q + t • (κ ∘ₘ W') := by
      rw [hWt, Measure.comp_add, ENNReal.smul_def, Measure.comp_smul, ENNReal.smul_def,
        Measure.comp_smul, ← ENNReal.smul_def, ← ENNReal.smul_def]
    have h_comp_int : ∫⁻ a, klDiv (κ a) Q ∂Wt = (1 - t) * C + t * D := by
      rw [hWt, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
      rfl
    -- the compensation identity at `Wt` and `ξ = Q`, and the maximality of `W`
    have h := lintegral_klDiv_eq_lintegral_klDiv_comp_add (κ := κ) Wt Q
    rw [h_comp_int, h_comp] at h
    have h' : (1 - t) * C + t * D ≤
        (1 - t) * C + (t * C + klDiv ((1 - t) • Q + t • (κ ∘ₘ W')) Q) := by
      rw [h, ← add_assoc, ← add_mul,
        tsub_add_cancel_of_le (by exact_mod_cast ht1.le : (t : ℝ≥0∞) ≤ 1), one_mul]
      gcongr
      rw [← h_comp]
      exact h_le t ht0 ht1
    have h'' := (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.coe_ne_top hC_top)).1 h'
    have ht : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht0.ne'
    calc D
    _ = D * t / t := (ENNReal.mul_div_cancel_right ht ENNReal.coe_ne_top).symm
    _ ≤ (C * t + klDiv ((1 - t) • Q + t • (κ ∘ₘ W')) Q) / t := by
      rw [mul_comm D, mul_comm C]
      gcongr
    _ = C + klDiv ((1 - t) • Q + t • (κ ∘ₘ W')) Q / t := by
      rw [ENNReal.add_div, ENNReal.mul_div_cancel_right ht ENNReal.coe_ne_top]
  -- the divergence along the segment is `o(t)`
  have h_lim : Tendsto (fun t : ℝ≥0 ↦ C + klDiv ((1 - t) • Q + t • (κ ∘ₘ W')) Q / t)
      (𝓝[>] 0) (𝓝 (C + 0)) :=
    tendsto_const_nhds.add (tendsto_klDiv_smul_add_smul_div hQ')
  rw [add_zero] at h_lim
  refine ge_of_tendsto h_lim ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)]
    with t ht0 ht1 using h_bound t ht0 ht1

/-- **The first-order condition of a maximizer of the mutual information**, along the segment from
`W` to the Dirac mass at `a`: if `I(W) = ∫ KL(κ a' ‖ κ ∘ₘ W) dW(a')` is at least
`I((1 - t) W + t δ_a)` for `t ∈ (0, 1)` and `KL(κ a ‖ κ ∘ₘ W)` is finite, then
`KL(κ a ‖ κ ∘ₘ W) ≤ I(W)`. -/
lemma klDiv_comp_le_lintegral_of_forall_le {W : Measure α} [IsProbabilityMeasure W] {a : α}
    (h_ne_top : klDiv (κ a) (κ ∘ₘ W) ≠ ∞)
    (h_le : ∀ t : ℝ≥0, 0 < t → t < 1 →
      ∫⁻ a', klDiv (κ a') (κ ∘ₘ ((1 - t) • W + t • Measure.dirac a))
          ∂((1 - t) • W + t • Measure.dirac a) ≤
        ∫⁻ a', klDiv (κ a') (κ ∘ₘ W) ∂W) :
    klDiv (κ a) (κ ∘ₘ W) ≤ ∫⁻ a', klDiv (κ a') (κ ∘ₘ W) ∂W := by
  have h_meas : Measurable fun a' ↦ klDiv (κ a') (κ ∘ₘ W) :=
    Kernel.measurable_klDiv κ (Kernel.const α (κ ∘ₘ W))
  have h := lintegral_klDiv_comp_le_of_forall_le (κ := κ) (W' := Measure.dirac a)
    (by rwa [lintegral_dirac' a h_meas]) h_le
  rwa [lintegral_dirac' a h_meas] at h

variable {s : Set α}

omit [MeasurableSpace.CountableOrCountablyGenerated α β] [IsMarkovKernel κ] in
/-- A probability measure `W` on `s` that maximizes the mutual information among the
probability measures on `s` stays a maximizer along the segments towards the Dirac masses at the
points of `s`. -/
lemma lintegral_klDiv_comp_smul_add_dirac_le (hs : MeasurableSet s) {W : Measure α}
    [IsProbabilityMeasure W] (hW : W sᶜ = 0)
    (h_max : ∀ W' : Measure α, IsProbabilityMeasure W' → W' sᶜ = 0 →
      ∫⁻ a, klDiv (κ a) (κ ∘ₘ W') ∂W' ≤ ∫⁻ a, klDiv (κ a) (κ ∘ₘ W) ∂W)
    {a : α} (ha : a ∈ s) {t : ℝ≥0} (ht : t ≤ 1) :
    ∫⁻ a', klDiv (κ a') (κ ∘ₘ ((1 - t) • W + t • Measure.dirac a))
        ∂((1 - t) • W + t • Measure.dirac a) ≤ ∫⁻ a', klDiv (κ a') (κ ∘ₘ W) ∂W := by
  refine h_max _ ⟨?_⟩ ?_
  · simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
      ← ENNReal.coe_add, tsub_add_cancel_of_le ht, ENNReal.coe_one]
  · rw [add_apply, Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply, hW,
      Measure.dirac_apply' _ hs.compl, Set.indicator_of_notMem (by simpa using ha)]
    simp

/-- **The capacity-achieving prior equalizes the divergences.** If the
probability measure `W` on a measurable set `s` maximizes the mutual information
`∫ KL(κ a ‖ κ ∘ₘ W') dW'(a)` over the probability measures `W'` on `s`, and the divergences
`KL(κ a ‖ κ ∘ₘ W)`, `a ∈ s`, are finite, then their supremum is the capacity
`∫ KL(κ a ‖ κ ∘ₘ W) dW(a)`. -/
lemma iSup_klDiv_comp_eq_lintegral (hs : MeasurableSet s) {W : Measure α}
    [IsProbabilityMeasure W] (hW : W sᶜ = 0)
    (h_max : ∀ W' : Measure α, IsProbabilityMeasure W' → W' sᶜ = 0 →
      ∫⁻ a, klDiv (κ a) (κ ∘ₘ W') ∂W' ≤ ∫⁻ a, klDiv (κ a) (κ ∘ₘ W) ∂W)
    (h_kl : ∀ a ∈ s, klDiv (κ a) (κ ∘ₘ W) ≠ ∞) :
    ⨆ a ∈ s, klDiv (κ a) (κ ∘ₘ W) = ∫⁻ a, klDiv (κ a) (κ ∘ₘ W) ∂W :=
  le_antisymm (iSup₂_le fun a ha ↦ klDiv_comp_le_lintegral_of_forall_le (h_kl a ha)
      fun _ _ ht1 ↦ lintegral_klDiv_comp_smul_add_dirac_le hs hW h_max ha ht1.le)
    (lintegral_klDiv_comp_le_iSup_klDiv W hW _)

/-- **The redundancy–capacity theorem** [CT, Theorem 13.1.1]. If the probability measure `W` on
a measurable set `s` maximizes the mutual information `∫ KL(κ a ‖ κ ∘ₘ W') dW'(a)` over the
probability measures `W'` on `s`, and the divergences `KL(κ a ‖ κ ∘ₘ W)`, `a ∈ s`, are finite,
then the minimax redundancy `inf_ξ sup_{a ∈ s} KL(κ a ‖ ξ)` over the probability measures `ξ` is
the capacity `∫ KL(κ a ‖ κ ∘ₘ W) dW(a)`, attained at the Bayes marginal `κ ∘ₘ W`
(`InformationTheory.iSup_klDiv_comp_eq_lintegral`). -/
theorem iInf_iSup_klDiv_eq_lintegral (hs : MeasurableSet s) {W : Measure α}
    [IsProbabilityMeasure W] (hW : W sᶜ = 0)
    (h_max : ∀ W' : Measure α, IsProbabilityMeasure W' → W' sᶜ = 0 →
      ∫⁻ a, klDiv (κ a) (κ ∘ₘ W') ∂W' ≤ ∫⁻ a, klDiv (κ a) (κ ∘ₘ W) ∂W)
    (h_kl : ∀ a ∈ s, klDiv (κ a) (κ ∘ₘ W) ≠ ∞) :
    ⨅ (ξ : Measure β) (_ : IsProbabilityMeasure ξ), ⨆ a ∈ s, klDiv (κ a) ξ =
      ∫⁻ a, klDiv (κ a) (κ ∘ₘ W) ∂W :=
  le_antisymm ((iInf₂_le (κ ∘ₘ W) (inferInstanceAs (IsProbabilityMeasure (κ ∘ₘ W)))).trans_eq
      (iSup_klDiv_comp_eq_lintegral hs hW h_max h_kl))
    (le_iInf₂ fun ξ _ ↦ lintegral_klDiv_comp_le_iSup_klDiv W hW ξ)

end InformationTheory
