/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.KLInf
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Kernel
import Grunwald2024Safe.ForLMLExplore.EValues.Numeraire.Minimizer
import Grunwald2024Safe.ForLMLExplore.InformationTheory.KullbackLeibler.MixtureSegment
import LMLExplore.InformationTheory.KullbackLeibler.Domination
import Statlib.ForMathlib.InformationTheory.KullbackLeibler.EIntegral
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Bochner

/-!
# The minimax step of the GROW theorem

Let `S` be a null of measures of mass at most one and `Q` a probability measure under which the
largest e-power `maxEPower Q S` is finite, with numeraire `N`. This file proves the three facts
that turn the GRO e-variable of a minimizing Bayes marginal into a GROW e-variable, in the proof of
[GdHK24, Theorem 1, further generalisation].

* **The logarithm of the numeraire is a supergradient of the largest e-power**: for every
  probability measure `P` with `KL(P ‖ Q) < ∞`,
  `maxEPower P S ≤ E_P [log N] + KL(P ‖ Q)`. The right-hand side is the relative entropy from `P`
  to the reverse information projection of `Q`, which belongs to the effective null.
* **First-order condition**: if the largest e-power along the segment from `Q` to `P` grows at
  least linearly, `maxEPower Q S + t c ≤ maxEPower ((1 - t) Q + t P) S` for `t ∈ (0, 1)`, then
  `maxEPower Q S + c ≤ E_P [log N]`. This combines the supergradient inequality with
  `KL((1 - t) Q + t P ‖ Q) = o(t)`.
* **The worst case is at most the average**: the infimum over `a ∈ s` of
  `∫ᵉ h ∂κ a - f a` is at most `∫ᵉ h ∂(κ ∘ₘ π) - ∫ f dπ` for a probability measure `π` carried by
  `s`; it applies to `h = log X` for an e-variable `X`, whose logarithm has a finite positive part
  under `Q`.

## Main statements

* `ProbabilityTheory.IsEVar.lintegral_toENNReal_log_ne_top`: the positive part of the logarithm
  of an e-variable has a finite expectation under `Q`.
* `ProbabilityTheory.maxEPower_le_eintegral_log_numeraire_add_klDiv`: the supergradient
  inequality.
* `ProbabilityTheory.le_eintegral_log_numeraire_of_le_maxEPower`: the first-order condition.
* `MeasureTheory.iInf_eintegral_sub_le_eintegral_comp_sub`: the worst case is at most the
  average.

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology InformationTheory
open scoped ENNReal NNReal

namespace MeasureTheory

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}

/-- **The worst case is at most the average.** For a kernel `κ`, a probability measure `π` carried
by `s`, an integrable offset `f` and a function `h` whose extended integral under the mixture
`κ ∘ₘ π` is defined, the smallest value over `a ∈ s` of `∫ᵉ h ∂κ a - f a` is at most the value
`∫ᵉ h ∂(κ ∘ₘ π) - ∫ f dπ` of the mixture. -/
lemma iInf_eintegral_sub_le_eintegral_comp_sub {κ : Kernel α β}
    {π : Measure α} [IsProbabilityMeasure π] {s : Set α} (hs : ∀ᵐ a ∂π, a ∈ s) {f : α → ℝ}
    (hf : Integrable f π) {h : β → EReal} (hh : AEMeasurable h (κ ∘ₘ π))
    (hh_int : EIntegrable h (κ ∘ₘ π)) :
    ⨅ a ∈ s, (∫ᵉ y, h y ∂κ a - f a) ≤ ∫ᵉ y, h y ∂(κ ∘ₘ π) - ∫ a, f a ∂π := by
  have h_real : ∀ r : ℝ, (r : EReal) ≤ ⨅ a ∈ s, (∫ᵉ y, h y ∂κ a - f a) →
      (r : EReal) ≤ ∫ᵉ y, h y ∂(κ ∘ₘ π) - ∫ a, f a ∂π := by
    intro r hr
    have h_le : ∀ a ∈ s, ((r + f a : ℝ) : EReal) ≤ ∫ᵉ y, h y ∂κ a := by
      intro a ha
      rw [EReal.coe_add, ← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
        (.inl (EReal.coe_ne_top _))]
      exact hr.trans (iInf₂_le a ha)
    have h_int : ∫ᵉ a, ((r + f a : ℝ) : EReal) ∂π ≤ ∫ᵉ y, h y ∂(κ ∘ₘ π) := by
      rw [eintegral_comp_measure hh hh_int]
      refine eintegral_mono_ae ?_
      filter_upwards [hs] with a ha using h_le a ha
    rw [eintegral_eq_integral (f := fun a ↦ r + f a) ((integrable_const r).add hf),
      integral_add (integrable_const r) hf,
      integral_const, probReal_univ, one_smul, EReal.coe_add] at h_int
    rwa [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
  by_contra! h_lt
  obtain ⟨r, hr₁, hr₂⟩ := EReal.lt_iff_exists_real_btwn.1 h_lt
  exact (hr₁.trans_le (h_real r hr₂.le)).false

end MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q P : Measure Ω} {S : Set (Measure Ω)}
  {X : Ω → ℝ≥0∞}

/-- When the largest e-power is finite, the relative entropy from `Q` to its reverse information
projection is finite. -/
lemma klDiv_ripr_ne_top [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (h_top : maxEPower Q S ≠ ⊤) : klDiv Q (ripr Q S) ≠ ∞ := by
  have h_kl : klIntegral Q (ripr Q S) ≠ ⊤ := by
    rwa [← maxUtility_eq_klIntegral_ripr hS, ← maxEPower_def]
  exact klDiv_ne_top (absolutelyContinuous_of_klIntegral_ne_top h_kl)
    (integrable_llr_of_klIntegral_ne_top h_kl)

/-- **The logarithm of an e-variable has an integrable positive part.** For a null `S` of measures
of mass at most one and a probability measure `Q` under which the largest e-power is finite, the
positive part of the logarithm of every e-variable has a finite expectation under `Q`: the
e-variable has expectation at most one under the reverse information projection of `Q`, at finite
relative entropy from `Q`. -/
lemma IsEVar.lintegral_toENNReal_log_ne_top [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hX : IsEVar X S) (h_top : maxEPower Q S ≠ ⊤) :
    ∫⁻ ω, (ENNReal.log (X ω)).toENNReal ∂Q ≠ ∞ := by
  have hR := ripr_mem_effectiveSet Q hS
  have : IsFiniteMeasure (ripr Q S) := isFiniteMeasure_of_mem_effectiveSet hS hR
  exact lintegral_toENNReal_log_ne_top_of_klDiv_ne_top (klDiv_ripr_ne_top hS h_top) hX.measurable
    (mem_effectiveSet_iff.mp hR X hX)

/-- When the largest e-power is finite, the expected logarithm of an e-variable is defined. -/
lemma IsEVar.eintegrable_log [IsProbabilityMeasure Q] (hS : ∀ P ∈ S, P univ ≤ 1)
    (hX : IsEVar X S) (h_top : maxEPower Q S ≠ ⊤) :
    EIntegrable (fun ω ↦ (ENNReal.log (X ω) : EReal)) Q :=
  .inl (hX.lintegral_toENNReal_log_ne_top hS h_top)

/-- **The logarithm of the numeraire is a supergradient of the largest e-power.** For a null `S`
of measures of mass at most one, a probability measure `Q` under which the largest e-power is
finite, with numeraire `N`, and a probability measure `P` with `KL(P ‖ Q) < ∞`,
`maxEPower P S ≤ E_P [log N] + KL(P ‖ Q)`. The right-hand side is the relative entropy from `P` to
the reverse information projection `R` of `Q`, by the chain rule `dP/dR = dP/dQ · N`, and `R`
belongs to the effective null. -/
lemma maxEPower_le_eintegral_log_numeraire_add_klDiv [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] (hS : ∀ P ∈ S, P univ ≤ 1) (h_top : maxEPower Q S ≠ ⊤)
    (hPQ : klDiv P Q ≠ ∞) :
    maxEPower P S ≤ ∫ᵉ ω, ENNReal.log (numeraire Q S ω) ∂P + klDiv P Q := by
  set R := ripr Q S
  set N := numeraire Q S
  have hR : R ∈ effectiveSet S := ripr_mem_effectiveSet Q hS
  have : IsFiniteMeasure R := isFiniteMeasure_of_mem_effectiveSet hS hR
  have hQR : Q ≪ R := (klDiv_ne_top_iff.mp (klDiv_ripr_ne_top hS h_top)).1
  obtain ⟨hPQ_ac, hPQ_int⟩ := klDiv_ne_top_iff.mp hPQ
  have hPR : P ≪ R := hPQ_ac.trans hQR
  have hN := isNumeraire_numeraire Q hS
  have hN_top : ∀ᵐ ω ∂Q, N ω ≠ ∞ := (isEVar_numeraire Q hS).ae_ne_top_of_maxEPower_ne_top hS h_top
  -- weak duality with the reverse information projection
  have h1 : maxEPower P S ≤ klIntegral P R :=
    (maxEPower_eq_klInf_effectiveSet hS).trans_le (klInf_le_klIntegral hR)
  refine h1.trans_eq ?_
  -- the chain rule `dP/dR = dP/dQ · dQ/dR`, with `dQ/dR = N`
  have h_eq : ∀ᵐ ω ∂P, (llr P R ω : EReal) = ENNReal.log (N ω) + (llr P Q ω : EReal) := by
    filter_upwards [hPR.ae_le (Measure.rnDeriv_mul_rnDeriv hPQ_ac),
      hPQ_ac.ae_le (rnDeriv_ripr hS hN_top), hPQ_ac.ae_le (hN.ae_ne_zero hS), hPQ_ac.ae_le hN_top,
      Measure.rnDeriv_pos hPQ_ac, hPQ_ac.ae_le (Measure.rnDeriv_lt_top P Q)]
      with ω h_chain h_rip hN0 hNtop h_pos h_lt
    rw [llr, llr, ← h_chain, Pi.mul_apply, h_rip, ENNReal.toReal_mul,
      Real.log_mul (ENNReal.toReal_pos h_pos.ne' h_lt.ne).ne' (ENNReal.toReal_pos hN0 hNtop).ne',
      ENNReal.log_pos_real hN0 hNtop, EReal.coe_add, add_comm]
  have h_llr : ∫ᵉ ω, (llr P Q ω : EReal) ∂P = klDiv P Q :=
    (coe_klDiv_eq_eintegral_llr_of_measure_eq hPQ_ac (by simp)).symm
  have h_llr_ne_top : ∫ᵉ ω, (llr P Q ω : EReal) ∂P ≠ ⊤ := by
    rw [h_llr]
    exact fun h ↦ hPQ (EReal.coe_ennreal_eq_top_iff.1 h)
  have h_llr_ne_bot : ∫ᵉ ω, (llr P Q ω : EReal) ∂P ≠ ⊥ := by
    rw [h_llr]
    exact EReal.coe_ennreal_ne_bot _
  rw [klIntegral_eq_eintegral_llr hPR, eintegral_congr_ae h_eq,
    eintegral_add (by fun_prop) (by fun_prop) (eintegrable_of_eintegral_ne_bot h_llr_ne_bot)
      (.inr h_llr_ne_top) (.inr h_llr_ne_bot), h_llr]

/-- **First-order condition for the largest e-power along a segment.** Let `S` be a null of
measures of mass at most one, `Q` a probability measure under which the largest e-power is finite,
with numeraire `N`, and `P` a probability measure with `KL(P ‖ Q) < ∞`. If the largest e-power
along the segment from `Q` to `P` grows at least linearly with slope `c`,
`maxEPower Q S + t c ≤ maxEPower ((1 - t) Q + t P) S` for `t ∈ (0, 1)`, then
`maxEPower Q S + c ≤ E_P [log N]`. This is the minimax step of [GdHK24, proof of Theorem 1,
further generalisation], done directly instead of through the saddle-point theorem of Grünwald and
Dawid: by the supergradient inequality, the largest e-power at `(1 - t) Q + t P` is at most
`(1 - t) maxEPower Q S + t E_P [log N] + KL((1 - t) Q + t P ‖ Q)`, and the last term is `o(t)`. -/
lemma le_eintegral_log_numeraire_of_le_maxEPower [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] (hS : ∀ P ∈ S, P univ ≤ 1) (h_top : maxEPower Q S ≠ ⊤)
    (hPQ : klDiv P Q ≠ ∞) {c : ℝ}
    (h : ∀ t : ℝ≥0, 0 < t → t < 1 →
      maxEPower Q S + ((t * c : ℝ) : EReal) ≤ maxEPower ((1 - t) • Q + t • P) S) :
    maxEPower Q S + c ≤ ∫ᵉ ω, ENNReal.log (numeraire Q S ω) ∂P := by
  set L := ∫ᵉ ω, ENNReal.log (numeraire Q S ω) ∂P with hL
  -- the largest e-power of `Q` is a real number `D`
  obtain ⟨D, hD⟩ : ∃ D : ℝ, maxEPower Q S = D :=
    ⟨(maxEPower Q S).toReal, (EReal.coe_toReal h_top
      (ne_bot_of_le_ne_bot (by simp) (maxEPower_nonneg Q hS))).symm⟩
  -- points of the segment at which the relative entropy to `Q` is small
  have h_small : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ≥0, 0 < t ∧ t < 1 ∧
      klDiv ((1 - t) • Q + t • P) Q ≠ ∞ ∧ (klDiv ((1 - t) • Q + t • P) Q).toReal / t < ε := by
    intro ε hε
    have h_ev := (tendsto_order.1 (tendsto_klDiv_smul_add_smul_div hPQ)).2 (ENNReal.ofReal ε)
      (ENNReal.ofReal_pos.2 hε)
    have h_lt_one : ∀ᶠ t : ℝ≥0 in 𝓝[>] 0, t < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    obtain ⟨t, ht, ht0, ht1⟩ := (h_ev.and (eventually_mem_nhdsWithin.and h_lt_one)).exists
    have ht0' : (t : ℝ≥0∞) ≠ 0 := by simpa using ht0.ne'
    have h_ne_top : klDiv ((1 - t) • Q + t • P) Q ≠ ∞ := by
      intro h_eq
      rw [h_eq, ENNReal.top_div_of_ne_top ENNReal.coe_ne_top] at ht
      exact (lt_top_iff_ne_top.1 (ht.trans ENNReal.ofReal_lt_top)) rfl
    refine ⟨t, ht0, ht1, h_ne_top, ?_⟩
    have h_div := ENNReal.toReal_lt_of_lt_ofReal ht
    rwa [ENNReal.toReal_div, ENNReal.coe_toReal] at h_div
  -- the supergradient inequality along the segment
  have h_seg : ∀ t : ℝ≥0, 0 < t → t < 1 → klDiv ((1 - t) • Q + t • P) Q ≠ ∞ →
      ((D + t * c : ℝ) : EReal) ≤
        (((1 - t : ℝ≥0) * D + (klDiv ((1 - t) • Q + t • P) Q).toReal : ℝ) : EReal) +
          (t : ℝ) * L := by
    intro t ht0 ht1 hkl
    have : IsProbabilityMeasure ((1 - t) • Q + t • P) := by
      constructor
      simp only [add_apply, Measure.coe_nnreal_smul_apply, measure_univ, mul_one,
        ← ENNReal.coe_add, tsub_add_cancel_of_le ht1.le, ENNReal.coe_one]
    have h1 := h t ht0 ht1
    have h2 := maxEPower_le_eintegral_log_numeraire_add_klDiv hS h_top hkl
    have h_int : ∫ᵉ ω, ENNReal.log (numeraire Q S ω) ∂((1 - t) • Q + t • P) =
        (((1 - t : ℝ≥0) * D : ℝ) : EReal) + (t : ℝ) * L := by
      rw [eintegral_add_measure, ENNReal.smul_def, eintegral_smul_measure ENNReal.coe_ne_top,
        ENNReal.smul_def, eintegral_smul_measure ENNReal.coe_ne_top,
        ← maxEPower_eq_eintegral_numeraire hS, hD, ← hL, EReal.coe_nnreal_eq_coe_real,
        EReal.coe_nnreal_eq_coe_real, ← EReal.coe_mul]
    rw [h_int, ← EReal.coe_ennreal_toReal hkl] at h2
    rw [hD, ← EReal.coe_add] at h1
    refine h1.trans (h2.trans_eq ?_)
    rw [EReal.coe_add]
    ac_rfl
  -- the expected logarithm `L` is not `⊥`
  obtain ⟨t₀, ht₀, ht₀1, hkl₀, -⟩ := h_small 1 one_pos
  have hL_bot : L ≠ ⊥ := by
    intro hL_eq
    have h := h_seg t₀ ht₀ ht₀1 hkl₀
    rw [hL_eq, EReal.coe_mul_bot_of_pos (NNReal.coe_pos.2 ht₀), EReal.add_bot] at h
    exact EReal.coe_ne_bot _ (le_bot_iff.1 h)
  rw [hD]
  -- if `L = ⊤` there is nothing to prove; otherwise it is a real number `ℓ`
  rcases eq_or_ne L ⊤ with hL_top | hL_top
  · rw [hL_top]
    exact le_top
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, L = ℓ := ⟨L.toReal, (EReal.coe_toReal hL_top hL_bot).symm⟩
  rw [hℓ, ← EReal.coe_add, EReal.coe_le_coe_iff]
  -- `D + c - ℓ ≤ KL / t` for small `t`, and the right-hand side tends to zero
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨t, ht0, ht1, hkl, ht_lt⟩ := h_small ε hε
  have h := h_seg t ht0 ht1 hkl
  rw [hℓ, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff, NNReal.coe_sub ht1.le,
    NNReal.coe_one] at h
  have ht0' : (0 : ℝ) < t := NNReal.coe_pos.2 ht0
  rw [div_lt_iff₀ ht0'] at ht_lt
  nlinarith

end ProbabilityTheory
