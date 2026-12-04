/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.ScaleFamily
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import LMLExplore.InformationTheory.KullbackLeibler.Domination
import LMLExplore.Probability.Distributions.Laplace
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Statlib.ForMathlib.InformationTheory.KullbackLeibler.DataProcessing
import Statlib.ForMathlib.InformationTheory.KullbackLeibler.EIntegral
import Statlib.ForMathlib.MeasureTheory.Integral.EReal.Kernel
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# The smallest relative entropy between mixtures of a scale family

For the scale family of `LMLExplore.EValues.ScaleFamily`, in log-polar coordinates, the relative
entropy from a mixture over the log-scale of the alternatives `scaleAlt Q t` to a mixture of the
nulls `scaleNull ν π₀ t` is at least the relative entropy `D = KL(Q.snd ‖ π₀)` of the laws of the
direction, by the data-processing inequality along the direction, since the direction has law
`Q.snd` under every mixture of the alternatives and `π₀` under every mixture of the nulls. If the
log-radius has a first moment under `ν` and under `Q`, the bound is sharp: Laplace priors of small
rate on the log-scale give mixtures with relative entropy at most `D + ε`
(`ProbabilityTheory.klDiv_bind_scaleAlt_le`). So `D` is the infimum, over pairs of priors on the
log-scale, of the relative entropy between the mixtures: the scale-invariant form of [GdHK24,
Theorem 2, (30)], which is the case of the t-test.

The second part lets the null be itself the scale family `scaleAlt Q₀ t` of a law `Q₀` of
(log-radius, direction), whose log-radius need not be independent of the direction, as for the
t-test with a nonzero effect size under the null [GdHK24, §4.3]. The chain rule along the direction
reduces the relative entropy between the mixtures to `KL(Q.snd ‖ Q₀.snd)` plus an average of
relative entropies between convolutions of `ρ` with the conditional laws of the log-radius, which
the Laplace priors make small under first moments. The GROW bound follows by the mixture method:
an e-variable for the nulls is one for their mixture.

## Main statements

* `ProbabilityTheory.klDiv_snd_le_klDiv_bind_scaleAlt`: `D ≤ KL(Q_ρ ‖ P_ρ')` for all priors `ρ`,
  `ρ'` on the log-scale.
* `ProbabilityTheory.exists_klDiv_bind_scaleAlt_le`: for every `ε > 0` there is a prior `ρ` with
  `KL(Q_ρ ‖ P_ρ) ≤ D + ε`.
* `ProbabilityTheory.iInf_klDiv_bind_scaleAlt`: `D` is the infimum of `KL(Q_ρ ‖ P_ρ')` over the
  pairs of priors on the log-scale.
* `ProbabilityTheory.klDiv_bind_scaleAlt_scaleAlt_le`: for a general null `scaleAlt Q₀ t`,
  `KL(Q_ρ ‖ Q₀_ρ) ≤ KL(Q.snd ‖ Q₀.snd) + b (E_Q |u| + E_{m ∼ Q.snd} E_{Q₀} [|u| | m])`.
* `ProbabilityTheory.iInf_eintegral_log_le_of_forall_exists_klDiv_bind_le`: the mixture method,
  from relative entropies between mixtures to the GROW bound.
* `ProbabilityTheory.iInf_eintegral_log_scaleAlt_le_of_isEVar_scaleAlt`: the GROW bound
  `inf_t E_{Q_t} [log X] ≤ KL(Q.snd ‖ Q₀.snd)` for the e-variables `X` of a general null.

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {M : Type*} {mM : MeasurableSpace M}

/-- The direction has law `π₀` under every mixture of the nulls. -/
@[simp]
lemma snd_bind_scaleNull (ν : Measure ℝ) [IsProbabilityMeasure ν] (π₀ : Measure M) [SFinite π₀]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] : (ρ.bind (scaleNull ν π₀)).snd = π₀ := by
  rw [bind_scaleNull, Measure.snd_prod]

/-- **The relative entropy between mixtures is at least that of the directions.** For all priors
`ρ`, `ρ'` on the log-scale, the relative entropy from the `ρ`-mixture of the alternatives to the
`ρ'`-mixture of the nulls is at least `D = KL(Q.snd ‖ π₀)`, by the data-processing inequality
along the direction. -/
lemma klDiv_snd_le_klDiv_bind_scaleAlt (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (π₀ : Measure M) [IsProbabilityMeasure π₀] (Q : Measure (ℝ × M)) [IsProbabilityMeasure Q]
    (ρ ρ' : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] :
    klDiv Q.snd π₀ ≤ klDiv (ρ.bind (scaleAlt Q)) (ρ'.bind (scaleNull ν π₀)) := by
  have : IsProbabilityMeasure (ρ.bind (scaleAlt Q)) := by
    rw [bind_scaleAlt]; infer_instance
  have : IsProbabilityMeasure (ρ'.bind (scaleNull ν π₀)) := by
    rw [bind_scaleNull]; infer_instance
  have h := klDiv_map_le (ρ.bind (scaleAlt Q)) (ρ'.bind (scaleNull ν π₀)) measurable_snd
  rwa [← Measure.snd, ← Measure.snd, snd_bind_scaleAlt, snd_bind_scaleNull] at h

/-- **Mixtures with relative entropy close to that of the directions.** If the log-radius has a
first moment under `ν` and under `Q`, then for every `ε > 0` there is a prior `ρ` on the log-scale,
a Laplace law of small rate, such that the relative entropy from the `ρ`-mixture of the
alternatives to the `ρ`-mixture of the nulls is at most `D + ε`, where `D = KL(Q.snd ‖ π₀)`. -/
lemma exists_klDiv_bind_scaleAlt_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (π₀ : Measure M) [IsFiniteMeasure π₀] (Q : Measure (ℝ × M)) [IsProbabilityMeasure Q]
    (hν : Integrable id ν) (hQ : Integrable Prod.fst Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      klDiv (ρ.bind (scaleAlt Q)) (ρ.bind (scaleNull ν π₀)) ≤
        klDiv Q.snd π₀ + ENNReal.ofReal ε := by
  set S := (∫⁻ x, ‖x.1‖ₑ ∂Q + ∫⁻ u, ‖u‖ₑ ∂ν).toReal with hS
  have hS_ne : ∫⁻ x, ‖x.1‖ₑ ∂Q + ∫⁻ u, ‖u‖ₑ ∂ν ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨hQ.2.ne, hν.2.ne⟩
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  -- the Laplace prior of scale `(S + 1) / ε`, that is of rate `ε / (S + 1)`
  set s := (S + 1) / ε with hs_def
  have hs : 0 < s := div_pos (by linarith) hε
  have hbS : ENNReal.ofReal s⁻¹ * (∫⁻ x, ‖x.1‖ₑ ∂Q + ∫⁻ u, ‖u‖ₑ ∂ν) ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal hS_ne, ← ENNReal.ofReal_mul (inv_pos.mpr hs).le, ← hS]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hs_def, inv_div, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hρ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 s) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hs 0
  exact ⟨_, hρ, (klDiv_bind_scaleAlt_le ν π₀ Q
    (TauCeti.Probability.laplaceMeasure_map_add_le 0 s)).trans (by gcongr)⟩

/-- **The smallest relative entropy between mixtures of a scale family.** If the log-radius has a
first moment under `ν` and under `Q`, the infimum over the pairs of priors `ρ`, `ρ'` on the
log-scale of the relative entropy from the `ρ`-mixture of the alternatives to the `ρ'`-mixture of
the nulls is the relative entropy `D = KL(Q.snd ‖ π₀)` of the laws of the direction. This is the
form for scale families of [GdHK24, Theorem 2, (30)]. -/
lemma iInf_klDiv_bind_scaleAlt (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (π₀ : Measure M) [IsProbabilityMeasure π₀] (Q : Measure (ℝ × M)) [IsProbabilityMeasure Q]
    (hν : Integrable id ν) (hQ : Integrable Prod.fst Q) :
    ⨅ (ρ : Measure ℝ) (_ : IsProbabilityMeasure ρ) (ρ' : Measure ℝ) (_ : IsProbabilityMeasure ρ'),
      klDiv (ρ.bind (scaleAlt Q)) (ρ'.bind (scaleNull ν π₀)) = klDiv Q.snd π₀ := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    (le_iInf₂ fun ρ _ ↦ le_iInf₂ fun ρ' _ ↦ klDiv_snd_le_klDiv_bind_scaleAlt ν π₀ Q ρ ρ')
  obtain ⟨ρ, hρ, h⟩ := exists_klDiv_bind_scaleAlt_le ν π₀ Q hν hQ (NNReal.coe_pos.mpr hε)
  refine (iInf₂_le ρ hρ).trans ((iInf₂_le ρ hρ).trans (h.trans_eq ?_))
  rw [ENNReal.ofReal_coe_nnreal]

/-! ### A general null -/

/-- An alternative whose log-radius is independent of the direction is a null. -/
lemma scaleAlt_prod (ν : Measure ℝ) (π₀ : Measure M) [SFinite π₀] :
    scaleAlt (ν.prod π₀) = scaleNull ν π₀ := by
  funext t
  rw [scaleAlt_def, scaleNull_def, ← Measure.map_id (μ := π₀),
    Measure.map_prod_map _ _ (measurable_add_const t) measurable_id, Measure.map_id]
  rfl

/-- **The relative entropy between two convolutions.** For a prior `ρ` whose translates by `u` are
at most `exp (b |u|) • ρ`, `KL(ρ ∗ μ ‖ ρ ∗ ν) ≤ b (E_μ |u| + E_ν |u|)`: the case of a trivial
direction of `ProbabilityTheory.klDiv_bind_scaleAlt_le`. -/
lemma klDiv_conv_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {b : ℝ}
    (hρ : ∀ u, ρ.map (· + u) ≤ ENNReal.ofReal (Real.exp (b * |u|)) • ρ)
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv (ρ ∗ μ) (ρ ∗ ν) ≤ ENNReal.ofReal b * (∫⁻ u, ‖u‖ₑ ∂μ + ∫⁻ u, ‖u‖ₑ ∂ν) := by
  have h := klDiv_bind_scaleAlt_le ν (Measure.dirac ()) (μ.prod (Measure.dirac ())) hρ
  rw [scaleAlt_prod, bind_scaleNull, bind_scaleNull, Measure.klDiv_prod_left, Measure.snd_prod,
    lintegral_prod _ (by fun_prop)] at h
  simpa using h

/-- The `ρ`-mixture of the alternatives `scaleAlt Q t`, for `Q` the law of `(u, m)` with `m ∼ π` and
`u ∼ κ m`, is the law of `(m, u + t)` with `m ∼ π`, `u ∼ κ m` and `t ∼ ρ` independent, written
with the direction first. -/
lemma map_swap_bind_scaleAlt (π : Measure M) [IsProbabilityMeasure π] (κ : Kernel M ℝ)
    [IsMarkovKernel κ] (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    (ρ.bind (scaleAlt ((π ⊗ₘ κ).map Prod.swap))).map Prod.swap =
      π ⊗ₘ ((Kernel.const M ρ ×ₖ κ).map fun p ↦ p.1 + p.2) := by
  ext s hs
  have hF : Measurable fun p : ℝ × (ℝ × M) ↦ (p.2.1 + p.1, p.2.2) := by fun_prop
  rw [Measure.map_apply measurable_swap hs, Measure.bind_apply (measurable_swap hs)
    (measurable_scaleAlt _).aemeasurable, Measure.compProd_apply hs]
  have h1 (t : ℝ) : scaleAlt ((π ⊗ₘ κ).map Prod.swap) t (Prod.swap ⁻¹' s) =
      ∫⁻ m, κ m {u | (m, u + t) ∈ s} ∂π := by
    rw [scaleAlt_def, Measure.map_apply (by fun_prop) (measurable_swap hs),
      Measure.map_apply measurable_swap ((by fun_prop : Measurable fun x : ℝ × M ↦ (x.1 + t, x.2))
        (measurable_swap hs)), Measure.compProd_apply (by
        exact (measurable_swap.comp (by fun_prop : Measurable fun x : ℝ × M ↦ (x.1 + t, x.2))).comp
          measurable_swap hs)]
    rfl
  have h2 (m : M) : ((Kernel.const M ρ ×ₖ κ).map fun p ↦ p.1 + p.2) m (Prod.mk m ⁻¹' s) =
      ∫⁻ t, κ m {u | (m, u + t) ∈ s} ∂ρ := by
    rw [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply, Kernel.const_apply,
      Measure.map_apply (by fun_prop) (measurable_prodMk_left hs), Measure.prod_apply (by
        exact (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2) (measurable_prodMk_left hs))]
    simp_rw [add_comm]
    rfl
  simp_rw [h1, h2]
  refine lintegral_lintegral_swap ?_
  have hs' : MeasurableSet {p : (ℝ × M) × ℝ | (p.1.2, p.2 + p.1.1) ∈ s} :=
    (by fun_prop : Measurable fun p : (ℝ × M) × ℝ ↦ (p.1.2, p.2 + p.1.1)) hs
  exact (Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.snd measurable_snd)
    hs').aemeasurable


/-- A law of (log-radius, direction) is that of `(u, m)` with `m` of law `Q.snd` and `u` drawn from
the conditional law of the log-radius given the direction. -/
lemma map_swap_disintegrate (Q : Measure (ℝ × M)) [IsProbabilityMeasure Q] :
    (Q.snd ⊗ₘ (Q.map Prod.swap).condKernel).map Prod.swap = Q := by
  rw [← Measure.fst_map_swap, Measure.disintegrate, Measure.map_map measurable_swap measurable_swap,
    Prod.swap_swap_eq, Measure.map_id]

/-- **The relative entropy between mixtures, for a general null.** Let the null be the scale family
`scaleAlt Q₀ t` of a law `Q₀` of (log-radius, direction), not necessarily with independent
coordinates. For a prior `ρ` whose translates by `u` are at most `exp (b |u|) • ρ`, the relative
entropy between the `ρ`-mixtures of the alternatives and of the nulls exceeds the relative
entropy `KL(Q.snd ‖ Q₀.snd)` of the laws of the direction by at most `b` times the first moment of
the log-radius under `Q` plus the conditional first moment of the log-radius under `Q₀`, given a
direction drawn from `Q.snd`. The chain rule along the direction reduces the bound to
`ProbabilityTheory.klDiv_conv_le` for each direction. -/
lemma klDiv_bind_scaleAlt_scaleAlt_le (Q Q₀ : Measure (ℝ × M)) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure Q₀] {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {b : ℝ}
    (hρ : ∀ u, ρ.map (· + u) ≤ ENNReal.ofReal (Real.exp (b * |u|)) • ρ) :
    klDiv (ρ.bind (scaleAlt Q)) (ρ.bind (scaleAlt Q₀)) ≤
      klDiv Q.snd Q₀.snd + ENNReal.ofReal b * (∫⁻ x, ‖x.1‖ₑ ∂Q +
        ∫⁻ m, ∫⁻ u, ‖u‖ₑ ∂(Q₀.map Prod.swap).condKernel m ∂Q.snd) := by
  set K := (Q.map Prod.swap).condKernel
  set K₀ := (Q₀.map Prod.swap).condKernel
  have hadd : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2 := by fun_prop
  have : IsMarkovKernel ((Kernel.const M ρ ×ₖ K).map fun p ↦ p.1 + p.2) :=
    Kernel.IsMarkovKernel.map _ hadd
  have : IsMarkovKernel ((Kernel.const M ρ ×ₖ K₀).map fun p ↦ p.1 + p.2) :=
    Kernel.IsMarkovKernel.map _ hadd
  have : IsProbabilityMeasure (ρ.bind (scaleAlt Q)) := by
    rw [bind_scaleAlt]; infer_instance
  have : IsProbabilityMeasure (ρ.bind (scaleAlt Q₀)) := by
    rw [bind_scaleAlt]; infer_instance
  have hK : ∫⁻ m, ∫⁻ u, ‖u‖ₑ ∂K m ∂Q.snd = ∫⁻ x, ‖x.1‖ₑ ∂Q := by
    conv_rhs => rw [← map_swap_disintegrate Q]
    rw [lintegral_map (by fun_prop) measurable_swap,
      Measure.lintegral_compProd (by fun_prop)]
    rfl
  have h1 : (ρ.bind (scaleAlt Q)).map Prod.swap =
      Q.snd ⊗ₘ ((Kernel.const M ρ ×ₖ K).map fun p ↦ p.1 + p.2) := by
    conv_lhs => rw [← map_swap_disintegrate Q]
    exact map_swap_bind_scaleAlt _ _ _
  have h2 : (ρ.bind (scaleAlt Q₀)).map Prod.swap =
      Q₀.snd ⊗ₘ ((Kernel.const M ρ ×ₖ K₀).map fun p ↦ p.1 + p.2) := by
    conv_lhs => rw [← map_swap_disintegrate Q₀]
    exact map_swap_bind_scaleAlt _ _ _
  rw [← klDiv_map_swap, h1, h2, TauCeti.klDiv_compProd_eq_add_lintegral]
  gcongr
  calc ∫⁻ m, klDiv (((Kernel.const M ρ ×ₖ K).map fun p ↦ p.1 + p.2) m)
        (((Kernel.const M ρ ×ₖ K₀).map fun p ↦ p.1 + p.2) m) ∂Q.snd
      ≤ ∫⁻ m, ENNReal.ofReal b * (∫⁻ u, ‖u‖ₑ ∂K m + ∫⁻ u, ‖u‖ₑ ∂K₀ m) ∂Q.snd := by
        refine lintegral_mono fun m ↦ ?_
        rw [Kernel.map_apply _ hadd, Kernel.map_apply _ hadd, Kernel.prod_apply,
          Kernel.prod_apply, Kernel.const_apply]
        exact klDiv_conv_le hρ _ _
  _ = _ := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_left (by fun_prop), hK]


/-- **The mixture method.** Let `A t` and `N t` be alternatives and nulls indexed by `t`. If, for
every `ε > 0`, some prior `ρ` on the index has `KL(ρ.bind A ‖ ρ.bind N) ≤ D + ε`, then every
e-variable `X` for the null `{N t}` has `inf_t E_{A t} [log X] ≤ D`: `X` is an e-variable for the
mixture `ρ.bind N`, so its expected logarithm under `ρ.bind A` is at most their relative entropy,
and the worst case over `t` is at most the average over `ρ`. -/
lemma iInf_eintegral_log_le_of_forall_exists_klDiv_bind_le {T 𝓧 : Type*} {mT : MeasurableSpace T}
    {m𝓧 : MeasurableSpace 𝓧} {A N : T → Measure 𝓧} (hA : Measurable A) (hN : Measurable N)
    [∀ t, IsProbabilityMeasure (A t)] [∀ t, IsProbabilityMeasure (N t)] {D : ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → ∃ ρ : Measure T, IsProbabilityMeasure ρ ∧
      klDiv (ρ.bind A) (ρ.bind N) ≤ D + ENNReal.ofReal ε)
    {X : 𝓧 → ℝ≥0∞} (hX : IsEVar X (Set.range N)) :
    ⨅ t, ∫ᵉ x, ENNReal.log (X x) ∂(A t) ≤ (D : EReal) := by
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  have hD : (D : EReal) = ((D : EReal).toReal : EReal) :=
    (EReal.coe_toReal hz.ne_top (EReal.coe_ennreal_ne_bot D)).symm
  have hDz : (D : EReal).toReal < z := by
    rw [hD] at hz
    exact EReal.coe_lt_coe_iff.mp hz
  obtain ⟨ρ, hρ, hKL⟩ := h _ (sub_pos.mpr hDz)
  have : IsProbabilityMeasure (ρ.bind A) :=
    ⟨by simp [Measure.bind_apply MeasurableSet.univ hA.aemeasurable]⟩
  have : IsProbabilityMeasure (ρ.bind N) :=
    ⟨by simp [Measure.bind_apply MeasurableSet.univ hN.aemeasurable]⟩
  have hD_ne : D ≠ ∞ := by
    rintro rfl
    simp at hz
  -- `X` is an e-variable for the mixture of the nulls
  have hX1 : ∫⁻ x, X x ∂(ρ.bind N) ≤ 1 := by
    rw [Measure.lintegral_bind hN.aemeasurable hX.measurable.aemeasurable]
    calc ∫⁻ t, ∫⁻ x, X x ∂(N t) ∂ρ ≤ ∫⁻ _, 1 ∂ρ :=
          lintegral_mono fun t ↦ hX.lintegral_le_one ⟨t, rfl⟩
    _ = 1 := by simp
  have hX' : IsEVar X {ρ.bind N} := ⟨hX.measurable, by rintro μ rfl; exact hX1⟩
  -- the iterated integral is the expected logarithm under the mixture
  have h_int : EIntegrable (fun x ↦ ENNReal.log (X x)) (ρ.bind A) :=
    Or.inl (lintegral_toENNReal_log_ne_top_of_klDiv_ne_top
      (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hD_ne, ENNReal.ofReal_ne_top⟩) hKL)
      hX.measurable hX1)
  calc ⨅ t, ∫ᵉ x, ENNReal.log (X x) ∂(A t)
      = ∫ᵉ _, ⨅ t, ∫ᵉ x, ENNReal.log (X x) ∂(A t) ∂ρ := by
        rw [eintegral_const, measure_univ, EReal.coe_ennreal_one, mul_one]
  _ ≤ ∫ᵉ t, ∫ᵉ x, ENNReal.log (X x) ∂(A t) ∂ρ := eintegral_mono fun t ↦ iInf_le _ t
  _ = ∫ᵉ x, ENNReal.log (X x) ∂(ρ.bind A) :=
        (eintegral_bind hA.aemeasurable hX.measurable.ennreal_log.aemeasurable h_int).symm
  _ ≤ maxEPower (ρ.bind A) {ρ.bind N} := hX'.eintegral_log_le_maxEPower _
  _ = (klDiv (ρ.bind A) (ρ.bind N) : EReal) := maxEPower_singleton_eq_klDiv _ _
  _ ≤ ((D + ENNReal.ofReal (z - (D : EReal).toReal) : ℝ≥0∞) : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.mpr hKL
  _ = z := by
        rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left (sub_pos.mpr hDz).le, hD,
          ← EReal.coe_add, EReal.toReal_coe, add_sub_cancel]

/-- If the law of the direction under `Q` is at most `C` times its law under `Q₀`, the conditional
first moment of the log-radius under `Q₀`, averaged over the direction drawn from `Q.snd`, is at
most `C` times the first moment of the log-radius under `Q₀`. -/
lemma lintegral_lintegral_enorm_condKernel_le (Q Q₀ : Measure (ℝ × M)) [IsProbabilityMeasure Q₀]
    {C : ℝ≥0∞} (hC : Q.snd ≤ C • Q₀.snd) :
    ∫⁻ m, ∫⁻ u, ‖u‖ₑ ∂(Q₀.map Prod.swap).condKernel m ∂Q.snd ≤ C * ∫⁻ x, ‖x.1‖ₑ ∂Q₀ := by
  calc ∫⁻ m, ∫⁻ u, ‖u‖ₑ ∂(Q₀.map Prod.swap).condKernel m ∂Q.snd
      ≤ ∫⁻ m, ∫⁻ u, ‖u‖ₑ ∂(Q₀.map Prod.swap).condKernel m ∂(C • Q₀.snd) :=
        lintegral_mono' hC le_rfl
  _ = C * ∫⁻ x, ‖x.1‖ₑ ∂Q₀ := by
        rw [lintegral_smul_measure]
        congr 1
        conv_rhs => rw [← map_swap_disintegrate Q₀]
        rw [lintegral_map (by fun_prop) measurable_swap,
          Measure.lintegral_compProd (by fun_prop)]
        rfl

/-- **Mixtures with relative entropy close to that of the directions, for a general null.** If
the log-radius has a first moment under `Q`, and a conditional first moment under `Q₀` given a
direction drawn from `Q.snd`, then for every `ε > 0` some Laplace prior `ρ` on the log-scale has
`KL(Q_ρ ‖ Q₀_ρ) ≤ KL(Q.snd ‖ Q₀.snd) + ε`. -/
lemma exists_klDiv_bind_scaleAlt_scaleAlt_le (Q Q₀ : Measure (ℝ × M)) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure Q₀] (hQ : Integrable Prod.fst Q)
    (hQ₀ : ∫⁻ m, ∫⁻ u, ‖u‖ₑ ∂(Q₀.map Prod.swap).condKernel m ∂Q.snd ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
      klDiv (ρ.bind (scaleAlt Q)) (ρ.bind (scaleAlt Q₀)) ≤
        klDiv Q.snd Q₀.snd + ENNReal.ofReal ε := by
  set I := ∫⁻ x, ‖x.1‖ₑ ∂Q + ∫⁻ m, ∫⁻ u, ‖u‖ₑ ∂(Q₀.map Prod.swap).condKernel m ∂Q.snd
  set S := I.toReal with hS
  have hS_ne : I ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hQ.2.ne, hQ₀⟩
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  -- the Laplace prior of scale `(S + 1) / ε`, that is of rate `ε / (S + 1)`
  set s := (S + 1) / ε with hs_def
  have hs : 0 < s := div_pos (by linarith) hε
  have hbS : ENNReal.ofReal s⁻¹ * I ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal hS_ne, ← ENNReal.ofReal_mul (inv_pos.mpr hs).le, ← hS]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hs_def, inv_div, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hρ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure 0 s) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hs 0
  exact ⟨_, hρ, (klDiv_bind_scaleAlt_scaleAlt_le Q Q₀
    (TauCeti.Probability.laplaceMeasure_map_add_le 0 s)).trans (by gcongr)⟩

/-- **The GROW bound for a scale family with a general null.** Under the moment conditions of
`ProbabilityTheory.exists_klDiv_bind_scaleAlt_scaleAlt_le`, every e-variable `X` for the null
`{scaleAlt Q₀ t}` has `inf_t E_{scaleAlt Q t} [log X] ≤ KL(Q.snd ‖ Q₀.snd)`. This generalizes
`ProbabilityTheory.iInf_eintegral_log_scaleAlt_le`, whose null has a log-radius independent of the
direction. -/
lemma iInf_eintegral_log_scaleAlt_le_of_isEVar_scaleAlt (Q Q₀ : Measure (ℝ × M))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure Q₀] (hQ : Integrable Prod.fst Q)
    (hQ₀ : ∫⁻ m, ∫⁻ u, ‖u‖ₑ ∂(Q₀.map Prod.swap).condKernel m ∂Q.snd ≠ ∞) {X : ℝ × M → ℝ≥0∞}
    (hX : IsEVar X (Set.range (scaleAlt Q₀))) :
    ⨅ t, ∫ᵉ x, ENNReal.log (X x) ∂(scaleAlt Q t) ≤ (klDiv Q.snd Q₀.snd : EReal) :=
  iInf_eintegral_log_le_of_forall_exists_klDiv_bind_le (measurable_scaleAlt Q)
    (measurable_scaleAlt Q₀) (fun _ hε ↦ exists_klDiv_bind_scaleAlt_scaleAlt_le Q Q₀ hQ hQ₀ hε) hX

end ProbabilityTheory
