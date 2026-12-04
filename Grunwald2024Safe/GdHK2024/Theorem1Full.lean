/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs
import Grunwald2024Safe.GdHK2024.Theorem1
import Grunwald2024Safe.ForLMLExplore.EValues.Numeraire.Minimax

/-!
# Theorem 1 in full generality: coarsenings and convex sets of priors

The full version of Theorem 1 allows the e-variable to depend on the data `Y` only through a
coarsening `V = g(Y)`, and replaces the priors on the alternative by a convex set `𝒲₁` of priors.
If the smallest relative growth gap is the same for the data and for the coarsening, and is attained
on the coarsening at a prior `W₁*` of `𝒲₁` (25), then the REGROW e-variable relative to the offset
`f` and to `𝒲₁` is the Bayes factor `p'_{W₁*}(V) / p'₀*(V)` of the coarsened data (26), (27). This
is the version that applies to the t-test, where the infimum over the data is not attained.

With the paper's hypothesis, finite divergences between the members `P_θ`, `θ ∈ Θ₁`, of the
alternative, the statement is false when `Θ₁` is infinite (erratum E6): a prior of `𝒲₁` can have
its Bayes marginal at infinite divergence from `P_{W₁*}`, and the expected logarithm of `E^f`
under it can be `-∞`. The proof of the paper needs finite divergences between the Bayes marginals.
With `D(P_W^[V] ‖ P_{W₁*}^[V]) < ∞` for `W ∈ 𝒲₁` instead, the conclusion holds.

## Main statements

* `Grunwald2024Safe.theorem_1_full`: [GdHK24, Theorem 1, full generality, (25)–(27)], as frozen
  at the end of phase 1, with the paper's hypothesis; false (erratum E6), and not proved.
* `Grunwald2024Safe.theorem_1_full_of_klDiv_ne_top`: [GdHK24, Theorem 1, full generality,
  (25)–(27)], corrected: the same conclusion, with finite divergences from `P_{W₁*}` on the
  coarsening instead of finite divergences between the members of the alternative.

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace Grunwald2024Safe

variable {Θ 𝓨 𝓥 : Type*} {mΘ : MeasurableSpace Θ} {m𝓨 : MeasurableSpace 𝓨}
  {m𝓥 : MeasurableSpace 𝓥} [MeasurableSpace.CountablyGenerated 𝓥]
  {κ : Kernel Θ 𝓨} [IsMarkovKernel κ] {ν : Measure 𝓥} [SigmaFinite ν] {Θ₀ Θ₁ : Set Θ}

/-- **Theorem 1 in full generality** [GdHK24, Theorem 1, full generality, (25)–(27)]. Let the
members `P_θ`, `θ ∈ Θ₁`, of the alternative
have finite divergences `D(P_θ ‖ P_θ')` between them, let `V = g(Y)` be a coarsening of the data
whose laws `P_θ^[V]` have densities with respect to `ν`, with full support for `θ ∈ Θ₁`, let the
offset `f` be measurable and bounded on `Θ₁`, `f(W) = ∫ f dW`, and let `𝒲₁` be a convex set of
priors on `Θ₁`. Assume (25): the prior `W₁*` of `𝒲₁` satisfies
`inf_{W₁ ∈ 𝒲₁} inf_{W₀} (D(P_{W₁} ‖ P_{W₀}) - f(W₁))
  = inf_{W₁ ∈ 𝒲₁} inf_{W₀} (D(P_{W₁}^[V] ‖ P_{W₀}^[V]) - f(W₁))
  = inf_{W₀} D(P_{W₁*}^[V] ‖ P_{W₀}^[V]) - f(W₁*)`, which is finite.
Then there is a sub-probability measure `P₀*^[V]` on the coarsening, with density `p'₀*` and
`D(P_{W₁*}^[V] ‖ P₀*^[V]) = inf_{W₀} D(P_{W₁*}^[V] ‖ P_{W₀}^[V])` (see erratum E3), such that

* `E^f = p'_{W₁*}(V) / p'₀*(V)` (26) is an e-variable for the null `{P_θ : θ ∈ Θ₀}`;
* `E^f` is REGROW relative to `f` and `𝒲₁` (27): `inf_{W ∈ 𝒲₁} (E_{P_W} [log E^f] - f(W)) =
  sup_E inf_{W ∈ 𝒲₁} (E_{P_W} [log E] - f(W)) = D(P_{W₁*}^[V] ‖ P₀*^[V]) - f(W₁*)`, the supremum
  being over all the e-variables for the null, functions of the data `Y`;
* if `D(P_{W₁*}^[V] ‖ P₀*^[V]) = D(P_{W₁*}^[V] ‖ P_{W₀*}^[V])` for a prior `W₀*` on `Θ₀`, then
  `P₀*^[V] = P_{W₀*}^[V]`.

The essential uniqueness of `E^f` claimed in the paper is not part of the statement, see erratum
E4. The space of the coarsening is countably generated, the full support is that of the laws of
the coarsening, and only the coarsened laws need densities. -/
theorem theorem_1_full (hΘ₀ : MeasurableSet Θ₀) (hΘ₁ : MeasurableSet Θ₁)
    (h_kl : ∀ θ ∈ Θ₁, ∀ θ' ∈ Θ₁, klDiv (κ θ) (κ θ') ≠ ∞)
    {g : 𝓨 → 𝓥} (hg : Measurable g) (hκν : ∀ θ, (κ θ).map g ≪ ν)
    (h_supp : ∀ θ ∈ Θ₁, ν ≪ (κ θ).map g)
    {f : Θ → ℝ} (hf : Measurable f) (hf_bdd : ∃ C, ∀ θ ∈ Θ₁, |f θ| ≤ C)
    {𝒲₁ : Set (Measure Θ)} (h𝒲₁ : 𝒲₁ ⊆ priors Θ₁) (h𝒲₁_conv : Convex ℝ≥0∞ 𝒲₁)
    {W₁ : Measure Θ} (hW₁ : W₁ ∈ 𝒲₁)
    (h_coarse : ⨅ W ∈ 𝒲₁, ⨅ W₀ ∈ priors Θ₀,
        (klIntegral (κ ∘ₘ W) (κ ∘ₘ W₀) - ((∫ θ, f θ ∂W : ℝ) : EReal)) =
      ⨅ W ∈ 𝒲₁, ⨅ W₀ ∈ priors Θ₀,
        (klIntegral ((κ ∘ₘ W).map g) ((κ ∘ₘ W₀).map g) - ((∫ θ, f θ ∂W : ℝ) : EReal)))
    (h_min : ⨅ W ∈ 𝒲₁, ⨅ W₀ ∈ priors Θ₀,
        (klIntegral ((κ ∘ₘ W).map g) ((κ ∘ₘ W₀).map g) - ((∫ θ, f θ ∂W : ℝ) : EReal)) =
      (⨅ W₀ ∈ priors Θ₀, klIntegral ((κ ∘ₘ W₁).map g) ((κ ∘ₘ W₀).map g)) -
        ((∫ θ, f θ ∂W₁ : ℝ) : EReal))
    (h_fin : ⨅ W₀ ∈ priors Θ₀, klIntegral ((κ ∘ₘ W₁).map g) ((κ ∘ₘ W₀).map g) ≠ ⊤) :
    ∃ P₀ : Measure 𝓥, P₀ ≪ ν ∧ P₀ Set.univ ≤ 1 ∧
      klIntegral ((κ ∘ₘ W₁).map g) P₀ =
        ⨅ W₀ ∈ priors Θ₀, klIntegral ((κ ∘ₘ W₁).map g) ((κ ∘ₘ W₀).map g) ∧
      IsEVar (fun y ↦ ((κ ∘ₘ W₁).map g).rnDeriv ν (g y) / P₀.rnDeriv ν (g y)) (κ '' Θ₀) ∧
      ⨅ W ∈ 𝒲₁, (∫ᵉ y, ENNReal.log (((κ ∘ₘ W₁).map g).rnDeriv ν (g y) / P₀.rnDeriv ν (g y))
          ∂(κ ∘ₘ W) - ((∫ θ, f θ ∂W : ℝ) : EReal)) =
        ⨆ (E : 𝓨 → ℝ≥0∞) (_ : IsEVar E (κ '' Θ₀)),
          ⨅ W ∈ 𝒲₁, (∫ᵉ y, ENNReal.log (E y) ∂(κ ∘ₘ W) - ((∫ θ, f θ ∂W : ℝ) : EReal)) ∧
      (⨆ (E : 𝓨 → ℝ≥0∞) (_ : IsEVar E (κ '' Θ₀)),
          ⨅ W ∈ 𝒲₁, (∫ᵉ y, ENNReal.log (E y) ∂(κ ∘ₘ W) - ((∫ θ, f θ ∂W : ℝ) : EReal))) =
        klIntegral ((κ ∘ₘ W₁).map g) P₀ - ((∫ θ, f θ ∂W₁ : ℝ) : EReal) ∧
      ∀ W₀ ∈ priors Θ₀, klIntegral ((κ ∘ₘ W₁).map g) P₀ =
          klIntegral ((κ ∘ₘ W₁).map g) ((κ ∘ₘ W₀).map g) →
        P₀ = (κ ∘ₘ W₀).map g := by
  sorry

omit [MeasurableSpace.CountablyGenerated 𝓥] in
/-- **Theorem 1 in full generality, with finite divergences between the Bayes marginals**
[GdHK24, Theorem 1, full generality, (25)–(27)], corrected as in erratum E6: the conclusion of
`theorem_1_full`, under the hypothesis `D(P_W^[V] ‖ P_{W₁*}^[V]) < ∞` for every `W ∈ 𝒲₁` instead
of the finiteness of the divergences between the members of the alternative. The proof in
Appendix A.2 of the paper uses the finiteness of the divergences between the Bayes marginals of
`𝒲₁`, which the finiteness between the `P_θ`, `θ ∈ Θ₁`, does not give (erratum E6), and the
conclusion fails without it. Only the divergences to `P_{W₁*}` on the coarsening are needed: the
lower bound for `W ∈ 𝒲₁` is the first-order condition of the minimality of `W₁*` along the segment
from `W₁*` to `W` (`ProbabilityTheory.le_eintegral_log_numeraire_of_le_maxEPower`). The data
space need not be countably generated, nor `Θ₁` measurable. -/
lemma theorem_1_full_of_klDiv_ne_top (hΘ₀ : MeasurableSet Θ₀)
    {g : 𝓨 → 𝓥} (hg : Measurable g) (hκν : ∀ θ, (κ θ).map g ≪ ν)
    (h_supp : ∀ θ ∈ Θ₁, ν ≪ (κ θ).map g)
    {f : Θ → ℝ} (hf : Measurable f) (hf_bdd : ∃ C, ∀ θ ∈ Θ₁, |f θ| ≤ C)
    {𝒲₁ : Set (Measure Θ)} (h𝒲₁ : 𝒲₁ ⊆ priors Θ₁) (h𝒲₁_conv : Convex ℝ≥0∞ 𝒲₁)
    {W₁ : Measure Θ} (hW₁ : W₁ ∈ 𝒲₁)
    (h_kl : ∀ W ∈ 𝒲₁, klDiv ((κ ∘ₘ W).map g) ((κ ∘ₘ W₁).map g) ≠ ∞)
    (h_coarse : ⨅ W ∈ 𝒲₁, ⨅ W₀ ∈ priors Θ₀,
        (klIntegral (κ ∘ₘ W) (κ ∘ₘ W₀) - ((∫ θ, f θ ∂W : ℝ) : EReal)) =
      ⨅ W ∈ 𝒲₁, ⨅ W₀ ∈ priors Θ₀,
        (klIntegral ((κ ∘ₘ W).map g) ((κ ∘ₘ W₀).map g) - ((∫ θ, f θ ∂W : ℝ) : EReal)))
    (h_min : ⨅ W ∈ 𝒲₁, ⨅ W₀ ∈ priors Θ₀,
        (klIntegral ((κ ∘ₘ W).map g) ((κ ∘ₘ W₀).map g) - ((∫ θ, f θ ∂W : ℝ) : EReal)) =
      (⨅ W₀ ∈ priors Θ₀, klIntegral ((κ ∘ₘ W₁).map g) ((κ ∘ₘ W₀).map g)) -
        ((∫ θ, f θ ∂W₁ : ℝ) : EReal))
    (h_fin : ⨅ W₀ ∈ priors Θ₀, klIntegral ((κ ∘ₘ W₁).map g) ((κ ∘ₘ W₀).map g) ≠ ⊤) :
    ∃ P₀ : Measure 𝓥, P₀ ≪ ν ∧ P₀ Set.univ ≤ 1 ∧
      klIntegral ((κ ∘ₘ W₁).map g) P₀ =
        ⨅ W₀ ∈ priors Θ₀, klIntegral ((κ ∘ₘ W₁).map g) ((κ ∘ₘ W₀).map g) ∧
      IsEVar (fun y ↦ ((κ ∘ₘ W₁).map g).rnDeriv ν (g y) / P₀.rnDeriv ν (g y)) (κ '' Θ₀) ∧
      ⨅ W ∈ 𝒲₁, (∫ᵉ y, ENNReal.log (((κ ∘ₘ W₁).map g).rnDeriv ν (g y) / P₀.rnDeriv ν (g y))
          ∂(κ ∘ₘ W) - ((∫ θ, f θ ∂W : ℝ) : EReal)) =
        ⨆ (E : 𝓨 → ℝ≥0∞) (_ : IsEVar E (κ '' Θ₀)),
          ⨅ W ∈ 𝒲₁, (∫ᵉ y, ENNReal.log (E y) ∂(κ ∘ₘ W) - ((∫ θ, f θ ∂W : ℝ) : EReal)) ∧
      (⨆ (E : 𝓨 → ℝ≥0∞) (_ : IsEVar E (κ '' Θ₀)),
          ⨅ W ∈ 𝒲₁, (∫ᵉ y, ENNReal.log (E y) ∂(κ ∘ₘ W) - ((∫ θ, f θ ∂W : ℝ) : EReal))) =
        klIntegral ((κ ∘ₘ W₁).map g) P₀ - ((∫ θ, f θ ∂W₁ : ℝ) : EReal) ∧
      ∀ W₀ ∈ priors Θ₀, klIntegral ((κ ∘ₘ W₁).map g) P₀ =
          klIntegral ((κ ∘ₘ W₁).map g) ((κ ∘ₘ W₀).map g) →
        P₀ = (κ ∘ₘ W₀).map g := by
  -- the kernel of the laws of the coarsening
  set κV := κ.map g with hκV
  have : IsMarkovKernel κV := Kernel.IsMarkovKernel.map κ hg
  have hcomp : ∀ W : Measure Θ, (κ ∘ₘ W).map g = κV ∘ₘ W := fun W ↦ Measure.map_comp W κ hg
  have hκV_apply : ∀ θ, κV θ = (κ θ).map g := Kernel.map_apply κ hg
  simp only [hcomp] at h_kl h_coarse h_min h_fin ⊢
  set S := κ '' Θ₀
  set SV := κV '' Θ₀
  have hS : ∀ P ∈ S, P Set.univ ≤ 1 := by
    rintro _ ⟨θ, -, rfl⟩
    exact prob_le_one
  have hSV : ∀ P ∈ SV, P Set.univ ≤ 1 := by
    rintro _ ⟨θ, -, rfl⟩
    exact prob_le_one
  have hκVν : ∀ θ, κV θ ≪ ν := fun θ ↦ (hκV_apply θ).symm ▸ hκν θ
  obtain ⟨hW₁_prob, hW₁Θ₁⟩ := h𝒲₁ hW₁
  have hW₁_ae : ∀ᵐ θ ∂W₁, θ ∈ Θ₁ := mem_ae_iff.2 hW₁Θ₁
  set Q := κV ∘ₘ W₁ with hQ
  -- `Q` has full support: it is equivalent to `ν`
  have h_ac : ∀ W : Measure Θ, κV ∘ₘ W ≪ ν := fun W ↦ by
    refine Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_
    have h0 : ∀ θ, κV θ s = 0 := fun θ ↦ hκVν θ hνs
    simp [Measure.bind_apply hs κV.aemeasurable, h0]
  have hνQ : ν ≪ Q := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ ?_
    rw [hQ, Measure.bind_apply hs κV.aemeasurable, lintegral_eq_zero_iff (κV.measurable_coe hs)]
      at hQs
    obtain ⟨θ, hθ, hθs⟩ := (hW₁_ae.and hQs).exists
    exact h_supp θ hθ ((hκV_apply θ) ▸ hθs)
  -- the largest e-power of a Bayes marginal of the coarsening
  have h_dualV : ∀ (Q' : Measure 𝓥) [IsProbabilityMeasure Q'],
      maxEPower Q' SV = ⨅ W₀ ∈ priors Θ₀, klIntegral Q' (κV ∘ₘ W₀) := fun Q' _ ↦
    maxEPower_image_eq_iInf_klIntegral_comp (fun θ _ ↦ hκVν θ) (fun θ _ ↦ prob_le_one) hΘ₀
  have h_top : maxEPower Q SV ≠ ⊤ := (h_dualV Q).symm ▸ h_fin
  obtain ⟨d, hd⟩ : ∃ d : ℝ, ⨅ W₀ ∈ priors Θ₀, klIntegral Q (κV ∘ₘ W₀) = d := by
    refine ⟨(⨅ W₀ ∈ priors Θ₀, klIntegral Q (κV ∘ₘ W₀)).toReal, (EReal.coe_toReal h_fin ?_).symm⟩
    rw [← h_dualV Q]
    exact ne_bot_of_le_ne_bot (by simp) (maxEPower_nonneg Q hSV)
  -- the GRO e-variable of `Q` on the coarsening (Theorem 1), which is the numeraire of `Q`
  obtain ⟨P₀, hP₀ν, hP₀1, hE', -, h_log, h_inf, -, h_last⟩ :=
    theorem_1 hκVν hΘ₀ (h_ac W₁) hνQ h_fin
  set E' : 𝓥 → ℝ≥0∞ := fun v ↦ Q.rnDeriv ν v / P₀.rnDeriv ν v with hE'_def
  have hE_num : E' =ᵐ[ν] numeraire Q SV :=
    hνQ.ae_le (hE'.ae_eq_numeraire_of_maxEPower_le hSV ((h_dualV Q).trans h_log.symm).le h_top)
  have hE'm := hE'.measurable
  -- `E' ∘ g` is an e-variable for the null on the data
  have hEf : IsEVar (fun y ↦ E' (g y)) S := by
    refine ⟨hE'm.comp hg, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    rw [← lintegral_map hE'm hg, ← hκV_apply]
    exact hE'.lintegral_le_one ⟨θ, hθ, rfl⟩
  -- the offset is integrable under the priors on `Θ₁`
  obtain ⟨C, hC⟩ := hf_bdd
  have hf_int : ∀ (W : Measure Θ) [IsFiniteMeasure W], W Θ₁ᶜ = 0 → Integrable f W :=
    fun W _ hW ↦ Integrable.of_bound hf.aestronglyMeasurable C
      (by filter_upwards [mem_ae_iff.2 hW] with θ hθ using (Real.norm_eq_abs _).le.trans (hC θ hθ))
  set f₁ := ∫ θ, f θ ∂W₁
  -- the upper bound: weak duality on the data, then (25)
  have h_upper : ∀ E : 𝓨 → ℝ≥0∞, IsEVar E S →
      ⨅ W ∈ 𝒲₁, (∫ᵉ y, ENNReal.log (E y) ∂(κ ∘ₘ W) - ((∫ θ, f θ ∂W : ℝ) : EReal)) ≤
        (d : EReal) - f₁ := by
    intro E hE
    rw [← hd, ← h_min, ← h_coarse]
    refine le_iInf₂ fun W hW ↦ (iInf₂_le W hW).trans
      (le_iInf₂ fun W₀ hW₀ ↦ EReal.sub_le_sub ?_ le_rfl)
    obtain ⟨hW_prob, -⟩ := h𝒲₁ hW
    obtain ⟨hW₀_prob, hW₀Θ₀⟩ := hW₀
    exact (hE.eintegral_log_le_maxEPower _).trans ((maxEPower_eq_klInf_effectiveSet hS).trans_le
      (klInf_le_klIntegral (comp_mem_effectiveSet_image prob_le_one hW₀Θ₀)))
  -- the lower bound: the minimality of `W₁*` along the segments of `𝒲₁`
  have h_lower : ∀ W ∈ 𝒲₁, (d : EReal) - f₁ ≤
      ∫ᵉ y, ENNReal.log (E' (g y)) ∂(κ ∘ₘ W) - ((∫ θ, f θ ∂W : ℝ) : EReal) := by
    intro W hW
    obtain ⟨hW_prob, hWΘ₁⟩ := h𝒲₁ hW
    have h_map : ∫ᵉ y, (ENNReal.log (E' (g y)) : EReal) ∂(κ ∘ₘ W) =
        ∫ᵉ v, ENNReal.log (E' v) ∂(κV ∘ₘ W) := by
      rw [← hcomp, eintegral_map (by fun_prop) hg]
    have h_ae : ∀ᵐ v ∂(κV ∘ₘ W), (ENNReal.log (E' v) : EReal) = ENNReal.log (numeraire Q SV v) :=
      (h_ac W).ae_le (by filter_upwards [hE_num] with v hv using by rw [hv])
    have h_fo := le_eintegral_log_numeraire_of_le_maxEPower (P := κV ∘ₘ W) hSV h_top (h_kl W hW)
      (c := (∫ θ, f θ ∂W) - f₁) fun t ht0 ht1 ↦ ?_
    · rw [h_map, eintegral_congr_ae h_ae, EReal.le_sub_iff_add_le
        (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
      rw [h_dualV Q, hd] at h_fo
      refine le_of_eq_of_le ?_ h_fo
      rw [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add]
      ring_nf
    -- the prior `(1 - t) W₁* + t W` of `𝒲₁`
    set Wt : Measure Θ := (1 - t) • W₁ + t • W with hWt
    have hWt_mem : Wt ∈ 𝒲₁ := by
      have h := h𝒲₁_conv hW₁ hW zero_le zero_le
        (show ((1 - t : NNReal) : ℝ≥0∞) + (t : ℝ≥0∞) = 1 by
          rw [← ENNReal.coe_add, tsub_add_cancel_of_le ht1.le, ENNReal.coe_one])
      rwa [hWt, ENNReal.smul_def, ENNReal.smul_def]
    have h_comp : κV ∘ₘ Wt = (1 - t) • Q + t • (κV ∘ₘ W) := by
      rw [hWt, Measure.comp_add, ENNReal.smul_def, Measure.comp_smul, ENNReal.smul_def,
        Measure.comp_smul, ← ENNReal.smul_def, ← ENNReal.smul_def]
    have h_int : ∫ θ', f θ' ∂Wt = ((1 - t : NNReal) : ℝ) * f₁ + t * ∫ θ, f θ ∂W := by
      rw [hWt, integral_add_measure (hf_int _ (by simp [hW₁Θ₁])) (hf_int _ (by simp [hWΘ₁])),
        integral_smul_nnreal_measure, integral_smul_nnreal_measure, NNReal.smul_def,
        NNReal.smul_def, smul_eq_mul, smul_eq_mul]
    -- the minimality of `W₁*` at `Wt`
    have h1 : (d : EReal) - f₁ ≤
        ⨅ W₀ ∈ priors Θ₀, (klIntegral (κV ∘ₘ Wt) (κV ∘ₘ W₀) - ((∫ θ', f θ' ∂Wt : ℝ) : EReal)) := by
      calc (d : EReal) - f₁
      _ = _ := by rw [← hd]
      _ = _ := h_min.symm
      _ ≤ _ := iInf₂_le Wt hWt_mem
    obtain ⟨hWt_prob, -⟩ := h𝒲₁ hWt_mem
    have h2 : (d : EReal) - f₁ + ((∫ θ', f θ' ∂Wt : ℝ) : EReal) ≤ maxEPower (κV ∘ₘ Wt) SV := by
      rw [h_dualV (κV ∘ₘ Wt)]
      refine le_iInf₂ fun W₀ hW₀ ↦ ?_
      rw [← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
      exact h1.trans (iInf₂_le W₀ hW₀)
    rw [h_comp] at h2
    refine le_of_eq_of_le ?_ h2
    rw [h_int, h_dualV Q, hd, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add,
      NNReal.coe_sub ht1.le, NNReal.coe_one]
    ring_nf
  -- the value of the REGROW criterion relative to `𝒲₁`
  have h_val : ⨅ W ∈ 𝒲₁, (∫ᵉ y, ENNReal.log (E' (g y)) ∂(κ ∘ₘ W) -
      ((∫ θ, f θ ∂W : ℝ) : EReal)) = (d : EReal) - f₁ :=
    le_antisymm (h_upper _ hEf) (le_iInf₂ h_lower)
  have h_sup : ⨆ (E : 𝓨 → ℝ≥0∞) (_ : IsEVar E S),
      ⨅ W ∈ 𝒲₁, (∫ᵉ y, ENNReal.log (E y) ∂(κ ∘ₘ W) - ((∫ θ, f θ ∂W : ℝ) : EReal)) =
        (d : EReal) - f₁ :=
    le_antisymm (iSup₂_le h_upper) (h_val ▸ le_iSup₂_of_le _ hEf le_rfl)
  refine ⟨P₀, hP₀ν, hP₀1, h_inf.symm, hEf, h_val.trans h_sup.symm, ?_, h_last⟩
  rw [h_sup, ← h_inf, hd]

end Grunwald2024Safe
