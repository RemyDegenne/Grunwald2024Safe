/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Monotone.Monovary
public import Statlib.ForMathlib.MeasureTheory.Integral.EReal.EIntegral

/-!
# Monotone likelihood ratios

A family of densities `p i`, `i : ι`, with respect to a measure `μ` has a *monotone likelihood
ratio* in a statistic `t : 𝓨 → α` if, for `i < j`, the likelihood ratio `p j / p i` is a
nondecreasing function of `t`. It is written in the cross-product form
`p j y * p i y' ≤ p j y' * p i y` whenever `t y ≤ t y'`, which needs no division.

The main consequence is stochastic dominance: if `μ.withDensity (p i)` and `μ.withDensity (p j)`
are probability measures and `i ≤ j`, the expectation of a measurable function `f` that varies
monotonically with `t` (`Monovary f t`) is larger under `μ.withDensity (p j)`, for `f` with values
in `[0, ∞]` and, with the extended integral, in `[-∞, ∞]`. The statistic need not be measurable.
The proof integrates over pairs `(y, y')` the rearrangement inequality
`(f y' - f y) (p j y' p i y - p j y p i y') ≥ 0`, written without subtractions.

## Main definitions

* `ProbabilityTheory.HasMonotoneLikelihoodRatio p t`: the densities `p i` have a monotone
  likelihood ratio in `t`.

## Main statements

* `ProbabilityTheory.lintegral_withDensity_le_of_monovary`: stochastic dominance for two
  densities whose likelihood ratio is nondecreasing in `t`, and its versions for functions that
  vary oppositely to `t` and for the extended integral.
* `ProbabilityTheory.HasMonotoneLikelihoodRatio.lintegral_le`,
  `ProbabilityTheory.HasMonotoneLikelihoodRatio.eintegral_le`: under a monotone likelihood ratio,
  the expectation of a function varying monotonically with `t` is nondecreasing in the parameter.
* `ProbabilityTheory.hasMonotoneLikelihoodRatio_ofReal_exp`: the densities
  `y ↦ exp (η T(y) - c(η))` of a one-parameter exponential family have a monotone likelihood ratio
  in `T`.

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {ι ι' 𝓨 α : Type*} {m𝓨 : MeasurableSpace 𝓨} {μ : Measure 𝓨}

/-! ### Two densities -/

section TwoDensities

variable [LinearOrder α] {p q : 𝓨 → ℝ≥0∞} {t : 𝓨 → α}

/-- The rearrangement inequality `a d + b c ≤ a c + b d` for `a ≤ b` and `c ≤ d` in `ℝ≥0∞`. -/
private lemma ennreal_mul_add_mul_le_mul_add_mul {a b c d : ℝ≥0∞} (hab : a ≤ b) (hcd : c ≤ d) :
    a * d + b * c ≤ a * c + b * d := by
  obtain ⟨x, rfl⟩ := exists_add_of_le hab
  obtain ⟨z, rfl⟩ := exists_add_of_le hcd
  calc a * (c + z) + (a + x) * c = a * c + (a * c + a * z + x * c) := by ring
  _ ≤ a * c + (a * c + a * z + x * c) + x * z := le_self_add
  _ = a * c + (a + x) * (c + z) := by ring

/-- The pointwise inequality behind stochastic dominance: if the likelihood ratio `q / p` is
nondecreasing in `t` and `f` varies monotonically with `t`, then
`p y' f y' q y + p y f y q y' ≤ q y' f y' p y + q y f y p y'`. -/
private lemma mul_add_mul_le_of_monovary
    (hpq : ∀ ⦃y y'⦄, t y ≤ t y' → q y * p y' ≤ q y' * p y) {f : 𝓨 → ℝ≥0∞} (hf : Monovary f t)
    (y y' : 𝓨) :
    p y' * f y' * q y + p y * f y * q y' ≤ q y' * f y' * p y + q y * f y * p y' := by
  rcases lt_trichotomy (t y) (t y') with h | h | h
  · have := ennreal_mul_add_mul_le_mul_add_mul (hf h) (hpq h.le)
    calc p y' * f y' * q y + p y * f y * q y' = f y * (q y' * p y) + f y' * (q y * p y') := by
          ring
    _ ≤ f y * (q y * p y') + f y' * (q y' * p y) := this
    _ = q y' * f y' * p y + q y * f y * p y' := by ring
  · have h_eq : q y * p y' = q y' * p y := le_antisymm (hpq h.le) (hpq h.ge)
    refine le_of_eq ?_
    calc p y' * f y' * q y + p y * f y * q y' = f y' * (q y * p y') + f y * (q y' * p y) := by
          ring
    _ = f y' * (q y' * p y) + f y * (q y * p y') := by rw [h_eq]
    _ = q y' * f y' * p y + q y * f y * p y' := by ring
  · have := ennreal_mul_add_mul_le_mul_add_mul (hf h) (hpq h.le)
    calc p y' * f y' * q y + p y * f y * q y' = f y' * (q y * p y') + f y * (q y' * p y) := by
          ring
    _ ≤ f y' * (q y' * p y) + f y * (q y * p y') := this
    _ = q y' * f y' * p y + q y * f y * p y' := by ring

/-- **Stochastic dominance under a monotone likelihood ratio**, for two densities `p` and `q` with
respect to `μ` and any masses: if the likelihood ratio `q / p` is nondecreasing in `t`, written
`q y * p y' ≤ q y' * p y` whenever `t y ≤ t y'`, and `f` varies monotonically with `t`, then
`(∫ p f) (∫ q) ≤ (∫ q f) (∫ p)`. -/
lemma lintegral_mul_mul_lintegral_le_of_monovary (hp : Measurable p) (hq : Measurable q)
    (hpq : ∀ ⦃y y'⦄, t y ≤ t y' → q y * p y' ≤ q y' * p y) {f : 𝓨 → ℝ≥0∞}
    (hf_meas : Measurable f) (hf : Monovary f t) :
    (∫⁻ y, p y * f y ∂μ) * ∫⁻ y, q y ∂μ ≤ (∫⁻ y, q y * f y ∂μ) * ∫⁻ y, p y ∂μ := by
  -- The integral over pairs of `p y' f y' q y + p y f y q y'` is `2 (∫ p f) (∫ q)`.
  have h_double (p q : 𝓨 → ℝ≥0∞) (hp : Measurable p) (hq : Measurable q) :
      ∫⁻ y, ∫⁻ y', p y' * f y' * q y + p y * f y * q y' ∂μ ∂μ =
        2 * ((∫⁻ y, p y * f y ∂μ) * ∫⁻ y, q y ∂μ) := by
    calc ∫⁻ y, ∫⁻ y', p y' * f y' * q y + p y * f y * q y' ∂μ ∂μ
    _ = ∫⁻ y, (∫⁻ y', p y' * f y' ∂μ) * q y + p y * f y * ∫⁻ y', q y' ∂μ ∂μ := by
      refine lintegral_congr fun y ↦ ?_
      rw [lintegral_add_left (by fun_prop), lintegral_mul_const _ (by fun_prop),
        lintegral_const_mul _ hq]
    _ = (∫⁻ y', p y' * f y' ∂μ) * ∫⁻ y, q y ∂μ + (∫⁻ y, p y * f y ∂μ) * ∫⁻ y', q y' ∂μ := by
      rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ hq,
        lintegral_mul_const _ (by fun_prop)]
    _ = 2 * ((∫⁻ y, p y * f y ∂μ) * ∫⁻ y, q y ∂μ) := by ring
  have h : ∫⁻ y, ∫⁻ y', p y' * f y' * q y + p y * f y * q y' ∂μ ∂μ ≤
      ∫⁻ y, ∫⁻ y', q y' * f y' * p y + q y * f y * p y' ∂μ ∂μ :=
    lintegral_mono fun y ↦ lintegral_mono fun y' ↦ mul_add_mul_le_of_monovary hpq hf y y'
  rw [h_double p q hp hq, h_double q p hq hp] at h
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp h

variable [IsProbabilityMeasure (μ.withDensity p)] [IsProbabilityMeasure (μ.withDensity q)]

/-- **Stochastic dominance under a monotone likelihood ratio** [GdHK24, proof of Proposition 3].
Let `μ.withDensity p` and `μ.withDensity q` be probability measures whose likelihood ratio `q / p`
is nondecreasing in `t`, written `q y * p y' ≤ q y' * p y` whenever `t y ≤ t y'`. The expectation
of a measurable `f` that varies monotonically with `t` is larger under `μ.withDensity q`. -/
lemma lintegral_withDensity_le_of_monovary (hp : Measurable p) (hq : Measurable q)
    (hpq : ∀ ⦃y y'⦄, t y ≤ t y' → q y * p y' ≤ q y' * p y) {f : 𝓨 → ℝ≥0∞}
    (hf_meas : Measurable f) (hf : Monovary f t) :
    ∫⁻ y, f y ∂μ.withDensity p ≤ ∫⁻ y, f y ∂μ.withDensity q := by
  have h_one (p : 𝓨 → ℝ≥0∞) [IsProbabilityMeasure (μ.withDensity p)] : ∫⁻ y, p y ∂μ = 1 := by
    simpa [withDensity_apply _ MeasurableSet.univ] using measure_univ (μ := μ.withDensity p)
  have h := lintegral_mul_mul_lintegral_le_of_monovary (μ := μ) hp hq hpq hf_meas hf
  rwa [h_one p, h_one q, mul_one, mul_one, ← Pi.mul_def, ← Pi.mul_def,
    ← lintegral_withDensity_eq_lintegral_mul _ hp hf_meas,
    ← lintegral_withDensity_eq_lintegral_mul _ hq hf_meas] at h

/-- **Stochastic dominance under a monotone likelihood ratio**, for a function varying oppositely
to `t`: its expectation is smaller under `μ.withDensity q`. -/
lemma lintegral_withDensity_le_of_antivary (hp : Measurable p) (hq : Measurable q)
    (hpq : ∀ ⦃y y'⦄, t y ≤ t y' → q y * p y' ≤ q y' * p y) {f : 𝓨 → ℝ≥0∞}
    (hf_meas : Measurable f) (hf : Antivary f t) :
    ∫⁻ y, f y ∂μ.withDensity q ≤ ∫⁻ y, f y ∂μ.withDensity p :=
  lintegral_withDensity_le_of_monovary (t := OrderDual.toDual ∘ t) hq hp
    (fun y y' h ↦ by
      rw [mul_comm (p y), mul_comm (p y')]
      exact hpq (OrderDual.toDual_le_toDual.mp h))
    hf_meas (monovary_toDual_right.mpr hf)

/-- **Stochastic dominance under a monotone likelihood ratio**, for the extended integral of an
`EReal`-valued function that varies monotonically with `t`. -/
lemma eintegral_withDensity_le_of_monovary (hp : Measurable p) (hq : Measurable q)
    (hpq : ∀ ⦃y y'⦄, t y ≤ t y' → q y * p y' ≤ q y' * p y) {f : 𝓨 → EReal}
    (hf_meas : Measurable f) (hf : Monovary f t) :
    ∫ᵉ y, f y ∂μ.withDensity p ≤ ∫ᵉ y, f y ∂μ.withDensity q := by
  refine EReal.sub_le_sub ?_ ?_
  · refine EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_
    exact lintegral_withDensity_le_of_monovary hp hq hpq (by fun_prop)
      (hf.comp_monotone_left fun _ _ h ↦ EReal.toENNReal_le_toENNReal h)
  · refine EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_
    exact lintegral_withDensity_le_of_antivary hp hq hpq (by fun_prop)
      (hf.comp_antitone_left (f' := fun x : EReal ↦ (-x).toENNReal)
        fun _ _ h ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr h))

end TwoDensities

/-! ### Families with a monotone likelihood ratio -/

/-- A family of densities `p i`, `i : ι`, has a *monotone likelihood ratio* in the statistic `t`
if, for `i < j`, the likelihood ratio `p j / p i` is a nondecreasing function of `t`. It is written
without divisions: `p j y * p i y' ≤ p j y' * p i y` whenever `t y ≤ t y'`. This is the hypothesis
of Proposition 3 of [GdHK24]. -/
def HasMonotoneLikelihoodRatio [Preorder ι] [Preorder α] (p : ι → 𝓨 → ℝ≥0∞) (t : 𝓨 → α) :
    Prop :=
  ∀ ⦃i j⦄, i < j → ∀ ⦃y y'⦄, t y ≤ t y' → p j y * p i y' ≤ p j y' * p i y

namespace HasMonotoneLikelihoodRatio

variable {p : ι → 𝓨 → ℝ≥0∞} {t : 𝓨 → α} {i j : ι}

/-- The cross-product inequality of a monotone likelihood ratio, for `i ≤ j`. -/
lemma mul_le_mul [PartialOrder ι] [Preorder α] (h : HasMonotoneLikelihoodRatio p t)
    (hij : i ≤ j) {y y' : 𝓨} (hyy' : t y ≤ t y') : p j y * p i y' ≤ p j y' * p i y := by
  rcases hij.lt_or_eq with hij | rfl
  · exact h hij hyy'
  · rw [mul_comm]

/-- A monotone likelihood ratio is preserved by a strictly monotone reparametrization, for
instance the restriction to a subset of the parameters. -/
lemma comp [Preorder ι] [Preorder ι'] [Preorder α] (h : HasMonotoneLikelihoodRatio p t)
    {g : ι' → ι} (hg : StrictMono g) : HasMonotoneLikelihoodRatio (p ∘ g) t :=
  fun _ _ hij _ _ hyy' ↦ h (hg hij) hyy'

/-- Under a monotone likelihood ratio, the likelihood ratio `p j / p i`, `i ≤ j`, varies
monotonically with `t` where `p i` is positive and finite. -/
lemma monovary_div [PartialOrder ι] [LinearOrder α] (h : HasMonotoneLikelihoodRatio p t)
    (hij : i ≤ j) (hp_zero : ∀ y, p i y ≠ 0) (hp_top : ∀ y, p i y ≠ ∞) :
    Monovary (fun y ↦ p j y / p i y) t := fun y y' hyy' ↦ by
  have h_le := h.mul_le_mul hij hyy'.le
  calc p j y / p i y = p j y * p i y' * ((p i y)⁻¹ * (p i y')⁻¹) := by
        rw [div_eq_mul_inv, mul_comm (p i y)⁻¹, ← mul_assoc, mul_assoc (p j y),
          ENNReal.mul_inv_cancel (hp_zero y') (hp_top y'), mul_one]
  _ ≤ p j y' * p i y * ((p i y)⁻¹ * (p i y')⁻¹) := by gcongr
  _ = p j y' / p i y' := by
        rw [div_eq_mul_inv, ← mul_assoc, mul_assoc (p j y'),
          ENNReal.mul_inv_cancel (hp_zero y) (hp_top y), mul_one]

variable [PartialOrder ι] [LinearOrder α]
  [IsProbabilityMeasure (μ.withDensity (p i))] [IsProbabilityMeasure (μ.withDensity (p j))]

/-- **Stochastic dominance under a monotone likelihood ratio** [GdHK24, proof of Proposition 3].
If the densities `p i` have a monotone likelihood ratio in `t` and `i ≤ j`, the expectation of a
measurable `f` that varies monotonically with `t` is larger under `μ.withDensity (p j)` than
under `μ.withDensity (p i)`. -/
lemma lintegral_le (h : HasMonotoneLikelihoodRatio p t) (hpi : Measurable (p i))
    (hpj : Measurable (p j)) (hij : i ≤ j) {f : 𝓨 → ℝ≥0∞} (hf_meas : Measurable f)
    (hf : Monovary f t) :
    ∫⁻ y, f y ∂μ.withDensity (p i) ≤ ∫⁻ y, f y ∂μ.withDensity (p j) :=
  lintegral_withDensity_le_of_monovary hpi hpj (fun _ _ ↦ h.mul_le_mul hij) hf_meas hf

/-- **Stochastic dominance under a monotone likelihood ratio**, for a function varying oppositely
to `t`: its expectation is nonincreasing in the parameter. -/
lemma lintegral_le_of_antivary (h : HasMonotoneLikelihoodRatio p t) (hpi : Measurable (p i))
    (hpj : Measurable (p j)) (hij : i ≤ j) {f : 𝓨 → ℝ≥0∞} (hf_meas : Measurable f)
    (hf : Antivary f t) :
    ∫⁻ y, f y ∂μ.withDensity (p j) ≤ ∫⁻ y, f y ∂μ.withDensity (p i) :=
  lintegral_withDensity_le_of_antivary hpi hpj (fun _ _ ↦ h.mul_le_mul hij) hf_meas hf

/-- **Stochastic dominance under a monotone likelihood ratio** [GdHK24, proof of Proposition 3],
for the extended integral of an `EReal`-valued function that varies monotonically with `t`. -/
lemma eintegral_le (h : HasMonotoneLikelihoodRatio p t) (hpi : Measurable (p i))
    (hpj : Measurable (p j)) (hij : i ≤ j) {f : 𝓨 → EReal} (hf_meas : Measurable f)
    (hf : Monovary f t) :
    ∫ᵉ y, f y ∂μ.withDensity (p i) ≤ ∫ᵉ y, f y ∂μ.withDensity (p j) :=
  eintegral_withDensity_le_of_monovary hpi hpj (fun _ _ ↦ h.mul_le_mul hij) hf_meas hf

end HasMonotoneLikelihoodRatio

/-- The densities `y ↦ exp (η T(y) - c(η))` of a one-parameter exponential family in its natural
parametrization, with any normalization `c`, have a monotone likelihood ratio in the statistic
`T`. -/
lemma hasMonotoneLikelihoodRatio_ofReal_exp (T : 𝓨 → ℝ) (c : ℝ → ℝ) :
    HasMonotoneLikelihoodRatio (fun η y ↦ ENNReal.ofReal (Real.exp (η * T y - c η))) T := by
  intro η η' hη y y' hy
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  nlinarith [mul_nonneg (sub_nonneg.mpr hη.le) (sub_nonneg.mpr hy)]

end ProbabilityTheory
