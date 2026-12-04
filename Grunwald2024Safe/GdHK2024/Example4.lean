/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Grunwald2024Safe.GdHK2024.Defs
public import LMLExplore.Probability.Distributions.ExponentialFamily.Basic

/-!
# Example 4: GROW for one-parameter exponential families

For `n` i.i.d. observations from a one-parameter exponential family, testing `η ≤ η⁻` against
`η ≥ η⁺`, the GROW e-variable is the likelihood ratio between the two boundary parameters, as
Proposition 3 gives through the monotone likelihood ratio of the family in its sufficient
statistic.

## Main statements

* `Grunwald2024Safe.example_4`: [GdHK24, Example 4].

## References

* [GdHK24] P. Grünwald, R. de Heide and W. M. Koolen, *Safe testing*, J. R. Stat. Soc. Ser. B 86
  (2024), arXiv:1906.07801v5.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real
open scoped ENNReal

namespace Grunwald2024Safe

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {ρ : Measure 𝓧} [SigmaFinite ρ] {T : 𝓧 → ℝ}

/-- **GROW for exponential families** [GdHK24, Example 4]. Let `ρ_η = ρ.expFamily T η` be the
exponential family of a measure `ρ` and a statistic `T`, with log-partition function
`ψ = cgf T ρ`, and let `Θ` be a set of natural parameters in the interior of the natural parameter
space. For `η⁻ < η⁺` in `Θ` and `n` i.i.d. observations, the null `{η ∈ Θ : η ≤ η⁻}` and the
alternative `{η ∈ Θ : η ≥ η⁺}`, the likelihood ratio
`E*(y) = ∏ exp ((η⁺ - η⁻) T(y_i) + ψ(η⁻) - ψ(η⁺))` of `ρ_{η⁺}^n` to `ρ_{η⁻}^n` is an e-variable for
the null, and it is GROW, with value `n D(ρ_{η⁺} ‖ ρ_{η⁻})`.

The paper uses the mean-value parametrization, in which the parameter is the mean of `T`; the mean
is an increasing function of the natural parameter, so the two problems are the same. -/
theorem example_4 (hT : Measurable T) (n : ℕ) {Θ : Set ℝ}
    (hΘ : Θ ⊆ interior (integrableExpSet T ρ)) {ηm ηp : ℝ} (hηm : ηm ∈ Θ) (hηp : ηp ∈ Θ)
    (hη : ηm < ηp) :
    IsEVar (fun y : Fin n → 𝓧 ↦ ∏ i, ENNReal.ofReal (exp ((ηp - ηm) * T (y i) + cgf T ρ ηm -
        cgf T ρ ηp)))
      ((fun η ↦ Measure.pi fun _ : Fin n ↦ ρ.expFamily T η) '' {η ∈ Θ | η ≤ ηm}) ∧
    ⨅ η ∈ {η ∈ Θ | ηp ≤ η}, ∫ᵉ y, ENNReal.log (∏ i, ENNReal.ofReal (exp ((ηp - ηm) * T (y i) +
        cgf T ρ ηm - cgf T ρ ηp))) ∂(Measure.pi fun _ : Fin n ↦ ρ.expFamily T η) =
      ⨆ (E : (Fin n → 𝓧) → ℝ≥0∞) (_ : IsEVar E
          ((fun η ↦ Measure.pi fun _ : Fin n ↦ ρ.expFamily T η) '' {η ∈ Θ | η ≤ ηm})),
        ⨅ η ∈ {η ∈ Θ | ηp ≤ η},
          ∫ᵉ y, ENNReal.log (E y) ∂(Measure.pi fun _ : Fin n ↦ ρ.expFamily T η) ∧
    ⨅ η ∈ {η ∈ Θ | ηp ≤ η}, ∫ᵉ y, ENNReal.log (∏ i, ENNReal.ofReal (exp ((ηp - ηm) * T (y i) +
        cgf T ρ ηm - cgf T ρ ηp))) ∂(Measure.pi fun _ : Fin n ↦ ρ.expFamily T η) =
      (n : EReal) * (klDiv (ρ.expFamily T ηp) (ρ.expFamily T ηm) : EReal) := by
  sorry

end Grunwald2024Safe
