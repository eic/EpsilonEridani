/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Analysis.Fourier.AddCircle
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.HasLaw

/-!
# The Fourier monomials of random angles

The Fourier monomial `AddCircle.fourier n` composed with a random angle on the circle: having
modulus `1` (`norm_fourier_eval`), it is integrable against any finite measure when composed with
an almost everywhere measurable angle (`integrable_fourier_comp`,
`integrable_fourier_mul_conj_fourier`). For two independent angles the expectation of the pair
harmonic `e^{i m X} conj (e^{i n Y})` factorises into the Fourier moments of their laws
(`integral_fourier_mul_conj_fourier`).

The docstrings below write the monomial as `e^{i n x}`: this abbreviates `AddCircle.fourier n x`,
which Mathlib defines (`AddCircle.fourier_coe_apply`) as `e^{2 π i n x / T}` for an arbitrary
period `T`, so the two readings coincide only in the physical case `T = 2π`.
-/

public section

open MeasureTheory AddCircle
open scoped ComplexConjugate

namespace EpsilonEridani

variable {T : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- For two independent angles `X` and `Y` with laws `μ` and `ν`, the expectation of the pair
harmonic `e^{i m X} conj (e^{i n Y})` is the product of the Fourier moment `∫ e^{i m x} dμ`
with the conjugate of `∫ e^{i n x} dν`. -/
theorem integral_fourier_mul_conj_fourier {μ ν : Measure (AddCircle T)} {X Y : Ω → AddCircle T}
    (hXY : ProbabilityTheory.IndepFun X Y P) (hX : ProbabilityTheory.HasLaw X μ P)
    (hY : ProbabilityTheory.HasLaw Y ν P) (m n : ℤ) :
    ∫ ω, AddCircle.fourier m (X ω) * conj (AddCircle.fourier n (Y ω)) ∂P =
      (∫ x, AddCircle.fourier m x ∂μ) * conj (∫ x, AddCircle.fourier n x ∂ν) := by
  rw [hXY.integral_fun_comp_mul_comp (f := fun x => AddCircle.fourier m x)
      (g := fun y => conj (AddCircle.fourier n y)) hX.aemeasurable hY.aemeasurable
      (AddCircle.fourier m).continuous.aestronglyMeasurable
      (Complex.continuous_conj.comp (AddCircle.fourier n).continuous).aestronglyMeasurable,
    integral_conj]
  exact congrArg₂ (fun a b => a * conj b)
    (hX.integral_comp (AddCircle.fourier m).continuous.aestronglyMeasurable)
    (hY.integral_comp (AddCircle.fourier n).continuous.aestronglyMeasurable)

variable [IsFiniteMeasure P]

/-- The harmonic `e^{i n X}` of an almost everywhere measurable angle `X` is integrable. -/
@[fun_prop]
theorem integrable_fourier_comp {X : Ω → AddCircle T} (hX : AEMeasurable X P) (n : ℤ) :
    Integrable (fun ω => AddCircle.fourier n (X ω)) P :=
  .of_bound
    ((AddCircle.fourier n).continuous.measurable.comp_aemeasurable hX).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => (norm_fourier_eval n (X ω)).le)

/-- The pair harmonic `e^{i m X} conj (e^{i n Y})` of two almost everywhere measurable angles is
integrable. -/
@[fun_prop]
theorem integrable_fourier_mul_conj_fourier {X Y : Ω → AddCircle T} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (m n : ℤ) :
    Integrable (fun ω => AddCircle.fourier m (X ω) * conj (AddCircle.fourier n (Y ω))) P :=
  .of_bound (((AddCircle.fourier m).continuous.measurable.comp_aemeasurable hX).mul
      ((Complex.continuous_conj.comp (AddCircle.fourier n).continuous).measurable.comp_aemeasurable
        hY)).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => by
      rw [norm_mul, norm_fourier_eval, Complex.norm_conj, norm_fourier_eval, one_mul])

end EpsilonEridani
