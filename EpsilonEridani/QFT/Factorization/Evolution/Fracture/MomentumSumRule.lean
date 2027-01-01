/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Fracture.Source
public import EpsilonEridani.QFT.Factorization.Evolution.Uniqueness

/-!
# The evolution of fracture functions and the momentum sum rule

The source `fractureSource` is what makes the evolution equation of the fracture functions
`M_h^i(x, ζ, Q²)` compatible with the momentum sum rule
`∑_h ∫₀^{1-x} ζ M_h^i(x, ζ) dζ = (1 - x) f_i(x)`. For an arbitrary source `S` the momentum defect,
the left side minus the right side, satisfies (`hasDerivAt_momentumDefect`)

`∂_τ Δ_i(x) = (α_s / 2π) (∑_j (P_ij ⊗ Δ_j)(x) + ∑_h ∫₀^{1-x} ζ S_h^i(x, ζ) dζ - W_i(x))`,

with `W_i(x)` the momentum of the partons emitted together with `i` (`splittingMomentum`).

* With `fractureSource c f D`, and fragmentation functions that satisfy their own momentum sum rule,
  the last two terms cancel and the defect solves the evolution equation of the parton densities. A
  defect that vanishes for almost every `x ∈ (0, 1]` at one scale then vanishes at every scale. This
  holds on an open interval of log scales with a continuous coupling, for a regular solution `M`
  (`IsFractureEvolutionRegular`) and parton densities that vanish above `1` and whose convolutions
  with `[1 / (1 - z)]₊` converge at every `0 < x < 1`, when the defect is moment-regular and the
  Mellin integrand of its convolution with `[1 / (1 - z)]₊` is jointly integrable.
* Without the source the last term remains. If at one scale the sum rule holds for all partons on
  `[x, 1)`, and the coupling and `W_i(x)` do not vanish, then for a regular solution the sum rule
  for `i` at `x` fails at every other nearby scale, when the integrals in `W_i(x)` converge.

## Main definitions

* `IsFractureEvolutionRegular c αs T S M`: the integrability and domination hypotheses on solutions,
  whose existence is a hypothesis as well.

## Main results

* `hasDerivAt_momentumDefect`: the evolution of the momentum defect, for any source.
* `momentumDefect_eq_zero_of_ae_eq_zero`, `momentumSumRuleAt_of_ae_eq_zero`: **the evolution
  preserves the momentum sum rule**; `IsLOFractureEvolutionLogScaleEquation.momentumSumRuleAt` is
  the case of a solution all integrals of which converge.
* `eventually_momentumDefect_ne_zero_of_source_eq_zero`: **without the source it does not**, if the
  coupling and `W_i(x)` do not vanish. In `…_of_nonneg` the products `P_ij f_j` are non-negative and
  one of them is positive on a set of positive measure.

## References

* L. Trentadue and G. Veneziano, *Fracture functions: an improved description of inclusive
  hard processes in QCD*, Phys. Lett. B323 (1994) 201.
* M. Grazzini, L. Trentadue and G. Veneziano, *Fracture functions from cut vertices*, Nucl. Phys.
  B519 (1998) 394.
-/

public section

namespace EpsilonEridani.QFT.Factorization.Evolution

open MeasureTheory Set Matrix QCD Particles.Parton Particles.Fragmentation
open Particles.Fragmentation.Fracture EpsilonEridani.QFT.Factorization.Convolution

variable {c : ColorFactors} {Hadron Flavor : Type} [DecidableEq Flavor] [Fintype Flavor]
  {αs : RunningCoupling} {T : Set ℝ} {S M : Fracture Hadron (Species Flavor)}
  {f : PDF.Pdf (Species Flavor)}

/-! ### The evolution of the momentum defect -/

/-- The regularity under which the momentum integrals over the hadron of a solution `M` of the
fracture evolution equation with source `S` can be differentiated in the scale and convolved with
the leading-order kernels, on the set `T` of log scales. -/
structure IsFractureEvolutionRegular (c : ColorFactors) (αs : RunningCoupling) (T : Set ℝ)
    (S M : Fracture Hadron (Species Flavor)) : Prop where
  /-- The momentum integrands of the fracture functions are integrable. -/
  integrableOn : ∀ h j, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T,
    IntegrableOn (fun ζ => ζ * M h j x ζ (Real.exp τ)) (Ioc 0 (1 - x))
  /-- The integrand of `[1 / (1 - z)]₊` in the convolution with `ζ M_h^j(·, ζ)` is integrable in
  `(ζ, z)`. In particular the integral over `z` converges at almost every `ζ`. -/
  integrable_plusOneMinus : ∀ h j, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, Integrable
    (fun p : ℝ × ℝ => (1 - p.2)⁻¹ * (mellinTestFunction
      (fun y => p.1 * M h j y p.1 (Real.exp τ)) x p.2 - p.1 * M h j x p.1 (Real.exp τ)))
    ((volume.restrict (Ioc 0 (1 - x))).prod (volume.restrict (Ioc 0 1)))
  /-- The momentum integrand of the right-hand side is dominated by an integrable function, locally
  uniformly in the scales of `T`. -/
  dominated : ∀ h i, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, ∃ ε > 0, ∃ bound : ℝ → ℝ,
    IntegrableOn bound (Ioc 0 (1 - x)) ∧ ∀ᵐ ζ ∂volume.restrict (Ioc 0 (1 - x)),
      ∀ s ∈ Metric.ball τ ε ∩ T,
        |ζ * fractureRhsLogScale (loKernelMatrix c) αs S M h i x ζ s| ≤ bound ζ

/-- **The evolution of the momentum of one hadron species.** Let `M` be a regular solution
(`IsFractureEvolutionRegular`) of the leading-order equation with source `S` on a neighbourhood `T`
of `τ`. At `0 < x < 1` the momentum `∫₀^{1-x} ζ M_h^i(x, ζ) dζ` evolves by the generator applied to
these integrals, plus the momentum supplied by the source. -/
theorem IsFractureEvolutionLogScaleEquation.hasDerivAt_integral_mul
    (hM : IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T S M)
    (hreg : IsFractureEvolutionRegular c αs T S M) (h : Hadron) (i : Species Flavor) {x τ : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hT : T ∈ nhds τ) :
    HasDerivAt (fun s => ∫ ζ in 0..1 - x, ζ * M h i x ζ (Real.exp s))
      (αs (Real.exp τ) / (2 * Real.pi) * (dglapGenerator (loKernelMatrix c)
          (fun j y => ∫ ζ in 0..1 - x, ζ * M h j y ζ (Real.exp τ)) i x +
        ∫ ζ in 0..1 - x, ζ * S h i x ζ (Real.exp τ))) τ := by
  have hτ := mem_of_mem_nhds hT
  obtain ⟨ε, hε, bound, hb, hbd⟩ := hreg.dominated h i x hx τ hτ
  have hdiff : ∀ᵐ ζ ∂volume.restrict (Ioc 0 (1 - x)), ∀ s ∈ Metric.ball τ ε ∩ interior T,
      HasDerivAt (fun s => ζ * M h i x ζ (Real.exp s))
        (ζ * fractureRhsLogScale (loKernelMatrix c) αs S M h i x ζ s) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (Measure.ae_ne volume (1 - x))] with ζ hζ hne s hs
    exact (hM.hasDerivAt h i hx.1 hζ.1 (by linarith [lt_of_le_of_ne hζ.2 hne])
      (mem_interior_iff_mem_nhds.1 hs.2)).const_mul ζ
  have hmeas : ∀ᶠ s in nhds τ, AEStronglyMeasurable (fun ζ => ζ * M h i x ζ (Real.exp s))
      (volume.restrict (Ioc 0 (1 - x))) :=
    Filter.eventually_of_mem hT fun s hs => (hreg.integrableOn h i x hx s hs).aestronglyMeasurable
  have hU : Metric.ball τ ε ∩ interior T ∈ nhds τ :=
    Filter.inter_mem (Metric.ball_mem_nhds τ hε) (interior_mem_nhds.2 hT)
  obtain ⟨hrhs, key⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hU hmeas
    (hreg.integrableOn h i x hx τ hτ) (aestronglyMeasurable_of_hasDerivAt hmeas
      (hdiff.mono fun ζ hζ => hζ τ (mem_of_mem_nhds hU)))
    (hbd.mono fun ζ hζ s hs => hζ s ⟨hs.1, interior_subset hs.2⟩) hb hdiff
  -- Both the generator and the source contribute an integrable function of `ζ`.
  have h1 (j : Species Flavor) : Integrable (fun ζ => ζ * M h j x ζ (Real.exp τ))
    (volume.restrict (Ioc 0 (1 - x))) := hreg.integrableOn h j x hx τ hτ
  have hplus (j : Species Flavor) := hreg.integrable_plusOneMinus h j x hx τ hτ
  have hg (j : Species Flavor) := integrable_of_integrable_plusOneMinus_integrand
    (φ := fun ζ => mellinTestFunction (fun y => ζ * M h j y ζ (Real.exp τ)) x)
    (by simpa only [mellinTestFunction_one _ hx.2.le] using h1 j)
    (by simpa only [mellinTestFunction_one _ hx.2.le] using hplus j)
  have hgen := (integrable_dglapGenerator_loKernelMatrix c
    (g := fun ζ j y => ζ * M h j y ζ (Real.exp τ)) (Ioo_subset_Ioc_self hx) h1
    (fun j _ _ => hg j) fun _ => hplus i).const_mul (αs (Real.exp τ) / (2 * Real.pi))
  have hadd (ζ : ℝ) : ζ * fractureRhsLogScale (loKernelMatrix c) αs S M h i x ζ τ =
      αs (Real.exp τ) / (2 * Real.pi) * dglapGenerator (loKernelMatrix c)
        (fun j y => ζ * M h j y ζ (Real.exp τ)) i x +
      αs (Real.exp τ) / (2 * Real.pi) * (ζ * S h i x ζ (Real.exp τ)) := by
    rw [fractureRhsLogScale_eq_mul_add, dglapGenerator_loKernelMatrix_const_mul]
    ring
  simp only [hadd] at hrhs key
  rw [integral_add hgen ((hrhs.sub hgen).congr (.of_forall fun ζ => add_sub_cancel_left _ _)),
    integral_const_mul, integral_const_mul, integral_dglapGenerator_loKernelMatrix c
      (Ioo_subset_Ioc_self hx) h1 (fun j _ _ => hg j) fun _ => hplus i, ← mul_add] at key
  simpa only [intervalIntegral.integral_of_le (sub_nonneg.2 hx.2.le)] using key

variable [Fintype Hadron]

/-- The terms of the momentum defect: the momentum of each hadron species, and the momentum of the
remnant. -/
private noncomputable def defectPart (M : Fracture Hadron (Species Flavor))
    (f : PDF.Pdf (Species Flavor)) (x Q2 : ℝ) (j : Species Flavor) : Option Hadron → ℝ → ℝ
  | none => fun y => (1 - y) * f j y Q2
  | some h => fun y => ∫ ζ in 0..1 - x, ζ * M h j y ζ Q2

/-- The signs of the terms of the momentum defect. -/
private def defectWeight : Option Hadron → ℝ
  | none => -1
  | some _ => 1

private theorem defectWeight_dotProduct (F : Option Hadron → ℝ) :
    (defectWeight ⬝ᵥ F) = ∑ h, F (some h) - F none := by
  simp only [dotProduct, Fintype.sum_option, defectWeight, one_mul]
  ring

omit [DecidableEq Flavor] [Fintype Flavor] in
/-- For `y ∈ [x, 1]` the momentum integral in the defect at `y` extends over `(0, 1 - x]`. -/
private theorem momentumDefect_eq_dotProduct {Q2 : ℝ}
    (hsupp : ∀ h i x ζ, (x, ζ) ∉ unitTriangle → M h i x ζ Q2 = 0) {x y : ℝ}
    (hy : y ∈ Icc x 1) (j : Species Flavor) :
    momentumDefect M f j y Q2 = defectWeight ⬝ᵥ fun r => defectPart M f x Q2 j r y := by
  rw [momentumDefect_apply, defectWeight_dotProduct]
  simp only [defectPart]
  congr 1
  refine Finset.sum_congr rfl fun h _ => intervalIntegral_eq_of_forall_mem_Ioc_eq_zero
    (sub_nonneg.2 hy.2) (by linarith [hy.1]) fun ζ hζ => ?_
  rw [hsupp h j y ζ fun h => hζ.1.not_ge (by linarith [(mem_unitTriangle.1 h).2.2]), mul_zero]

section Defect

variable {x Q2 : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) {j : Species Flavor}
    (h1 : ∀ h, IntegrableOn (fun ζ => ζ * M h j x ζ Q2) (Ioc 0 (1 - x)))
    (hplus : ∀ h, Integrable (fun p : ℝ × ℝ => (1 - p.2)⁻¹ * (mellinTestFunction
        (fun y => p.1 * M h j y p.1 Q2) x p.2 - p.1 * M h j x p.1 Q2))
      ((volume.restrict (Ioc 0 (1 - x))).prod (volume.restrict (Ioc 0 1))))
    (hfp : IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun y => f j y Q2) x z - f j x Q2)) volume 0 1)

include hx h1 hplus hfp

omit [Fintype Hadron] [DecidableEq Flavor] [Fintype Flavor] in
private theorem intervalIntegrable_plus_defectPart (r : Option Hadron) :
    IntervalIntegrable (fun z => (1 - z)⁻¹ * (mellinTestFunction (defectPart M f x Q2 j r) x z -
      defectPart M f x Q2 j r x)) volume 0 1 := by
  cases r with
  | none => exact intervalIntegrable_plusOneMinus_integrand_one_sub_mul (Ioo_subset_Ioc_self hx) hfp
  | some h =>
    simp only [defectPart, intervalIntegral.integral_of_le (sub_nonneg.2 hx.2.le)]
    exact intervalIntegrable_plusOneMinus_integrand_integral (g := fun ζ y => ζ * M h j y ζ Q2)
      (h1 h) (hplus h)

omit [DecidableEq Flavor] [Fintype Flavor] in
/-- At a fixed scale let `ζ M_h^j(x, ζ)` be integrable over `(0, 1 - x]` and the integrand of
`[1 / (1 - z)]₊` in the convolution with `ζ M_h^j(·, ζ)` be integrable in `(ζ, z)`, for every `h`,
and let `M` vanish outside the unit triangle. Then the integral of `[1 / (1 - z)]₊` in the
convolution with the momentum defect of `j` converges at every `0 < x < 1` at which it converges for
the density of `j`. -/
theorem intervalIntegrable_plusOneMinus_momentumDefect
    (hsupp : ∀ h i x ζ, (x, ζ) ∉ unitTriangle → M h i x ζ Q2 = 0) :
    IntervalIntegrable (fun z => (1 - z)⁻¹ * (mellinTestFunction
      (fun y => momentumDefect M f j y Q2) x z - momentumDefect M f j x Q2)) volume 0 1 := by
  have h := IntervalIntegrable.sum Finset.univ fun r (_ : r ∈ Finset.univ) =>
    (intervalIntegrable_plus_defectPart hx h1 hplus hfp r).const_mul (defectWeight r)
  refine h.congr fun z hz => ?_
  rw [uIoc_of_le zero_le_one] at hz
  have hmTF : mellinTestFunction (fun y => momentumDefect M f j y Q2) x z =
      defectWeight ⬝ᵥ fun r => mellinTestFunction (defectPart M f x Q2 j r) x z := by
    rcases le_or_gt x z with hxz | hzx
    · simp only [mellinTestFunction_of_le _ hxz]
      rw [momentumDefect_eq_dotProduct hsupp
        ⟨le_div_self hx.1.le hz.1 hz.2, (div_le_one hz.1).2 hxz⟩]
      simp only [dotProduct, Finset.sum_div, mul_div_assoc]
    · simp [mellinTestFunction_of_lt _ hzx, dotProduct]
  rw [hmTF, momentumDefect_eq_dotProduct hsupp (left_mem_Icc.2 hx.2.le)]
  simp only [Finset.sum_apply, dotProduct, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

end Defect

/-- The leading-order generator of the momentum defect, from those of its terms. -/
private theorem dglapGenerator_momentumDefect {x Q2 : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    {j : Species Flavor}
    (h1 : ∀ h j, IntegrableOn (fun ζ => ζ * M h j x ζ Q2) (Ioc 0 (1 - x)))
    (hplus : ∀ h j, Integrable (fun p : ℝ × ℝ => (1 - p.2)⁻¹ * (mellinTestFunction
        (fun y => p.1 * M h j y p.1 Q2) x p.2 - p.1 * M h j x p.1 Q2))
      ((volume.restrict (Ioc 0 (1 - x))).prod (volume.restrict (Ioc 0 1))))
    (hf : ∀ k, IntervalIntegrable (mellinTestFunction (fun y => f k y Q2) x) volume 0 1)
    (hfp : IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun y => f j y Q2) x z - f j x Q2)) volume 0 1)
    (hsupp : ∀ h i x ζ, (x, ζ) ∉ unitTriangle → M h i x ζ Q2 = 0) :
    dglapGenerator (loKernelMatrix c) (fun j y => momentumDefect M f j y Q2) j x =
      (∑ h, dglapGenerator (loKernelMatrix c)
        (fun j y => ∫ ζ in 0..1 - x, ζ * M h j y ζ Q2) j x) -
      dglapGenerator (loKernelMatrix c) (fun j y => (1 - y) * f j y Q2) j x := by
  have hpart (k : Species Flavor) (r : Option Hadron) :
      IntervalIntegrable (mellinTestFunction (defectPart M f x Q2 k r) x) volume 0 1 := by
    cases r with
    | none =>
      simp only [defectPart, mellinTestFunction_one_sub_mul, mellinTestFunction_const_mul]
      exact ((hf k).const_mul (1 - x)).sub
        (intervalIntegrable_mellinTestFunction_sub_mul_div hx.1 (hf k)).of_div_id
    | some h =>
      simp only [defectPart, intervalIntegral.integral_of_le (sub_nonneg.2 hx.2.le)]
      exact intervalIntegrable_mellinTestFunction_of_plusOneMinus_integrand hx.2.le fun _ =>
        intervalIntegrable_plusOneMinus_integrand_integral (g := fun ζ y => ζ * M h k y ζ Q2)
          (h1 h k) (hplus h k)
  simp only [dglapGenerator_apply]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [CoefficientFunctional.convolve_congr_of_eqOn_Icc (dependsOn_loKernelMatrix c j k) hx.1
      fun y hy => momentumDefect_eq_dotProduct hsupp hy k,
    convolve_loKernelMatrix_dotProduct c j k _ _ (Ioo_subset_Ioc_self hx) (fun r _ _ => hpart k r)
      fun r _ _ => (eq_or_ne j k).elim
        (fun h => .inr (h ▸ intervalIntegrable_plus_defectPart hx (h1 · j) (hplus · j) hfp r))
        fun h => .inl (flavorBlindMatrix_plusCoeff_eq_zero_of_ne c h),
    defectWeight_dotProduct]
  simp only [defectPart]

/-- **The evolution of the momentum defect.** On a neighbourhood `T` of `τ` let `f` solve the
leading-order evolution equation and `M` that of the fracture functions with an arbitrary source
`S`, with `IsFractureEvolutionRegular`. At `τ` and `0 < x < 1` let the test function of each parton
density other than `f_i` be integrable, and the integral of `[1 / (1 - z)]₊` in the convolution with
`f_i` converge. Then the defect evolves by the leading-order generator, plus the momentum
`∑_h ∫₀^{1-x} ζ S_h^i(x, ζ) dζ` from the source, minus the momentum `W_i(x)` of the partons emitted
together with `i`. -/
theorem hasDerivAt_momentumDefect (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hM : IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T S M)
    (hreg : IsFractureEvolutionRegular c αs T S M) {x τ : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hT : T ∈ nhds τ) {i : Species Flavor} (hfi : ∀ j ≠ i, IntervalIntegrable
      (mellinTestFunction (fun y => f j y (Real.exp τ)) x) volume 0 1)
    (hfp : IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun y => f i y (Real.exp τ)) x z - f i x (Real.exp τ))) volume 0 1) :
    HasDerivAt (fun s => momentumDefect M f i x (Real.exp s))
      (αs (Real.exp τ) / (2 * Real.pi) *
        (dglapGenerator (loKernelMatrix c) (fun j y => momentumDefect M f j y (Real.exp τ)) i x +
          ((∑ h, ∫ ζ in 0..1 - x, ζ * S h i x ζ (Real.exp τ)) -
            splittingMomentum c (fun j y => f j y (Real.exp τ)) i x))) τ := by
  have hτ := mem_of_mem_nhds hT
  have hf' := (hf.hasDerivAt i ⟨hx.1, hx.2.le⟩ hT).const_mul (1 - x)
  rw [funext fun s => momentumDefect_apply M f i x (Real.exp s)]
  refine ((HasDerivAt.fun_sum fun h (_ : h ∈ Finset.univ) =>
    hM.hasDerivAt_integral_mul hreg h i hx hT).fun_sub hf').congr_deriv ?_
  rw [dglapGenerator_momentumDefect hx (fun h j => hreg.integrableOn h j x hx τ hτ)
      (fun h j => hreg.integrable_plusOneMinus h j x hx τ hτ)
      (intervalIntegrable_mellinTestFunction_of_ne (f := fun j y => f j y (Real.exp τ)) hx.2.le hfi
        fun _ => hfp) hfp (hM.support τ hτ),
    splittingMomentum_eq_sub c i (Ioo_subset_Ioc_self hx) hfi fun _ => hfp,
    dglapGeneratorRhsLogScale_def, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

/-! ### Preservation of the momentum sum rule -/

section Source

variable {D : Frag Hadron (Species Flavor)} (hTo : IsOpen T)
    (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hreg : IsFractureEvolutionRegular c αs T (fractureSource c f D) M)
    (hfp : ∀ j, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ T, IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun y => f j y (Real.exp τ)) x z - f j x (Real.exp τ))) volume 0 1)
    (hD : ∀ τ ∈ T, Particles.Fragmentation.MomentumSumRuleAt D (Real.exp τ))

include hTo hf hreg hfp hD

/-- **The momentum defect solves the evolution equation of the parton densities.** On an open set
`T` of log scales let `f`, which vanishes above `1`, solve the leading-order evolution equation and
`M` that of the fracture functions with the source `fractureSource c f D`, with
`IsFractureEvolutionRegular`. At every scale in `T` let the fragmentation functions `D` satisfy the
momentum sum rule, and the integral of `[1 / (1 - z)]₊` in the convolution with each parton density
converge at every `0 < x < 1`. Then the source and the emitted partons cancel in its evolution. -/
theorem isDGLAPGeneratorLogScaleEquation_momentumDefect
    (hM : IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T (fractureSource c f D) M)
    (hf1 : ∀ τ ∈ T, ∀ j y, 1 < y → f j y (Real.exp τ) = 0) :
    IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T (momentumDefect M f) := by
  refine isDGLAPGeneratorLogScaleEquation_iff.2 fun i x hx τ hτ => ?_
  rw [dglapGeneratorRhsLogScale_def]
  rcases hx.2.lt_or_eq with hx1 | rfl
  · have hx' : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx1⟩
    have hφ := fun j => intervalIntegrable_mellinTestFunction_of_plusOneMinus_integrand hx.2
      fun _ => hfp j x hx' τ hτ
    have h := hasDerivAt_momentumDefect hf hM hreg hx' (hTo.mem_nhds hτ) (fun j _ => hφ j)
      (hfp i x hx' τ hτ)
    rw [sum_integral_mul_fractureSource c i hx (hf1 τ hτ) hφ (hD τ hτ), sub_self, add_zero] at h
    exact h.hasDerivWithinAt
  · rw [dglapGenerator_loKernelMatrix_eq_zero_of_forall_mem_Icc c
      (g := fun j y => momentumDefect M f j y (Real.exp τ)) one_pos fun j y hy => by
        rw [le_antisymm hy.2 hy.1, momentumDefect_one], mul_zero]
    simpa only [momentumDefect_one] using hasDerivWithinAt_const τ T (0 : ℝ)

variable (hTc : IsPreconnected T) (hα : ContinuousOn (fun τ => αs (Real.exp τ)) T)
    (hreg' : IsMomentRegular (loKernelMatrix c) αs T (momentumDefect M f))
    (hplus : ∀ j, ∀ τ ∈ T, IntegrableOn (CoefficientFunctional.plusConvolveIntegrand
      (fun z => (1 - z)⁻¹) (fun x => momentumDefect M f j x (Real.exp τ)) 2) (Ioc 0 1 ×ˢ Ioc 0 1))
    {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ T) (hτ : τ ∈ T)
    (h₀ : ∀ i, ∀ᵐ x ∂volume.restrict (Ioc 0 1), momentumDefect M f i x (Real.exp τ₀) = 0)

include hTc hα hreg' hplus hτ₀ hτ h₀

/-- **The inhomogeneous evolution keeps the momentum defect zero.** Under the hypotheses of
`isDGLAPGeneratorLogScaleEquation_momentumDefect`, let `T` be an open interval on which the coupling
is continuous, let the momentum defect be moment-regular (`IsMomentRegular`), and let the Mellin
integrand of its convolution with `[1 / (1 - z)]₊` at index two be integrable on the unit square. If
the defect vanishes at almost every `0 < x ≤ 1` at one scale, for all partons, then it vanishes at
every `0 < x < 1` and every scale in `T`. -/
theorem momentumDefect_eq_zero_of_ae_eq_zero
    (hM : IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T (fractureSource c f D) M)
    (hf1 : ∀ τ ∈ T, ∀ j y, 1 < y → f j y (Real.exp τ) = 0) (i : Species Flavor) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : momentumDefect M f i x (Real.exp τ) = 0 := by
  refine eq_zero_of_ae_eq_zero_of_intervalIntegrable_plusOneMinus
    (g := fun y => momentumDefect M f i y (Real.exp τ)) hx ?_
    (intervalIntegrable_plusOneMinus_momentumDefect hx
      (fun h => hreg.integrableOn h i x hx τ hτ)
      (fun h => hreg.integrable_plusOneMinus h i x hx τ hτ) (hfp i x hx τ hτ) (hM.support τ hτ))
  exact (isDGLAPGeneratorLogScaleEquation_momentumDefect hTo hf hreg hfp hD hM
    hf1).ae_eq_zero_of_ae_eq_zero_of_loKernelMatrix hTo hTc hα hreg' hplus hτ₀ hτ h₀ i

/-- **The inhomogeneous evolution preserves the momentum sum rule.** Under the hypotheses of
`momentumDefect_eq_zero_of_ae_eq_zero` the sum rule holds at every scale in `T`, with the
integrability of its integrands. -/
theorem momentumSumRuleAt_of_ae_eq_zero
    (hM : IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T (fractureSource c f D) M)
    (hf1 : ∀ τ ∈ T, ∀ j y, 1 < y → f j y (Real.exp τ) = 0) :
    MomentumSumRuleAt M f (Real.exp τ) :=
  momentumSumRuleAt_iff.2 fun i x hx0 hx1 =>
    ⟨fun h => (intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.2 hx1.le)).2
      (hreg.integrableOn h i x ⟨hx0, hx1⟩ τ hτ), momentumDefect_eq_zero_iff.1
        (momentumDefect_eq_zero_of_ae_eq_zero hTo hf hreg hfp hD hTc hα hreg' hplus
          hτ₀ hτ h₀ hM hf1 i ⟨hx0, hx1⟩)⟩

/-- **The leading-order evolution preserves the momentum sum rule**: the case of
`momentumSumRuleAt_of_ae_eq_zero` of a solution all integrals of which converge. -/
theorem IsLOFractureEvolutionLogScaleEquation.momentumSumRuleAt
    (hM : IsLOFractureEvolutionLogScaleEquation c αs T f D M) :
    MomentumSumRuleAt M f (Real.exp τ) :=
  momentumSumRuleAt_of_ae_eq_zero hTo hf hreg hfp hD hTc hα hreg' hplus hτ₀ hτ h₀
    hM.toIsFractureEvolutionLogScaleEquation hM.pdf_support

end Source

/-! ### Failure without the source -/

section NoSource

variable {x τ : ℝ} (hf : IsDGLAPGeneratorLogScaleEquation (loKernelMatrix c) αs T f)
    (hM : IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T 0 M)
    (hreg : IsFractureEvolutionRegular c αs T 0 M) (hx : x ∈ Ioo (0 : ℝ) 1) (hT : T ∈ nhds τ)
    {i : Species Flavor} (hfi : ∀ j ≠ i, IntervalIntegrable
      (mellinTestFunction (fun y => f j y (Real.exp τ)) x) volume 0 1)
    (hfp : IntervalIntegrable (fun z => (1 - z)⁻¹ *
      (mellinTestFunction (fun y => f i y (Real.exp τ)) x z - f i x (Real.exp τ))) volume 0 1)
    (h₀ : ∀ j, ∀ y ∈ Ico x 1, momentumDefect M f j y (Real.exp τ) = 0)

include hf hM hreg hx hT hfi hfp h₀

/-- For a regular solution (`IsFractureEvolutionRegular`) without the source, at a scale where the
sum rule holds on `[x, 1)`, the defect has the derivative `-(α_s / 2π) W_i(x)`, when the test
function of each parton density other than `f_i` at `x` is integrable and the integral of
`[1 / (1 - z)]₊` in the convolution with `f_i` converges at `x`. -/
theorem hasDerivAt_momentumDefect_of_source_eq_zero :
    HasDerivAt (fun s => momentumDefect M f i x (Real.exp s))
      (-(αs (Real.exp τ) / (2 * Real.pi) * splittingMomentum c (fun j y => f j y (Real.exp τ)) i x))
      τ := by
  have hgen := dglapGenerator_loKernelMatrix_eq_zero_of_forall_mem_Icc c
    (g := fun j y => momentumDefect M f j y (Real.exp τ)) hx.1
    (fun j y hy => hy.2.lt_or_eq.elim (fun hy1 => h₀ j y ⟨hy.1, hy1⟩)
      fun hy1 => hy1 ▸ momentumDefect_one M f j _) i
  exact (hasDerivAt_momentumDefect hf hM hreg hx hT hfi hfp).congr_deriv (by simp [hgen])

/-- **Without the source the evolution violates the momentum sum rule.** Under the hypotheses of
`hasDerivAt_momentumDefect_of_source_eq_zero`, if the coupling and the momentum `W_i(x)` of the
partons emitted together with `i` are not zero, then the sum rule for `i` at `x`, which holds at the
scale `e^τ`, fails at every other scale near it. -/
theorem eventually_momentumDefect_ne_zero_of_source_eq_zero (hα : αs (Real.exp τ) ≠ 0)
    (hW : splittingMomentum c (fun j y => f j y (Real.exp τ)) i x ≠ 0) :
    ∀ᶠ s in nhdsWithin τ {τ}ᶜ, momentumDefect M f i x (Real.exp s) ≠ 0 :=
  (hasDerivAt_momentumDefect_of_source_eq_zero hf hM hreg hx hT hfi hfp h₀).eventually_ne
    (neg_ne_zero.2 (mul_ne_zero (div_ne_zero hα (by positivity)) hW))

/-- **Without the source the evolution violates the momentum sum rule for physical densities**: the
case of `eventually_momentumDefect_ne_zero_of_source_eq_zero` in which the products `P_ij f_j` of
the unregularised kernels and the densities are non-negative almost everywhere above `x`, and one of
them is positive on a set of positive measure there. -/
theorem eventually_momentumDefect_ne_zero_of_source_eq_zero_of_nonneg (hα : αs (Real.exp τ) ≠ 0)
    {j : Species Flavor} (hP : ∀ l, ∀ᵐ y ∂volume.restrict (Ioo x 1),
      0 ≤ loSpacelikeUnregularizedKernelMatrix c i l (x / y) * f l y (Real.exp τ))
    (hj : 0 < volume {y ∈ Ioo x 1 |
      0 < loSpacelikeUnregularizedKernelMatrix c i j (x / y) * f j y (Real.exp τ)}) :
    ∀ᶠ s in nhdsWithin τ {τ}ᶜ, momentumDefect M f i x (Real.exp s) ≠ 0 :=
  eventually_momentumDefect_ne_zero_of_source_eq_zero hf hM hreg hx hT hfi hfp h₀ hα
    (splittingMomentum_pos c hx (intervalIntegrable_mellinTestFunction_of_ne
      (f := fun j y => f j y (Real.exp τ)) hx.2.le hfi fun _ => hfp) hP hj).ne'

end NoSource

end EpsilonEridani.QFT.Factorization.Evolution
