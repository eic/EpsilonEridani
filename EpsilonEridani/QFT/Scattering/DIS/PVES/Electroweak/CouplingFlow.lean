/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.OneLoopCoupling
public import EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak.Mixing
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The one-loop flow of the electroweak couplings and the running mixing angle

The weak mixing angle is not a constant: in a mass-independent renormalisation scheme such as
`MS-bar` it is a function of the renormalisation scale `μ`, obtained from the running of the two
electroweak gauge couplings. This module develops that running at one loop.

The couplings are taken in the normalisation `a = g² / (16 π²) = α / (4 π)` of
`EpsilonEridani.QFT.Factorization.Evolution.oneLoopA4LogScale`, and a point of coupling space is
the pair `a = (a₁, a₂)` with `a₁ = g'² / (16 π²)` the hypercharge coupling, in the
normalisation `Q = T³ + Y/2` of `EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak.Mixing`
(no grand-unified factor `5/3`), and
`a₂ = g² / (16 π²)` the `SU(2)` coupling. The evolution variable is `t = log (μ² / μ₀²)`. At one
loop the two gauge couplings do not mix (Yukawa and scalar couplings enter their running only at
two loops), and each obeys the one-loop equation `daᵢ/dt = -bᵢ aᵢ²` of
`IsOneLoopRGSolution`, with `bᵢ = (11/3) C₂(Gᵢ) - (2/3) Σ T(Weyl fermions) - (1/3) Σ T(complex
scalars)`; for the abelian factor `C₂ = 0` and `T` is the square of the charge `Y/2`. The
coefficients `b₁`, `b₂` are parameters throughout; in the Standard Model with
three generations and one Higgs doublet they are `b₁ = -41/6` and `b₂ = 19/6`, but nothing here
depends on those values. The one-loop coefficients are the same in every mass-independent
scheme; an on-shell definition such as `1 - M_W² / M_Z²` does not run at all and is not
described by this flow.

## Main definitions

* `couplingBeta b₁ b₂`: the flow field `(a₁, a₂) ↦ (-b₁ a₁², -b₂ a₂²)` on coupling space.
* `IsCouplingFlowSolution b₁ b₂ s f`: `f` is an integral curve of `couplingBeta b₁ b₂` on `s`.
* `couplingFlow b₁ b₂ a t`: the solution through `a` at `t = 0`, componentwise
  `oneLoopA4LogScale`.
* `sin2ThetaW a = a₁ / (a₁ + a₂)` and `emA4 a = a₁ a₂ / (a₁ + a₂)`: `sin² θ_W` and the
  electromagnetic coupling `e² / (16 π²)` of a coupling vector
  (`sin2ThetaW_eq_sin_sq_weakMixingAngle`, `emA4_eq_mul_sin_weakMixingAngle_sq_div` relate them
  to `weakMixingAngle`).
* `runningSin2ThetaW b₁ b₂ s₀ e₀ t = (s₀ + b₂ e₀ t) / (1 + (b₁ + b₂) e₀ t)`: the running
  mixing angle in terms of its value `s₀` and the electromagnetic coupling `e₀` at `t = 0`.

## Main statements

* `isCouplingFlowSolution_iff_isOneLoopRGSolution`: the flow decouples into two one-loop
  equations.
* `isCouplingFlowSolution_couplingFlow`, `IsCouplingFlowSolution.eqOn_couplingFlow`: existence
  of the flow wherever neither coupling meets its Landau log-scale, and uniqueness of solutions on
  any preconnected set, with the solution determined by its value at any one point.
* `couplingFlow_couplingFlow_sub`: the flow property under a change of reference scale.
* `contDiffAt_couplingFlow`, `contDiffAt_runningSin2ThetaW`: smooth dependence of the couplings
  and of the angle at one scale on their values at another.
* `IsCouplingFlowSolution.hasDerivWithinAt_sin2ThetaW`: the flow equation of the mixing angle,
  `d sin² θ_W / dt = a_em (b₂ cos² θ_W - b₁ sin² θ_W)`.
* `IsCouplingFlowSolution.isOneLoopRGSolution_emA4`: the electromagnetic coupling obeys the
  one-loop equation with coefficient `b₁ + b₂`.
* `IsCouplingFlowSolution.sin2ThetaW_eqOn`, `IsCouplingFlowSolution.emA4_eqOn`: along any
  solution the angle and the electromagnetic coupling at one scale are the closed-form functions
  of their values at another.
* `IsCouplingFlowSolution.sin2ThetaW_sub_sin2ThetaW`: **stability of the running angle.** For
  two solutions with the same electromagnetic coupling at `t₀`, the difference of their mixing
  angles at `t` is exactly `a_em(t) / a_em(t₀)` times their difference at `t₀`. This is the
  precise sense in which a determination of the angle at one scale constrains it at another
  only through the running. At one loop the dependence on the initial angle is exactly affine,
  so the transported uncertainty is computed exactly rather than estimated.

## References

* H. Georgi, H. R. Quinn and S. Weinberg, *Hierarchy of interactions in unified gauge
  theories*, Phys. Rev. Lett. 33 (1974) 451.
* M. E. Machacek and M. T. Vaughn, *Two-loop renormalization group equations in a general
  quantum field theory (I)*, Nucl. Phys. B 222 (1983) 83, for the one-loop coefficients.
* Particle Data Group, *Electroweak model and constraints on new physics*.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak

open Set Real
open EpsilonEridani.QFT.Factorization.Evolution

variable {b₁ b₂ s₀ e₀ t t₀ u : ℝ} {a : ℝ × ℝ} {s : Set ℝ} {f f' : ℝ → ℝ × ℝ}

/-! ### The flow field and its solutions -/

/-- The one-loop flow field of the electroweak gauge couplings, `(a₁, a₂) ↦ (-b₁ a₁², -b₂ a₂²)`,
for the hypercharge coupling `a₁ = g'² / (16 π²)` and the `SU(2)` coupling `a₂ = g² / (16 π²)`,
in the evolution variable `t = log (μ² / μ₀²)`. At one loop the two couplings run independently;
the coefficients `b₁`, `b₂` are those of `daᵢ/dt = -bᵢ aᵢ²`, positive for an asymptotically free
factor. -/
def couplingBeta (b₁ b₂ : ℝ) (a : ℝ × ℝ) : ℝ × ℝ := (-b₁ * a.1 ^ 2, -b₂ * a.2 ^ 2)

/-- The hypercharge component of the flow field. -/
@[simp]
theorem couplingBeta_fst (b₁ b₂ : ℝ) (a : ℝ × ℝ) : (couplingBeta b₁ b₂ a).1 = -b₁ * a.1 ^ 2 :=
  (rfl)

/-- The `SU(2)` component of the flow field. -/
@[simp]
theorem couplingBeta_snd (b₁ b₂ : ℝ) (a : ℝ × ℝ) : (couplingBeta b₁ b₂ a).2 = -b₂ * a.2 ^ 2 :=
  (rfl)

/-- `f` solves the one-loop flow of the electroweak couplings on `s`: it is an integral curve on
`s` of the autonomous vector field `couplingBeta b₁ b₂`, so Mathlib's `IsIntegralCurveOn` API
applies to it. -/
def IsCouplingFlowSolution (b₁ b₂ : ℝ) (s : Set ℝ) (f : ℝ → ℝ × ℝ) : Prop :=
  IsIntegralCurveOn f (fun _ a => couplingBeta b₁ b₂ a) s

/-- Unfolding `IsCouplingFlowSolution` to Mathlib's `IsIntegralCurveOn`. -/
theorem isCouplingFlowSolution_iff :
    IsCouplingFlowSolution b₁ b₂ s f ↔ IsIntegralCurveOn f (fun _ a => couplingBeta b₁ b₂ a) s :=
  Iff.rfl

/-- A solution of the one-loop flow on `s` is a solution on any subset of `s`. -/
theorem IsCouplingFlowSolution.mono {s' : Set ℝ} (hf : IsCouplingFlowSolution b₁ b₂ s f)
    (h : s' ⊆ s) : IsCouplingFlowSolution b₁ b₂ s' f :=
  IsIntegralCurveOn.mono hf h

/-- **The one-loop flow decouples.** A curve in coupling space solves the electroweak flow
exactly when its hypercharge component solves the one-loop equation with coefficient `b₁` and
its `SU(2)` component the one with coefficient `b₂`. -/
theorem isCouplingFlowSolution_iff_isOneLoopRGSolution :
    IsCouplingFlowSolution b₁ b₂ s f ↔
      IsOneLoopRGSolution b₁ s (fun t => (f t).1) ∧
        IsOneLoopRGSolution b₂ s (fun t => (f t).2) := by
  simp only [isCouplingFlowSolution_iff, isOneLoopRGSolution_iff, IsIntegralCurveOn]
  constructor
  · intro h
    exact ⟨fun t ht => by
        simpa [Function.comp_def] using hasFDerivAt_fst.comp_hasDerivWithinAt t (h t ht),
      fun t ht => by
        simpa [Function.comp_def] using hasFDerivAt_snd.comp_hasDerivWithinAt t (h t ht)⟩
  · rintro ⟨h₁, h₂⟩ t ht
    exact (h₁ t ht).prodMk (h₂ t ht)

/-! ### The flow -/

/-- The one-loop flow of the electroweak couplings: the coupling vector at the log-scale `t` of
the solution taking the value `a` at `t = 0`, componentwise the one-loop coupling
`oneLoopA4LogScale`. It is a solution wherever neither component meets its Landau log-scale
(`isCouplingFlowSolution_couplingFlow`), and every solution is of this form
(`IsCouplingFlowSolution.eqOn_couplingFlow`). -/
def couplingFlow (b₁ b₂ : ℝ) (a : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (oneLoopA4LogScale b₁ a.1 t, oneLoopA4LogScale b₂ a.2 t)

/-- The hypercharge component of the flow is the one-loop coupling with coefficient `b₁`. -/
@[simp]
theorem couplingFlow_fst (b₁ b₂ : ℝ) (a : ℝ × ℝ) (t : ℝ) :
    (couplingFlow b₁ b₂ a t).1 = oneLoopA4LogScale b₁ a.1 t :=
  (rfl)

/-- The `SU(2)` component of the flow is the one-loop coupling with coefficient `b₂`. -/
@[simp]
theorem couplingFlow_snd (b₁ b₂ : ℝ) (a : ℝ × ℝ) (t : ℝ) :
    (couplingFlow b₁ b₂ a t).2 = oneLoopA4LogScale b₂ a.2 t :=
  (rfl)

/-- The flow takes its initial value at `t = 0`. -/
@[simp]
theorem couplingFlow_zero (b₁ b₂ : ℝ) (a : ℝ × ℝ) : couplingFlow b₁ b₂ a 0 = a := by
  ext <;> simp

/-- **The flow equation.** Away from the Landau log-scales of its two components, the flow
satisfies `da/dt = couplingBeta b₁ b₂ a`. -/
theorem hasDerivAt_couplingFlow (h₁ : 1 + b₁ * a.1 * t ≠ 0) (h₂ : 1 + b₂ * a.2 * t ≠ 0) :
    HasDerivAt (couplingFlow b₁ b₂ a) (couplingBeta b₁ b₂ (couplingFlow b₁ b₂ a t)) t :=
  (hasDerivAt_oneLoopA4LogScale b₁ a.1 h₁).prodMk (hasDerivAt_oneLoopA4LogScale b₂ a.2 h₂)

/-- **Existence of the flow.** The flow through `a` solves the one-loop flow of the electroweak
couplings on the set of log-scales at which neither coupling meets its Landau log-scale. -/
theorem isCouplingFlowSolution_couplingFlow (b₁ b₂ : ℝ) (a : ℝ × ℝ) :
    IsCouplingFlowSolution b₁ b₂ {t | 1 + b₁ * a.1 * t ≠ 0 ∧ 1 + b₂ * a.2 * t ≠ 0}
      (couplingFlow b₁ b₂ a) :=
  fun _ ht => (hasDerivAt_couplingFlow ht.1 ht.2).hasDerivWithinAt

/-- **Existence of the flow on an interval.** The flow through `a` solves the one-loop flow of the
electroweak couplings on the set of log-scales at which both one-loop denominators are positive.
That set is an intersection of two open half-lines containing `t = 0`, hence an interval on which
`IsCouplingFlowSolution.eqOn_couplingFlow` applies. -/
theorem isCouplingFlowSolution_couplingFlow_pos (b₁ b₂ : ℝ) (a : ℝ × ℝ) :
    IsCouplingFlowSolution b₁ b₂ {t | 0 < 1 + b₁ * a.1 * t ∧ 0 < 1 + b₂ * a.2 * t}
      (couplingFlow b₁ b₂ a) :=
  (isCouplingFlowSolution_couplingFlow b₁ b₂ a).mono fun _ ht => ⟨ht.1.ne', ht.2.ne'⟩

/-- **Uniqueness of the flow.** A solution of the one-loop flow of the electroweak couplings on a
preconnected set agrees on that set with the flow through its own value at any point `t₀` of the
set. -/
theorem IsCouplingFlowSolution.eqOn_couplingFlow (hf : IsCouplingFlowSolution b₁ b₂ s f)
    (hs : IsPreconnected s) (ht₀ : t₀ ∈ s) :
    EqOn f (fun t => couplingFlow b₁ b₂ (f t₀) (t - t₀)) s := by
  obtain ⟨h₁, h₂⟩ := isCouplingFlowSolution_iff_isOneLoopRGSolution.1 hf
  exact fun t ht => Prod.ext (h₁.eqOn_oneLoopA4LogScale hs ht₀ ht)
    (h₂.eqOn_oneLoopA4LogScale hs ht₀ ht)

/-- **The flow property.** Flowing from `a` to the log-scale `u` and then by `t - u` is the same
as flowing from `a` to `t`, provided neither coupling meets its Landau log-scale at `u`. -/
@[simp]
theorem couplingFlow_couplingFlow_sub (h₁ : 1 + b₁ * a.1 * u ≠ 0) (h₂ : 1 + b₂ * a.2 * u ≠ 0) :
    couplingFlow b₁ b₂ (couplingFlow b₁ b₂ a u) (t - u) = couplingFlow b₁ b₂ a t :=
  Prod.ext (oneLoopA4LogScale_oneLoopA4LogScale_sub h₁)
    (oneLoopA4LogScale_oneLoopA4LogScale_sub h₂)

/-- **Smooth dependence on the initial couplings.** At a fixed log-scale `t`, the coupling vector
reached by the flow is a smooth function of the initial coupling vector, near any initial value
for which neither coupling's one-loop denominator vanishes at `t`. -/
theorem contDiffAt_couplingFlow {n : WithTop ℕ∞} (h₁ : 1 + b₁ * a.1 * t ≠ 0)
    (h₂ : 1 + b₂ * a.2 * t ≠ 0) :
    ContDiffAt ℝ n (fun a => couplingFlow b₁ b₂ a t) a := by
  simp only [couplingFlow, oneLoopA4LogScale_def]
  exact (contDiffAt_fst.div (by fun_prop) h₁).prodMk (contDiffAt_snd.div (by fun_prop) h₂)

/-! ### The mixing angle and the electromagnetic coupling of a coupling vector -/

/-- The squared sine of the weak mixing angle of the coupling vector `a = (a₁, a₂)`,
`sin² θ_W = g'² / (g² + g'²) = a₁ / (a₁ + a₂)` (`sin2ThetaW_eq_sin_sq_weakMixingAngle`). It is the
scale-dependent `MS-bar` angle when `a` is the vector of running couplings. -/
def sin2ThetaW (a : ℝ × ℝ) : ℝ := a.1 / (a.1 + a.2)

theorem sin2ThetaW_def (a : ℝ × ℝ) : sin2ThetaW a = a.1 / (a.1 + a.2) :=
  (rfl)

/-- The angle of the coupling vector of gauge couplings `g`, `g'` is the squared sine of their
weak mixing angle `arctan (g'/g)`. -/
theorem sin2ThetaW_eq_sin_sq_weakMixingAngle {g : ℝ} (hg : g ≠ 0) (g' : ℝ) :
    sin2ThetaW (g' ^ 2 / (16 * π ^ 2), g ^ 2 / (16 * π ^ 2)) =
      sin (weakMixingAngle g g') ^ 2 := by
  have hgg : g ^ 2 + g' ^ 2 ≠ 0 := by positivity
  rw [sin_sq_weakMixingAngle hg, sin2ThetaW_def]
  field_simp
  ring

/-- The electromagnetic coupling `e² / (16 π²) = a₁ a₂ / (a₁ + a₂)` of the coupling vector
`a = (a₁, a₂)`, in the normalisation `α_em / (4 π)` of the gauge couplings: since
`e = g sin θ_W`, it is `a₂ sin² θ_W` (`emA4_eq_mul_sin2ThetaW`,
`emA4_eq_mul_sin_weakMixingAngle_sq_div`). -/
def emA4 (a : ℝ × ℝ) : ℝ := a.1 * a.2 / (a.1 + a.2)

theorem emA4_def (a : ℝ × ℝ) : emA4 a = a.1 * a.2 / (a.1 + a.2) :=
  (rfl)

/-- `e² = g² sin² θ_W`: the electromagnetic coupling is the `SU(2)` coupling times the squared
sine of the mixing angle. -/
theorem emA4_eq_mul_sin2ThetaW (a : ℝ × ℝ) : emA4 a = a.2 * sin2ThetaW a := by
  rw [emA4_def, sin2ThetaW_def, mul_comm a.1, mul_div_assoc]

/-- A coupling vector with nonzero electromagnetic coupling has couplings not summing to zero. -/
theorem fst_add_snd_ne_zero_of_emA4_ne_zero (h : emA4 a ≠ 0) : a.1 + a.2 ≠ 0 :=
  fun h' => h (by rw [emA4_def, h', div_zero])

/-- The electromagnetic coupling of the coupling vector of gauge couplings `g`, `g'` is
`(g sin θ_W)² / (16 π²)`, with `θ_W` their weak mixing angle. -/
theorem emA4_eq_mul_sin_weakMixingAngle_sq_div {g : ℝ} (hg : g ≠ 0) (g' : ℝ) :
    emA4 (g' ^ 2 / (16 * π ^ 2), g ^ 2 / (16 * π ^ 2)) =
      (g * sin (weakMixingAngle g g')) ^ 2 / (16 * π ^ 2) := by
  rw [emA4_eq_mul_sin2ThetaW, sin2ThetaW_eq_sin_sq_weakMixingAngle hg, mul_pow]
  ring

/-! ### The flow equations of the angle and of the electromagnetic coupling -/

/-- **The flow equation of the mixing angle.** Along a solution of the one-loop flow, at a point
where the couplings do not sum to zero,
`d sin² θ_W / dt = a_em (b₂ (1 - sin² θ_W) - b₁ sin² θ_W)`, with `a_em = emA4`. -/
theorem IsCouplingFlowSolution.hasDerivWithinAt_sin2ThetaW
    (hf : IsCouplingFlowSolution b₁ b₂ s f) (ht : t ∈ s) (hne : (f t).1 + (f t).2 ≠ 0) :
    HasDerivWithinAt (fun t => sin2ThetaW (f t))
      (emA4 (f t) * (b₂ * (1 - sin2ThetaW (f t)) - b₁ * sin2ThetaW (f t))) s t := by
  obtain ⟨h₁, h₂⟩ := isCouplingFlowSolution_iff_isOneLoopRGSolution.1 hf
  have h₁t := isOneLoopRGSolution_iff.1 h₁ t ht
  have h₂t := isOneLoopRGSolution_iff.1 h₂ t ht
  refine (h₁t.div (h₁t.add h₂t) hne).congr_deriv ?_
  simp only [Pi.add_apply, emA4_def, sin2ThetaW_def]
  field_simp
  ring

/-- **The running of the electromagnetic coupling.** Along a solution of the one-loop flow on
which the couplings never sum to zero, the electromagnetic coupling `a_em = a₁ a₂ / (a₁ + a₂)`
obeys the one-loop equation `d a_em / dt = -(b₁ + b₂) a_em²`. -/
theorem IsCouplingFlowSolution.isOneLoopRGSolution_emA4 (hf : IsCouplingFlowSolution b₁ b₂ s f)
    (hne : ∀ t ∈ s, (f t).1 + (f t).2 ≠ 0) :
    IsOneLoopRGSolution (b₁ + b₂) s (fun t => emA4 (f t)) := by
  obtain ⟨h₁, h₂⟩ := isCouplingFlowSolution_iff_isOneLoopRGSolution.1 hf
  refine isOneLoopRGSolution_iff.2 fun t ht => ?_
  have h₁t := isOneLoopRGSolution_iff.1 h₁ t ht
  have h₂t := isOneLoopRGSolution_iff.1 h₂ t ht
  have hnet := hne t ht
  refine ((h₁t.mul h₂t).div (h₁t.add h₂t) hnet).congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, emA4_def]
  field_simp
  ring

/-! ### The running mixing angle in closed form -/

/-- The one-loop running mixing angle `(s₀ + b₂ e₀ t) / (1 + (b₁ + b₂) e₀ t)` at the log-scale
`t`, in terms of the angle `s₀ = sin² θ_W` and the electromagnetic coupling `e₀ = α_em / (4 π)`
at `t = 0`: along the flow, `sin² θ_W (t)` is this function of its initial data
(`sin2ThetaW_couplingFlow`, `IsCouplingFlowSolution.sin2ThetaW_eqOn`). Where the denominator
vanishes, at the Landau log-scale of the electromagnetic coupling, the value `0` is junk. -/
def runningSin2ThetaW (b₁ b₂ s₀ e₀ t : ℝ) : ℝ := (s₀ + b₂ * e₀ * t) / (1 + (b₁ + b₂) * e₀ * t)

theorem runningSin2ThetaW_def (b₁ b₂ s₀ e₀ t : ℝ) :
    runningSin2ThetaW b₁ b₂ s₀ e₀ t = (s₀ + b₂ * e₀ * t) / (1 + (b₁ + b₂) * e₀ * t) :=
  (rfl)

/-- The running mixing angle takes its initial value at `t = 0`. -/
@[simp]
theorem runningSin2ThetaW_zero (b₁ b₂ s₀ e₀ : ℝ) : runningSin2ThetaW b₁ b₂ s₀ e₀ 0 = s₀ := by
  simp [runningSin2ThetaW_def]

/-- **The mixing angle along the flow.** If the initial couplings do not sum to zero, the mixing
angle of the flow at a log-scale `t` at which neither coupling is at its Landau log-scale is the
running mixing angle of the initial angle and electromagnetic coupling. -/
theorem sin2ThetaW_couplingFlow (h₁ : 1 + b₁ * a.1 * t ≠ 0) (h₂ : 1 + b₂ * a.2 * t ≠ 0)
    (ha : a.1 + a.2 ≠ 0) :
    sin2ThetaW (couplingFlow b₁ b₂ a t) = runningSin2ThetaW b₁ b₂ (sin2ThetaW a) (emA4 a) t := by
  obtain ⟨x, y⟩ := a
  simp only at h₁ h₂ ha
  have hr : 1 + (b₁ + b₂) * (x * y / (x + y)) * t =
      (x * (1 + b₂ * y * t) + (1 + b₁ * x * t) * y) / (x + y) := by
    field_simp
    ring
  simp only [sin2ThetaW_def, couplingFlow_fst, couplingFlow_snd, oneLoopA4LogScale_def,
    runningSin2ThetaW_def, emA4_def, hr]
  -- `field_simp` does not match `h₁`, `h₂` against its normal form of the one-loop
  -- denominators, so they are made atoms before clearing denominators.
  generalize hA : 1 + b₁ * x * t = A at h₁ ⊢
  generalize hB : 1 + b₂ * y * t = B at h₂ ⊢
  rcases eq_or_ne (x * B + A * y) 0 with h | h
  · have hl : x / A + y / B = 0 := by rw [div_add_div _ _ h₁ h₂, h, zero_div]
    simp [hl, h]
  · field_simp
    rw [← hB]
    ring

/-- **The electromagnetic coupling along the flow.** If the initial couplings do not sum to zero,
the electromagnetic coupling of the flow at a log-scale `t` at which neither coupling is at its
Landau log-scale is the one-loop coupling with coefficient `b₁ + b₂` and initial value the
initial electromagnetic coupling. -/
theorem emA4_couplingFlow (h₁ : 1 + b₁ * a.1 * t ≠ 0) (h₂ : 1 + b₂ * a.2 * t ≠ 0)
    (ha : a.1 + a.2 ≠ 0) :
    emA4 (couplingFlow b₁ b₂ a t) = oneLoopA4LogScale (b₁ + b₂) (emA4 a) t := by
  obtain ⟨x, y⟩ := a
  simp only at h₁ h₂ ha
  have hr : 1 + (b₁ + b₂) * (x * y / (x + y)) * t =
      (x * (1 + b₂ * y * t) + (1 + b₁ * x * t) * y) / (x + y) := by
    field_simp
    ring
  simp only [emA4_def, couplingFlow_fst, couplingFlow_snd, oneLoopA4LogScale_def, hr]
  -- `field_simp` does not match `h₁`, `h₂` against its normal form of the one-loop
  -- denominators, so they are made atoms before clearing denominators.
  generalize hA : 1 + b₁ * x * t = A at h₁ ⊢
  generalize hB : 1 + b₂ * y * t = B at h₂ ⊢
  rcases eq_or_ne (x * B + A * y) 0 with h | h
  · have hl : x / A + y / B = 0 := by rw [div_add_div _ _ h₁ h₂, h, zero_div]
    simp [hl, h]
  · field_simp

/-- **The mixing angle along any solution.** Along a solution of the one-loop flow on a
preconnected set, the mixing angle at any point `t` of the set is the running mixing angle, over
the interval `t - t₀`, of the angle and the electromagnetic coupling at any point `t₀` of the set
at which the couplings do not sum to zero. -/
theorem IsCouplingFlowSolution.sin2ThetaW_eqOn (hf : IsCouplingFlowSolution b₁ b₂ s f)
    (hs : IsPreconnected s) (ht₀ : t₀ ∈ s) (h₀ : (f t₀).1 + (f t₀).2 ≠ 0) :
    EqOn (fun t => sin2ThetaW (f t))
      (fun t => runningSin2ThetaW b₁ b₂ (sin2ThetaW (f t₀)) (emA4 (f t₀)) (t - t₀)) s := by
  obtain ⟨h₁, h₂⟩ := isCouplingFlowSolution_iff_isOneLoopRGSolution.1 hf
  intro t ht
  simp only
  rw [hf.eqOn_couplingFlow hs ht₀ ht]
  exact sin2ThetaW_couplingFlow (h₁.one_add_mul_sub_ne_zero hs ht₀ ht)
    (h₂.one_add_mul_sub_ne_zero hs ht₀ ht) h₀

/-- **The electromagnetic coupling along any solution.** Along a solution of the one-loop flow on
a preconnected set, the electromagnetic coupling at any point `t` of the set is the one-loop
coupling with coefficient `b₁ + b₂`, re-referenced at any point `t₀` of the set at which the
couplings do not sum to zero. -/
theorem IsCouplingFlowSolution.emA4_eqOn (hf : IsCouplingFlowSolution b₁ b₂ s f)
    (hs : IsPreconnected s) (ht₀ : t₀ ∈ s) (h₀ : (f t₀).1 + (f t₀).2 ≠ 0) :
    EqOn (fun t => emA4 (f t)) (fun t => oneLoopA4LogScale (b₁ + b₂) (emA4 (f t₀)) (t - t₀)) s := by
  obtain ⟨h₁, h₂⟩ := isCouplingFlowSolution_iff_isOneLoopRGSolution.1 hf
  intro t ht
  simp only
  rw [hf.eqOn_couplingFlow hs ht₀ ht]
  exact emA4_couplingFlow (h₁.one_add_mul_sub_ne_zero hs ht₀ ht)
    (h₂.one_add_mul_sub_ne_zero hs ht₀ ht) h₀

/-- **Smooth dependence of the running angle on its initial data.** At a fixed log-scale `t`, the
running mixing angle is a smooth function of the initial angle and electromagnetic coupling,
near any initial value for which the electromagnetic coupling does not meet its Landau
log-scale at `t`. -/
theorem contDiffAt_runningSin2ThetaW {n : WithTop ℕ∞} {p : ℝ × ℝ}
    (h : 1 + (b₁ + b₂) * p.2 * t ≠ 0) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => runningSin2ThetaW b₁ b₂ p.1 p.2 t) p := by
  simp only [runningSin2ThetaW]
  exact ContDiffAt.div (by fun_prop) (by fun_prop) h

/-! ### Stability of the running angle -/

/-- **The running angle is affine in its initial value.** For a fixed electromagnetic coupling,
the difference of the running mixing angles of two initial angles is their initial difference
times `(1 + (b₁ + b₂) e₀ t)⁻¹`, which is `a_em(t) / a_em(0)` for `e₀ ≠ 0`
(`oneLoopA4LogScale_div_self`). -/
theorem runningSin2ThetaW_sub_runningSin2ThetaW (b₁ b₂ s₀ s₀' e₀ t : ℝ) :
    runningSin2ThetaW b₁ b₂ s₀ e₀ t - runningSin2ThetaW b₁ b₂ s₀' e₀ t =
      (1 + (b₁ + b₂) * e₀ * t)⁻¹ * (s₀ - s₀') := by
  rw [runningSin2ThetaW_def, runningSin2ThetaW_def, div_sub_div_same, div_eq_inv_mul]
  ring

/-- **Stability of the running mixing angle.** Let `f` and `f'` solve the one-loop flow on a
preconnected set containing `t₀` and `t`, with the same nonzero electromagnetic coupling at
`t₀`. Then the difference of their mixing angles at `t` is
exactly their difference at `t₀` scaled by the running of the electromagnetic coupling,
`a_em(t) / a_em(t₀)`: an uncertainty on `sin² θ_W` at one scale is transported to another only
through the running. -/
theorem IsCouplingFlowSolution.sin2ThetaW_sub_sin2ThetaW (hf : IsCouplingFlowSolution b₁ b₂ s f)
    (hf' : IsCouplingFlowSolution b₁ b₂ s f') (hs : IsPreconnected s) (ht₀ : t₀ ∈ s) (ht : t ∈ s)
    (he : emA4 (f t₀) = emA4 (f' t₀)) (he₀ : emA4 (f t₀) ≠ 0) :
    sin2ThetaW (f t) - sin2ThetaW (f' t) =
      emA4 (f t) / emA4 (f t₀) * (sin2ThetaW (f t₀) - sin2ThetaW (f' t₀)) := by
  have h₀ := fst_add_snd_ne_zero_of_emA4_ne_zero he₀
  have h₀' := fst_add_snd_ne_zero_of_emA4_ne_zero (he ▸ he₀)
  have hs₁ : sin2ThetaW (f t) = _ := hf.sin2ThetaW_eqOn hs ht₀ h₀ ht
  have hs₂ : sin2ThetaW (f' t) = _ := hf'.sin2ThetaW_eqOn hs ht₀ h₀' ht
  have he₁ : emA4 (f t) = _ := hf.emA4_eqOn hs ht₀ h₀ ht
  rw [hs₁, hs₂, ← he, runningSin2ThetaW_sub_runningSin2ThetaW, he₁,
    oneLoopA4LogScale_div_self _ he₀]

end EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak
