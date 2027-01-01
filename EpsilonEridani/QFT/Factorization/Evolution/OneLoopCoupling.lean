/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import EpsilonEridani.QFT.QCD.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.ODE.Transform
import Mathlib.Topology.Algebra.Order.Field
import EpsilonEridani.Mathematics.Analysis.ODE.Basic.Extensions
import EpsilonEridani.Mathematics.Analysis.ODE.ExistUnique.Extensions
import EpsilonEridani.Mathematics.Topology.Instances.Sign.Extensions

/-!
# The one-loop running coupling

The renormalisation-group equation for the strong coupling, truncated at one loop, is the scalar
autonomous equation

`da/dt = -β₀ a²`,

with `t = log (Q² / μ₀²)` the logarithm of the scale in units of a reference scale `μ₀`, `a` the
coupling in the normalisation `a = a₄ = α_s / (4π)` in which `β₀ = (11/3) C_A - (4/3) T_F n_f` is
`EpsilonEridani.QFT.QCD.beta0`, and the sign fixed so that `β₀ > 0` is asymptotic freedom.

`oneLoopA4LogScale β₀ a₀ t = a₀ / (1 + β₀ a₀ t)` is its solution with `a (0) = a₀`; the
`A4` records that its value is `a₄ = α_s / (4π)`, not `α_s` (unlike `QCD.oneLoopAlphaS` and
`RunningCoupling`), and the `LogScale` suffix that its argument is the log-scale `t`, not `Q²`.
This file proves that it is a solution (`hasDerivAt_oneLoopA4LogScale`), that on a
preconnected set every solution is the one of these referenced at any point of the set
(`IsOneLoopRGSolution.eqOn_oneLoopA4LogScale`), and the three qualitative facts the truncation
is used for: the coupling decreases with the scale and tends to zero
(`strictAntiOn_oneLoopA4LogScale`, `tendsto_oneLoopA4LogScale_atTop_zero`) at the
rate `a(t) = 1/(β₀ t) + O(t⁻²)` (`isBigO_oneLoopA4LogScale_sub_inv`), and it blows up at the
finite value `landauLogScale β₀ a₀ = -(β₀ a₀)⁻¹` of the evolution variable
(`tendsto_oneLoopA4LogScale_nhdsGT_landauLogScale`). These describe the solution through
`a(0) = a₀` when `0 < β₀ a₀`; for `β₀ a₀ < 0` the limits at large `t` and above the Landau
log-scale are those of the other branch of the formula. For `β₀ ≠ 0`, no nonzero solution on
a preconnected set has its own Landau log-scale in its domain, so this solution does not
continue through it (`IsOneLoopRGSolution.add_landauLogScale_notMem`); for `0 < β₀ f(t₀)` the
domain lies strictly above it (`IsOneLoopRGSolution.subset_Ioi_add_landauLogScale`). The last is
a property of the truncation, not of QCD.

`landauLogScale` is the `Λ` parameter of the one-loop coupling, expressed in the evolution
variable: it is a derived quantity, not an independent one. Re-referencing the coupling at
`t = u` shifts it by `-u`, so that it names the same point of the scale axis
(`add_landauLogScale_oneLoopA4LogScale`), and the scale
`Λ² = μ₀² exp (landauLogScale β₀ a₀)` itself does not depend on which scale is taken as the
reference (`landauScaleSq_oneLoopA4LogScale`). Eliminating `a₀` in favour of it turns the
solution into the familiar
`a(Q²) = 1 / (β₀ log (Q² / Λ²))` (`oneLoopA4LogScale_log_eq_inv`). Two one-loop couplings with
coefficients `β₀` and `β₀'` that agree at the scale `m²` have Landau scales related by
`Λ² = Λ'² (m² / Λ'²) ^ (1 - β₀' / β₀)` (`landauScaleSq_eq_mul_div_rpow`), and chaining two such
matchings through the coupling at the lower matching scale expresses the ratio of the two upper
Landau scales in the two matching scales and the lowest Landau scale
(`landauScaleSq_div_landauScaleSq_oneLoopA4LogScale`).

The Landau scale also depends on the renormalisation scheme. A change of scheme
`a' = a + c₁ a² + ⋯` leaves `β₀` unchanged, so at one loop the couplings of two schemes run with
the same `β₀` and differ in their reference values. Their Landau log-scales differ by
`(a₀⁻¹ - a₀'⁻¹) / β₀` (`landauLogScale_sub_landauLogScale`), and the two couplings are related
exactly by the redefinition `a ↦ a / (1 - C a)` with `C = a₀⁻¹ - a₀'⁻¹`
(`oneLoopA4LogScale_eq_div_one_sub_mul`). At large scales they satisfy `a' = a + c₁ a² + o(a²)`,
or equivalently `a' = a + c₁ a² + O(a³)`, exactly when the Landau log-scales differ by `c₁ / β₀`
(`isLittleO_oneLoopA4LogScale_sub_sub_iff`, `isBigO_oneLoopA4LogScale_sub_sub_iff`). For the
scales this reads `Λ'² = Λ² exp (c₁ / β₀)` (`landauScaleSq_eq_mul_exp_iff_isLittleO`).

The coupling here is `a₄` as a function of the evolution variable `t`, not `α_s` as a function of
`Q²`; it is a different object from `EpsilonEridani.QFT.QCD.oneLoopAlphaS`, which is a regularised
proxy, total in `Q²` and `Λ²` by construction and therefore not a solution of the equation above.
For the same reason `oneLoopA4LogScale β₀ a₀` is not meant as an
`Evolution.RunningCoupling`. That type is an abbreviation for `ℝ → ℝ`, so
`oneLoopA4LogScale β₀ a₀` typechecks as one, but a `RunningCoupling` means `α_s` as a
function of `Q²`. Supplying `oneLoopA4LogScale β₀ a₀` to `dglapRhsLogScale` or
`IsDGLAPLogScaleEquation` is wrong mathematics that the elaborator does not catch.

## References

* D. J. Gross and F. Wilczek, *Ultraviolet behavior of non-abelian gauge theories*, Phys. Rev.
  Lett. 30 (1973) 1343.
* H. D. Politzer, *Reliable perturbative results for strong interactions?*, Phys. Rev. Lett. 30
  (1973) 1346.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 3.
* W. Celmaster and R. J. Gonsalves, *Renormalization-prescription dependence of the
  quantum-chromodynamic coupling constant*, Phys. Rev. D 20 (1979) 1420, for the relation between
  the `Λ` parameters of two schemes.
-/

public section

noncomputable section

open Asymptotics Filter Set Topology

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

variable {β₀ a₀ t u μ₀sq μ₁sq Q2 : ℝ} {s : Set ℝ} {f : ℝ → ℝ}

/-! ### The solution and its Landau log-scale -/

/-- The one-loop running coupling `a₀ / (1 + β₀ a₀ t)`: the solution of `da/dt = -β₀ a²` taking
the value `a₀` at `t = 0`, where `t = log (Q² / μ₀²)` and the coupling is normalised as
`a₄ = α_s / (4π)` (the `A4` of the name), not as `α_s`. It is a solution on `{t | 1 + β₀ a₀ t ≠ 0}`
(`isOneLoopRGSolution_oneLoopA4LogScale`); at the Landau log-scale the division is by zero
and the value `0` is junk (`oneLoopA4LogScale_landauLogScale`, cf.
`inv_oneLoopA4LogScale`). -/
def oneLoopA4LogScale (β₀ a₀ t : ℝ) : ℝ := a₀ / (1 + β₀ * a₀ * t)

theorem oneLoopA4LogScale_def (β₀ a₀ t : ℝ) :
    oneLoopA4LogScale β₀ a₀ t = a₀ / (1 + β₀ * a₀ * t) :=
  (rfl)

/-- The one-loop coupling takes the reference value `a₀` at `t = 0`: the initial condition of the
solution. -/
@[simp]
theorem oneLoopA4LogScale_zero (β₀ a₀ : ℝ) : oneLoopA4LogScale β₀ a₀ 0 = a₀ := by
  rw [oneLoopA4LogScale_def]
  norm_num

/-- The one-loop coupling with zero reference value is identically zero. -/
@[simp]
theorem oneLoopA4LogScale_zero_reference (β₀ t : ℝ) : oneLoopA4LogScale β₀ 0 t = 0 := by
  rw [oneLoopA4LogScale_def, zero_div]

/-- The reciprocal of the one-loop coupling is affine in the evolution variable with slope `β₀`.
For `β₀ ≠ 0`, at the Landau log-scale both sides are `0`. -/
theorem inv_oneLoopA4LogScale (β₀ : ℝ) (ha : a₀ ≠ 0) (t : ℝ) :
    (oneLoopA4LogScale β₀ a₀ t)⁻¹ = a₀⁻¹ + β₀ * t := by
  rw [oneLoopA4LogScale_def, inv_div]
  field_simp

/-- The one-loop coupling relative to its reference value is the reciprocal of the denominator
`1 + β₀ a₀ t`. For `β₀ ≠ 0`, at the Landau log-scale both sides are `0`. -/
theorem oneLoopA4LogScale_div_eq_inv (β₀ : ℝ) (ha : a₀ ≠ 0) (t : ℝ) :
    oneLoopA4LogScale β₀ a₀ t / a₀ = (1 + β₀ * a₀ * t)⁻¹ := by
  rw [oneLoopA4LogScale_def]
  field_simp

/-- **Smooth dependence on the reference value.** At a fixed log-scale `t`, the one-loop coupling
is a smooth function of its reference value `a₀`, near any `a₀` whose denominator
`1 + β₀ a₀ t` does not vanish. -/
theorem contDiffAt_oneLoopA4LogScale {n : WithTop ℕ∞} (h : 1 + β₀ * a₀ * t ≠ 0) :
    ContDiffAt ℝ n (fun a => oneLoopA4LogScale β₀ a t) a₀ := by
  simp only [oneLoopA4LogScale_def]
  exact contDiffAt_id.div (by fun_prop) h

/-- The Landau log-scale of the one-loop coupling: for `β₀ a₀ ≠ 0`, the value `-(β₀ a₀)⁻¹` of
the evolution variable at which the denominator of `oneLoopA4LogScale β₀ a₀` vanishes
(`one_add_mul_eq_zero_iff_eq_landauLogScale`); for `β₀ a₀ = 0` the denominator never vanishes and
the value `0` is junk. This is the `Λ` parameter of the one-loop coupling in the evolution
variable, as a quantity derived from the reference value `a₀` rather than an independent
parameter; see `landauScaleSq` for the scale itself. -/
def landauLogScale (β₀ a₀ : ℝ) : ℝ := -(β₀ * a₀)⁻¹

theorem landauLogScale_def (β₀ a₀ : ℝ) : landauLogScale β₀ a₀ = -(β₀ * a₀)⁻¹ :=
  (rfl)

/-- `β₀` times the Landau log-scale is `-a₀⁻¹`: the reference log-scale `0` is displaced from the
Landau log-scale by the signed amount `1 / (β₀ a₀)`, so it lies above it exactly when
`0 < β₀ a₀`. For `a₀ = 0` both sides are `0`. -/
@[simp]
theorem mul_landauLogScale (hβ : β₀ ≠ 0) : β₀ * landauLogScale β₀ a₀ = -a₀⁻¹ := by
  rw [landauLogScale_def, mul_inv, mul_neg, mul_inv_cancel_left₀ hβ]

/-- The denominator of the one-loop coupling vanishes at the Landau log-scale. -/
@[simp]
theorem one_add_mul_landauLogScale_eq_zero (h : β₀ * a₀ ≠ 0) :
    1 + β₀ * a₀ * landauLogScale β₀ a₀ = 0 := by
  rw [landauLogScale_def, mul_neg, mul_inv_cancel₀ h]
  norm_num

/-- At the Landau log-scale the one-loop coupling divides by zero, so it takes the junk value
`0` there, although it diverges as the Landau log-scale is approached
(`tendsto_oneLoopA4LogScale_nhdsGT_landauLogScale`). -/
@[simp]
theorem oneLoopA4LogScale_landauLogScale (h : β₀ * a₀ ≠ 0) :
    oneLoopA4LogScale β₀ a₀ (landauLogScale β₀ a₀) = 0 := by
  rw [oneLoopA4LogScale_def, one_add_mul_landauLogScale_eq_zero h, div_zero]

/-- For `β₀ a₀ ≠ 0` the denominator of the one-loop coupling vanishes exactly at the Landau
log-scale. -/
theorem one_add_mul_eq_zero_iff_eq_landauLogScale (h : β₀ * a₀ ≠ 0) :
    1 + β₀ * a₀ * t = 0 ↔ t = landauLogScale β₀ a₀ := by
  refine ⟨fun ht => mul_left_cancel₀ h ?_, fun ht => ht ▸ one_add_mul_landauLogScale_eq_zero h⟩
  linarith [one_add_mul_landauLogScale_eq_zero h]

/-- For a positive `β₀ a₀` the Landau log-scale is negative: the one-loop coupling diverges at a
finite scale *below* the reference scale. -/
theorem landauLogScale_neg (h : 0 < β₀ * a₀) : landauLogScale β₀ a₀ < 0 := by
  rw [landauLogScale_def, neg_lt_zero]
  exact inv_pos.2 h

/-- For a positive `β₀ a₀` the denominator of the one-loop coupling is positive exactly above the
Landau log-scale. -/
theorem landauLogScale_lt_iff (h : 0 < β₀ * a₀) :
    landauLogScale β₀ a₀ < t ↔ 0 < 1 + β₀ * a₀ * t := by
  have key : β₀ * a₀ * landauLogScale β₀ a₀ = -1 := by
    linarith [one_add_mul_landauLogScale_eq_zero h.ne']
  constructor <;> intro ht <;> nlinarith

/-- The one-loop coupling with the reference value eliminated in favour of the Landau log-scale:
`a(t) = 1 / (β₀ (t - t_Λ))`. -/
theorem oneLoopA4LogScale_eq_inv (hβ : β₀ ≠ 0) (ha : a₀ ≠ 0) (t : ℝ) :
    oneLoopA4LogScale β₀ a₀ t = (β₀ * (t - landauLogScale β₀ a₀))⁻¹ := by
  rw [← inv_inv (oneLoopA4LogScale β₀ a₀ t), inv_oneLoopA4LogScale β₀ ha,
    landauLogScale_def]
  field_simp
  ring

/-! ### The renormalisation-group equation -/

/-- `IsOneLoopRGSolution β₀ s f` says that `f` solves the one-loop renormalisation-group equation
`da/dt = -β₀ a²` on `s`, where `t = log (Q² / μ₀²)`: it is an integral curve on `s` of the
autonomous vector field `a ↦ -β₀ a²` (`isOneLoopRGSolution_iff`), so Mathlib's
`IsIntegralCurveOn` API applies to it. On a preconnected `s`, every solution is a one-loop
coupling of `oneLoopA4LogScale`, by `isOneLoopRGSolution_oneLoopA4LogScale_Ioi` and
`IsOneLoopRGSolution.eqOn_oneLoopA4LogScale`. -/
def IsOneLoopRGSolution (β₀ : ℝ) (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  IsIntegralCurveOn f (fun _ a => -β₀ * a ^ 2) s

theorem isOneLoopRGSolution_iff :
    IsOneLoopRGSolution β₀ s f ↔ IsIntegralCurveOn f (fun _ a => -β₀ * a ^ 2) s :=
  Iff.rfl

/-- A solution of the one-loop renormalisation-group equation on a set of log scales is a solution
on every subset. -/
theorem IsOneLoopRGSolution.mono {s' : Set ℝ} (hf : IsOneLoopRGSolution β₀ s f) (h : s' ⊆ s) :
    IsOneLoopRGSolution β₀ s' f :=
  isOneLoopRGSolution_iff.2 ((isOneLoopRGSolution_iff.1 hf).mono h)

/-- The zero function solves the one-loop renormalisation-group equation; by
`IsOneLoopRGSolution.ne_zero` it is the only solution on a preconnected set that vanishes
somewhere on the set. -/
theorem isOneLoopRGSolution_zero (β₀ : ℝ) (s : Set ℝ) : IsOneLoopRGSolution β₀ s fun _ => 0 :=
  isOneLoopRGSolution_iff.2 <| (isIntegralCurve_const fun _ => by simp).isIntegralCurveOn s

/-- **The one-loop renormalisation-group equation.** Away from its Landau log-scale, the one-loop
coupling satisfies `da/dt = -β₀ a²`. -/
theorem hasDerivAt_oneLoopA4LogScale (β₀ a₀ : ℝ) (h : 1 + β₀ * a₀ * t ≠ 0) :
    HasDerivAt (oneLoopA4LogScale β₀ a₀) (-β₀ * oneLoopA4LogScale β₀ a₀ t ^ 2) t := by
  have hd : HasDerivAt (fun x : ℝ => 1 + β₀ * a₀ * x) (β₀ * a₀) t := by
    simpa using ((hasDerivAt_id t).const_mul (β₀ * a₀)).const_add 1
  refine ((hasDerivAt_const t a₀).div hd h).congr_deriv ?_
  rw [oneLoopA4LogScale_def]
  field_simp
  ring

/-- The one-loop coupling solves the one-loop renormalisation-group equation off its Landau
log-scale. -/
theorem isOneLoopRGSolution_oneLoopA4LogScale (β₀ a₀ : ℝ) :
    IsOneLoopRGSolution β₀ {t | 1 + β₀ * a₀ * t ≠ 0} (oneLoopA4LogScale β₀ a₀) :=
  isOneLoopRGSolution_iff.2 fun _ ht =>
    (hasDerivAt_oneLoopA4LogScale β₀ a₀ ht).hasDerivWithinAt

/-- The one-loop coupling solves the one-loop renormalisation-group equation on the whole half
line above its Landau log-scale. For `0 < β₀ a₀` this half line contains `t = 0` and is the
maximal domain of the solution through `a(0) = a₀`, by
`IsOneLoopRGSolution.subset_Ioi_add_landauLogScale`; for `β₀ a₀ < 0` it is the branch of the
formula above the Landau log-scale, which does not contain `t = 0`. -/
theorem isOneLoopRGSolution_oneLoopA4LogScale_Ioi (β₀ a₀ : ℝ) :
    IsOneLoopRGSolution β₀ (Ioi (landauLogScale β₀ a₀)) (oneLoopA4LogScale β₀ a₀) :=
  (isOneLoopRGSolution_oneLoopA4LogScale β₀ a₀).mono fun _ ht hz => by
    obtain h | h := eq_or_ne (β₀ * a₀) 0
    · simp [h] at hz
    · exact ht.ne' ((one_add_mul_eq_zero_iff_eq_landauLogScale h).1 hz)

/-- A solution of the one-loop renormalisation-group equation on a preconnected set that is nonzero
somewhere on the set is nonzero everywhere on it: a coupling obeying the one-loop equation cannot
reach zero at a finite scale. The other case is `isOneLoopRGSolution_zero`. -/
theorem IsOneLoopRGSolution.ne_zero {t₀ : ℝ} (hf : IsOneLoopRGSolution β₀ s f)
    (hs : IsPreconnected s) (ht₀ : t₀ ∈ s) (h₀ : f t₀ ≠ 0) :
    ∀ t ∈ s, f t ≠ 0 := fun t ht hz =>
  h₀ (((isOneLoopRGSolution_iff.1 hf).eqOn_const_of_eq_zero hs ht (by fun_prop)
    (by simp [hz]) ht₀).trans hz)

/-- The reciprocal of a solution of the one-loop renormalisation-group equation on a preconnected
set, nonzero at one point of the set, is affine in the evolution variable with slope `β₀`. This is
the separation of variables behind `IsOneLoopRGSolution.eqOn_oneLoopA4LogScale`. -/
theorem IsOneLoopRGSolution.inv_eqOn {t₀ : ℝ} (hf : IsOneLoopRGSolution β₀ s f)
    (hs : IsPreconnected s) (ht₀ : t₀ ∈ s) (h₀ : f t₀ ≠ 0) :
    EqOn (fun t => (f t)⁻¹) (fun t => (f t₀)⁻¹ + β₀ * (t - t₀)) s := by
  have hne := hf.ne_zero hs ht₀ h₀
  exact (isOneLoopRGSolution_iff.1 hf).comp_eqOn_add_mul (G := fun a => a⁻¹)
    (G' := fun a => -(a ^ 2)⁻¹) hs ht₀ (fun t ht => hasDerivAt_inv (hne t ht))
    fun t ht => by field_simp [hne t ht]

/-- **Uniqueness of the one-loop running coupling.** A solution of `da/dt = -β₀ a²` on a
preconnected set agrees on that set with the one-loop coupling whose reference value is its own
value at any point `t₀` of the set. Together with `isOneLoopRGSolution_oneLoopA4LogScale_Ioi` this
determines the one-loop coupling completely. -/
theorem IsOneLoopRGSolution.eqOn_oneLoopA4LogScale {t₀ : ℝ}
    (hf : IsOneLoopRGSolution β₀ s f) (hs : IsPreconnected s) (ht₀ : t₀ ∈ s) :
    EqOn f (fun t => oneLoopA4LogScale β₀ (f t₀) (t - t₀)) s := by
  intro t ht
  rcases eq_or_ne (f t₀) 0 with h₀ | h₀
  · simp only [h₀, oneLoopA4LogScale_zero_reference]
    by_contra h
    exact hf.ne_zero hs ht h t₀ ht₀ h₀
  · exact inv_injective
      ((hf.inv_eqOn hs ht₀ h₀ ht).trans (inv_oneLoopA4LogScale β₀ h₀ _).symm)

/-- Along a solution of the one-loop renormalisation-group equation on a preconnected set, the
denominator `1 + β₀ f(t₀) (t - t₀)` of the solution re-referenced at a point `t₀` of the set does
not vanish anywhere on the set: the set contains no Landau log-scale of the solution, so the
formula of `IsOneLoopRGSolution.eqOn_oneLoopA4LogScale` never takes its junk value there. -/
theorem IsOneLoopRGSolution.one_add_mul_sub_ne_zero {t₀ t : ℝ} (hf : IsOneLoopRGSolution β₀ s f)
    (hs : IsPreconnected s) (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    1 + β₀ * f t₀ * (t - t₀) ≠ 0 := by
  rcases eq_or_ne (f t₀) 0 with h₀ | h₀
  · simp [h₀]
  · have hne := hf.ne_zero hs ht₀ h₀ t ht
    have h : (f t)⁻¹ = (f t₀)⁻¹ + β₀ * (t - t₀) := hf.inv_eqOn hs ht₀ h₀ ht
    have key : f t₀ * (f t)⁻¹ = 1 + β₀ * f t₀ * (t - t₀) := by
      rw [h]
      field_simp
    exact key ▸ mul_ne_zero h₀ (inv_ne_zero hne)

/-- A solution of the one-loop renormalisation-group equation on a preconnected set, nonzero at a
point `t₀` of the set, has the same sign everywhere on the set: the ratio `f t / f t₀` is
positive. This is what makes a real power of the ratio of the coupling at two scales
well defined. -/
theorem IsOneLoopRGSolution.div_pos {t₀ t : ℝ} (hf : IsOneLoopRGSolution β₀ s f)
    (hs : IsPreconnected s) (ht₀ : t₀ ∈ s) (ht : t ∈ s) (h₀ : f t₀ ≠ 0) :
    0 < f t / f t₀ :=
  hs.div_pos_of_continuousOn (isOneLoopRGSolution_iff.1 hf).continuousOn (hf.ne_zero hs ht₀ h₀)
    ht ht₀

/-- **The one-loop coupling ratio.** A solution of the one-loop renormalisation-group equation on
a preconnected set, nonzero at a point `t₀` of the set, satisfies
`f t / f t₀ = (1 + β₀ f(t₀) (t - t₀))⁻¹` at every point `t` of the set. -/
theorem IsOneLoopRGSolution.div_eq_inv {t₀ t : ℝ} (hf : IsOneLoopRGSolution β₀ s f)
    (hs : IsPreconnected s) (ht₀ : t₀ ∈ s) (ht : t ∈ s) (h₀ : f t₀ ≠ 0) :
    f t / f t₀ = (1 + β₀ * f t₀ * (t - t₀))⁻¹ := by
  rw [hf.eqOn_oneLoopA4LogScale hs ht₀ ht, oneLoopA4LogScale_div_eq_inv β₀ h₀]

/-- **The one-loop solution does not extend past its Landau log-scale.** For `β₀ ≠ 0`, a
solution of `da/dt = -β₀ a²` on a preconnected set, nonzero at a point `t₀` of the set, does
not have the Landau log-scale of its value at `t₀` in that set: a solution's domain stops short
of its own Landau log-scale, so the divergence of
`tendsto_oneLoopA4LogScale_nhdsGT_landauLogScale` cannot be removed by continuing the
solution differently. -/
theorem IsOneLoopRGSolution.add_landauLogScale_notMem {t₀ : ℝ} (hf : IsOneLoopRGSolution β₀ s f)
    (hs : IsPreconnected s) (hβ : β₀ ≠ 0) (ht₀ : t₀ ∈ s) (h₀ : f t₀ ≠ 0) :
    t₀ + landauLogScale β₀ (f t₀) ∉ s := fun hmem =>
  hf.one_add_mul_sub_ne_zero hs ht₀ hmem (by
    rw [add_sub_cancel_left]
    exact one_add_mul_landauLogScale_eq_zero (mul_ne_zero hβ h₀))

/-- **The one-loop solution does not extend below its Landau log-scale.** A solution of
`da/dt = -β₀ a²` on a preconnected set, with `β₀ f(t₀) > 0` at a point `t₀` of the set (for
instance `β₀ > 0` and `f(t₀) > 0`), lives strictly above the Landau log-scale of its value at
`t₀`. -/
theorem IsOneLoopRGSolution.subset_Ioi_add_landauLogScale {t₀ : ℝ}
    (hf : IsOneLoopRGSolution β₀ s f) (hs : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (h : 0 < β₀ * f t₀) :
    s ⊆ Ioi (t₀ + landauLogScale β₀ (f t₀)) := by
  intro x hx
  by_contra hle
  have hlt : t₀ + landauLogScale β₀ (f t₀) < t₀ := by
    linarith [landauLogScale_neg h]
  exact hf.add_landauLogScale_notMem hs (left_ne_zero_of_mul h.ne') ht₀
    (right_ne_zero_of_mul h.ne')
    (hs.ordConnected.out hx ht₀ ⟨not_lt.1 hle, hlt.le⟩)

/-! ### Asymptotic freedom -/

/-- Above its Landau log-scale, a one-loop coupling with `β₀ > 0` and nonzero reference value is
positive, since there it equals `(β₀ (t - t_Λ))⁻¹`. For a positive reference value this is the
solution through `a(0) = a₀`; for a negative one it is the branch of the formula above the Landau
log-scale, which does not contain `t = 0`. -/
theorem oneLoopA4LogScale_pos (hβ : 0 < β₀) (ha : a₀ ≠ 0) (ht : landauLogScale β₀ a₀ < t) :
    0 < oneLoopA4LogScale β₀ a₀ t := by
  rw [oneLoopA4LogScale_eq_inv hβ.ne' ha]
  exact inv_pos.2 (mul_pos hβ (sub_pos.2 ht))

/-- **The one-loop coupling decreases with the scale.** For `β₀ > 0` and a nonzero reference
value, the coupling `(β₀ (t - t_Λ))⁻¹` is strictly decreasing in `t = log (Q² / μ₀²)` above its
Landau log-scale. For a positive reference value this is the solution through `a(0) = a₀`; for a
negative one it is the branch of the formula above the Landau log-scale, which does not contain
`t = 0`. -/
theorem strictAntiOn_oneLoopA4LogScale (hβ : 0 < β₀) (ha : a₀ ≠ 0) :
    StrictAntiOn (oneLoopA4LogScale β₀ a₀) (Ioi (landauLogScale β₀ a₀)) := by
  intro x hx y _ hxy
  rw [oneLoopA4LogScale_eq_inv hβ.ne' ha, oneLoopA4LogScale_eq_inv hβ.ne' ha]
  exact inv_strictAnti₀ (mul_pos hβ (sub_pos.2 hx))
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) hβ)

/-- The exact remainder of the leading asymptotics `1 / (β₀ t)` of the one-loop coupling. -/
theorem oneLoopA4LogScale_sub_inv (hβ : β₀ ≠ 0) (ht : t ≠ 0) (h : 1 + β₀ * a₀ * t ≠ 0) :
    oneLoopA4LogScale β₀ a₀ t - (β₀ * t)⁻¹ = -(β₀ * t * (1 + β₀ * a₀ * t))⁻¹ := by
  -- `field_simp` commutes the two factors in the denominator, so it needs `h` in that form.
  have h' : 1 + a₀ * β₀ * t ≠ 0 := by rwa [mul_comm a₀ β₀]
  rw [oneLoopA4LogScale_def]
  field_simp
  ring

/-- **The rate of asymptotic freedom.** For `β₀ a₀ ≠ 0` the one-loop coupling is
`1 / (β₀ t) + O(t⁻²)`: the leading behaviour is independent of the reference value, which enters
first at second order. This is a statement about the solution through `a(0) = a₀` only for
`0 < β₀ a₀`, whose domain `Ioi (landauLogScale β₀ a₀)` contains `0`
(`isOneLoopRGSolution_oneLoopA4LogScale_Ioi`). For `β₀ a₀ < 0` the Landau log-scale is
positive and the large-`t` estimate concerns the branch of the formula above it, which does not
contain `t = 0`. -/
theorem isBigO_oneLoopA4LogScale_sub_inv (h : β₀ * a₀ ≠ 0) :
    (fun t => oneLoopA4LogScale β₀ a₀ t - (β₀ * t)⁻¹) =O[atTop] fun t : ℝ => (t ^ 2)⁻¹ := by
  have hβ : 0 < |β₀| := abs_pos.2 (left_ne_zero_of_mul h)
  have hc : 0 < |β₀ * a₀| := abs_pos.2 h
  rw [isBigO_iff]
  refine ⟨2 * (|β₀| * |β₀ * a₀|)⁻¹, ?_⟩
  filter_upwards [eventually_gt_atTop (2 / |β₀ * a₀|), eventually_gt_atTop 0] with t ht ht0
  -- For large `t` the denominator `1 + β₀ a₀ t` is at least half its leading term.
  have hct : 2 < |β₀ * a₀| * t := by rwa [div_lt_iff₀' hc] at ht
  have hD : |β₀ * a₀| * t / 2 ≤ |1 + β₀ * a₀ * t| := by
    rcases abs_cases (β₀ * a₀) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (1 + β₀ * a₀ * t) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> nlinarith
  have hpos : 0 < |β₀| * |β₀ * a₀| * t ^ 2 / 2 := by positivity
  have hD0 : 1 + β₀ * a₀ * t ≠ 0 := abs_pos.1 (by linarith)
  rw [oneLoopA4LogScale_sub_inv (left_ne_zero_of_mul h) ht0.ne' hD0]
  simp only [norm_neg, norm_inv, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos ht0]
  calc (|β₀| * t * |1 + β₀ * a₀ * t|)⁻¹ ≤ (|β₀| * |β₀ * a₀| * t ^ 2 / 2)⁻¹ := by
        refine inv_anti₀ hpos ?_
        calc |β₀| * |β₀ * a₀| * t ^ 2 / 2 = |β₀| * t * (|β₀ * a₀| * t / 2) := by ring
          _ ≤ |β₀| * t * |1 + β₀ * a₀ * t| := by gcongr
    _ = 2 * (|β₀| * |β₀ * a₀|)⁻¹ * (t ^ 2)⁻¹ := by field_simp

/-- **Asymptotic freedom at one loop.** For `β₀ ≠ 0`, the one-loop coupling tends to zero as the
scale grows; for `a₀ ≠ 0` this is the leading term of `isBigO_oneLoopA4LogScale_sub_inv`,
and for `a₀ = 0` the coupling vanishes identically. It is asymptotic freedom of the solution
through `a(0) = a₀` only for `0 < β₀ a₀`, whose domain `Ioi (landauLogScale β₀ a₀)` contains `0`
(`isOneLoopRGSolution_oneLoopA4LogScale_Ioi`). For `β₀ a₀ < 0`, for instance a theory with
`β₀ < 0 < a₀` that is not asymptotically free, the solution through `a₀` reaches its Landau
log-scale at a positive `t` and does not exist at large scales; the limit is then that of the
branch of the formula above the Landau log-scale. -/
theorem tendsto_oneLoopA4LogScale_atTop_zero (hβ : β₀ ≠ 0) :
    Tendsto (oneLoopA4LogScale β₀ a₀) atTop (𝓝 0) := by
  rcases eq_or_ne a₀ 0 with rfl | ha
  · exact tendsto_const_nhds.congr fun t => (oneLoopA4LogScale_zero_reference β₀ t).symm
  have hrem := (isBigO_oneLoopA4LogScale_sub_inv (mul_ne_zero hβ ha)).trans_tendsto
    (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero))
  have hlead : Tendsto (fun t : ℝ => (β₀ * t)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.const_mul β₀⁻¹).congr fun t => (mul_inv β₀ t).symm
  simpa using hrem.add hlead

/-- **A one-loop solution on a half line tends to zero.** For `β₀ ≠ 0`, every solution of the
one-loop renormalisation-group equation at all log-scales above `t₀` tends to zero as the scale
grows. For `β₀ > 0` this is asymptotic freedom. For `β₀ < 0` a positive coupling reaches its Landau
pole at a finite scale, so the hypothesis of a solution at all log-scales above `t₀` excludes it. -/
theorem IsOneLoopRGSolution.tendsto_atTop_zero {t₀ : ℝ} (hf : IsOneLoopRGSolution β₀ (Ici t₀) f)
    (hβ : β₀ ≠ 0) : Tendsto f atTop (𝓝 0) := by
  refine ((tendsto_oneLoopA4LogScale_atTop_zero (a₀ := f t₀) hβ).comp
    (tendsto_atTop_add_const_right _ (-t₀) tendsto_id)).congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  simpa [sub_eq_add_neg] using
    (hf.eqOn_oneLoopA4LogScale isPreconnected_Ici self_mem_Ici (mem_Ici.2 ht)).symm

/-- For a nonzero reference value, the one-loop coupling is eventually nonzero at large scales: for
`β₀ ≠ 0` it vanishes only at the Landau log-scale, where it takes the junk value `0`, and for
`β₀ = 0` it is the constant `a₀`. -/
theorem eventually_oneLoopA4LogScale_ne_zero (ha : a₀ ≠ 0) :
    ∀ᶠ t in atTop, oneLoopA4LogScale β₀ a₀ t ≠ 0 := by
  rcases eq_or_ne β₀ 0 with rfl | hβ
  · simp [oneLoopA4LogScale_def, ha]
  filter_upwards [eventually_ne_atTop (landauLogScale β₀ a₀)] with t ht
  rw [oneLoopA4LogScale_def]
  exact div_ne_zero ha (mt (one_add_mul_eq_zero_iff_eq_landauLogScale (mul_ne_zero hβ ha)).1 ht)

/-- **The Landau pole of the one-loop coupling.** For `β₀ > 0` and a nonzero reference value the
one-loop coupling diverges to `+∞` as the Landau log-scale is approached from above. For a positive
reference value this is the Landau pole of the solution through `a(0) = a₀`, whose domain
`Ioi (landauLogScale β₀ a₀)` contains `0`. For a negative one the Landau log-scale is positive and
the solution through `a₀` lives below it, where it diverges to `-∞`; the limit here is then that of
the branch of the formula above the Landau log-scale, which does not contain `t = 0`. -/
theorem tendsto_oneLoopA4LogScale_nhdsGT_landauLogScale (hβ : 0 < β₀) (ha : a₀ ≠ 0) :
    Tendsto (oneLoopA4LogScale β₀ a₀) (𝓝[>] landauLogScale β₀ a₀) atTop := by
  have hmap : Tendsto (fun x => β₀ * (x - landauLogScale β₀ a₀))
      (𝓝[>] landauLogScale β₀ a₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous fun x : ℝ => β₀ * (x - landauLogScale β₀ a₀) :=
        continuous_const.mul (continuous_id.sub continuous_const)
      simpa using (hc.tendsto (landauLogScale β₀ a₀)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_pos hβ (sub_pos.2 hx)
  exact Tendsto.congr (fun x => (oneLoopA4LogScale_eq_inv hβ.ne' ha x).symm)
    (tendsto_inv_nhdsGT_zero.comp hmap)

/-! ### Changing the reference scale -/

/-- The denominator of the one-loop flow after re-referencing is the ratio of the original
one-loop denominators at the destination and new reference scales. -/
theorem one_add_mul_oneLoopA4LogScale_sub (h : 1 + β₀ * a₀ * u ≠ 0) :
    1 + β₀ * oneLoopA4LogScale β₀ a₀ u * (t - u) =
      (1 + β₀ * a₀ * t) / (1 + β₀ * a₀ * u) := by
  rw [oneLoopA4LogScale_def]
  field_simp
  ring

/-- **Changing the reference scale.** Re-referencing the one-loop coupling at `t = u`, with the
value it takes there, gives the same function of the evolution variable. -/
@[simp]
theorem oneLoopA4LogScale_oneLoopA4LogScale_sub (h : 1 + β₀ * a₀ * u ≠ 0) :
    oneLoopA4LogScale β₀ (oneLoopA4LogScale β₀ a₀ u) (t - u)
      = oneLoopA4LogScale β₀ a₀ t := by
  rw [oneLoopA4LogScale_def, one_add_mul_oneLoopA4LogScale_sub h, oneLoopA4LogScale_def β₀ a₀ u,
    oneLoopA4LogScale_def β₀ a₀ t]
  rcases eq_or_ne (1 + β₀ * a₀ * t) 0 with ht | ht
  · simp [ht]
  · rw [div_div_div_cancel_right₀ h]

/-- **Re-referencing shifts the Landau log-scale.** Re-referencing the one-loop coupling at
`t = u` shifts its Landau log-scale by `-u`, so `u + t_Λ(a(u))` and `t_Λ(a₀)` are the same point
of the scale axis: the coupling diverges at the same scale in both parametrisations. -/
@[simp]
theorem add_landauLogScale_oneLoopA4LogScale (hβ : β₀ ≠ 0) (ha : a₀ ≠ 0) (u : ℝ) :
    u + landauLogScale β₀ (oneLoopA4LogScale β₀ a₀ u) = landauLogScale β₀ a₀ := by
  simp only [landauLogScale_def, mul_inv, inv_oneLoopA4LogScale β₀ ha]
  field_simp
  ring

/-! ### The scale form -/

/-- The Landau scale `Λ² = μ₀² exp (t_Λ)` of the one-loop coupling with reference value `a₀` at
the reference scale `μ₀²`: for `β₀, a₀ > 0`, the scale at which the one-loop coupling diverges
(`tendsto_oneLoopA4LogScale_nhdsGT_landauLogScale`). For `β₀ a₀ = 0` the coupling does not
diverge and the value `μ₀²` is junk. -/
def landauScaleSq (β₀ a₀ μ₀sq : ℝ) : ℝ := μ₀sq * Real.exp (landauLogScale β₀ a₀)

theorem landauScaleSq_def (β₀ a₀ μ₀sq : ℝ) :
    landauScaleSq β₀ a₀ μ₀sq = μ₀sq * Real.exp (landauLogScale β₀ a₀) :=
  (rfl)

/-- The Landau scale of a positive reference scale is positive. -/
theorem landauScaleSq_pos (β₀ a₀ : ℝ) (hμ : 0 < μ₀sq) : 0 < landauScaleSq β₀ a₀ μ₀sq := by
  rw [landauScaleSq_def]
  positivity

/-- **The Landau scale sits at the Landau log-scale.** In the evolution variable of the reference
scale `μ₀²`, the scale `Λ²` sits at `landauLogScale β₀ a₀`. -/
@[simp]
theorem log_landauScaleSq_div (β₀ a₀ : ℝ) (hμ : 0 < μ₀sq) :
    Real.log (landauScaleSq β₀ a₀ μ₀sq / μ₀sq) = landauLogScale β₀ a₀ := by
  rw [landauScaleSq_def, mul_div_cancel_left₀ _ hμ.ne', Real.log_exp]

/-- **The one-loop coupling in terms of its Landau scale.** Eliminating the reference value in
favour of `Λ²` turns the solution into `a(Q²) = 1 / (β₀ log (Q² / Λ²))`. -/
theorem oneLoopA4LogScale_log_eq_inv (hβ : β₀ ≠ 0) (ha : a₀ ≠ 0) (hμ : 0 < μ₀sq)
    (hQ : 0 < Q2) :
    oneLoopA4LogScale β₀ a₀ (Real.log (Q2 / μ₀sq))
      = (β₀ * Real.log (Q2 / landauScaleSq β₀ a₀ μ₀sq))⁻¹ := by
  have hΛ : 0 < landauScaleSq β₀ a₀ μ₀sq := landauScaleSq_pos β₀ a₀ hμ
  have hlog : Real.log (Q2 / landauScaleSq β₀ a₀ μ₀sq)
      = Real.log (Q2 / μ₀sq) - landauLogScale β₀ a₀ := by
    rw [← log_landauScaleSq_div β₀ a₀ hμ, Real.log_div hQ.ne' hΛ.ne',
      Real.log_div hQ.ne' hμ.ne', Real.log_div hΛ.ne' hμ.ne']
    ring
  rw [oneLoopA4LogScale_eq_inv hβ ha, hlog]

/-- **The Landau scale does not depend on the reference scale.** Re-referencing the one-loop
coupling at the scale `μ₁²`, with the value it takes there, leaves `Λ²` unchanged. -/
@[simp]
theorem landauScaleSq_oneLoopA4LogScale (hβ : β₀ ≠ 0) (ha : a₀ ≠ 0) (hμ₀ : 0 < μ₀sq)
    (hμ₁ : 0 < μ₁sq) :
    landauScaleSq β₀ (oneLoopA4LogScale β₀ a₀ (Real.log (μ₁sq / μ₀sq))) μ₁sq
      = landauScaleSq β₀ a₀ μ₀sq := by
  have hshift := add_landauLogScale_oneLoopA4LogScale hβ ha (Real.log (μ₁sq / μ₀sq))
  have hL : landauLogScale β₀ (oneLoopA4LogScale β₀ a₀ (Real.log (μ₁sq / μ₀sq)))
      = landauLogScale β₀ a₀ - Real.log (μ₁sq / μ₀sq) := by linarith
  rw [landauScaleSq_def, landauScaleSq_def, hL, Real.exp_sub,
    Real.exp_log (div_pos hμ₁ hμ₀)]
  field_simp

/-- **The `Λ` parameters on the two sides of a threshold.** Two one-loop couplings with nonzero
coefficients `β₀` and `β₀'` that take the same value `a` at the matching scale `m²` — the
leading-order matching condition at a threshold — have Landau scales related by
`Λ² = Λ'² (m² / Λ'²) ^ (1 - β₀' / β₀)`. In the physical case `a ≠ 0` and `0 < m²`, where both
Landau scales are genuine and positive, this is the statement
`β₀ log (m² / Λ²) = β₀' log (m² / Λ'²)` that both sides equal `1 / a`. The identity needs neither
hypothesis and extends algebraically to the degenerate cases: for `m² = 0` both sides are `0`,
and for `a = 0` it relates the junk values `Λ² = Λ'² = m²` of `landauScaleSq`. -/
theorem landauScaleSq_eq_mul_div_rpow {β₀ β₀' a msq : ℝ} (hβ : β₀ ≠ 0) (hβ' : β₀' ≠ 0) :
    landauScaleSq β₀ a msq =
      landauScaleSq β₀' a msq * (msq / landauScaleSq β₀' a msq) ^ (1 - β₀' / β₀) := by
  have hL : landauLogScale β₀ a = landauLogScale β₀' a * (β₀' / β₀) := by
    have h₁ := mul_landauLogScale (a₀ := a) hβ
    have h₂ := mul_landauLogScale (a₀ := a) hβ'
    field_simp
    linarith
  rcases eq_or_ne msq 0 with rfl | hm
  · simp [landauScaleSq_def]
  have hpow : (msq / landauScaleSq β₀' a msq) ^ (1 - β₀' / β₀) =
      Real.exp (-landauLogScale β₀' a * (1 - β₀' / β₀)) := by
    rw [Real.exp_mul, Real.exp_neg, landauScaleSq_def, div_mul_cancel_left₀ hm]
  rw [hpow, landauScaleSq_def, landauScaleSq_def, mul_assoc, ← Real.exp_add, hL]
  congr 2
  ring

/-- **Two thresholds chained through common reference data.** Take one-loop couplings with
coefficients `β₀`, `β₀'` and `β₀''`. The first two take the same value `a` at the lower matching
scale `m_c²`; the one with `β₀'` is run to the upper matching scale `m_b²` and matched there to
the one with `β₀''`. Then the Landau scales `Λ'²` (referenced at `m_c²`) and `Λ''²` (referenced
at `m_b²`) satisfy
`Λ'² / Λ''² = (m_b² / m_c²) ^ (β₀' / β₀'' - 1) (m_c² / Λ²) ^ (β₀ / β₀'' - β₀ / β₀')`,
a closed form in the two matching scales and the Landau scale `Λ²` of the lowest coupling,
referenced at `m_c²`. Only `β₀ ≠ 0` is needed: for `β₀' = 0` or `β₀'' = 0` the identity also
holds for the junk values of `landauScaleSq`. -/
theorem landauScaleSq_div_landauScaleSq_oneLoopA4LogScale {β₀ β₀' β₀'' a mcsq mbsq : ℝ}
    (hβ : β₀ ≠ 0) (ha : a ≠ 0) (hmc : 0 < mcsq) (hmb : 0 < mbsq) :
    landauScaleSq β₀' a mcsq /
        landauScaleSq β₀'' (oneLoopA4LogScale β₀' a (Real.log (mbsq / mcsq))) mbsq =
      (mbsq / mcsq) ^ (β₀' / β₀'' - 1) *
        (mcsq / landauScaleSq β₀ a mcsq) ^ (β₀ / β₀'' - β₀ / β₀') := by
  set u := Real.log (mbsq / mcsq)
  have hu : mbsq / mcsq = Real.exp u := (Real.exp_log (div_pos hmb hmc)).symm
  have hΛ : mcsq / landauScaleSq β₀ a mcsq = Real.exp (β₀⁻¹ * a⁻¹) := by
    rw [landauScaleSq_def, div_mul_cancel_left₀ hmc.ne', ← Real.exp_neg, landauLogScale_def,
      neg_neg, mul_inv]
  have hΛ' : landauScaleSq β₀' a mcsq / landauScaleSq β₀'' (oneLoopA4LogScale β₀' a u) mbsq =
      Real.exp (-(β₀'⁻¹ * a⁻¹) - u + β₀''⁻¹ * (a⁻¹ + β₀' * u)) := by
    rw [landauScaleSq_def, landauScaleSq_def, mul_div_mul_comm, ← inv_div, hu, ← Real.exp_neg,
      ← Real.exp_sub, ← Real.exp_add]
    congr 1
    simp only [landauLogScale_def, mul_inv, inv_oneLoopA4LogScale _ ha]
    ring
  rw [hΛ', hu, hΛ, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-! ### The scheme dependence of the Landau scale

Two renormalisation schemes give two couplings `a` and `a'` of the same theory. A change of scheme
leaves `β₀` unchanged, so at one loop both run with the same `β₀`, and they differ only in their
reference values `a₀` and `a₀'` at the common reference scale. The Landau log-scales then differ by
`(a₀⁻¹ - a₀'⁻¹) / β₀`. At large scales `a' = a + c₁ a² + o(a²)` holds exactly when that difference
is `c₁ / β₀`, which gives `Λ'² = Λ² exp (c₁ / β₀)`. -/

section SchemeChange

variable {a₀' c₁ : ℝ}

/-- **The Landau log-scale depends on the scheme only through the reference value.** Two one-loop
couplings with the same `β₀` and reference values `a₀` and `a₀'` at the same reference scale have
Landau log-scales differing by `(a₀⁻¹ - a₀'⁻¹) / β₀`. The identity also holds for the junk values
of `landauLogScale` when `β₀`, `a₀` or `a₀'` vanishes. -/
theorem landauLogScale_sub_landauLogScale (β₀ a₀ a₀' : ℝ) :
    landauLogScale β₀ a₀' - landauLogScale β₀ a₀ = (a₀⁻¹ - a₀'⁻¹) / β₀ := by
  simp only [landauLogScale_def, mul_inv]
  ring

/-- **One-loop couplings with the same `β₀` differ by an exact change of scheme.** For a nonzero
reference value `a₀'`, the one-loop coupling through `a₀'` is the image of the one through `a₀`
under the redefinition `a ↦ a / (1 - C a) = a + C a² + C² a³ + ⋯` of the coupling, with
`C = a₀⁻¹ - a₀'⁻¹`. This holds at every `t` where the coupling through `a₀` is nonzero, that is,
for `β₀ ≠ 0` and `a₀ ≠ 0` everywhere except its Landau log-scale, and for `β₀ = 0` and `a₀ ≠ 0`
everywhere. -/
theorem oneLoopA4LogScale_eq_div_one_sub_mul (ha' : a₀' ≠ 0)
    (hne : oneLoopA4LogScale β₀ a₀ t ≠ 0) :
    oneLoopA4LogScale β₀ a₀' t =
      oneLoopA4LogScale β₀ a₀ t / (1 - (a₀⁻¹ - a₀'⁻¹) * oneLoopA4LogScale β₀ a₀ t) := by
  have ha : a₀ ≠ 0 := by
    rintro rfl
    exact hne (oneLoopA4LogScale_zero_reference β₀ t)
  -- The reciprocals satisfy `1 / a' = 1 / a - C`.
  have hrec : (oneLoopA4LogScale β₀ a₀' t)⁻¹ = (oneLoopA4LogScale β₀ a₀ t)⁻¹ - (a₀⁻¹ - a₀'⁻¹) := by
    rw [inv_oneLoopA4LogScale β₀ ha', inv_oneLoopA4LogScale β₀ ha]
    ring
  rw [← inv_inv (oneLoopA4LogScale β₀ a₀' t), hrec, ← inv_div]
  -- It remains to see `1 / a - C = (1 - C a) / a`, which is `(1 / a - C) a = 1 - C a`.
  congr 1
  rw [eq_div_iff hne, sub_mul, inv_mul_cancel₀ hne]

/-- **The Landau log-scales of two schemes differ by `c₁ / β₀`** exactly when the reciprocals of
the reference values differ by `c₁`, by `landauLogScale_sub_landauLogScale`. -/
theorem landauLogScale_eq_add_div_iff (hβ : β₀ ≠ 0) :
    landauLogScale β₀ a₀' = landauLogScale β₀ a₀ + c₁ / β₀ ↔ a₀⁻¹ - a₀'⁻¹ = c₁ := by
  rw [← sub_eq_iff_eq_add', landauLogScale_sub_landauLogScale, div_left_inj₀ hβ]

/-- For `β₀ ≠ 0` and any `C`, the denominator `1 - C a(t)` of the scheme change of
`oneLoopA4LogScale_eq_div_one_sub_mul` tends to `1` at large scales, since the coupling tends to
zero. -/
private theorem tendsto_one_sub_mul_oneLoopA4LogScale (a₀ : ℝ) (hβ : β₀ ≠ 0) (C : ℝ) :
    Tendsto (fun t => 1 - C * oneLoopA4LogScale β₀ a₀ t) atTop (𝓝 1) := by
  simpa using ((tendsto_oneLoopA4LogScale_atTop_zero hβ).const_mul C).const_sub 1

/-- At large scales the remainder `a' - a - c₁ a²` is `a²` times `C / (1 - C a) - c₁`, with
`C = a₀⁻¹ - a₀'⁻¹`. -/
private theorem eventually_sub_sub_eq_sq_mul (hβ : β₀ ≠ 0) (ha : a₀ ≠ 0) (ha' : a₀' ≠ 0)
    (c₁ : ℝ) :
    ∀ᶠ t in atTop, oneLoopA4LogScale β₀ a₀' t - oneLoopA4LogScale β₀ a₀ t -
        c₁ * oneLoopA4LogScale β₀ a₀ t ^ 2 =
      oneLoopA4LogScale β₀ a₀ t ^ 2 *
        ((a₀⁻¹ - a₀'⁻¹) / (1 - (a₀⁻¹ - a₀'⁻¹) * oneLoopA4LogScale β₀ a₀ t) - c₁) := by
  filter_upwards [eventually_oneLoopA4LogScale_ne_zero ha,
    (tendsto_one_sub_mul_oneLoopA4LogScale a₀ hβ (a₀⁻¹ - a₀'⁻¹)).eventually_ne one_ne_zero]
    with t h₁ h₂
  rw [oneLoopA4LogScale_eq_div_one_sub_mul ha' h₁]
  generalize a₀⁻¹ - a₀'⁻¹ = C at h₂ ⊢
  generalize oneLoopA4LogScale β₀ a₀ t = x at h₂ ⊢
  -- `field_simp` would need `h₂` in its internal form `1 - x * C`. Write `y = (1 - C x)⁻¹`
  -- instead: the two sides differ by `x ((1 - C x) y - 1)`, which vanishes.
  rw [div_eq_mul_inv, div_eq_mul_inv]
  linear_combination x * mul_inv_cancel₀ h₂

/-- **The `Λ` parameters of two schemes at one loop.** Take two one-loop couplings with the same
`β₀ ≠ 0` and nonzero reference values `a₀` and `a₀'` at the same reference scale. At large scales
they are related by `a' = a + c₁ a² + o(a²)` exactly when their Landau log-scales differ by
`c₁ / β₀`. The relation `a' = a + c₁ a² + ⋯` is a change of scheme with unit leading coefficient,
which leaves `β₀` unchanged (`betaCoeff_zero_transformBeta_of_coeff_one_eq_one`). So `Λ` depends
on the scheme, and the shift of its log-scale is fixed by the second-order coefficient `c₁` and
`β₀` alone. `landauScaleSq_eq_mul_exp_iff_isLittleO` is the same statement for the scales. -/
theorem isLittleO_oneLoopA4LogScale_sub_sub_iff (hβ : β₀ ≠ 0) (ha : a₀ ≠ 0) (ha' : a₀' ≠ 0) :
    (fun t => oneLoopA4LogScale β₀ a₀' t - oneLoopA4LogScale β₀ a₀ t -
        c₁ * oneLoopA4LogScale β₀ a₀ t ^ 2) =o[atTop]
      (fun t => oneLoopA4LogScale β₀ a₀ t ^ 2) ↔
      landauLogScale β₀ a₀' = landauLogScale β₀ a₀ + c₁ / β₀ := by
  set C := a₀⁻¹ - a₀'⁻¹ with hCdef
  -- The cofactor `C / (1 - C a) - c₁` of `a²` in the remainder tends to `C - c₁`.
  have hg : Tendsto (fun t => C / (1 - C * oneLoopA4LogScale β₀ a₀ t) - c₁) atTop
      (𝓝 (C - c₁)) := by
    simpa using (tendsto_const_nhds.div (tendsto_one_sub_mul_oneLoopA4LogScale a₀ hβ C)
      one_ne_zero).sub_const c₁
  rw [isLittleO_congr (eventually_sub_sub_eq_sq_mul hβ ha ha' c₁) EventuallyEq.rfl,
    landauLogScale_eq_add_div_iff hβ, ← hCdef,
    isLittleO_iff_tendsto fun t h => by simp [h]]
  rw [tendsto_congr' (f₂ := fun t => C / (1 - C * oneLoopA4LogScale β₀ a₀ t) - c₁) <| by
    filter_upwards [eventually_oneLoopA4LogScale_ne_zero ha] with t ht
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 ht)]
  exact ⟨fun h => sub_eq_zero.1 (tendsto_nhds_unique hg h),
    fun hC => by rwa [sub_eq_zero.2 hC] at hg⟩

/-- **The `Λ` parameters of two schemes, with the third-order remainder.** For two one-loop
couplings with the same `β₀ ≠ 0` and nonzero reference values, the scheme relation holds with an
`O(a³)` remainder, `a' = a + c₁ a² + O(a³)`, exactly when the Landau log-scales differ by `c₁ / β₀`.
With `isLittleO_oneLoopA4LogScale_sub_sub_iff`, the `o(a²)` and `O(a³)` forms of the relation are
equivalent for one-loop couplings. -/
theorem isBigO_oneLoopA4LogScale_sub_sub_iff (hβ : β₀ ≠ 0) (ha : a₀ ≠ 0) (ha' : a₀' ≠ 0) :
    (fun t => oneLoopA4LogScale β₀ a₀' t - oneLoopA4LogScale β₀ a₀ t -
        c₁ * oneLoopA4LogScale β₀ a₀ t ^ 2) =O[atTop]
      (fun t => oneLoopA4LogScale β₀ a₀ t ^ 3) ↔
      landauLogScale β₀ a₀' = landauLogScale β₀ a₀ + c₁ / β₀ := by
  have hlim : Tendsto (oneLoopA4LogScale β₀ a₀) atTop (𝓝 0) :=
    tendsto_oneLoopA4LogScale_atTop_zero hβ
  refine ⟨fun h => (isLittleO_oneLoopA4LogScale_sub_sub_iff hβ ha ha').1
    (h.trans_isLittleO ?_), fun h => ?_⟩
  · -- `a³ = o(a²)`, because the coupling tends to zero.
    exact (isLittleO_pow_pow (by norm_num : 2 < 3)).comp_tendsto hlim
  · have hC : a₀⁻¹ - a₀'⁻¹ = c₁ := (landauLogScale_eq_add_div_iff hβ).1 h
    -- The remainder is `a³` times `c₁² / (1 - c₁ a)`, which tends to `c₁²`.
    have h1 := tendsto_one_sub_mul_oneLoopA4LogScale a₀ hβ c₁
    have hk : Tendsto (fun t => c₁ ^ 2 / (1 - c₁ * oneLoopA4LogScale β₀ a₀ t)) atTop
        (𝓝 (c₁ ^ 2)) := by
      simpa [div_eq_mul_inv] using (h1.inv₀ one_ne_zero).const_mul (c₁ ^ 2)
    refine ((isBigO_refl (fun t => oneLoopA4LogScale β₀ a₀ t ^ 3) atTop).mul
      (hk.isBigO_one ℝ)).congr' ?_ (Eventually.of_forall fun _ => mul_one _)
    filter_upwards [eventually_sub_sub_eq_sq_mul hβ ha ha' c₁,
      h1.eventually_ne one_ne_zero] with t ht h₂
    rw [ht, hC]
    generalize oneLoopA4LogScale β₀ a₀ t = x at h₂ ⊢
    -- With `y = (1 - c₁ x)⁻¹` the two sides differ by `-x² c₁ ((1 - c₁ x) y - 1)`, which vanishes.
    rw [div_eq_mul_inv, div_eq_mul_inv]
    linear_combination -(x ^ 2 * c₁) * mul_inv_cancel₀ h₂

/-- **The explicit relation between the `Λ` parameters of two schemes.** For two one-loop
couplings with the same `β₀ ≠ 0` and nonzero reference values at the same reference scale
`μ₀² ≠ 0`, the Landau scales satisfy `Λ'² = Λ² exp (c₁ / β₀)` exactly when the couplings are
related at large scales by the change of scheme `a' = a + c₁ a² + o(a²)`. -/
theorem landauScaleSq_eq_mul_exp_iff_isLittleO (hβ : β₀ ≠ 0) (ha : a₀ ≠ 0) (ha' : a₀' ≠ 0)
    (hμ : μ₀sq ≠ 0) :
    landauScaleSq β₀ a₀' μ₀sq = landauScaleSq β₀ a₀ μ₀sq * Real.exp (c₁ / β₀) ↔
      (fun t => oneLoopA4LogScale β₀ a₀' t - oneLoopA4LogScale β₀ a₀ t -
          c₁ * oneLoopA4LogScale β₀ a₀ t ^ 2) =o[atTop]
        (fun t => oneLoopA4LogScale β₀ a₀ t ^ 2) := by
  rw [isLittleO_oneLoopA4LogScale_sub_sub_iff hβ ha ha', landauScaleSq_def, landauScaleSq_def,
    mul_assoc, ← Real.exp_add, mul_right_inj' hμ, Real.exp_eq_exp]

end SchemeChange

/-! ### The QCD coupling -/

section QCD

open EpsilonEridani.QFT.QCD

/-- **The one-loop coupling of an `SU(N_c)` gauge theory decreases with the scale**, in the
asymptotically free flavour window `2 n_f < 11 N_c`; for `N_c = 3` this is `n_f < 16.5`, so every
physical flavour number. For a positive (physical) reference value `a₀` this is the solution
through `a(0) = a₀`; see `strictAntiOn_oneLoopA4LogScale` for the meaning when `a₀ < 0`. -/
theorem strictAntiOn_oneLoopA4LogScale_beta0_suN {nC nF : ℝ} (h : 2 * nF < 11 * nC)
    (ha : a₀ ≠ 0) :
    StrictAntiOn (oneLoopA4LogScale (beta0 (suNColorFactors nC nF)) a₀)
      (Ioi (landauLogScale (beta0 (suNColorFactors nC nF)) a₀)) :=
  strictAntiOn_oneLoopA4LogScale (isAsymptoticallyFree_suNColorFactors nC nF h) ha

/-- **Asymptotic freedom of an `SU(N_c)` gauge theory at one loop**, in the flavour window
`2 n_f < 11 N_c`. For a positive (physical) reference value `a₀` this is the large-scale limit of
the solution through `a(0) = a₀`; see `tendsto_oneLoopA4LogScale_atTop_zero` for the meaning
of the limit when `a₀ < 0`. -/
theorem tendsto_oneLoopA4LogScale_beta0_suN_atTop_zero {nC nF : ℝ} (h : 2 * nF < 11 * nC) :
    Tendsto (oneLoopA4LogScale (beta0 (suNColorFactors nC nF)) a₀) atTop (𝓝 0) :=
  tendsto_oneLoopA4LogScale_atTop_zero (isAsymptoticallyFree_suNColorFactors nC nF h).ne'

end QCD

end Evolution
end Factorization
end QFT
end EpsilonEridani
