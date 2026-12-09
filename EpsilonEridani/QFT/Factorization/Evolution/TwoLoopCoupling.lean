/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import EpsilonEridani.QFT.Factorization.Evolution.OneLoopCoupling
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.ODE.ExistUnique

/-!
# The two-loop running coupling

The renormalisation-group equation for the strong coupling, truncated at two loops, is the scalar
autonomous equation

`da/dt = -β₀ a² - β₁ a³`,

with `t = log (Q² / μ₀²)` and `a = a₄ = α_s / (4π)`, in the conventions of
`EpsilonEridani.QFT.Factorization.Evolution.OneLoopCoupling`; for `SU(N_c)` the coefficients are
`EpsilonEridani.QFT.QCD.beta0` and `EpsilonEridani.QFT.QCD.beta1`. Unlike the one-loop equation it
has no closed-form solution in `t`. What it does have is a closed form for `t` as a function of
`a`: separating variables, `t` is an antiderivative of `1 / β(a)`, namely

`twoLoopLogScale β₀ β₁ a = 1 / (β₀ a) + (β₁ / β₀²) log (a / (β₀ + β₁ a))`

(`hasDerivAt_twoLoopLogScale`). For `β₁ = 0` it is `1 / (β₀ a)`, and the implicit solution below
reduces to the one-loop relation `1 / a(t) = 1 / a(t₀) + β₀ (t - t₀)`
(`IsOneLoopRGSolution.inv_eqOn`).

This file states the two-loop solution in that implicit form and derives from it what the
truncation is used for.

* Away from the zeros `a = 0` and `β₀ + β₁ a = 0` of the right-hand side, a solution on a
  preconnected set satisfies `twoLoopLogScale (a t) = twoLoopLogScale (a t₀) + (t - t₀)`
  (`IsTwoLoopRGSolution.twoLoopLogScale_eqOn`). Conversely, by the inverse function theorem, a
  continuous function satisfying this relation on an open set solves the equation
  (`isTwoLoopRGSolution_of_twoLoopLogScale_eqOn`).
* A solution that starts in the region `0 < a`, `0 < β₀ + β₁ a` stays there
  (`IsTwoLoopRGSolution.mapsTo`) and decreases with the scale
  (`IsTwoLoopRGSolution.strictAntiOn`).
* **Asymptotic freedom at two loops**: for `β₀ > 0` such a solution tends to zero as the scale
  grows (`IsTwoLoopRGSolution.tendsto_atTop_nhdsGT_zero`), with the one-loop leading behaviour
  `a(t) ~ 1 / (β₀ t)` (`IsTwoLoopRGSolution.isEquivalent_inv`). The two-loop coefficient enters
  only at the next order, which is of order `log t / t²` rather than the `t⁻²` of the one-loop
  solution; that correction is not stated here.

No sign of `β₁` is assumed. When `β₁ < 0` the right-hand side has a second zero at `-β₀ / β₁`
(the Banks–Zaks fixed point of a theory with many flavours), and the region above restricts the
coupling to lie below it. Through `beta0` and `beta1` this gives asymptotic freedom of an
`SU(N_c)` gauge theory at two loops in the flavour window `2 n_f < 11 N_c`
(`IsTwoLoopRGSolution.tendsto_beta0_beta1_suN_atTop_nhdsGT_zero`).

## References

* W. E. Caswell, *Asymptotic behavior of non-Abelian gauge theories to two-loop order*, Phys.
  Rev. Lett. 33 (1974) 244.
* T. Banks and A. Zaks, *On the phase structure of vector-like gauge theories with massless
  fermions*, Nucl. Phys. B 196 (1982) 189.
* R. K. Ellis, W. J. Stirling and B. R. Webber, *QCD and Collider Physics*, Cambridge University
  Press (1996), ch. 2.
-/

public section

noncomputable section

open Asymptotics Filter Set Topology

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

variable {β₀ β₁ a c t₀ t₁ : ℝ} {s : Set ℝ} {f : ℝ → ℝ}

/-! ### The evolution variable as a function of the coupling -/

/-- The two-loop beta function factors as `-a² (β₀ + β₁ a)`. -/
private theorem neg_mul_sq_sub_mul_cube_eq (β₀ β₁ a : ℝ) :
    -β₀ * a ^ 2 - β₁ * a ^ 3 = -(a ^ 2 * (β₀ + β₁ * a)) := by
  ring

private theorem neg_mul_sq_sub_mul_cube_ne_zero (ha : a ≠ 0) (hb : β₀ + β₁ * a ≠ 0) :
    -β₀ * a ^ 2 - β₁ * a ^ 3 ≠ 0 := by
  rw [neg_mul_sq_sub_mul_cube_eq]
  exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 ha) hb)

/-- The evolution variable as a function of the two-loop coupling,
`1 / (β₀ a) + (β₁ / β₀²) log (a / (β₀ + β₁ a))`: an antiderivative of `1 / β(a)` for the two-loop
beta function `β(a) = -β₀ a² - β₁ a³` (`hasDerivAt_twoLoopLogScale`), so that along a solution of
the two-loop equation it increases exactly as `t` does
(`IsTwoLoopRGSolution.twoLoopLogScale_eqOn`). It is meaningful for `β₀ ≠ 0`, away from `a = 0`
and `β₀ + β₁ a = 0`; there the logarithm, and for `a = 0` also the reciprocal, take Mathlib's junk
value `0`. -/
def twoLoopLogScale (β₀ β₁ a : ℝ) : ℝ := (β₀ * a)⁻¹ + β₁ / β₀ ^ 2 * Real.log (a / (β₀ + β₁ * a))

theorem twoLoopLogScale_def (β₀ β₁ a : ℝ) :
    twoLoopLogScale β₀ β₁ a = (β₀ * a)⁻¹ + β₁ / β₀ ^ 2 * Real.log (a / (β₀ + β₁ * a)) :=
  (rfl)

/-- **`twoLoopLogScale` integrates `1 / β`.** Away from the zeros of the two-loop beta function
`-β₀ a² - β₁ a³`, the derivative of `twoLoopLogScale β₀ β₁` is its reciprocal. -/
theorem hasDerivAt_twoLoopLogScale (hβ₀ : β₀ ≠ 0) (ha : a ≠ 0) (hb : β₀ + β₁ * a ≠ 0) :
    HasDerivAt (twoLoopLogScale β₀ β₁) (-β₀ * a ^ 2 - β₁ * a ^ 3)⁻¹ a := by
  have hlin : HasDerivAt (fun x : ℝ => β₀ + β₁ * x) β₁ a := by
    simpa using ((hasDerivAt_id a).const_mul β₁).const_add β₀
  have hq : HasDerivAt (fun x : ℝ => x / (β₀ + β₁ * x))
      ((1 * (β₀ + β₁ * a) - a * β₁) / (β₀ + β₁ * a) ^ 2) a :=
    (hasDerivAt_id a).div hlin hb
  have hinv : HasDerivAt (fun x : ℝ => (β₀ * x)⁻¹) (-(β₀ * 1) / (β₀ * a) ^ 2) a :=
    ((hasDerivAt_id a).const_mul β₀).inv (mul_ne_zero hβ₀ ha)
  refine (hinv.add ((hq.log (div_ne_zero ha hb)).const_mul (β₁ / β₀ ^ 2))).congr_deriv ?_
  have hb' : β₀ + a * β₁ ≠ 0 := by rwa [mul_comm a β₁]
  rw [neg_mul_sq_sub_mul_cube_eq]
  field_simp
  ring

/-- The region `0 < a`, `0 < β₀ + β₁ a` is order-connected: it is an interval of couplings. -/
private theorem ordConnected_setOf_pos_and_pos (β₀ β₁ : ℝ) :
    OrdConnected {a : ℝ | 0 < a ∧ 0 < β₀ + β₁ * a} := by
  refine ⟨fun x hx y hy z hz => ⟨hx.1.trans_le hz.1, ?_⟩⟩
  rcases le_total 0 β₁ with h | h
  · nlinarith [hx.2, hz.1]
  · nlinarith [hy.2, hz.2]

/-- For `β₀ > 0`, `twoLoopLogScale β₀ β₁` is strictly decreasing on the region `0 < a`,
`0 < β₀ + β₁ a` where the two-loop beta function is negative. This is the region that a positive
asymptotically free coupling occupies (`IsTwoLoopRGSolution.mapsTo`). -/
theorem strictAntiOn_twoLoopLogScale (hβ₀ : 0 < β₀) :
    StrictAntiOn (twoLoopLogScale β₀ β₁) {a | 0 < a ∧ 0 < β₀ + β₁ * a} := by
  have hd : ∀ a ∈ {a : ℝ | 0 < a ∧ 0 < β₀ + β₁ * a},
      HasDerivAt (twoLoopLogScale β₀ β₁) (-β₀ * a ^ 2 - β₁ * a ^ 3)⁻¹ a := fun a ha =>
    hasDerivAt_twoLoopLogScale hβ₀.ne' ha.1.ne' ha.2.ne'
  refine strictAntiOn_of_hasDerivWithinAt_neg (ordConnected_setOf_pos_and_pos β₀ β₁).convex
    (fun a ha => (hd a ha).continuousAt.continuousWithinAt)
    (fun a ha => (hd a (interior_subset ha)).hasDerivWithinAt) fun a ha => ?_
  obtain ⟨ha, hb⟩ := interior_subset (s := {a : ℝ | 0 < a ∧ 0 < β₀ + β₁ * a}) ha
  rw [neg_mul_sq_sub_mul_cube_eq, inv_neg, neg_lt_zero, inv_pos]
  positivity

/-- Near zero the two-loop evolution variable is dominated by its one-loop term: for `β₀ ≠ 0`,
`a · twoLoopLogScale β₀ β₁ a → 1 / β₀` as `a → 0`, since the logarithm grows more slowly than
`1 / a`. -/
theorem tendsto_mul_twoLoopLogScale_nhdsNE_zero (hβ₀ : β₀ ≠ 0) :
    Tendsto (fun a => a * twoLoopLogScale β₀ β₁ a) (𝓝[≠] 0) (𝓝 β₀⁻¹) := by
  -- Write `a log (a / (β₀ + β₁ a))` as `(β₀ + β₁ a) · x log x` with `x = a / (β₀ + β₁ a)`, which
  -- is continuous at `a = 0` with value `0`.
  have hden : ContinuousAt (fun a : ℝ => β₀ + β₁ * a) 0 := by fun_prop
  have hx : ContinuousAt (fun a : ℝ => a / (β₀ + β₁ * a)) 0 :=
    continuousAt_id.div hden (by simpa using hβ₀)
  have hc : ContinuousAt (fun a : ℝ => β₀⁻¹ + β₁ / β₀ ^ 2 *
      ((β₀ + β₁ * a) * (a / (β₀ + β₁ * a) * Real.log (a / (β₀ + β₁ * a))))) 0 :=
    continuousAt_const.add (continuousAt_const.mul
      (hden.mul (Real.continuous_mul_log.continuousAt.comp hx)))
  have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  simp only [zero_div, zero_mul, mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  have hne : ∀ᶠ a in 𝓝 (0 : ℝ), β₀ + β₁ * a ≠ 0 :=
    hden.eventually_ne (by simpa using hβ₀)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hne] with a (ha : a ≠ 0) hb
  rw [twoLoopLogScale_def]
  field_simp

/-- For `β₀ > 0`, the two-loop evolution variable tends to `+∞` as the coupling tends to zero from
above: small couplings correspond to large scales. -/
theorem tendsto_twoLoopLogScale_nhdsGT_zero_atTop (hβ₀ : 0 < β₀) :
    Tendsto (twoLoopLogScale β₀ β₁) (𝓝[>] 0) atTop := by
  have h := ((tendsto_mul_twoLoopLogScale_nhdsNE_zero (β₁ := β₁) hβ₀.ne').mono_left
    (nhdsWithin_mono _ fun a (ha : a ∈ Ioi 0) => ne_of_gt ha)).pos_mul_atTop (inv_pos.2 hβ₀)
    tendsto_inv_nhdsGT_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  field_simp

/-! ### The renormalisation-group equation -/

/-- `IsTwoLoopRGSolution β₀ β₁ s f` says that `f` solves the two-loop renormalisation-group
equation `da/dt = -β₀ a² - β₁ a³` on `s`, where `t = log (Q² / μ₀²)`: it is an integral curve on
`s` of the autonomous vector field `a ↦ -β₀ a² - β₁ a³` (`isTwoLoopRGSolution_iff`), so Mathlib's
`IsIntegralCurveOn` API applies to it. For `β₁ = 0` it is `IsOneLoopRGSolution`
(`isTwoLoopRGSolution_zero_iff`). -/
def IsTwoLoopRGSolution (β₀ β₁ : ℝ) (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  IsIntegralCurveOn f (fun _ a => -β₀ * a ^ 2 - β₁ * a ^ 3) s

theorem isTwoLoopRGSolution_iff :
    IsTwoLoopRGSolution β₀ β₁ s f ↔ IsIntegralCurveOn f (fun _ a => -β₀ * a ^ 2 - β₁ * a ^ 3) s :=
  Iff.rfl

/-- With vanishing two-loop coefficient the two-loop equation is the one-loop equation. -/
@[simp]
theorem isTwoLoopRGSolution_zero_iff :
    IsTwoLoopRGSolution β₀ 0 s f ↔ IsOneLoopRGSolution β₀ s f := by
  simp [isTwoLoopRGSolution_iff, isOneLoopRGSolution_iff]

/-- A constant coupling at a zero of the two-loop beta function solves the two-loop equation: the
zero solution, and for `β₁ ≠ 0` the fixed point `-β₀ / β₁`. -/
theorem isTwoLoopRGSolution_const (hc : -β₀ * c ^ 2 - β₁ * c ^ 3 = 0) :
    IsTwoLoopRGSolution β₀ β₁ s fun _ => c :=
  isTwoLoopRGSolution_iff.2 fun t _ => by
    beta_reduce
    rw [hc]
    exact hasDerivWithinAt_const t s c

/-- **Fixed points are not reached.** A solution of the two-loop equation on a preconnected set
that takes a value at a zero of the two-loop beta function is constant on the set. -/
theorem IsTwoLoopRGSolution.eqOn_const (hf : IsTwoLoopRGSolution β₀ β₁ s f)
    (hs : IsPreconnected s) (ht₁ : t₁ ∈ s) (hc : -β₀ * f t₁ ^ 2 - β₁ * f t₁ ^ 3 = 0) :
    EqOn f (fun _ => f t₁) s :=
  (hs.ode_eqOn_of_contDiffAt (V := fun p : ℝ × ℝ => -β₀ * p.2 ^ 2 - β₁ * p.2 ^ 3)
    (f := fun _ => f t₁) (g := f)
    (fun _ _ => by fun_prop) ht₁ rfl (isTwoLoopRGSolution_iff.1 (isTwoLoopRGSolution_const hc))
    (isTwoLoopRGSolution_iff.1 hf)).symm

/-- A solution of the two-loop equation on a preconnected set that is nonzero somewhere on the set
is nonzero everywhere on it. -/
theorem IsTwoLoopRGSolution.ne_zero (hf : IsTwoLoopRGSolution β₀ β₁ s f) (hs : IsPreconnected s)
    (ht₀ : t₀ ∈ s) (h₀ : f t₀ ≠ 0) : ∀ t ∈ s, f t ≠ 0 := fun t ht hz =>
  h₀ ((hf.eqOn_const hs ht (by simp [hz]) ht₀).trans hz)

/-- A solution of the two-loop equation on a preconnected set that is away from the fixed point
`β₀ + β₁ a = 0` somewhere on the set is away from it everywhere on the set. -/
theorem IsTwoLoopRGSolution.add_mul_ne_zero (hf : IsTwoLoopRGSolution β₀ β₁ s f)
    (hs : IsPreconnected s) (ht₀ : t₀ ∈ s) (h₀ : β₀ + β₁ * f t₀ ≠ 0) :
    ∀ t ∈ s, β₀ + β₁ * f t ≠ 0 := fun t ht hz => by
  have hc : -β₀ * f t ^ 2 - β₁ * f t ^ 3 = 0 := by linear_combination -(f t ^ 2) * hz
  exact h₀ (by rw [hf.eqOn_const hs ht hc ht₀]; exact hz)

/-- **The physical region is invariant.** A solution of the two-loop equation on a preconnected
set that lies at one point in the region `0 < a`, `0 < β₀ + β₁ a`, where the two-loop beta
function is negative, lies in that region on the whole set. -/
theorem IsTwoLoopRGSolution.mapsTo (hf : IsTwoLoopRGSolution β₀ β₁ s f) (hs : IsPreconnected s)
    (ht₀ : t₀ ∈ s) (h₀ : 0 < f t₀) (h₁ : 0 < β₀ + β₁ * f t₀) :
    MapsTo f s {a | 0 < a ∧ 0 < β₀ + β₁ * a} := by
  have hcont : ContinuousOn f s := fun t ht =>
    ((isTwoLoopRGSolution_iff.1 hf) t ht).continuousWithinAt
  intro t ht
  constructor
  · by_contra hle
    obtain ⟨u, hu, hu0⟩ := hs.intermediate_value ht ht₀ hcont ⟨not_lt.1 hle, h₀.le⟩
    exact hf.ne_zero hs ht₀ h₀.ne' u hu hu0
  · by_contra hle
    obtain ⟨u, hu, hu0⟩ := hs.intermediate_value ht ht₀ (continuousOn_const.add
      (continuousOn_const.mul hcont)) ⟨not_lt.1 hle, h₁.le⟩
    exact hf.add_mul_ne_zero hs ht₀ h₁.ne' u hu hu0

/-- **The two-loop coupling decreases with the scale.** A solution of the two-loop equation on a
preconnected set that lies at one point in the region `0 < a`, `0 < β₀ + β₁ a` is strictly
decreasing in `t = log (Q² / μ₀²)` on the set. -/
theorem IsTwoLoopRGSolution.strictAntiOn (hf : IsTwoLoopRGSolution β₀ β₁ s f)
    (hs : IsPreconnected s) (ht₀ : t₀ ∈ s) (h₀ : 0 < f t₀) (h₁ : 0 < β₀ + β₁ * f t₀) :
    StrictAntiOn f s := by
  have hd := isTwoLoopRGSolution_iff.1 hf
  refine strictAntiOn_of_hasDerivWithinAt_neg hs.convex (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => ((hd t (interior_subset ht)).mono interior_subset)) fun t ht => ?_
  obtain ⟨ha, hb⟩ := hf.mapsTo hs ht₀ h₀ h₁ (interior_subset ht)
  beta_reduce
  rw [neg_mul_sq_sub_mul_cube_eq, neg_lt_zero]
  positivity

/-! ### The implicit two-loop solution -/

/-- **The implicit two-loop solution.** Along a solution of the two-loop equation on a preconnected
set that avoids the zeros of the beta function at one point (and hence everywhere), the evolution
variable `twoLoopLogScale` of the coupling increases exactly as `t`: the separated form
`∫ da / β(a) = t - t₀` of the equation. -/
theorem IsTwoLoopRGSolution.twoLoopLogScale_eqOn (hf : IsTwoLoopRGSolution β₀ β₁ s f)
    (hs : IsPreconnected s) (hβ₀ : β₀ ≠ 0) (ht₀ : t₀ ∈ s) (h₀ : f t₀ ≠ 0)
    (h₁ : β₀ + β₁ * f t₀ ≠ 0) :
    EqOn (fun t => twoLoopLogScale β₀ β₁ (f t)) (fun t => twoLoopLogScale β₀ β₁ (f t₀) + (t - t₀))
      s := by
  -- `t ↦ twoLoopLogScale (f t) - t` has derivative zero within the convex set `s`.
  have hd : ∀ t ∈ s, HasDerivWithinAt (fun t => twoLoopLogScale β₀ β₁ (f t) - t) 0 s t := by
    intro t ht
    have ha := hf.ne_zero hs ht₀ h₀ t ht
    have hb := hf.add_mul_ne_zero hs ht₀ h₁ t ht
    have hβ := neg_mul_sq_sub_mul_cube_ne_zero ha hb
    have := ((hasDerivAt_twoLoopLogScale hβ₀ ha hb).comp_hasDerivWithinAt t
      (isTwoLoopRGSolution_iff.1 hf t ht)).sub (hasDerivWithinAt_id t s)
    exact this.congr_deriv (by beta_reduce; rw [inv_mul_cancel₀ hβ, sub_self])
  intro t ht
  have h := hs.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd (fun _ _ => by simp)
    ht₀ ht
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  dsimp only
  linarith

/-- **The inverse function theorem for the two-loop coupling.** Conversely to
`IsTwoLoopRGSolution.twoLoopLogScale_eqOn`, a function continuous on an open set, avoiding the
zeros of the two-loop beta function there, along which `twoLoopLogScale` increases exactly as `t`,
solves the two-loop equation: the coupling is determined as a function of `t` by inverting
`twoLoopLogScale`. -/
theorem isTwoLoopRGSolution_of_twoLoopLogScale_eqOn (hβ₀ : β₀ ≠ 0) (hs : IsOpen s)
    (hfc : ContinuousOn f s) (h₀ : ∀ t ∈ s, f t ≠ 0) (h₁ : ∀ t ∈ s, β₀ + β₁ * f t ≠ 0)
    (hG : EqOn (fun t => twoLoopLogScale β₀ β₁ (f t)) (fun t => c + t) s) :
    IsTwoLoopRGSolution β₀ β₁ s f := by
  refine isTwoLoopRGSolution_iff.2 fun t ht => HasDerivAt.hasDerivWithinAt ?_
  have hβ := neg_mul_sq_sub_mul_cube_ne_zero (h₀ t ht) (h₁ t ht)
  have hinv := HasDerivAt.of_local_left_inverse (f := fun a => twoLoopLogScale β₀ β₁ a - c)
    (hfc.continuousAt (hs.mem_nhds ht))
    ((hasDerivAt_twoLoopLogScale hβ₀ (h₀ t ht) (h₁ t ht)).sub_const c) (inv_ne_zero hβ)
    (Filter.mem_of_superset (hs.mem_nhds ht) fun y hy => by simp [hG hy])
  simpa using hinv

/-! ### Asymptotic freedom at two loops -/

/-- **Asymptotic freedom at two loops.** For `β₀ > 0`, a solution of the two-loop equation on a
preconnected set containing all large `t`, lying at one point in the region `0 < a`,
`0 < β₀ + β₁ a`, tends to zero from above as the scale grows. No sign of `β₁` is needed. -/
theorem IsTwoLoopRGSolution.tendsto_atTop_nhdsGT_zero (hf : IsTwoLoopRGSolution β₀ β₁ s f)
    (hs : IsPreconnected s) (hs' : s ∈ atTop) (hβ₀ : 0 < β₀) (ht₀ : t₀ ∈ s) (h₀ : 0 < f t₀)
    (h₁ : 0 < β₀ + β₁ * f t₀) :
    Tendsto f atTop (𝓝[>] 0) := by
  have hmaps := hf.mapsTo hs ht₀ h₀ h₁
  have hG := hf.twoLoopLogScale_eqOn hs hβ₀.ne' ht₀ h₀.ne' h₁.ne'
  -- Along the solution the evolution variable grows without bound.
  have hGt : Tendsto (fun t => twoLoopLogScale β₀ β₁ (f t)) atTop atTop := by
    refine (tendsto_atTop_add_const_left atTop (twoLoopLogScale β₀ β₁ (f t₀) - t₀)
      tendsto_id).congr' ?_
    filter_upwards [hs'] with t ht
    have h := hG ht
    dsimp only at h
    rw [h, id]
    ring
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩, ?_⟩
  · filter_upwards [hs'] with t ht
    exact hb.trans (hmaps ht).1
  · -- A coupling `ε ≤ f t₀` below `b` is in the region; past it `twoLoopLogScale` is too large.
    have hε0 : 0 < min b (f t₀) := lt_min hb h₀
    have hε : min b (f t₀) ∈ {a : ℝ | 0 < a ∧ 0 < β₀ + β₁ * a} := by
      refine ⟨hε0, ?_⟩
      rcases le_total 0 β₁ with h | h
      · nlinarith [mul_nonneg h hε0.le]
      · nlinarith [mul_le_mul_of_nonpos_left (min_le_right b (f t₀)) h]
    filter_upwards [hs', hGt.eventually_gt_atTop (twoLoopLogScale β₀ β₁ (min b (f t₀)))]
      with t ht hlt
    exact ((strictAntiOn_twoLoopLogScale (β₁ := β₁) hβ₀).lt_iff_gt hε (hmaps ht)).1 hlt |>.trans_le
      (min_le_left _ _)
  · filter_upwards [hs'] with t ht
    exact (hmaps ht).1

/-- **The rate of asymptotic freedom at two loops.** Under the hypotheses of
`IsTwoLoopRGSolution.tendsto_atTop_nhdsGT_zero`, the two-loop coupling is asymptotically
`1 / (β₀ t)`, as at one loop: neither the reference value nor `β₁` enters the leading term. -/
theorem IsTwoLoopRGSolution.isEquivalent_inv (hf : IsTwoLoopRGSolution β₀ β₁ s f)
    (hs : IsPreconnected s) (hs' : s ∈ atTop) (hβ₀ : 0 < β₀) (ht₀ : t₀ ∈ s) (h₀ : 0 < f t₀)
    (h₁ : 0 < β₀ + β₁ * f t₀) :
    f ~[atTop] fun t => (β₀ * t)⁻¹ := by
  have hf0 := hf.tendsto_atTop_nhdsGT_zero hs hs' hβ₀ ht₀ h₀ h₁
  have hG := hf.twoLoopLogScale_eqOn hs hβ₀.ne' ht₀ h₀.ne' h₁.ne'
  -- `f t · twoLoopLogScale (f t) → 1 / β₀`, and `twoLoopLogScale (f t) = t + const`.
  have hprod := (tendsto_mul_twoLoopLogScale_nhdsNE_zero (β₁ := β₁) hβ₀.ne').comp
    (hf0.mono_right (nhdsWithin_mono _ fun a (ha : a ∈ Ioi 0) => ne_of_gt ha))
  have hconst : Tendsto (fun t => f t * (twoLoopLogScale β₀ β₁ (f t₀) - t₀)) atTop (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.1 hf0).1.mul_const (twoLoopLogScale β₀ β₁ (f t₀) - t₀)
  have hlim : Tendsto (fun t => β₀ * t * f t) atTop (𝓝 1) := by
    have := (hprod.sub hconst).const_mul β₀
    rw [sub_zero, mul_inv_cancel₀ hβ₀.ne'] at this
    refine this.congr' ?_
    filter_upwards [hs'] with t ht
    have h := hG ht
    dsimp only at h
    simp only [Function.comp_apply]
    rw [h]
    ring
  refine isEquivalent_of_tendsto_one (hlim.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Pi.div_apply]
  field_simp

/-! ### The QCD coupling -/

section QCD

open EpsilonEridani.QFT.QCD

/-- **Asymptotic freedom of an `SU(N_c)` gauge theory at two loops**, in the flavour window
`2 n_f < 11 N_c`: a solution of the two-loop equation with the coefficients `beta0` and `beta1`,
on a preconnected set containing all large `t` and lying at one point in the region `0 < a`,
`0 < β₀ + β₁ a`, tends to zero from above as the scale grows. -/
theorem IsTwoLoopRGSolution.tendsto_beta0_beta1_suN_atTop_nhdsGT_zero {nC nF : ℝ}
    (h : 2 * nF < 11 * nC)
    (hf : IsTwoLoopRGSolution (beta0 (suNColorFactors nC nF)) (beta1 (suNColorFactors nC nF)) s f)
    (hs : IsPreconnected s) (hs' : s ∈ atTop) (ht₀ : t₀ ∈ s) (h₀ : 0 < f t₀)
    (h₁ : 0 < beta0 (suNColorFactors nC nF) + beta1 (suNColorFactors nC nF) * f t₀) :
    Tendsto f atTop (𝓝[>] 0) :=
  hf.tendsto_atTop_nhdsGT_zero hs hs' (isAsymptoticallyFree_suNColorFactors nC nF h) ht₀ h₀ h₁

end QCD

end Evolution
end Factorization
end QFT
end EpsilonEridani
