/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.OneLoopCoupling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The one-loop coupling across flavour thresholds

The running coupling is defined for a fixed number `n_f` of active quark flavours, and crossing
the mass threshold of a heavy quark changes that number: the coupling with `n_f` and with
`n_f + 1` active flavours are different functions, obeying renormalisation-group equations with
different coefficients `β₀`. At leading order the matching condition between them is that the
coupling is *continuous* at the matching scale, which is taken to be the quark mass.

This file builds the leading-order coupling across finitely many thresholds. The heavy quarks are
indexed by a finite type `ι`, and `tm i = log (m_i² / μ₀²)` is the log-scale of the threshold of
the quark `i`, in the evolution variable `t = log (Q² / μ₀²)` of `OneLoopCoupling`. Of the colour
factors `c`, the entry `c.nF` counts the light flavours, which are active at every scale; at the
log-scale `t` the active flavours are those together with the heavy quarks with `tm i ≤ t`
(`activeColorFactors`), so `β₀` is the step function
`t ↦ β₀ - (4/3) T_F #{i | tm i ≤ t}` (`beta0_activeColorFactors`). Its integral from the reference
log-scale `0` is the continuous, piecewise affine `thresholdBeta0Integral`, and

  `a(t) = a₀ / (1 + a₀ ∫₀ᵗ β₀)`

(`thresholdOneLoopA4LogScale`) is the coupling with reference value `a(0) = a₀` that runs with
the `β₀` of the flavours active at each scale and is continuous at every threshold. It is the
composite flow across the thresholds, and it is well defined: on every interval containing no
threshold in its interior it is the one-loop coupling of `OneLoopCoupling` for the flavours
active there, and conversely it is the only continuous, nowhere-vanishing function that runs
with the local `β₀` at every scale.

Matching two one-loop couplings at the scale `m²` relates their `Λ` parameters: since
`1 / a(m²) = β₀ log (m² / Λ²)` on either side, `β₀⁽ⁿᶠ⁾ log (m² / Λ²_{n_f}) =
β₀⁽ⁿᶠ⁺¹⁾ log (m² / Λ²_{n_f+1})`, so that

  `Λ²_{n_f} = Λ²_{n_f+1} (m² / Λ²_{n_f+1}) ^ (1 - β₀⁽ⁿᶠ⁺¹⁾ / β₀⁽ⁿᶠ⁾)`.

For three colours this gives the familiar one-loop relations
`Λ₄ = Λ₅ (m_b / Λ₅) ^ (2/25)` at the bottom threshold and `Λ₃ = Λ₄ (m_c / Λ₄) ^ (2/27)` at the
charm threshold, here stated for the squared scales. Chaining the two through the coupling at the
charm mass gives `Λ₄ / Λ₅ = (m_b / m_c) ^ (2/23) (m_c / Λ₃) ^ (54/575)`.

## Main definitions

* `activeColorFactors c tm t`: the colour factors of the flavours active at the log-scale `t`.
* `thresholdBeta0Integral c tm t`: the integral `∫₀ᵗ β₀` of the step function `β₀` of the
  active flavours.
* `thresholdOneLoopA4LogScale c tm a₀ t`: the one-loop coupling with leading-order matching at
  every threshold.

## Main statements

* `thresholdBeta0Integral_eq_integral`: `thresholdBeta0Integral` is the integral of the active
  `β₀`.
* `continuousAt_thresholdOneLoopA4LogScale`: the matching condition, continuity of the coupling,
  at thresholds as elsewhere.
* `hasDerivWithinAt_thresholdOneLoopA4LogScale`: the coupling runs with the `β₀` of the flavours
  active at each scale, `da/dt = -β₀ a²` as a right derivative.
* `thresholdOneLoopA4LogScale_eq_oneLoopA4LogScale`,
  `isOneLoopRGSolution_thresholdOneLoopA4LogScale`: between thresholds it is the one-loop
  coupling of the flavours active there.
* `eqOn_thresholdOneLoopA4LogScale`: uniqueness of the composite flow.
* `landauScaleSq_eq_mul_div_rpow`: the relation between the `Λ` parameters on the two sides of
  a threshold, and `landauScaleSq_beta0_suN_three_four`, `landauScaleSq_beta0_suN_three_three`
  for the bottom and charm thresholds of three-colour QCD.
* `landauScaleSq_div_landauScaleSq_oneLoopA4LogScale`: two thresholds chained through the
  coupling at the lower one, and `landauScaleSq_beta0_suN_three_four_div_five` for `Λ₄ / Λ₅` in
  the charm and bottom masses.

## References

* W. Bernreuther and W. Wetzel, *Decoupling of heavy quarks in the minimal subtraction scheme*,
  Nucl. Phys. B 197 (1982) 228.
* W. J. Marciano, *Flavor thresholds and Λ in the modified minimal-subtraction prescription*,
  Phys. Rev. D 29 (1984) 580.
* K. G. Chetyrkin, B. A. Kniehl and M. Steinhauser, *Strong coupling constant with flavor
  thresholds at four loops in the modified minimal-subtraction scheme*, Phys. Rev. Lett. 79 (1997)
  2184.
-/

public section

noncomputable section

open Set Filter Topology Finset

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open EpsilonEridani.QFT.QCD

variable {ι : Type*} [Fintype ι] (c : ColorFactors) (tm : ι → ℝ) {a₀ t s u l r : ℝ}

/-! ### The active flavours -/

/-- The colour factors of the flavours active at the log-scale `t`: the `c.nF` light flavours of
`c` together with the heavy quarks `i` whose threshold log-scale `tm i` is at most `t`. A heavy
quark is counted as active from its threshold upwards, so the number of active flavours is a
right-continuous step function of `t`. -/
def activeColorFactors (t : ℝ) : ColorFactors :=
  { c with nF := c.nF + #{i | tm i ≤ t} }

@[simp]
theorem activeColorFactors_nF : (activeColorFactors c tm t).nF = c.nF + #{i | tm i ≤ t} :=
  (rfl)

@[simp]
theorem activeColorFactors_cF : (activeColorFactors c tm t).cF = c.cF :=
  (rfl)

@[simp]
theorem activeColorFactors_cA : (activeColorFactors c tm t).cA = c.cA :=
  (rfl)

@[simp]
theorem activeColorFactors_tF : (activeColorFactors c tm t).tF = c.tF :=
  (rfl)

/-- Below every threshold only the light flavours are active. -/
theorem activeColorFactors_of_forall_lt (h : ∀ i, t < tm i) : activeColorFactors c tm t = c := by
  have : #{i | tm i ≤ t} = 0 := by
    simpa [Finset.filter_eq_empty_iff] using fun i => h i
  simp [activeColorFactors, this]

/-- Each active heavy flavour lowers `β₀` by `(4/3) T_F`. -/
theorem beta0_activeColorFactors :
    beta0 (activeColorFactors c tm t) = beta0 c - 4 / 3 * c.tF * #{i | tm i ≤ t} := by
  simp only [beta0, activeColorFactors_cA, activeColorFactors_tF, activeColorFactors_nF]
  ring

/-! ### The integrated coefficient -/

/-- The integral `∫₀ᵗ β₀` of the coefficient `β₀` of the flavours active at each log-scale
(`thresholdBeta0Integral_eq_integral`), in closed form: a continuous, piecewise affine function
of `t` (`continuous_thresholdBeta0Integral`), vanishing at the reference log-scale `0`, whose
right derivative is the `β₀` of `activeColorFactors c tm t`
(`hasDerivWithinAt_thresholdBeta0Integral`). Each heavy quark contributes a ramp `(t - tm i)⁺`,
normalised to vanish at `0`. -/
def thresholdBeta0Integral (t : ℝ) : ℝ :=
  beta0 c * t - 4 / 3 * c.tF * ∑ i, (max (t - tm i) 0 - max (-tm i) 0)

theorem thresholdBeta0Integral_def :
    thresholdBeta0Integral c tm t =
      beta0 c * t - 4 / 3 * c.tF * ∑ i, (max (t - tm i) 0 - max (-tm i) 0) :=
  (rfl)

@[simp]
theorem thresholdBeta0Integral_zero : thresholdBeta0Integral c tm 0 = 0 := by
  simp [thresholdBeta0Integral_def]

/-- With no heavy quarks the integrated coefficient is `β₀ t`. -/
@[simp]
theorem thresholdBeta0Integral_of_isEmpty [IsEmpty ι] :
    thresholdBeta0Integral c tm t = beta0 c * t := by
  simp [thresholdBeta0Integral_def]

theorem continuous_thresholdBeta0Integral : Continuous (thresholdBeta0Integral c tm) := by
  unfold thresholdBeta0Integral
  fun_prop

/-- **The integrated coefficient has the active `β₀` as its right derivative.** At every
log-scale, thresholds included, `∫₀ᵗ β₀` grows to the right at the rate `β₀` of the flavours
active there. -/
theorem hasDerivWithinAt_thresholdBeta0Integral :
    HasDerivWithinAt (thresholdBeta0Integral c tm) (beta0 (activeColorFactors c tm t))
      (Ici t) t := by
  -- the right derivative of the ramp `(x - t₁)⁺` is `1` from the kink `t₁` upwards, `0` below
  have hramp : ∀ t₁ : ℝ, HasDerivWithinAt (fun x => max (x - t₁) 0)
      (if t₁ ≤ t then 1 else 0) (Ici t) t := by
    intro t₁
    split_ifs with h
    · refine ((hasDerivAt_id t).sub_const t₁).hasDerivWithinAt.congr (fun x hx => ?_) ?_
      · exact max_eq_left (sub_nonneg.2 (h.trans hx))
      · exact max_eq_left (sub_nonneg.2 h)
    · refine (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (not_le.1 h))] with x hx
        exact max_eq_right (sub_nonpos.2 (le_of_lt hx))
      · exact max_eq_right (sub_nonpos.2 (le_of_lt (not_le.1 h)))
  have hsum : HasDerivWithinAt (fun x => ∑ i, (max (x - tm i) 0 - max (-tm i) 0))
      (∑ i, if tm i ≤ t then (1 : ℝ) else 0) (Ici t) t :=
    HasDerivWithinAt.fun_sum fun i _ => (hramp (tm i)).sub_const _
  refine ((((hasDerivAt_id t).const_mul (beta0 c)).hasDerivWithinAt).sub
    (hsum.const_mul (4 / 3 * c.tF))).congr_deriv ?_
  rw [beta0_activeColorFactors, Finset.sum_boole]
  simp

/-- **The integrated coefficient is the integral of the active `β₀`.** `thresholdBeta0Integral`
is `∫₀ᵗ β₀`, the integral of the step function `β₀` of the flavours active at each log-scale. -/
theorem thresholdBeta0Integral_eq_integral :
    thresholdBeta0Integral c tm t = ∫ x in 0..t, beta0 (activeColorFactors c tm x) := by
  have hmono : Monotone fun x : ℝ => (#{i | tm i ≤ x} : ℝ) := fun x y hxy =>
    Nat.cast_le.2 <| Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans hxy
  have hint : IntervalIntegrable (fun x => beta0 (activeColorFactors c tm x)) MeasureTheory.volume
      0 t := by
    simp only [beta0_activeColorFactors]
    exact intervalIntegrable_const.sub (hmono.intervalIntegrable.const_mul _)
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (continuous_thresholdBeta0Integral c tm).continuousOn
    (fun x _ => (hasDerivWithinAt_thresholdBeta0Integral c tm).mono Ioi_subset_Ici_self) hint,
    thresholdBeta0Integral_zero, sub_zero]

/-- **Between thresholds the integrated coefficient is affine.** On an interval `[l, r]` with no
threshold in its interior, `∫₀ᵗ β₀` has the constant slope `β₀` of the flavours active at `l`. -/
theorem thresholdBeta0Integral_sub_thresholdBeta0Integral (h : ∀ i, tm i ≤ l ∨ r ≤ tm i)
    (hs : s ∈ Icc l r) (hu : u ∈ Icc l r) :
    thresholdBeta0Integral c tm s - thresholdBeta0Integral c tm u =
      beta0 (activeColorFactors c tm l) * (s - u) := by
  have key : ∀ x ∈ Icc l r, ∀ i,
      max (x - tm i) 0 = max (l - tm i) 0 + (if tm i ≤ l then 1 else 0) * (x - l) := by
    intro x hx i
    split_ifs with hi
    · rw [max_eq_left (by linarith [hx.1]), max_eq_left (by linarith)]
      ring
    · have hr : r ≤ tm i := (h i).resolve_left hi
      rw [max_eq_right (by linarith [hx.2]), max_eq_right (by linarith [not_le.1 hi])]
      ring
  have hsum : ∀ x ∈ Icc l r, ∑ i, (max (x - tm i) 0 - max (-tm i) 0) =
      ∑ i, (max (l - tm i) 0 - max (-tm i) 0) + #{i | tm i ≤ l} * (x - l) := by
    intro x hx
    simp only [key x hx, add_sub_right_comm, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_boole]
  rw [thresholdBeta0Integral_def, thresholdBeta0Integral_def, hsum s hs, hsum u hu,
    beta0_activeColorFactors]
  ring

/-! ### The coupling across thresholds -/

/-- **The one-loop coupling across flavour thresholds**, `a₀ / (1 + a₀ ∫₀ᵗ β₀)`, with the
coefficient `β₀` of the flavours active at each log-scale and the reference value `a₀` at `t = 0`.
It is continuous at every threshold (`continuousAt_thresholdOneLoopA4LogScale`), the
leading-order matching condition, and between thresholds it is the one-loop coupling of the
flavours active there (`thresholdOneLoopA4LogScale_eq_oneLoopA4LogScale`). Where the denominator
vanishes the value `0` is junk, as for `oneLoopA4LogScale`. -/
def thresholdOneLoopA4LogScale (a₀ t : ℝ) : ℝ :=
  a₀ / (1 + a₀ * thresholdBeta0Integral c tm t)

theorem thresholdOneLoopA4LogScale_def :
    thresholdOneLoopA4LogScale c tm a₀ t = a₀ / (1 + a₀ * thresholdBeta0Integral c tm t) :=
  (rfl)

@[simp]
theorem thresholdOneLoopA4LogScale_zero : thresholdOneLoopA4LogScale c tm a₀ 0 = a₀ := by
  simp [thresholdOneLoopA4LogScale_def]

/-- With no heavy quarks the coupling across thresholds is the one-loop coupling of the light
flavours. -/
@[simp]
theorem thresholdOneLoopA4LogScale_of_isEmpty [IsEmpty ι] :
    thresholdOneLoopA4LogScale c tm a₀ t = oneLoopA4LogScale (beta0 c) a₀ t := by
  rw [thresholdOneLoopA4LogScale_def, thresholdBeta0Integral_of_isEmpty, oneLoopA4LogScale_def]
  ring_nf

/-- The reciprocal of the coupling across thresholds is `a₀⁻¹ + ∫₀ᵗ β₀`. Where the denominator
vanishes both sides are `0`. -/
theorem inv_thresholdOneLoopA4LogScale (ha : a₀ ≠ 0) :
    (thresholdOneLoopA4LogScale c tm a₀ t)⁻¹ = a₀⁻¹ + thresholdBeta0Integral c tm t := by
  rw [thresholdOneLoopA4LogScale_def, inv_div]
  field_simp

/-- **The leading-order matching condition.** The coupling across thresholds is continuous at
every log-scale where its denominator does not vanish, in particular at each threshold: the
couplings with `n_f` and with `n_f + 1` active flavours agree at the matching scale. -/
theorem continuousAt_thresholdOneLoopA4LogScale
    (h : 1 + a₀ * thresholdBeta0Integral c tm t ≠ 0) :
    ContinuousAt (thresholdOneLoopA4LogScale c tm a₀) t := by
  have hB := (continuous_thresholdBeta0Integral c tm).continuousAt (x := t)
  exact continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul hB)) h

/-- **The coupling runs with the active flavours.** At every log-scale where its denominator does
not vanish, thresholds included, the coupling across thresholds obeys `da/dt = -β₀ a²` as a right
derivative, with the `β₀` of the flavours active at that scale. -/
theorem hasDerivWithinAt_thresholdOneLoopA4LogScale
    (h : 1 + a₀ * thresholdBeta0Integral c tm t ≠ 0) :
    HasDerivWithinAt (thresholdOneLoopA4LogScale c tm a₀)
      (-beta0 (activeColorFactors c tm t) * thresholdOneLoopA4LogScale c tm a₀ t ^ 2)
      (Ici t) t := by
  have hD := ((hasDerivWithinAt_thresholdBeta0Integral c tm (t := t)).const_mul a₀).const_add 1
  refine ((hasDerivWithinAt_const t (Ici t) a₀).div hD h).congr_deriv ?_
  rw [thresholdOneLoopA4LogScale_def]
  field_simp
  ring

/-- **Between thresholds, the one-loop coupling of the active flavours.** On an interval `[l, r]`
with no threshold in its interior, the coupling across thresholds is the one-loop coupling with
the `β₀` of the flavours active there, referenced at any point `u` of the interval at which the
denominator does not vanish. -/
theorem thresholdOneLoopA4LogScale_eq_oneLoopA4LogScale (h : ∀ i, tm i ≤ l ∨ r ≤ tm i)
    (hs : s ∈ Icc l r) (hu : u ∈ Icc l r) (hD : 1 + a₀ * thresholdBeta0Integral c tm u ≠ 0) :
    thresholdOneLoopA4LogScale c tm a₀ s =
      oneLoopA4LogScale (beta0 (activeColorFactors c tm l))
        (thresholdOneLoopA4LogScale c tm a₀ u) (s - u) := by
  have hB := thresholdBeta0Integral_sub_thresholdBeta0Integral c tm h hs hu
  have hden : 1 + beta0 (activeColorFactors c tm l) * thresholdOneLoopA4LogScale c tm a₀ u *
      (s - u) = (1 + a₀ * thresholdBeta0Integral c tm s) /
        (1 + a₀ * thresholdBeta0Integral c tm u) := by
    rw [thresholdOneLoopA4LogScale_def, eq_div_iff hD]
    field_simp
    linear_combination (-a₀) * hB
  rw [oneLoopA4LogScale_def, hden, thresholdOneLoopA4LogScale_def,
    thresholdOneLoopA4LogScale_def, div_div_div_cancel_right₀ hD]

/-- **Between thresholds the coupling solves the one-loop equation of the active flavours.** On
an interval `[l, r]` with no threshold in its interior and on which the denominator does not
vanish, the coupling across thresholds solves `da/dt = -β₀ a²` with the `β₀` of the flavours
active there, including at the endpoints, as one-sided derivatives. -/
theorem isOneLoopRGSolution_thresholdOneLoopA4LogScale (h : ∀ i, tm i ≤ l ∨ r ≤ tm i)
    (hD : ∀ x ∈ Icc l r, 1 + a₀ * thresholdBeta0Integral c tm x ≠ 0) :
    IsOneLoopRGSolution (beta0 (activeColorFactors c tm l)) (Icc l r)
      (thresholdOneLoopA4LogScale c tm a₀) := by
  refine isOneLoopRGSolution_iff.2 fun x hx => ?_
  set b := beta0 (activeColorFactors c tm l)
  set ax := thresholdOneLoopA4LogScale c tm a₀ x
  have heq : EqOn (thresholdOneLoopA4LogScale c tm a₀)
      (fun y => oneLoopA4LogScale b ax (y - x)) (Icc l r) := fun y hy =>
    thresholdOneLoopA4LogScale_eq_oneLoopA4LogScale c tm h hy hx (hD x hx)
  have hne : 1 + b * ax * (x - x) ≠ 0 := by simp
  have hd := (hasDerivAt_oneLoopA4LogScale b ax hne).comp_sub_const x x
  refine (hd.hasDerivWithinAt.congr heq (heq hx)).congr_deriv ?_
  simp [ax]

/-- **Uniqueness of the coupling across thresholds.** On an interval `[l, r]` containing the
reference log-scale `0`, a continuous, nowhere-vanishing function that obeys `da/dt = -β₀ a²` as
a right derivative at every scale, with the `β₀` of the flavours active there, is the coupling
across thresholds with its own reference value. Continuity is the leading-order matching
condition, and with it the composite flow across any finite set of thresholds is determined by
the value of the coupling at the reference scale. -/
theorem eqOn_thresholdOneLoopA4LogScale {f : ℝ → ℝ} (h₀ : 0 ∈ Icc l r)
    (hf : ContinuousOn f (Icc l r)) (hne : ∀ x ∈ Icc l r, f x ≠ 0)
    (hderiv : ∀ x ∈ Ico l r,
      HasDerivWithinAt f (-beta0 (activeColorFactors c tm x) * f x ^ 2) (Ici x) x) :
    EqOn f (thresholdOneLoopA4LogScale c tm (f 0)) (Icc l r) := by
  set g : ℝ → ℝ := fun x => (f x)⁻¹ - thresholdBeta0Integral c tm x
  have hg_cont : ContinuousOn g (Icc l r) :=
    (hf.inv₀ hne).sub (continuous_thresholdBeta0Integral c tm).continuousOn
  have hg_deriv : ∀ x ∈ Ico l r, HasDerivWithinAt g 0 (Ici x) x := by
    intro x hx
    have hx' : x ∈ Icc l r := Ico_subset_Icc_self hx
    refine (((hderiv x hx).inv (hne x hx')).sub
      (hasDerivWithinAt_thresholdBeta0Integral c tm)).congr_deriv ?_
    field_simp [hne x hx']
    ring
  have hconst := constant_of_has_deriv_right_zero hg_cont hg_deriv
  intro x hx
  have hgx : g x = g 0 := (hconst x hx).trans (hconst 0 h₀).symm
  have hf0 := hne 0 h₀
  refine inv_injective ?_
  rw [inv_thresholdOneLoopA4LogScale c tm hf0]
  simp only [g, thresholdBeta0Integral_zero, sub_zero] at hgx
  linarith

/-! ### The `Λ` parameters on the two sides of a threshold -/

/-- **The `Λ` parameters on the two sides of a threshold.** Two one-loop couplings with nonzero
coefficients `β₀` and `β₀'` that take the same value `a` at the matching scale `m²` — the
leading-order matching condition at a threshold — have Landau scales related by
`Λ² = Λ'² (m² / Λ'²) ^ (1 - β₀' / β₀)`. This is the statement
`β₀ log (m² / Λ²) = β₀' log (m² / Λ'²)` that both sides equal `1 / a`. The physical case is
`a ≠ 0` and `0 < m²`, where both Landau scales are genuine and positive; the identity needs
neither, and for `a = 0` it relates the junk values `Λ² = Λ'² = m²` of `landauScaleSq`. -/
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

/-- **The bottom threshold of three-colour QCD.** Matching the one-loop couplings with four and
five active flavours at the bottom mass `m_b²`, `Λ₄² = Λ₅² (m_b² / Λ₅²) ^ (2/25)`, that is
`Λ₄ = Λ₅ (m_b / Λ₅) ^ (2/25)`. -/
theorem landauScaleSq_beta0_suN_three_four {a mbsq : ℝ} :
    landauScaleSq (beta0 (suNColorFactors 3 4)) a mbsq =
      landauScaleSq (beta0 (suNColorFactors 3 5)) a mbsq *
        (mbsq / landauScaleSq (beta0 (suNColorFactors 3 5)) a mbsq) ^ (2 / 25 : ℝ) := by
  simp only [beta0_suNColorFactors]
  rw [landauScaleSq_eq_mul_div_rpow (β₀' := (11 / 3) * 3 - (2 / 3) * 5) (by norm_num)
    (by norm_num)]
  norm_num

/-- **The charm threshold of three-colour QCD.** Matching the one-loop couplings with three and
four active flavours at the charm mass `m_c²`, `Λ₃² = Λ₄² (m_c² / Λ₄²) ^ (2/27)`, that is
`Λ₃ = Λ₄ (m_c / Λ₄) ^ (2/27)`. -/
theorem landauScaleSq_beta0_suN_three_three {a mcsq : ℝ} :
    landauScaleSq (beta0 (suNColorFactors 3 3)) a mcsq =
      landauScaleSq (beta0 (suNColorFactors 3 4)) a mcsq *
        (mcsq / landauScaleSq (beta0 (suNColorFactors 3 4)) a mcsq) ^ (2 / 27 : ℝ) := by
  simp only [beta0_suNColorFactors]
  rw [landauScaleSq_eq_mul_div_rpow (β₀' := (11 / 3) * 3 - (2 / 3) * 4) (by norm_num)
    (by norm_num)]
  norm_num

/-- **`Λ₄ / Λ₅` in the charm and bottom masses.** Chain the charm and bottom thresholds of
three-colour QCD through common reference data: the coupling `a` at the charm mass `m_c²`, where
the three- and four-flavour couplings agree. The four-flavour coupling is run from `m_c²` to the
bottom mass `m_b²` and matched there to the five-flavour one. Then
`Λ₄² / Λ₅² = (m_b² / m_c²) ^ (2/23) (m_c² / Λ₃²) ^ (54/575)`, with `Λ₃²` and `Λ₄²` the Landau
scales referenced at `m_c²` and `Λ₅²` the one referenced at `m_b²`. That is
`Λ₄ / Λ₅ = (m_b / m_c) ^ (2/23) (m_c / Λ₃) ^ (54/575)`. -/
theorem landauScaleSq_beta0_suN_three_four_div_five {a mcsq mbsq : ℝ} (ha : a ≠ 0)
    (hmc : 0 < mcsq) (hmb : 0 < mbsq) :
    landauScaleSq (beta0 (suNColorFactors 3 4)) a mcsq /
        landauScaleSq (beta0 (suNColorFactors 3 5))
          (oneLoopA4LogScale (beta0 (suNColorFactors 3 4)) a (Real.log (mbsq / mcsq))) mbsq =
      (mbsq / mcsq) ^ (2 / 23 : ℝ) *
        (mcsq / landauScaleSq (beta0 (suNColorFactors 3 3)) a mcsq) ^ (54 / 575 : ℝ) := by
  rw [landauScaleSq_div_landauScaleSq_oneLoopA4LogScale (β₀ := beta0 (suNColorFactors 3 3))
    (by norm_num [beta0_suNColorFactors]) ha hmc hmb]
  norm_num [beta0_suNColorFactors]

end Evolution
end Factorization
end QFT
end EpsilonEridani
