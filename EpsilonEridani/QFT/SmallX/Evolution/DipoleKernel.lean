/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import EpsilonEridani.Mathematics.MeasureTheory.Integral.NormRpowExtensions
public import Mathlib.Topology.MetricSpace.Holder

/-!
# The leading-order dipole kernel and the real-virtual cancellation

In Mueller's dipole picture, leading-order BFKL evolution of the colour dipole amplitude
`N x y` acts by

```
(K N) x y = (αbar / (2 π)) ∫ d²z ‖x - y‖² / (‖x - z‖² ‖z - y‖²) (N x z + N z y - N x y).
```

A parent dipole `(x, y)` emits a soft gluon at the transverse position `z` and splits into the
two dipoles `(x, z)` and `(z, y)`. The *dipole kernel* `‖x - y‖² / (‖x - z‖² ‖z - y‖²)`
(`SmallX.dipoleKernel`), times `αbar / (2 π)`, is the emission rate per unit rapidity and per
unit transverse area; it is not normalisable. The *BFKL bracket*
`N x z + N z y - N x y` (`SmallX.bfklBracket`) is the scattering of the two daughter dipoles
(the real terms) minus that of the parent (the virtual term). The operator itself is
`SmallX.bfklOperator`.

The kernel is non-negative and behaves like `‖x - z‖⁻²` as `z → x` and like `‖z - y‖⁻²` as
`z → y`. Neither singularity is integrable in the transverse plane. The integral defining `K N`
therefore converges only through the *real-virtual cancellation*: for a colour-transparent
amplitude, `N x x = 0`, that is Hölder continuous of exponent `α > 0` with constant `C`, the
bracket is bounded by `2 C ‖x - z‖ ^ α` and by `2 C ‖y - z‖ ^ α`. It vanishes at both
singular points and makes the integrand `O(‖x - z‖ ^ (α - 2))` there, which is integrable in two
dimensions. At large `z` the kernel decays like `‖z‖⁻⁴`, which is integrable against an amplitude
that grows at most like a power `β < 2` of the dipole size. When the parent dipole scatters,
`N x y ≠ 0`, neither the real nor the virtual terms are integrable on their own, so the
cancellation is not an artefact of the estimate.

The operator vanishes on the diagonal, preserves the endpoint symmetry `N x y = N y x`, and has
the positive-minimum property: at a zero of a non-negative amplitude, `K N` is non-negative.
This last property is the generator-level form of positivity preservation.

See Mueller, *Nucl. Phys.* **B415** (1994) 373, for the dipole form of the BFKL equation, and
Kovchegov and Levin, *Quantum Chromodynamics at High Energy*, CUP 2012, ch. 4, for the kernel,
its singularities and their cancellation.

## Main definitions

- `SmallX.dipoleKernel`: the leading-order dipole kernel `‖x - y‖² / (‖x - z‖² ‖z - y‖²)`.
- `SmallX.bfklBracket`: the real-virtual combination `N x z + N z y - N x y`.
- `SmallX.bfklOperator`: the leading-order BFKL operator at fixed coupling `αbar`.

## Main results

- `SmallX.dipoleKernel_nonneg`, `SmallX.dipoleKernel_comm`: the kernel is non-negative and
  symmetric in the parent endpoints.
- `SmallX.dipoleKernel_le_div`, `SmallX.div_le_dipoleKernel`: for `δ ≤ ‖z - y‖ ≤ D`, the
  kernel is bounded above and below by multiples of `‖x - z‖⁻²`;
  `SmallX.div_le_dipoleKernel_of_norm_sub_le_half` gives the lower bound `4 / (9 ‖x - z‖²)`
  within half the dipole size of the quark.
- `SmallX.abs_bfklBracket_le_left`, `SmallX.abs_bfklBracket_le_right`: the bracket of a
  colour-transparent amplitude, `α`-Hölder near the endpoint on the slices through the parent
  endpoints, is `O(‖x - z‖ ^ α)` and `O(‖y - z‖ ^ α)`.
- `SmallX.abs_bfklBracket_le_one_add_rpow`: the bracket of an amplitude that grows at most like a
  power `β ≥ 0` of the dipole size on those slices grows at most like the power `β` of the distance
  to the quark.
- `SmallX.abs_bfklBracket_le`, `SmallX.continuous_bfklBracket`: the bracket of an amplitude
  bounded, resp. continuous, on those slices is bounded, resp. continuous, in the emission point;
  `SmallX.measurable_bfklBracket` is the measurable version.
- `SmallX.integrableOn_dipoleKernel_mul_ball`: the kernel times a function vanishing at the quark
  at a Hölder rate is integrable near the quark.
- `SmallX.integrableOn_dipoleKernel_mul_compl_union_ball`: the kernel times a function that grows
  at most like a power `β < 2` of the distance to the quark is integrable away from the two singular
  points; `SmallX.integrableOn_dipoleKernel_compl_union_ball` is the case of the kernel itself.
- `SmallX.integrable_dipoleKernel_mul_bfklBracket`: **the real-virtual cancellation**. For an
  amplitude that is colour-transparent at both endpoints, and whose slices through them are
  measurable, grow at most like a power `β < 2` of the dipole size, and are Hölder of positive
  exponent near the endpoints, the BFKL integrand is integrable over the whole transverse plane.
- `SmallX.not_integrableOn_dipoleKernel_mul_const` and
  `SmallX.not_integrableOn_dipoleKernel_mul_add`: whenever a non-degenerate parent dipole,
  `x ≠ y`, scatters, `N x y ≠ 0`, the virtual term is not integrable on any neighbourhood of
  the quark, and neither are the real terms for an amplitude that is colour-transparent at the
  quark, `N x x = 0`, and continuous there in each endpoint.
- `SmallX.bfklOperator_add`, `SmallX.bfklOperator_sub`, `SmallX.bfklOperator_neg`,
  `SmallX.bfklOperator_smul`: linearity of the operator.
- `SmallX.bfklOperator_self`, `SmallX.bfklOperator_comm`: the operator vanishes on the diagonal
  and preserves endpoint symmetry.
- `SmallX.bfklOperator_nonneg_of_apply_eq_zero`: the positive-minimum property.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open MeasureTheory Metric Set
open scoped NNReal Topology

/-! ### The dipole kernel -/

/-- The **leading-order dipole kernel** `‖x - y‖² / (‖x - z‖² ‖z - y‖²)`. Times `αbar / (2 π)`,
it is the rate per unit rapidity and per unit transverse area at which a dipole with quark at `x`
and antiquark at `y` emits a soft gluon at the transverse position `z`, splitting into the dipoles
`(x, z)` and `(z, y)`. At the singular points `z = x` and `z = y` the division by zero makes it
`0`. -/
def dipoleKernel (x y z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖x - y‖ ^ 2 / (‖x - z‖ ^ 2 * ‖z - y‖ ^ 2)

lemma dipoleKernel_def (x y z : EuclideanSpace ℝ (Fin 2)) :
    dipoleKernel x y z = ‖x - y‖ ^ 2 / (‖x - z‖ ^ 2 * ‖z - y‖ ^ 2) := (rfl)

/-- The dipole kernel is non-negative. -/
theorem dipoleKernel_nonneg (x y z : EuclideanSpace ℝ (Fin 2)) : 0 ≤ dipoleKernel x y z := by
  rw [dipoleKernel_def]
  positivity

/-- The dipole kernel is symmetric under exchange of the quark and the antiquark. -/
theorem dipoleKernel_comm (x y z : EuclideanSpace ℝ (Fin 2)) :
    dipoleKernel x y z = dipoleKernel y x z := by
  rw [dipoleKernel_def, dipoleKernel_def, norm_sub_rev x y, norm_sub_rev x z, norm_sub_rev z y,
    mul_comm]

/-- A dipole of zero size does not emit. -/
@[simp]
theorem dipoleKernel_self (x z : EuclideanSpace ℝ (Fin 2)) : dipoleKernel x x z = 0 := by
  simp [dipoleKernel_def]

/-- The dipole kernel vanishes, by the division-by-zero convention, at the quark. -/
@[simp]
theorem dipoleKernel_self_left (x y : EuclideanSpace ℝ (Fin 2)) : dipoleKernel x y x = 0 := by
  simp [dipoleKernel_def]

/-- The dipole kernel vanishes, by the division-by-zero convention, at the antiquark. -/
@[simp]
theorem dipoleKernel_self_right (x y : EuclideanSpace ℝ (Fin 2)) : dipoleKernel x y y = 0 := by
  simp [dipoleKernel_def]

/-- The dipole kernel is measurable in the emission point. -/
@[fun_prop]
theorem measurable_dipoleKernel (x y : EuclideanSpace ℝ (Fin 2)) :
    Measurable (dipoleKernel x y) := by
  unfold dipoleKernel
  fun_prop

/-- Away from the antiquark, the dipole kernel is bounded by the inverse square distance to the
quark: if `δ ≤ ‖z - y‖` with `δ > 0`, then `dipoleKernel x y z ≤ ‖x - y‖² / (δ² ‖x - z‖²)`. -/
theorem dipoleKernel_le_div {x y z : EuclideanSpace ℝ (Fin 2)} {δ : ℝ} (hδ : 0 < δ)
    (h : δ ≤ ‖z - y‖) : dipoleKernel x y z ≤ ‖x - y‖ ^ 2 / (δ ^ 2 * ‖x - z‖ ^ 2) := by
  rcases eq_or_ne x z with rfl | hxz
  · simp
  have hxz' : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
  rw [dipoleKernel_def, mul_comm (δ ^ 2)]
  gcongr

/-- Within distance `D` of the antiquark (but not at it), the dipole kernel is bounded below by
the inverse square distance to the quark: if `0 < ‖z - y‖ ≤ D`, then
`‖x - y‖² / (D² ‖x - z‖²) ≤ dipoleKernel x y z`. -/
theorem div_le_dipoleKernel {x y z : EuclideanSpace ℝ (Fin 2)} {D : ℝ} (hzy : 0 < ‖z - y‖)
    (h : ‖z - y‖ ≤ D) : ‖x - y‖ ^ 2 / (D ^ 2 * ‖x - z‖ ^ 2) ≤ dipoleKernel x y z := by
  rcases eq_or_ne x z with rfl | hxz
  · simp
  have hxz' : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
  rw [dipoleKernel_def, mul_comm (D ^ 2)]
  gcongr

/-- Near the quark, the dipole kernel is bounded below by the inverse square distance to the
quark: if `‖x - z‖ ≤ ‖x - y‖ / 2`, then `4 / (9 ‖x - z‖²) ≤ dipoleKernel x y z`. -/
theorem div_le_dipoleKernel_of_norm_sub_le_half {x y z : EuclideanSpace ℝ (Fin 2)}
    (h : ‖x - z‖ ≤ ‖x - y‖ / 2) : 4 / (9 * ‖x - z‖ ^ 2) ≤ dipoleKernel x y z := by
  rcases eq_or_ne x z with rfl | hxz
  · simp
  have ht : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
  have h₁ := dist_triangle_left z y x
  have h₂ := dist_triangle x z y
  simp only [dist_eq_norm] at h₁ h₂
  -- `0 < ‖x - y‖ / 2 ≤ ‖z - y‖ ≤ 3 ‖x - y‖ / 2`.
  have hker := div_le_dipoleKernel (x := x) (D := 3 * ‖x - y‖ / 2) (by linarith) (by linarith)
  convert hker using 1
  have : ‖x - y‖ ≠ 0 := by linarith
  field_simp
  ring

/-! ### The BFKL bracket -/

/-- The **BFKL bracket** `N x z + N z y - N x y`: the scattering amplitudes of the two daughter
dipoles `(x, z)` and `(z, y)` produced by a gluon emitted at `z` (the real terms), minus that of
the parent dipole `(x, y)` (the virtual term). -/
def bfklBracket (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  N x z + N z y - N x y

variable {N M : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}

lemma bfklBracket_def (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y z : EuclideanSpace ℝ (Fin 2)) : bfklBracket N x y z = N x z + N z y - N x y := (rfl)

/-- The bracket of the zero amplitude vanishes. -/
@[simp]
theorem bfklBracket_zero (x y z : EuclideanSpace ℝ (Fin 2)) :
    bfklBracket (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) x y z = 0 := by
  simp [bfklBracket_def]

@[simp]
theorem bfklBracket_add (N M : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y z : EuclideanSpace ℝ (Fin 2)) :
    bfklBracket (N + M) x y z = bfklBracket N x y z + bfklBracket M x y z := by
  simp only [bfklBracket_def, Pi.add_apply]
  ring

@[simp]
theorem bfklBracket_smul (c : ℝ) (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y z : EuclideanSpace ℝ (Fin 2)) : bfklBracket (c • N) x y z = c * bfklBracket N x y z := by
  simp only [bfklBracket_def, Pi.smul_apply, smul_eq_mul]
  ring

@[simp]
theorem bfklBracket_neg (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y z : EuclideanSpace ℝ (Fin 2)) : bfklBracket (-N) x y z = -bfklBracket N x y z := by
  simp only [bfklBracket_def, Pi.neg_apply]
  ring

@[simp]
theorem bfklBracket_sub (N M : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y z : EuclideanSpace ℝ (Fin 2)) :
    bfklBracket (N - M) x y z = bfklBracket N x y z - bfklBracket M x y z := by
  simp only [bfklBracket_def, Pi.sub_apply]
  ring

/-- For a symmetric amplitude the bracket is symmetric under exchange of the parent endpoints. -/
theorem bfklBracket_comm (hN : ∀ x y, N x y = N y x) (x y z : EuclideanSpace ℝ (Fin 2)) :
    bfklBracket N x y z = bfklBracket N y x z := by
  rw [bfklBracket_def, bfklBracket_def, hN x z, hN z y, hN x y]
  ring

/-- **The real-virtual cancellation at the quark.** For an amplitude whose slices `N x` and
`fun w ↦ N w y` through the parent endpoints are Hölder continuous of exponent `α` with constant
`C` on a set `s` containing the quark, and which is colour-transparent at the quark, `N x x = 0`,
the bracket vanishes at `z = x` at the rate `|N x z + N z y - N x y| ≤ 2 C ‖x - z‖ ^ α` for
`z ∈ s`. -/
theorem abs_bfklBracket_le_left {C α : ℝ≥0} {x y z : EuclideanSpace ℝ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hx : HolderOnWith C α (N x) s)
    (hy : HolderOnWith C α (fun w ↦ N w y) s) (hdiag : N x x = 0) (hxs : x ∈ s) (hzs : z ∈ s) :
    |bfklBracket N x y z| ≤ 2 * C * ‖x - z‖ ^ (α : ℝ) := by
  have h₁ := hx.dist_le hxs hzs
  have h₂ := hy.dist_le hxs hzs
  rw [Real.dist_eq, hdiag, zero_sub, abs_neg, dist_eq_norm] at h₁
  rw [Real.dist_eq, dist_eq_norm] at h₂
  rw [show bfklBracket N x y z = N x z - (N x y - N z y) by rw [bfklBracket_def]; ring]
  linarith [abs_sub (N x z) (N x y - N z y)]

/-- **The real-virtual cancellation at the antiquark.** For an amplitude whose slices `N x` and
`fun w ↦ N w y` through the parent endpoints are Hölder continuous of exponent `α` with constant
`C` on a set `s` containing the antiquark, and which is colour-transparent at the antiquark,
`N y y = 0`, the bracket vanishes at `z = y` at the rate
`|N x z + N z y - N x y| ≤ 2 C ‖y - z‖ ^ α` for `z ∈ s`. -/
theorem abs_bfklBracket_le_right {C α : ℝ≥0} {x y z : EuclideanSpace ℝ (Fin 2)}
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hx : HolderOnWith C α (N x) s)
    (hy : HolderOnWith C α (fun w ↦ N w y) s) (hdiag : N y y = 0) (hys : y ∈ s) (hzs : z ∈ s) :
    |bfklBracket N x y z| ≤ 2 * C * ‖y - z‖ ^ (α : ℝ) := by
  -- The quark-side bound for the amplitude with its endpoints exchanged, at the dipole `(y, x)`.
  have h := abs_bfklBracket_le_left (N := fun a b ↦ N b a) hy hx hdiag hys hzs
  rwa [show bfklBracket (fun a b ↦ N b a) y x z = bfklBracket N x y z by
    simp only [bfklBracket_def]; ring] at h

/-- The bracket of an amplitude whose slices through the parent endpoints grow at most like the
power `β ≥ 0` of the dipole size grows at most like the power `β` of the distance to the quark. -/
theorem abs_bfklBracket_le_one_add_rpow {B β : ℝ} (hβ : 0 ≤ β)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : ∀ z, |N x z| ≤ B * (1 + ‖x - z‖) ^ β)
    (hy : ∀ z, |N z y| ≤ B * (1 + ‖z - y‖) ^ β) (z : EuclideanSpace ℝ (Fin 2)) :
    |bfklBracket N x y z| ≤ 3 * (B * (1 + ‖x - y‖) ^ β) * (1 + ‖x - z‖) ^ β := by
  have hB : 0 ≤ B := by simpa using (abs_nonneg _).trans (hx x)
  -- Each of the three dipole sizes `r` satisfies `1 + r ≤ (1 + ‖x - y‖) (1 + ‖x - z‖)`.
  have hsize {r : ℝ} (hr : 0 ≤ r) (h : 1 + r ≤ (1 + ‖x - y‖) * (1 + ‖x - z‖)) :
      B * (1 + r) ^ β ≤ B * (1 + ‖x - y‖) ^ β * (1 + ‖x - z‖) ^ β := by
    rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    gcongr
  have hzy : ‖z - y‖ ≤ ‖x - z‖ + ‖x - y‖ := by
    simpa [dist_eq_norm] using dist_triangle_left z y x
  have hprod : 0 ≤ ‖x - y‖ * ‖x - z‖ := by positivity
  have h₁ := abs_le.1 ((hx z).trans (hsize (norm_nonneg _) (by linarith [norm_nonneg (x - y)])))
  have h₂ := abs_le.1 ((hy z).trans (hsize (norm_nonneg _) (by linarith)))
  have h₃ := abs_le.1 ((hx y).trans (hsize (norm_nonneg _) (by linarith [norm_nonneg (x - z)])))
  rw [bfklBracket_def, abs_le]
  constructor <;> linarith

/-- The bracket of an amplitude whose slices `N x` and `fun w ↦ N w y` through the parent
endpoints are bounded by `B` is bounded by `3 B`. -/
theorem abs_bfklBracket_le {B : ℝ} {x y : EuclideanSpace ℝ (Fin 2)} (hx : ∀ z, |N x z| ≤ B)
    (hy : ∀ z, |N z y| ≤ B) (z : EuclideanSpace ℝ (Fin 2)) : |bfklBracket N x y z| ≤ 3 * B := by
  simpa using abs_bfklBracket_le_one_add_rpow le_rfl (by simpa using hx) (by simpa using hy) z

/-- The bracket of an amplitude whose slices `N x` and `fun w ↦ N w y` through the parent
endpoints are continuous is continuous in the emission point. -/
theorem continuous_bfklBracket {x y : EuclideanSpace ℝ (Fin 2)} (hx : Continuous (N x))
    (hy : Continuous fun w ↦ N w y) : Continuous (bfklBracket N x y) :=
  (hx.add hy).sub continuous_const

/-- The bracket of an amplitude whose slices `N x` and `fun w ↦ N w y` through the parent
endpoints are measurable is measurable in the emission point. -/
theorem measurable_bfklBracket {x y : EuclideanSpace ℝ (Fin 2)} (hx : Measurable (N x))
    (hy : Measurable fun w ↦ N w y) : Measurable (bfklBracket N x y) :=
  (hx.add hy).sub measurable_const

/-! ### Integrability of the BFKL integrand -/

/-- **Integrability near the quark.** The dipole kernel times a function vanishing at the quark
at the Hölder rate `|g z| ≤ C ‖x - z‖ ^ α`, `α > 0`, is integrable on every ball about the quark
that stays away from the antiquark: there the product is
`O(‖x - z‖ ^ (α - 2))`, which is integrable in two dimensions. -/
theorem integrableOn_dipoleKernel_mul_ball {x y : EuclideanSpace ℝ (Fin 2)} {δ : ℝ}
    (hδ : δ < ‖x - y‖) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (ball x δ))) {C α : ℝ} (hC : 0 ≤ C)
    (hα : 0 < α) (hb : ∀ z ∈ ball x δ, |g z| ≤ C * ‖x - z‖ ^ α) :
    IntegrableOn (fun z ↦ dipoleKernel x y z * g z) (ball x δ) := by
  set c := ‖x - y‖ ^ 2 / (‖x - y‖ - δ) ^ 2
  have hint : IntegrableOn (fun z ↦ c * C * ‖x - z‖ ^ (α - 2)) (ball x δ) :=
    (TauCeti.integrableOn_norm_sub_rpow_ball (by simp; linarith) x).const_mul _
  refine hint.mono' ((measurable_dipoleKernel x y).aestronglyMeasurable.restrict.mul hg) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  rcases eq_or_ne x z with rfl | hxz
  · rw [dipoleKernel_self_left, zero_mul, norm_zero]
    positivity
  have ht : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
  -- Away from the antiquark: `‖z - y‖ ≥ ‖x - y‖ - ‖z - x‖ ≥ ‖x - y‖ - δ > 0`.
  have hzy : ‖x - y‖ - δ ≤ ‖z - y‖ := by
    have := dist_triangle_left x y z
    rw [mem_ball] at hz
    simp only [dist_eq_norm] at this hz
    linarith
  have hker := dipoleKernel_le_div (x := x) (sub_pos.2 hδ) hzy
  rw [div_mul_eq_div_div] at hker
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dipoleKernel_nonneg x y z)]
  calc dipoleKernel x y z * |g z| ≤ c / ‖x - z‖ ^ 2 * (C * ‖x - z‖ ^ α) :=
        mul_le_mul hker (hb z hz) (abs_nonneg _) (by positivity)
    _ = c * C * ‖x - z‖ ^ (α - 2) := by
        rw [Real.rpow_sub ht, Real.rpow_two]
        ring

/-- **Integrability away from the singular points.** Outside balls of any positive radius about
the quark and the antiquark, the dipole kernel times a function of growth `|g z| ≤ C ‖x - z‖ ^ β`,
`β < 2`, is integrable: the kernel decays like `‖z‖⁻⁴` at large `z`. -/
theorem integrableOn_dipoleKernel_mul_compl_union_ball {x y : EuclideanSpace ℝ (Fin 2)} {δ : ℝ}
    (hδ : 0 < δ) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (ball x δ ∪ ball y δ)ᶜ)) {C β : ℝ} (hβ : β < 2)
    (hb : ∀ z ∈ (ball x δ ∪ ball y δ)ᶜ, |g z| ≤ C * ‖x - z‖ ^ β) :
    IntegrableOn (fun z ↦ dipoleKernel x y z * g z) (ball x δ ∪ ball y δ)ᶜ := by
  set c := ‖x - y‖ / δ + 1
  have hc : 0 < c := by positivity
  have hpow : IntegrableOn (fun z ↦ ‖x - z‖ ^ (β - 4)) (closedBall x (δ / 2))ᶜ :=
    (TauCeti.integrableOn_norm_sub_rpow_compl_closedBall_iff (half_pos hδ) x).2
      (by simp; linarith)
  have hsub : (ball x δ ∪ ball y δ)ᶜ ⊆ (closedBall x (δ / 2))ᶜ :=
    compl_subset_compl.2 (subset_union_of_subset_left
      (closedBall_subset_ball (half_lt_self hδ)) _)
  refine ((hpow.mono_set hsub).const_mul (‖x - y‖ ^ 2 * c ^ 2 * C)).mono'
    ((measurable_dipoleKernel x y).aestronglyMeasurable.restrict.mul hg) ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball.union measurableSet_ball).compl] with z hz
  have hgz := hb z hz
  simp only [compl_union, mem_inter_iff, mem_compl_iff, mem_ball, not_lt, dist_eq_norm] at hz
  obtain ⟨hzx, hzy⟩ := hz
  rw [norm_sub_rev] at hzx
  have ht : 0 < ‖x - z‖ := hδ.trans_le hzx
  -- `‖x - z‖ ≤ ‖x - y‖ + ‖z - y‖ ≤ (‖x - y‖ / δ + 1) ‖z - y‖`, since `δ ≤ ‖z - y‖`.
  have h3 : ‖x - z‖ / c ≤ ‖z - y‖ := by
    rw [div_le_iff₀ hc]
    have h₁ := dist_triangle_right x z y
    simp only [dist_eq_norm] at h₁
    have h₂ : ‖x - y‖ / δ * δ ≤ ‖x - y‖ / δ * ‖z - y‖ := by gcongr
    rw [div_mul_cancel₀ _ hδ.ne'] at h₂
    linarith
  have hker := dipoleKernel_le_div (x := x) (by positivity) h3
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dipoleKernel_nonneg x y z)]
  calc dipoleKernel x y z * |g z|
      ≤ ‖x - y‖ ^ 2 / ((‖x - z‖ / c) ^ 2 * ‖x - z‖ ^ 2) * (C * ‖x - z‖ ^ β) :=
        mul_le_mul hker hgz (abs_nonneg _) (by positivity)
    _ = ‖x - y‖ ^ 2 * c ^ 2 * C * ‖x - z‖ ^ (β - 4) := by
        rw [Real.rpow_sub ht, Real.rpow_ofNat]
        field_simp

/-- Outside balls of any positive radius about the quark and the antiquark, the dipole kernel is
integrable. -/
theorem integrableOn_dipoleKernel_compl_union_ball (x y : EuclideanSpace ℝ (Fin 2)) {δ : ℝ}
    (hδ : 0 < δ) : IntegrableOn (dipoleKernel x y) (ball x δ ∪ ball y δ)ᶜ := by
  simpa using integrableOn_dipoleKernel_mul_compl_union_ball (x := x) (y := y) (g := fun _ ↦ 1)
    (C := 1) (β := 0) hδ aestronglyMeasurable_const two_pos (by simp)

/-- **The real-virtual cancellation.** For an amplitude whose slices `N x` and `fun w ↦ N w y`
through the parent endpoints are measurable, grow at most like a power `β < 2` of the dipole size,
and are Hölder continuous of positive exponent on a neighbourhood `s` of both endpoints, and which
is colour-transparent at both endpoints, `N x x = N y y = 0`, the leading-order BFKL integrand
`‖x - y‖² / (‖x - z‖² ‖z - y‖²) (N x z + N z y - N x y)` is integrable over the transverse plane.
The singularities of the kernel at `z = x` and `z = y` are cancelled by the vanishing of the
bracket there, and the `‖z‖⁻⁴` decay of the kernel controls large `z`. Bounded amplitudes are the
case `β = 0`. -/
theorem integrable_dipoleKernel_mul_bfklBracket {C α : ℝ≥0} {B β : ℝ} (hα : 0 < α)
    {x y : EuclideanSpace ℝ (Fin 2)} {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hx : HolderOnWith C α (N x) s) (hy : HolderOnWith C α (fun w ↦ N w y) s)
    (hxs : s ∈ 𝓝 x) (hys : s ∈ 𝓝 y) (hmx : AEStronglyMeasurable (N x))
    (hmy : AEStronglyMeasurable fun w ↦ N w y) (hβ : β < 2)
    (hBx : ∀ z, |N x z| ≤ B * (1 + ‖x - z‖) ^ β) (hBy : ∀ z, |N z y| ≤ B * (1 + ‖z - y‖) ^ β)
    (hxx : N x x = 0) (hyy : N y y = 0) :
    Integrable (fun z ↦ dipoleKernel x y z * bfklBracket N x y z) := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  obtain ⟨ρx, hρx, hρxs⟩ := Metric.mem_nhds_iff.1 hxs
  obtain ⟨ρy, hρy, hρys⟩ := Metric.mem_nhds_iff.1 hys
  -- A radius below half the dipole size whose balls about both endpoints lie in `s`.
  set δ := min (‖x - y‖ / 2) (min ρx ρy)
  have hδ : 0 < δ := lt_min (half_pos hr) (lt_min hρx hρy)
  have hδr : δ < ‖x - y‖ := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hδx : ball x δ ⊆ s :=
    (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hρxs
  have hδy : ball y δ ⊆ s :=
    (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hρys
  have hbr : AEStronglyMeasurable (bfklBracket N x y) :=
    (hmx.add hmy).sub aestronglyMeasurable_const
  -- Split the plane into the balls of radius `δ` about the two endpoints and their complement.
  rw [← integrableOn_univ, ← union_compl_self (ball x δ ∪ ball y δ)]
  refine (IntegrableOn.union ?_ ?_).union ?_
  · exact integrableOn_dipoleKernel_mul_ball hδr hbr.restrict (by positivity)
      (NNReal.coe_pos.2 hα)
      (fun z hz ↦ abs_bfklBracket_le_left hx hy hxx (hδx (mem_ball_self hδ)) (hδx hz))
  · -- Near the antiquark, by the symmetry of the kernel.
    have h := integrableOn_dipoleKernel_mul_ball (x := y) (y := x) (δ := δ)
      (by rwa [norm_sub_rev]) hbr.restrict (by positivity) (NNReal.coe_pos.2 hα)
      (fun z hz ↦ abs_bfklBracket_le_right hx hy hyy (hδy (mem_ball_self hδ)) (hδy hz))
    exact h.congr_fun (fun z _ ↦ by rw [dipoleKernel_comm]) measurableSet_ball
  · -- Away from the endpoints, where `1 + ‖x - z‖` is at most a multiple of `‖x - z‖`. A negative
    -- power `β` may be replaced by `0`.
    have hB : 0 ≤ B := by simpa using (abs_nonneg _).trans (hBx x)
    have hmono {t : ℝ} (ht : 0 ≤ t) : B * (1 + t) ^ β ≤ B * (1 + t) ^ max β 0 := by
      gcongr
      · linarith
      · exact le_max_left β 0
    refine integrableOn_dipoleKernel_mul_compl_union_ball hδ hbr.restrict (β := max β 0)
      (C := 3 * (B * (1 + ‖x - y‖) ^ max β 0) * (1 / δ + 1) ^ max β 0)
      (max_lt hβ two_pos) fun z hz ↦ ?_
    have hzx : δ ≤ ‖x - z‖ := by
      simp only [compl_union, mem_inter_iff, mem_compl_iff, mem_ball, not_lt] at hz
      rw [← dist_eq_norm, dist_comm]
      exact hz.1
    have hle : 1 + ‖x - z‖ ≤ (1 / δ + 1) * ‖x - z‖ := by
      rw [add_mul, one_mul, one_div_mul_eq_div]
      gcongr
      exact (one_le_div hδ).2 hzx
    refine (abs_bfklBracket_le_one_add_rpow (le_max_right β 0)
      (fun z ↦ (hBx z).trans (hmono (norm_nonneg _)))
      (fun z ↦ (hBy z).trans (hmono (norm_nonneg _))) z).trans ?_
    rw [mul_assoc _ ((1 / δ + 1) ^ max β 0), ← Real.mul_rpow (by positivity) (by positivity)]
    gcongr

/-! ### The separate divergences -/

/-- For a non-degenerate dipole, `x ≠ y`, the singularity of the dipole kernel at the quark is
not integrable, on any neighbourhood of the quark, against any function that is continuous and
non-zero there. -/
theorem not_integrableOn_dipoleKernel_mul_of_continuousAt {x y : EuclideanSpace ℝ (Fin 2)}
    (hxy : x ≠ y) {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContinuousAt g x) (hgx : g x ≠ 0)
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : s ∈ 𝓝 x) :
    ¬IntegrableOn (fun z ↦ dipoleKernel x y z * g z) s := by
  intro hint
  have hr : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hgx' : 0 < |g x| := abs_pos.2 hgx
  obtain ⟨ε, hε, hεg⟩ := Metric.continuousAt_iff.1 hg (|g x| / 2) (half_pos hgx')
  obtain ⟨ρ₀, hρ₀, hρ₀s⟩ := Metric.mem_nhds_iff.1 hs
  set ρ := min ε (min (‖x - y‖ / 2) ρ₀) with hρ_def
  have hρ : 0 < ρ := lt_min hε (lt_min (half_pos hr) hρ₀)
  have hρs : ball x ρ ⊆ s :=
    (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))).trans hρ₀s
  -- On `ball x ρ`, `‖x - z‖⁻² ≤ (9 / (2 |g x|)) ‖dipoleKernel x y z * g z‖`, which would make
  -- `‖x - z‖⁻²` integrable near `x`.
  have hpow : IntegrableOn (fun z ↦ ‖x - z‖ ^ (-2 : ℝ)) (ball x ρ) := by
    refine ((hint.mono_set hρs).norm.const_mul (9 / (2 * |g x|))).mono'
      (by fun_prop : Measurable fun z ↦ ‖x - z‖ ^ (-2 : ℝ)).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne x z with rfl | hxz
    · simp only [sub_self, norm_zero]
      rw [Real.zero_rpow (by norm_num)]
      positivity
    have ht : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
    rw [mem_ball] at hz
    have hzx : ‖x - z‖ ≤ ‖x - y‖ / 2 := by
      rw [← dist_eq_norm, dist_comm]
      exact hz.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hgz : |g x| / 2 ≤ |g z| := by
      have := hεg (hz.trans_le (min_le_left _ _))
      rw [Real.dist_eq] at this
      have := abs_sub_abs_le_abs_sub (g x) (g z)
      rw [abs_sub_comm] at this
      linarith
    have hker := div_le_dipoleKernel_of_norm_sub_le_half hzx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dipoleKernel_nonneg x y z),
      Real.rpow_neg ht.le, Real.rpow_two]
    calc (‖x - z‖ ^ 2)⁻¹ = 9 / (2 * |g x|) * (4 / (9 * ‖x - z‖ ^ 2) * (|g x| / 2)) := by
          field_simp
          ring
      _ ≤ 9 / (2 * |g x|) * (dipoleKernel x y z * |g z|) := by
          gcongr
          exact dipoleKernel_nonneg x y z
  have := (TauCeti.integrableOn_norm_rpow_ball_iff hρ).1
    ((TauCeti.integrableOn_norm_sub_rpow_ball_iff_integrableOn_norm_rpow_ball x).1 hpow)
  rw [finrank_euclideanSpace_fin, Nat.cast_ofNat] at this
  exact lt_irrefl _ this

/-- **The virtual term diverges.** If a non-degenerate parent dipole, `x ≠ y`, scatters,
`N x y ≠ 0`, then the virtual term `‖x - y‖² / (‖x - z‖² ‖z - y‖²) N x y` is not integrable on
any neighbourhood of the quark. -/
theorem not_integrableOn_dipoleKernel_mul_const {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (hN : N x y ≠ 0) {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : s ∈ 𝓝 x) :
    ¬IntegrableOn (fun z ↦ dipoleKernel x y z * N x y) s :=
  not_integrableOn_dipoleKernel_mul_of_continuousAt hxy continuousAt_const hN hs

/-- **The real terms diverge.** For a colour-transparent amplitude continuous in each endpoint
at the quark, if a non-degenerate parent dipole, `x ≠ y`, scatters, `N x y ≠ 0`, then the
real-emission term `‖x - y‖² / (‖x - z‖² ‖z - y‖²) (N x z + N z y)` is not integrable on any
neighbourhood of the quark: as `z → x` the daughter amplitudes tend to `N x x + N x y = N x y`. -/
theorem not_integrableOn_dipoleKernel_mul_add {x y : EuclideanSpace ℝ (Fin 2)} (hxy : x ≠ y)
    (h₁ : ContinuousAt (N x) x) (h₂ : ContinuousAt (fun z ↦ N z y) x) (hdiag : N x x = 0)
    (hN : N x y ≠ 0) {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : s ∈ 𝓝 x) :
    ¬IntegrableOn (fun z ↦ dipoleKernel x y z * (N x z + N z y)) s :=
  not_integrableOn_dipoleKernel_mul_of_continuousAt hxy (h₁.add h₂) (by simpa [hdiag] using hN)
    hs

/-! ### The leading-order BFKL operator -/

/-- The **leading-order BFKL operator** at fixed coupling `αbar = α_s N_c / π`:
`(K N) x y = (αbar / (2 π)) ∫ d²z ‖x - y‖² / (‖x - z‖² ‖z - y‖²) (N x z + N z y - N x y)`.
The integral is a Bochner integral, and is meaningful when the integrand is integrable, which
`SmallX.integrable_dipoleKernel_mul_bfklBracket` guarantees for colour-transparent, Hölder
continuous amplitudes that grow at most like a power `β < 2` of the dipole size. When the integrand
is not integrable, the Bochner integral, and hence this definition, returns the junk value `0`
rather than the divergent physical integral; lemmas such as `SmallX.bfklOperator_neg` and
`SmallX.bfklOperator_smul` hold without integrability hypotheses only because of this
convention. -/
def bfklOperator (αbar : ℝ) (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  αbar / (2 * Real.pi) * ∫ z, dipoleKernel x y z * bfklBracket N x y z

lemma bfklOperator_def (αbar : ℝ) (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    bfklOperator αbar N x y =
      αbar / (2 * Real.pi) * ∫ z, dipoleKernel x y z * bfklBracket N x y z := (rfl)

/-- The BFKL operator is additive on amplitudes whose BFKL integrands are integrable. -/
theorem bfklOperator_add (αbar : ℝ) {x y : EuclideanSpace ℝ (Fin 2)}
    (hN : Integrable fun z ↦ dipoleKernel x y z * bfklBracket N x y z)
    (hM : Integrable fun z ↦ dipoleKernel x y z * bfklBracket M x y z) :
    bfklOperator αbar (N + M) x y = bfklOperator αbar N x y + bfklOperator αbar M x y := by
  simp only [bfklOperator_def, bfklBracket_add, mul_add, integral_add hN hM]

/-- The BFKL operator maps differences to differences on amplitudes whose BFKL integrands are
integrable. -/
theorem bfklOperator_sub (αbar : ℝ) {x y : EuclideanSpace ℝ (Fin 2)}
    (hN : Integrable fun z ↦ dipoleKernel x y z * bfklBracket N x y z)
    (hM : Integrable fun z ↦ dipoleKernel x y z * bfklBracket M x y z) :
    bfklOperator αbar (N - M) x y = bfklOperator αbar N x y - bfklOperator αbar M x y := by
  simp only [bfklOperator_def, bfklBracket_sub, mul_sub, integral_sub hN hM]

/-- The BFKL operator commutes with negation of the amplitude. -/
@[simp]
theorem bfklOperator_neg (αbar : ℝ) (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) : bfklOperator αbar (-N) x y = -bfklOperator αbar N x y := by
  simp only [bfklOperator_def, bfklBracket_neg, mul_neg, integral_neg]

/-- The BFKL operator annihilates the zero amplitude. -/
@[simp]
theorem bfklOperator_zero (αbar : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    bfklOperator αbar (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ) x y = 0 := by
  simp [bfklOperator_def]

/-- The BFKL operator is homogeneous. -/
@[simp]
theorem bfklOperator_smul (αbar c : ℝ)
    (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    bfklOperator αbar (c • N) x y = c * bfklOperator αbar N x y := by
  simp only [bfklOperator_def, bfklBracket_smul, mul_left_comm _ c, integral_const_mul]

/-- The BFKL operator vanishes on the diagonal: a dipole of zero size does not evolve. This
is the linear condition under which evolution can preserve colour transparency. -/
@[simp]
theorem bfklOperator_self (αbar : ℝ)
    (N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : bfklOperator αbar N x x = 0 := by
  simp [bfklOperator_def]

/-- The BFKL operator preserves the symmetry of an amplitude under exchange of the endpoints. -/
theorem bfklOperator_comm (αbar : ℝ) (hN : ∀ x y, N x y = N y x)
    (x y : EuclideanSpace ℝ (Fin 2)) : bfklOperator αbar N x y = bfklOperator αbar N y x := by
  simp only [bfklOperator_def, dipoleKernel_comm x y, bfklBracket_comm hN x y]

/-- **The positive-minimum property.** At a zero `(x, y)` of an amplitude that is non-negative on
the slices `N x` and `fun w ↦ N w y`, the BFKL operator at non-negative coupling is
non-negative: there the virtual term vanishes and only the non-negative real terms remain. -/
theorem bfklOperator_nonneg_of_apply_eq_zero {αbar : ℝ} (hαbar : 0 ≤ αbar)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : ∀ z, 0 ≤ N x z) (hy : ∀ z, 0 ≤ N z y)
    (hxy : N x y = 0) : 0 ≤ bfklOperator αbar N x y := by
  rw [bfklOperator_def]
  refine mul_nonneg (by positivity) (integral_nonneg fun z ↦ ?_)
  rw [bfklBracket_def, hxy, sub_zero]
  exact mul_nonneg (dipoleKernel_nonneg x y z) (add_nonneg (hx z) (hy z))

end SmallX
end QFT
end EpsilonEridani
