/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.DataStructures.Matrix.UnitaryTrace
public import EpsilonEridani.QFT.SmallX.Dipole.Operator
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Quantitative colour transparency

A point-like colour dipole does not scatter: `S U x x = 1` for every Wilson-line configuration
(`SmallX.dipoleS_self`). This file makes the statement quantitative, so that a small dipole
scatters weakly, at a rate set by the transverse regularity of the configuration.

The starting point is an exact identity. For a single configuration the unaveraged dipole
amplitude is the squared Frobenius distance between the two Wilson lines,

```
1 - S U x y = ‖U(x) - U(y)‖² / (2 N_c),
```

because both lines are unitary. Hence:

* if the configuration is Hölder continuous of exponent `α` with constant `C` in the Frobenius
  norm, then `1 - S U x y ≤ C² ‖x - y‖^(2α) / (2 N_c)`, so the amplitude is
  `O(‖x - y‖^(2α))` as `y → x`;
* if the configuration is differentiable at `x`, with derivative `L`, the leading behaviour is
  quadratic in the dipole size `r = y - x`:
  `1 - S U x y = ‖L r‖² / (2 N_c) + o(‖r‖²)`.

The exponent doubles because the amplitude is quadratic in the difference of the two lines. The
estimates hold configuration by configuration, before any averaging. In the Hölder bound the
constant depends on the configuration only through its Hölder constant `C`.

Hölder continuity and the derivative of a configuration are taken with respect to the Frobenius
norm on matrices, through `open scoped Matrix.Norms.Frobenius`. On `N_c × N_c` matrices the other
matrix norms Mathlib provides — the elementwise sup norm (`Matrix.Norms.Elementwise`), the `L^∞`
operator norm (`Matrix.Norms.Operator`) and the `L²` operator norm (`Matrix.Norms.L2Operator`) —
are equivalent to it up to factors depending only on `N_c`.

See Kovchegov and Levin, *Quantum Chromodynamics at High Energy*, CUP 2012, ch. 4, and Mueller,
*Nucl. Phys.* **B415** (1994) 373, for colour transparency of small dipoles and its quadratic
behaviour in the dipole size.

## Main results

- `SmallX.one_sub_dipoleS_eq_norm_sub_sq_div`: `1 - S U x y = ‖U(x) - U(y)‖² / (2 N_c)`.
- `SmallX.one_sub_dipoleS_le_of_holderOnWith`: the Hölder bound
  `1 - S U x y ≤ C² ‖x - y‖^(2α) / (2 N_c)`.
- `SmallX.isBigO_one_sub_dipoleS_of_holderOnWith`: the amplitude is `O(‖y - x‖^(2α))` as `y → x`
  when the configuration is `α`-Hölder near `x`.
- `SmallX.isLittleO_one_sub_dipoleS_sub_norm_sq_div_of_hasFDerivAt`: for a configuration
  differentiable at `x` with derivative `L`, `1 - S U x y - ‖L (y - x)‖² / (2 N_c) = o(‖y - x‖²)`.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open Matrix Filter Topology Asymptotics
open scoped NNReal Matrix.Norms.Frobenius

variable {Nc : ℕ}

/-- The unaveraged dipole amplitude of a configuration is the squared Frobenius distance between
its two Wilson lines, `1 - S U x y = ‖U(x) - U(y)‖² / (2 N_c)`. -/
theorem one_sub_dipoleS_eq_norm_sub_sq_div [NeZero Nc] (U : WilsonConfiguration Nc)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    1 - dipoleS U x y = ‖(U x : Matrix (Fin Nc) (Fin Nc) ℂ) - U y‖ ^ 2 / (2 * Nc) := by
  have hNc : (Nc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Nc)
  rw [frobenius_norm_sub_sq_of_mem_unitaryGroup (U x).property (U y).property, dipoleS_def,
    Fintype.card_fin, star_eq_conjTranspose]
  field_simp
  simp only [RCLike.re_to_complex]

/-- **Hölder colour transparency.** If a configuration is Hölder continuous of exponent `α` with
constant `C` on a set `s`, in the Frobenius norm, then for endpoints `x, y ∈ s` the unaveraged
dipole amplitude obeys `1 - S U x y ≤ C² ‖x - y‖^(2α) / (2 N_c)`. -/
theorem one_sub_dipoleS_le_of_holderOnWith [NeZero Nc] {U : WilsonConfiguration Nc} {C α : ℝ≥0}
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hU : HolderOnWith C α U s)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ s) (hy : y ∈ s) :
    1 - dipoleS U x y ≤ C ^ 2 * dist x y ^ (2 * (α : ℝ)) / (2 * Nc) := by
  have hdist := hU.dist_le hx hy
  rw [Subtype.dist_eq, dist_eq_norm] at hdist
  calc 1 - dipoleS U x y = ‖(U x : Matrix (Fin Nc) (Fin Nc) ℂ) - U y‖ ^ 2 / (2 * Nc) :=
        one_sub_dipoleS_eq_norm_sub_sq_div U x y
    _ ≤ (C * dist x y ^ (α : ℝ)) ^ 2 / (2 * Nc) := by gcongr
    _ = C ^ 2 * dist x y ^ (2 * (α : ℝ)) / (2 * Nc) := by
        rw [mul_pow, ← Real.rpow_mul_natCast dist_nonneg, mul_comm (α : ℝ)]
        push_cast
        ring

/-- **Hölder colour transparency**, asymptotic form: if a configuration is Hölder continuous of
exponent `α` on a neighbourhood of `x`, in the Frobenius norm, then the unaveraged dipole
amplitude is `O(‖y - x‖^(2α))` as `y → x`. -/
theorem isBigO_one_sub_dipoleS_of_holderOnWith [NeZero Nc] {U : WilsonConfiguration Nc}
    {C α : ℝ≥0} {s : Set (EuclideanSpace ℝ (Fin 2))} (hU : HolderOnWith C α U s)
    {x : EuclideanSpace ℝ (Fin 2)} (hs : s ∈ 𝓝 x) :
    (fun y => 1 - dipoleS U x y) =O[𝓝 x] fun y => ‖y - x‖ ^ (2 * (α : ℝ)) := by
  refine IsBigO.of_bound (C ^ 2 / (2 * Nc)) ?_
  filter_upwards [hs] with y hy
  rw [Real.norm_of_nonneg (one_sub_dipoleS_mem_Icc U x y).1, Real.norm_of_nonneg (by positivity),
    ← dist_eq_norm']
  exact (one_sub_dipoleS_le_of_holderOnWith hU (mem_of_mem_nhds hs) hy).trans_eq (by ring)

/-- **Colour transparency of a smooth configuration.** If a configuration is differentiable at
`x`, with derivative `L` in the Frobenius norm, then the unaveraged dipole amplitude is quadratic
in the dipole size `r = y - x` to leading order: `1 - S U x y = ‖L r‖² / (2 N_c) + o(‖r‖²)`. -/
theorem isLittleO_one_sub_dipoleS_sub_norm_sq_div_of_hasFDerivAt [NeZero Nc]
    {U : WilsonConfiguration Nc} {x : EuclideanSpace ℝ (Fin 2)}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Matrix (Fin Nc) (Fin Nc) ℂ}
    (hU : HasFDerivAt (fun z => (U z : Matrix (Fin Nc) (Fin Nc) ℂ)) L x) :
    (fun y => 1 - dipoleS U x y - ‖L (y - x)‖ ^ 2 / (2 * Nc)) =o[𝓝 x]
      fun y => ‖y - x‖ ^ 2 := by
  -- The increment `a y = U(y) - U(x)` and its linearisation `b y = L (y - x)` are both
  -- `O(‖y - x‖)`, and they differ by `o(‖y - x‖)`; the difference of their squared norms is at
  -- most `‖a - b‖ (‖a‖ + ‖b‖)`, hence `o(‖y - x‖²)`.
  set a : EuclideanSpace ℝ (Fin 2) → Matrix (Fin Nc) (Fin Nc) ℂ :=
    fun y => (U y : Matrix (Fin Nc) (Fin Nc) ℂ) - U x
  set b : EuclideanSpace ℝ (Fin 2) → Matrix (Fin Nc) (Fin Nc) ℂ := fun y => L (y - x)
  have hab : (fun y => ‖a y - b y‖ * (‖a y‖ + ‖b y‖)) =o[𝓝 x]
      fun y => ‖y - x‖ * ‖y - x‖ :=
    (hasFDerivAt_iff_isLittleO.mp hU).norm_norm.mul_isBigO
      (hU.isBigO_sub.norm_norm.add (L.isBigO_sub (𝓝 x) x).norm_norm)
  refine IsBigO.trans_isLittleO (IsBigO.of_bound (2 * Nc : ℝ)⁻¹ (Eventually.of_forall fun y => ?_))
    (by simpa only [← sq] using hab)
  have hsq : 1 - dipoleS U x y - ‖b y‖ ^ 2 / (2 * Nc) =
      (2 * Nc : ℝ)⁻¹ * ((‖a y‖ - ‖b y‖) * (‖a y‖ + ‖b y‖)) := by
    rw [one_sub_dipoleS_eq_norm_sub_sq_div, norm_sub_rev]
    simp only [a]
    ring
  rw [hsq]
  simp only [norm_mul, norm_norm, norm_inv, Real.norm_ofNat, Real.norm_natCast]
  gcongr
  exact (Real.norm_eq_abs _).trans_le (abs_norm_sub_norm_le _ _)

end SmallX
end QFT
end EpsilonEridani
