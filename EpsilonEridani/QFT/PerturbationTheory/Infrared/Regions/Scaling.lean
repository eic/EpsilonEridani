/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.LightConeBasis
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Pow.AsymptoticsExtensions

/-!
# Scalings of a momentum and its virtuality

The infrared regions of a Feynman integral are described by how fast the light-cone components of
a loop momentum `k` shrink as a small positive parameter `lam` tends to zero, relative to a hard
scale `Q`: a *scaling* is an exponent triple `(a, b, c)` saying that `(k⁺, k⁻, |k_T|)` is of
order `Q (lam ^ a, lam ^ b, lam ^ c)`. The words "hard", "collinear", "soft", "ultrasoft" and
"Glauber" are names of particular triples, or of a set of triples, fixed here, so a statement
that depends on which soft scaling is meant has to say so: in the literature "soft" denotes
`(1, 1, 1)` in some places and `(2, 2, 2)` in others.

The light-cone components are those of a `LinearMap.BilinForm.LightConeBasis`, so that
`k² = 2 k⁺ k⁻ + k_T · k_T`. The size of the transverse part is measured by its square
`k_T · k_T`, of order `Q ^ 2 lam ^ (2 c)`; for Minkowski space `k_T · k_T = -|k_T|²` is minus the
Euclidean square of the transverse components, so this is the statement `|k_T| ≍ Q lam ^ c`.

The *virtuality exponent* `virtExp (a, b, c) = min (a + b) (2 c)` is the power of `lam` that
bounds `k² / Q²`, and it is attained when the two terms of `k²` do not have the same order. The
named scalings all lie on the boundary `a + b = 2 c`, where the two terms can cancel, so for them
the exponent is only an upper bound.

## Main definitions

* `Scaling`: an exponent triple `(a, b, c)` for the plus, minus and transverse components.
* `Scaling.hard`, `Scaling.collinearPlus`, `Scaling.collinearMinus`, `Scaling.soft`,
  `Scaling.ultrasoft`: the triples `(0, 0, 0)`, `(0, 2, 1)`, `(2, 0, 1)`, `(1, 1, 1)`,
  `(2, 2, 2)`.
* `Scaling.glauber`: the Glauber set, the triples `(a, b, 1)` with `a + b > 2`.
* `Scaling.virtExp`: the virtuality exponent `min (a + b) (2 c)`.
* `HasScalingLE L s Q k`: the light-cone components of the family `k lam` are bounded by the
  powers of `lam` that `s` prescribes, as `lam → 0⁺`.
* `HasScaling L s Q k`: they are of exactly those orders.

## Main results

* `Scaling.virtExp_hard`, `Scaling.virtExp_collinearPlus`, `Scaling.virtExp_collinearMinus`,
  `Scaling.virtExp_soft`, `Scaling.virtExp_ultrasoft`, `Scaling.virtExp_of_mem_glauber`: the
  table of virtuality exponents, `0, 2, 2, 2, 4` and `2` on the Glauber set.
* `HasScalingLE.isBigO_bilinForm_self`: `k² = O(Q ^ 2 lam ^ virtExp s)`.
* `bilinForm_self_isEquivalent_two_mul_plus_mul_minus_of_isBigO`,
  `bilinForm_self_isEquivalent_transverseProj_self_of_isBigO`: when `a + b < 2 c` the virtuality
  is asymptotic to `2 k⁺ k⁻`, and when `2 c < a + b` to `k_T · k_T`, given only an upper bound on
  the subleading term and a lower bound on the dominant one; the `HasScaling` forms
  `HasScaling.bilinForm_self_isEquivalent_two_mul_plus_mul_minus` and
  `HasScaling.bilinForm_self_isEquivalent_transverseProj_self` follow.
* `HasScaling.isTheta_bilinForm_self`: when `a + b ≠ 2 c` the bound is attained,
  `k² ≍ Q ^ 2 lam ^ virtExp s`.
* `bilinForm_self_isEquivalent_transverseProj_self_of_mem_glauber`: the defining
  property of the Glauber set, `k² = k_T · k_T (1 + o(1))`; it needs no lower bound on the
  longitudinal components, which may vanish identically.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), §5.5 and
  §5.8.
* M. Beneke and V. A. Smirnov, *Asymptotic expansion of Feynman integrals near threshold*,
  Nucl. Phys. B522 (1998) 321.
-/

public section

open Filter Topology Asymptotics LinearMap.BilinForm

namespace EpsilonEridani
namespace QFT
namespace PerturbationTheory
namespace Infrared

/-- A *scaling*: the exponents `(a, b, c)` with which the plus component, the minus component and
the transverse part of a momentum shrink as the power-counting parameter `lam` tends to zero:
`(k⁺, k⁻, |k_T|) ≍ Q (lam ^ a, lam ^ b, lam ^ c)`. -/
@[ext]
structure Scaling where
  /-- The exponent `a` of the plus component. -/
  plus : ℝ
  /-- The exponent `b` of the minus component. -/
  minus : ℝ
  /-- The exponent `c` of the transverse part. -/
  transverse : ℝ

namespace Scaling

/-- The hard scaling `(0, 0, 0)`: every component of order `Q`. -/
def hard : Scaling := ⟨0, 0, 0⟩

@[simp] theorem hard_plus : hard.plus = 0 := (rfl)
@[simp] theorem hard_minus : hard.minus = 0 := (rfl)
@[simp] theorem hard_transverse : hard.transverse = 0 := (rfl)

/-- The scaling `(0, 2, 1)` of a momentum collinear to the plus direction `n₊`. -/
def collinearPlus : Scaling := ⟨0, 2, 1⟩

@[simp] theorem collinearPlus_plus : collinearPlus.plus = 0 := (rfl)
@[simp] theorem collinearPlus_minus : collinearPlus.minus = 2 := (rfl)
@[simp] theorem collinearPlus_transverse : collinearPlus.transverse = 1 := (rfl)

/-- The scaling `(2, 0, 1)` of a momentum collinear to the minus direction `n₋`. -/
def collinearMinus : Scaling := ⟨2, 0, 1⟩

@[simp] theorem collinearMinus_plus : collinearMinus.plus = 2 := (rfl)
@[simp] theorem collinearMinus_minus : collinearMinus.minus = 0 := (rfl)
@[simp] theorem collinearMinus_transverse : collinearMinus.transverse = 1 := (rfl)

/-- The soft scaling `(1, 1, 1)`. -/
def soft : Scaling := ⟨1, 1, 1⟩

@[simp] theorem soft_plus : soft.plus = 1 := (rfl)
@[simp] theorem soft_minus : soft.minus = 1 := (rfl)
@[simp] theorem soft_transverse : soft.transverse = 1 := (rfl)

/-- The ultrasoft scaling `(2, 2, 2)`. -/
def ultrasoft : Scaling := ⟨2, 2, 2⟩

@[simp] theorem ultrasoft_plus : ultrasoft.plus = 2 := (rfl)
@[simp] theorem ultrasoft_minus : ultrasoft.minus = 2 := (rfl)
@[simp] theorem ultrasoft_transverse : ultrasoft.transverse = 2 := (rfl)

/-- The *Glauber set*: the scalings `(a, b, 1)` with `a + b > 2`, whose longitudinal product
`k⁺ k⁻` is negligible against the transverse square `k_T · k_T`. -/
def glauber : Set Scaling := {s | s.transverse = 1 ∧ 2 < s.plus + s.minus}

@[simp]
theorem mem_glauber {s : Scaling} : s ∈ glauber ↔ s.transverse = 1 ∧ 2 < s.plus + s.minus :=
  (Iff.rfl)

/-- On the Glauber set the transverse square dominates the longitudinal product:
`2 c < a + b`. -/
theorem two_mul_transverse_lt_of_mem_glauber {s : Scaling} (hs : s ∈ glauber) :
    2 * s.transverse < s.plus + s.minus := by
  rw [mem_glauber] at hs
  linarith [hs.1, hs.2]

/-- The scaling `(2, 2, 1)`, with longitudinal components of the order of an ultrasoft momentum
and a transverse part of the order of a soft one, lies in the Glauber set. -/
theorem mk_two_two_one_mem_glauber : (⟨2, 2, 1⟩ : Scaling) ∈ glauber := by
  rw [mem_glauber]
  norm_num

/-- The soft scaling is not in the Glauber set: its longitudinal product and its transverse
square have the same order. -/
theorem soft_notMem_glauber : soft ∉ glauber := by
  norm_num [mem_glauber]

/-- The *virtuality exponent* `min (a + b) (2 c)`: the power of `lam` bounding `k² / Q²` for a
momentum of scaling `(a, b, c)`, since `k² = 2 k⁺ k⁻ + k_T · k_T`. -/
def virtExp (s : Scaling) : ℝ := min (s.plus + s.minus) (2 * s.transverse)

theorem virtExp_def (s : Scaling) : s.virtExp = min (s.plus + s.minus) (2 * s.transverse) :=
  (rfl)

/-- The virtuality exponent is at most that of the longitudinal product, `a + b`. -/
theorem virtExp_le_plus_add_minus (s : Scaling) : s.virtExp ≤ s.plus + s.minus :=
  min_le_left _ _

/-- The virtuality exponent is at most that of the transverse square, `2 c`. -/
theorem virtExp_le_two_mul_transverse (s : Scaling) : s.virtExp ≤ 2 * s.transverse :=
  min_le_right _ _

/-- When the longitudinal product is not smaller in order, `a + b ≤ 2 c`, the virtuality
exponent is `a + b`. -/
theorem virtExp_eq_plus_add_minus {s : Scaling} (h : s.plus + s.minus ≤ 2 * s.transverse) :
    s.virtExp = s.plus + s.minus :=
  min_eq_left h

/-- When the transverse square is not smaller in order, `2 c ≤ a + b`, the virtuality exponent
is `2 c`. -/
theorem virtExp_eq_two_mul_transverse {s : Scaling} (h : 2 * s.transverse ≤ s.plus + s.minus) :
    s.virtExp = 2 * s.transverse :=
  min_eq_right h

/-- The virtuality exponent of the hard scaling `(0, 0, 0)` is `0`; by
`HasScalingLE.isBigO_bilinForm_self` a momentum bounded by it has `k² = O(Q ^ 2)`. -/
@[simp]
theorem virtExp_hard : hard.virtExp = 0 := by
  norm_num [virtExp_def]

/-- The virtuality exponent of the collinear-plus scaling `(0, 2, 1)` is `2`; by
`HasScalingLE.isBigO_bilinForm_self` a momentum bounded by it has `k² = O(Q ^ 2 lam ^ 2)`. -/
@[simp]
theorem virtExp_collinearPlus : collinearPlus.virtExp = 2 := by
  norm_num [virtExp_def]

/-- The virtuality exponent of the collinear-minus scaling `(2, 0, 1)` is `2`; by
`HasScalingLE.isBigO_bilinForm_self` a momentum bounded by it has `k² = O(Q ^ 2 lam ^ 2)`. -/
@[simp]
theorem virtExp_collinearMinus : collinearMinus.virtExp = 2 := by
  norm_num [virtExp_def]

/-- The virtuality exponent of the soft scaling `(1, 1, 1)` is `2`, the same as for the collinear
scalings; by `HasScalingLE.isBigO_bilinForm_self` a momentum bounded by it has
`k² = O(Q ^ 2 lam ^ 2)`. -/
@[simp]
theorem virtExp_soft : soft.virtExp = 2 := by
  norm_num [virtExp_def]

/-- The virtuality exponent of the ultrasoft scaling `(2, 2, 2)` is `4`; by
`HasScalingLE.isBigO_bilinForm_self` a momentum bounded by it has `k² = O(Q ^ 2 lam ^ 4)`. -/
@[simp]
theorem virtExp_ultrasoft : ultrasoft.virtExp = 4 := by
  norm_num [virtExp_def]

/-- On the Glauber set the virtuality exponent is that of the transverse square, `2`. -/
theorem virtExp_of_mem_glauber {s : Scaling} (hs : s ∈ glauber) : s.virtExp = 2 := by
  rw [virtExp_eq_two_mul_transverse (two_mul_transverse_lt_of_mem_glauber hs).le,
    (mem_glauber.1 hs).1, mul_one]

end Scaling

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}

/-- `HasScalingLE L s Q k`: the momenta `k lam` have components bounded by the scaling `s` as
`lam → 0⁺`, `k⁺ = O(Q lam ^ a)`, `k⁻ = O(Q lam ^ b)` and `k_T · k_T = O(Q ^ 2 lam ^ (2 c))`, the
light-cone components being those of `L`. -/
structure HasScalingLE (L : LightConeBasis B) (s : Scaling) (Q : ℝ) (k : ℝ → V) : Prop where
  /-- The plus component is `O(Q lam ^ a)`. -/
  plus : (fun lam => L.plus (k lam)) =O[𝓝[>] 0] fun lam => Q * lam ^ s.plus
  /-- The minus component is `O(Q lam ^ b)`. -/
  minus : (fun lam => L.minus (k lam)) =O[𝓝[>] 0] fun lam => Q * lam ^ s.minus
  /-- The transverse square is `O(Q ^ 2 lam ^ (2 c))`. -/
  transverse : (fun lam => B (L.transverseProj (k lam)) (L.transverseProj (k lam))) =O[𝓝[>] 0]
    fun lam => Q ^ 2 * lam ^ (2 * s.transverse)

/-- `HasScaling L s Q k`: the momenta `k lam` have components of exactly the orders the scaling
`s` prescribes as `lam → 0⁺`, `k⁺ ≍ Q lam ^ a`, `k⁻ ≍ Q lam ^ b` and
`k_T · k_T ≍ Q ^ 2 lam ^ (2 c)`; that is, each is eventually bounded above and below, in absolute
value, by positive multiples of the absolute value of that power. -/
structure HasScaling (L : LightConeBasis B) (s : Scaling) (Q : ℝ) (k : ℝ → V) : Prop where
  /-- The plus component is of order `Q lam ^ a`. -/
  plus : (fun lam => L.plus (k lam)) =Θ[𝓝[>] 0] fun lam => Q * lam ^ s.plus
  /-- The minus component is of order `Q lam ^ b`. -/
  minus : (fun lam => L.minus (k lam)) =Θ[𝓝[>] 0] fun lam => Q * lam ^ s.minus
  /-- The transverse square is of order `Q ^ 2 lam ^ (2 c)`. -/
  transverse : (fun lam => B (L.transverseProj (k lam)) (L.transverseProj (k lam))) =Θ[𝓝[>] 0]
    fun lam => Q ^ 2 * lam ^ (2 * s.transverse)

variable {L : LightConeBasis B} {s t : Scaling} {Q : ℝ} {k p : ℝ → V}

/-- A momentum of scaling `s` is bounded by `s`. -/
theorem HasScaling.hasScalingLE (h : HasScaling L s Q k) : HasScalingLE L s Q k :=
  ⟨h.plus.isBigO, h.minus.isBigO, h.transverse.isBigO⟩

/-- For `lam > 0`, `(Q lam ^ a) (Q lam ^ b) = Q ^ 2 lam ^ (a + b)`, eventually as `lam → 0⁺`. -/
private theorem mul_rpow_mul_mul_rpow_eventuallyEq (a b : ℝ) :
    (fun lam : ℝ => Q * lam ^ a * (Q * lam ^ b)) =ᶠ[𝓝[>] 0]
      fun lam => Q ^ 2 * lam ^ (a + b) := by
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  rw [Real.rpow_add hlam]
  ring

/-- The product of the plus component of a momentum bounded by `s` and the minus component of a
momentum bounded by `t` is bounded: `2 k⁺ p⁻ = O(Q ^ 2 lam ^ (s⁺ + t⁻))`. For `p = k` this bounds
the longitudinal term `2 k⁺ k⁻` of the virtuality. -/
theorem HasScalingLE.isBigO_two_mul_plus_mul_minus (h : HasScalingLE L s Q k)
    (h' : HasScalingLE L t Q p) :
    (fun lam => 2 * L.plus (k lam) * L.minus (p lam)) =O[𝓝[>] 0]
      fun lam => Q ^ 2 * lam ^ (s.plus + t.minus) :=
  ((h.plus.const_mul_left 2).mul h'.minus).congr' .rfl (mul_rpow_mul_mul_rpow_eventuallyEq _ _)

/-- The product of the plus component of a momentum of scaling `s` and the minus component of a
momentum of scaling `t` has the order the scalings prescribe: `2 k⁺ p⁻ ≍ Q ^ 2 lam ^ (s⁺ + t⁻)`.
For `p = k` this is the order of the longitudinal term `2 k⁺ k⁻` of the virtuality. -/
theorem HasScaling.isTheta_two_mul_plus_mul_minus (h : HasScaling L s Q k)
    (h' : HasScaling L t Q p) :
    (fun lam => 2 * L.plus (k lam) * L.minus (p lam)) =Θ[𝓝[>] 0]
      fun lam => Q ^ 2 * lam ^ (s.plus + t.minus) :=
  ((h.plus.const_mul_left two_ne_zero).mul h'.minus).trans_eventuallyEq
    (mul_rpow_mul_mul_rpow_eventuallyEq _ _)

variable (hB : B.IsRefl)
include hB

/-- **The virtuality bound.** A momentum bounded by the scaling `s` has virtuality
`k² = O(Q ^ 2 lam ^ virtExp s)`, since each of the two terms of `k² = 2 k⁺ k⁻ + k_T · k_T` is. -/
theorem HasScalingLE.isBigO_bilinForm_self (h : HasScalingLE L s Q k) :
    (fun lam => B (k lam) (k lam)) =O[𝓝[>] 0] fun lam => Q ^ 2 * lam ^ s.virtExp := by
  have hlong := (h.isBigO_two_mul_plus_mul_minus h).trans <|
    (isBigO_refl (fun _ => Q ^ 2) _).mul
      (IsBigO.rpow_rpow_nhdsGT_zero_of_le s.virtExp_le_plus_add_minus)
  have htrans := h.transverse.trans <| (isBigO_refl (fun _ => Q ^ 2) _).mul
    (IsBigO.rpow_rpow_nhdsGT_zero_of_le s.virtExp_le_two_mul_transverse)
  rw [funext fun lam => L.bilinForm_self_eq_two_mul_plus_mul_minus_add hB (k lam)]
  exact hlong.add htrans

/-- When the transverse square dominates, `2 c < a + b`, a momentum whose longitudinal term is
`2 k⁺ k⁻ = O(Q ^ 2 lam ^ (a + b))` and whose transverse square is at least of order
`Q ^ 2 lam ^ (2 c)` has virtuality asymptotic to that square: `k² ~ k_T · k_T`. No lower bound on
`k⁺` or `k⁻` and no upper bound on `k_T · k_T` is needed. -/
theorem bilinForm_self_isEquivalent_transverseProj_self_of_isBigO
    (hlong : (fun lam => 2 * L.plus (k lam) * L.minus (k lam)) =O[𝓝[>] 0]
      fun lam => Q ^ 2 * lam ^ (s.plus + s.minus))
    (hT : (fun lam => Q ^ 2 * lam ^ (2 * s.transverse)) =O[𝓝[>] 0]
      fun lam => B (L.transverseProj (k lam)) (L.transverseProj (k lam)))
    (hs : 2 * s.transverse < s.plus + s.minus) :
    (fun lam => B (k lam) (k lam)) ~[𝓝[>] 0]
      fun lam => B (L.transverseProj (k lam)) (L.transverseProj (k lam)) := by
  have hlong := hlong.trans_isLittleO <|
    ((isBigO_refl (fun _ => Q ^ 2) _).mul_isLittleO
      (IsLittleO.rpow_rpow_nhdsGT_zero_of_lt hs)).trans_isBigO hT
  rw [funext fun lam => L.bilinForm_self_eq_two_mul_plus_mul_minus_add hB (k lam)]
  exact hlong.add_isEquivalent IsEquivalent.refl

/-- When the transverse square dominates, `2 c < a + b`, the virtuality of a momentum of scaling
`s` is asymptotic to the square of its transverse part: `k² ~ k_T · k_T`. -/
theorem HasScaling.bilinForm_self_isEquivalent_transverseProj_self (h : HasScaling L s Q k)
    (hs : 2 * s.transverse < s.plus + s.minus) :
    (fun lam => B (k lam) (k lam)) ~[𝓝[>] 0]
      fun lam => B (L.transverseProj (k lam)) (L.transverseProj (k lam)) :=
  bilinForm_self_isEquivalent_transverseProj_self_of_isBigO hB
    (h.hasScalingLE.isBigO_two_mul_plus_mul_minus h.hasScalingLE) h.transverse.symm.isBigO hs

/-- When the longitudinal product dominates, `a + b < 2 c`, a momentum whose transverse square is
`k_T · k_T = O(Q ^ 2 lam ^ (2 c))` and whose longitudinal term is at least of order
`Q ^ 2 lam ^ (a + b)` has virtuality asymptotic to that term: `k² ~ 2 k⁺ k⁻`. No lower bound on
the transverse square and no upper bound on `k⁺` or `k⁻` is needed. -/
theorem bilinForm_self_isEquivalent_two_mul_plus_mul_minus_of_isBigO
    (htr : (fun lam => B (L.transverseProj (k lam)) (L.transverseProj (k lam))) =O[𝓝[>] 0]
      fun lam => Q ^ 2 * lam ^ (2 * s.transverse))
    (hlong : (fun lam => Q ^ 2 * lam ^ (s.plus + s.minus)) =O[𝓝[>] 0]
      fun lam => 2 * L.plus (k lam) * L.minus (k lam))
    (hs : s.plus + s.minus < 2 * s.transverse) :
    (fun lam => B (k lam) (k lam)) ~[𝓝[>] 0]
      fun lam => 2 * L.plus (k lam) * L.minus (k lam) := by
  have htrans := htr.trans_isLittleO <|
    ((isBigO_refl (fun _ => Q ^ 2) _).mul_isLittleO
      (IsLittleO.rpow_rpow_nhdsGT_zero_of_lt hs)).trans_isBigO hlong
  rw [funext fun lam => L.bilinForm_self_eq_two_mul_plus_mul_minus_add hB (k lam)]
  exact IsEquivalent.refl.add_isLittleO htrans

/-- When the longitudinal product dominates, `a + b < 2 c`, the virtuality of a momentum of
scaling `s` is asymptotic to its longitudinal term: `k² ~ 2 k⁺ k⁻`. -/
theorem HasScaling.bilinForm_self_isEquivalent_two_mul_plus_mul_minus (h : HasScaling L s Q k)
    (hs : s.plus + s.minus < 2 * s.transverse) :
    (fun lam => B (k lam) (k lam)) ~[𝓝[>] 0]
      fun lam => 2 * L.plus (k lam) * L.minus (k lam) :=
  bilinForm_self_isEquivalent_two_mul_plus_mul_minus_of_isBigO hB h.transverse.isBigO
    (h.isTheta_two_mul_plus_mul_minus h).symm.isBigO hs

/-- **The virtuality bound is attained.** When `a + b ≠ 2 c`, so that the two terms of
`k² = 2 k⁺ k⁻ + k_T · k_T` cannot cancel at leading order, a momentum of scaling `s` has
virtuality of exactly the order `k² ≍ Q ^ 2 lam ^ virtExp s`. -/
theorem HasScaling.isTheta_bilinForm_self (h : HasScaling L s Q k)
    (hs : s.plus + s.minus ≠ 2 * s.transverse) :
    (fun lam => B (k lam) (k lam)) =Θ[𝓝[>] 0] fun lam => Q ^ 2 * lam ^ s.virtExp := by
  rcases hs.lt_or_gt with hs | hs
  · rw [Scaling.virtExp_eq_plus_add_minus hs.le]
    exact (h.bilinForm_self_isEquivalent_two_mul_plus_mul_minus hB hs).isTheta.trans
      (h.isTheta_two_mul_plus_mul_minus h)
  · rw [Scaling.virtExp_eq_two_mul_transverse hs.le]
    exact (h.bilinForm_self_isEquivalent_transverseProj_self hB hs).isTheta.trans h.transverse

/-- **The defining property of the Glauber set.** For a scaling `s` in the Glauber set, a momentum
with longitudinal term `2 k⁺ k⁻ = O(Q ^ 2 lam ^ (a + b))` and transverse square at least of order
`Q ^ 2 lam ^ 2` has virtuality dominated by its transverse part, `k² = k_T · k_T (1 + o(1))`. The
longitudinal components are only bounded above, so they may, for instance, vanish identically. -/
theorem bilinForm_self_isEquivalent_transverseProj_self_of_mem_glauber
    (hlong : (fun lam => 2 * L.plus (k lam) * L.minus (k lam)) =O[𝓝[>] 0]
      fun lam => Q ^ 2 * lam ^ (s.plus + s.minus))
    (hT : (fun lam => Q ^ 2 * lam ^ (2 * s.transverse)) =O[𝓝[>] 0]
      fun lam => B (L.transverseProj (k lam)) (L.transverseProj (k lam)))
    (hs : s ∈ Scaling.glauber) :
    (fun lam => B (k lam) (k lam)) ~[𝓝[>] 0]
      fun lam => B (L.transverseProj (k lam)) (L.transverseProj (k lam)) :=
  bilinForm_self_isEquivalent_transverseProj_self_of_isBigO hB hlong hT
    (Scaling.two_mul_transverse_lt_of_mem_glauber hs)

/-- **The defining property of the Glauber set**, for a momentum of scaling `s` in the Glauber
set: `k² = k_T · k_T (1 + o(1))`. -/
theorem HasScaling.bilinForm_self_isEquivalent_transverseProj_self_of_mem_glauber
    (h : HasScaling L s Q k) (hs : s ∈ Scaling.glauber) :
    (fun lam => B (k lam) (k lam)) ~[𝓝[>] 0]
      fun lam => B (L.transverseProj (k lam)) (L.transverseProj (k lam)) :=
  h.bilinForm_self_isEquivalent_transverseProj_self hB
    (Scaling.two_mul_transverse_lt_of_mem_glauber hs)

end Infrared
end PerturbationTheory
end QFT
end EpsilonEridani
