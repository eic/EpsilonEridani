/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.LightConeBasis.Basic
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

The light-cone components are those of a `LinearMap.BilinForm.LightConeBasis`. For a reflexive
form (`B.IsRefl`), they satisfy `k² = 2 k⁺ k⁻ + k_T · k_T`. The size of the transverse part
is measured by its square
`k_T · k_T`, of order `Q ^ 2 lam ^ (2 c)`; for Minkowski space `k_T · k_T = -|k_T|²` is minus the
Euclidean square of the transverse components, so this is the statement `|k_T| ≍ Q lam ^ c`.
The results on transverse scalar products and on sums of momenta (the Cauchy–Schwarz bound, the
addition law and the vertex constraint) assume in addition that the form `B` is symmetric and
negative semidefinite on the transverse subspace (`B.IsSymm` and `∀ w ∈ L.transverse, B w w ≤ 0`),
as the Minkowski product is; on an indefinite transverse subspace the transverse square of a sum
is not bounded by those of its terms.

The *virtuality exponent* `virtExp (a, b, c) = min (a + b) (2 c)` is the power of `lam` that
bounds `k² / Q²`, and it is attained when the two terms of `k²` do not have the same order. The
named scalings all lie on the boundary `a + b = 2 c`, where the two terms can cancel. There the
bound is attained for a reflexive form if the two terms, divided by `Q ^ 2 * lam ^ virtExp s`,
have limits with nonzero sum.

## Main definitions

* `Scaling`: an exponent triple `(a, b, c)` for the plus, minus and transverse components.
* `Scaling.hard`, `Scaling.collinearPlus`, `Scaling.collinearMinus`, `Scaling.soft`,
  `Scaling.ultrasoft`: the triples `(0, 0, 0)`, `(0, 2, 1)`, `(2, 0, 1)`, `(1, 1, 1)`,
  `(2, 2, 2)`.
* `Scaling.glauber`: the Glauber set, the triples `(a, b, 1)` with `a + b > 2`.
* `Scaling.virtExp`: the virtuality exponent `min (a + b) (2 c)`.
* `Scaling.measureExp`: the measure exponent `a + b + (d - 2) * c` in spacetime dimension `d`.
* `HasScalingLE L s Q k`: the light-cone components of the family `k lam` are bounded by the
  powers of `lam` that `s` prescribes, as `lam → 0⁺`.
* `HasScaling L s Q k`: they are of exactly those orders.
* The componentwise order on scalings, a `Lattice`: `s ≤ t` when every exponent of `s` is at most
  that of `t`, so that a bound by `t` is the stronger one.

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
* `isTheta_bilinForm_self_of_tendsto`: for a reflexive form, the bound is also attained when the
  two terms divided by `Q ^ 2 lam ^ virtExp s` converge to limits with nonzero sum.
* `bilinForm_self_isEquivalent_transverseProj_self_of_mem_glauber`: the defining
  property of the Glauber set, `k² = k_T · k_T (1 + o(1))`; it needs no lower bound on the
  longitudinal components, which may vanish identically.
* `HasScalingLE.le_of_hasScaling`, `HasScaling.hasScalingLE_iff`: for `Q ≠ 0`, a momentum of
  scaling `s` is bounded by the scaling `t` exactly when `t ≤ s`; hence `HasScaling.unique`, for
  `Q ≠ 0` distinct scalings are disjoint: no family of momenta has two, and
  `HasScaling.hasScaling_iff`, a momentum of scaling `s` has scaling `t` exactly when `t = s`.
* `HasScalingLE.isBigO_bilinForm_transverseProj`: for `B` symmetric and negative semidefinite on
  the transverse subspace, the transverse scalar product of momenta bounded by `t` and `s` is
  `p_T · k_T = O(Q ^ 2 lam ^ (t_T + s_T))`, by the Cauchy–Schwarz inequality.
* `HasScalingLE.add`, `HasScalingLE.sub`, `HasScalingLE.sum`: under the same hypothesis on `B`,
  the sum of momenta bounded by `s` and `t` is bounded by the componentwise minimum `s ⊓ t`.
* `Scaling.inf'_plus`, `Scaling.inf'_minus`, `Scaling.inf'_transverse`: each component of a
  finite nonempty infimum is the minimum of the corresponding components.
* `Scaling.apply_inf'_eq_of_strict_min`: a component with a strict minimizer takes that value
  on the infimum.
* `Scaling.isTheta_projected_sum_nhdsGT_zero_of_strict_min`: the exact order of a projected sum
  comes from its unique dominant term.
* `HasScaling.sum_of_strict_min`: if each component has a unique dominant summand, the bound
  on the sum is attained.
* `HasScaling.inf'_erase_le_of_eventually_sum_eq_zero`: under the same hypothesis on `B` and for
  `Q ≠ 0`, when momenta eventually sum to zero and there is at least one other momentum
  (the erased set is nonempty), the scaling of each is at least the componentwise minimum of the
  scalings of the others.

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

/-- The measure exponent in spacetime dimension `d`. The two longitudinal coordinates
contribute one power each, and the `d - 2` transverse coordinates contribute the remaining
powers. The exponent is defined for real `d` to allow dimensional regularization. -/
def measureExp (s : Scaling) (d : ℝ) : ℝ :=
  s.plus + s.minus + (d - 2) * s.transverse

-- The dedicated simp lemmas below normalize the named scalings. This formula can be
-- used explicitly for arbitrary scalings.
theorem measureExp_def (s : Scaling) (d : ℝ) :
    s.measureExp d = s.plus + s.minus + (d - 2) * s.transverse := (rfl)

/-- The product of the scaling cutoffs, counting the transverse dimensions, is the
power-counting factor given by the measure exponent. -/
theorem cutoff_product_eq (s : Scaling) {n d : ℕ} (hd : n + 2 = d)
    {Q lam : ℝ} (hlam : 0 < lam) :
    (Q * lam ^ s.plus) * (Q * lam ^ s.minus) * (Q * lam ^ s.transverse) ^ n =
      Q ^ d * lam ^ s.measureExp (d : ℝ) := by
  subst d
  have hexp : s.measureExp (↑(n + 2) : ℝ) = s.plus + s.minus + s.transverse * n := by
    simp [measureExp_def, mul_comm]
  rw [hexp, Real.rpow_add hlam, Real.rpow_add hlam, Real.rpow_mul_natCast hlam.le]
  rw [mul_pow, pow_add]
  ring

/-- The hard region has measure exponent zero. -/
@[simp]
theorem measureExp_hard (d : ℝ) : hard.measureExp d = 0 := by
  simp [measureExp_def]

/-- The collinear-plus region has measure exponent `d`. -/
@[simp]
theorem measureExp_collinearPlus (d : ℝ) : collinearPlus.measureExp d = d := by
  simp [measureExp_def]

/-- The collinear-minus region has measure exponent `d`. -/
@[simp]
theorem measureExp_collinearMinus (d : ℝ) : collinearMinus.measureExp d = d := by
  simp [measureExp_def]

/-- The soft region has measure exponent `d`. -/
@[simp]
theorem measureExp_soft (d : ℝ) : soft.measureExp d = d := by
  simp [measureExp_def]
  ring

/-- The ultrasoft region has measure exponent `2 * d`. -/
@[simp]
theorem measureExp_ultrasoft (d : ℝ) : ultrasoft.measureExp d = 2 * d := by
  simp [measureExp_def]
  ring

/-! ### The order on scalings

Scalings are ordered componentwise. A larger exponent is a stronger bound, so `s ≤ t` says that
every momentum bounded by `t` is bounded by `s` (`HasScalingLE.of_le`), and the infimum `s ⊓ t`,
the componentwise minimum, is the scaling by which the sum of two momenta of scalings `s` and `t`
is bounded (`HasScalingLE.add`). -/

instance : LE Scaling :=
  ⟨fun s t => s.plus ≤ t.plus ∧ s.minus ≤ t.minus ∧ s.transverse ≤ t.transverse⟩

/-- The strict order derived from the componentwise order: `s < t` when `s ≤ t` and not `t ≤ s`,
that is, every exponent of `s` is at most that of `t` and at least one is strictly smaller. -/
instance : LT Scaling := ⟨fun s t => s ≤ t ∧ ¬t ≤ s⟩

/-- The componentwise minimum of two scalings. -/
instance : Min Scaling :=
  ⟨fun s t => ⟨min s.plus t.plus, min s.minus t.minus, min s.transverse t.transverse⟩⟩

/-- The componentwise maximum of two scalings. -/
instance : Max Scaling :=
  ⟨fun s t => ⟨max s.plus t.plus, max s.minus t.minus, max s.transverse t.transverse⟩⟩

/-- `s ≤ t` when each exponent of `s` is at most the corresponding exponent of `t`. It is not a
simp lemma, since unfolding every inequality would pre-empt the lattice lemmas such as
`le_inf_iff`; `mk_le_mk` is the simp form on explicit triples, as for `Prod.le_def` and
`Prod.mk_le_mk`. -/
theorem le_def {s t : Scaling} :
    s ≤ t ↔ s.plus ≤ t.plus ∧ s.minus ≤ t.minus ∧ s.transverse ≤ t.transverse :=
  .rfl

/-- Explicit scalings compare componentwise: `(a, b, c) ≤ (a', b', c')` exactly when `a ≤ a'`,
`b ≤ b'` and `c ≤ c'`. -/
@[simp]
theorem mk_le_mk {a b c a' b' c' : ℝ} :
    (⟨a, b, c⟩ : Scaling) ≤ ⟨a', b', c'⟩ ↔ a ≤ a' ∧ b ≤ b' ∧ c ≤ c' :=
  .rfl

@[simp] theorem inf_plus (s t : Scaling) : (s ⊓ t).plus = min s.plus t.plus := (rfl)
@[simp] theorem inf_minus (s t : Scaling) : (s ⊓ t).minus = min s.minus t.minus := (rfl)
@[simp] theorem inf_transverse (s t : Scaling) :
    (s ⊓ t).transverse = min s.transverse t.transverse := (rfl)
@[simp] theorem sup_plus (s t : Scaling) : (s ⊔ t).plus = max s.plus t.plus := (rfl)
@[simp] theorem sup_minus (s t : Scaling) : (s ⊔ t).minus = max s.minus t.minus := (rfl)
@[simp] theorem sup_transverse (s t : Scaling) :
    (s ⊔ t).transverse = max s.transverse t.transverse := (rfl)

/-- Scalings form a lattice under the componentwise order, that of the exponent triples
`(a, b, c)` in `ℝ × ℝ × ℝ`. -/
instance : Lattice Scaling :=
  Function.Injective.lattice (fun s : Scaling => (s.plus, s.minus, s.transverse))
    (fun s t h => by simp only [Prod.mk.injEq] at h; exact Scaling.ext h.1 h.2.1 h.2.2)
    .rfl (lt_iff_le_not_ge.trans (and_congr .rfl (not_congr .rfl))) (fun _ _ => rfl)
    (fun _ _ => rfl)

/-- The plus exponent of an infimum is the minimum of the plus exponents. -/
@[simp]
theorem inf'_plus {ι : Type*} {S : Finset ι} (hne : S.Nonempty) (σ : ι → Scaling) :
    (S.inf' hne σ).plus = S.inf' hne (fun i => (σ i).plus) :=
  Finset.apply_inf'_eq_inf'_comp hne Scaling.plus inf_plus

/-- The minus exponent of an infimum is the minimum of the minus exponents. -/
@[simp]
theorem inf'_minus {ι : Type*} {S : Finset ι} (hne : S.Nonempty) (σ : ι → Scaling) :
    (S.inf' hne σ).minus = S.inf' hne (fun i => (σ i).minus) :=
  Finset.apply_inf'_eq_inf'_comp hne Scaling.minus inf_minus

/-- The transverse exponent of an infimum is the minimum of the transverse exponents. -/
@[simp]
theorem inf'_transverse {ι : Type*} {S : Finset ι} (hne : S.Nonempty) (σ : ι → Scaling) :
    (S.inf' hne σ).transverse = S.inf' hne (fun i => (σ i).transverse) :=
  Finset.apply_inf'_eq_inf'_comp hne Scaling.transverse inf_transverse

/-- A projection that preserves infima takes the value of its strict minimizer on a finite
infimum of scalings. -/
theorem apply_inf'_eq_of_strict_min {ι : Type*} {S : Finset ι} (hne : S.Nonempty)
    {σ : ι → Scaling} (f : Scaling → ℝ) (hf : ∀ s t, f (s ⊓ t) = min (f s) (f t))
    {i : ι} (hi : i ∈ S) (hlt : ∀ j ∈ S, j ≠ i → f (σ i) < f (σ j)) :
    f (S.inf' hne σ) = f (σ i) := by
  rw [Finset.apply_inf'_eq_inf'_comp hne f hf]
  refine le_antisymm (Finset.inf'_le _ hi) (Finset.le_inf' _ _ fun j hj => ?_)
  rcases eq_or_ne j i with rfl | hji
  · exact le_rfl
  · exact (hlt j hj hji).le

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

/-- A momentum bounded by the scaling `t` is bounded by every smaller scaling `s ≤ t`. -/
theorem HasScalingLE.of_le (h : HasScalingLE L t Q k) (hst : s ≤ t) : HasScalingLE L s Q k where
  plus := h.plus.trans <| IsBigO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_le _ hst.1
  minus := h.minus.trans <| IsBigO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_le _ hst.2.1
  transverse := h.transverse.trans <|
    IsBigO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_le _ (by linarith [hst.2.2])

/-- The zero momentum is bounded by every scaling. -/
theorem hasScalingLE_zero : HasScalingLE L s Q 0 where
  plus := by simpa using isBigO_zero _ _
  minus := by simpa using isBigO_zero _ _
  transverse := by simpa using isBigO_zero _ _

/-- The negative of a momentum bounded by `s` is bounded by `s`. -/
theorem HasScalingLE.neg (h : HasScalingLE L s Q k) : HasScalingLE L s Q (-k) where
  plus := by simpa using h.plus.neg_left
  minus := by simpa using h.minus.neg_left
  transverse := by simpa using h.transverse

/-- Reversing the momentum preserves its scaling. -/
theorem HasScaling.neg (h : HasScaling L s Q k) : HasScaling L s Q (-k) where
  plus := by simpa [IsTheta] using h.plus
  minus := by simpa [IsTheta] using h.minus
  transverse := by simpa using h.transverse

/-- Multiplication by a nonzero constant preserves exact scaling. -/
theorem HasScaling.const_smul (h : HasScaling L s Q k) {c : ℝ} (hc : c ≠ 0) :
    HasScaling L s Q (c • k) where
  plus := by simpa using h.plus.const_mul_left hc
  minus := by simpa using h.minus.const_mul_left hc
  transverse := by
    simpa [pow_two, mul_assoc] using h.transverse.const_mul_left (mul_ne_zero hc hc)

/-- An eventual equality of momentum families preserves an upper scaling bound. -/
theorem HasScalingLE.congr' (h : HasScalingLE L s Q k) (he : k =ᶠ[𝓝[>] 0] p) :
    HasScalingLE L s Q p :=
  ⟨h.plus.congr' (he.fun_comp L.plus) .rfl, h.minus.congr' (he.fun_comp L.minus) .rfl,
    h.transverse.congr' (he.fun_comp fun x => B (L.transverseProj x) (L.transverseProj x)) .rfl⟩

/-- An eventual equality of momentum families preserves exact scaling. -/
theorem HasScaling.congr' (h : HasScaling L s Q k) (he : k =ᶠ[𝓝[>] 0] p) : HasScaling L s Q p :=
  ⟨(he.fun_comp L.plus).symm.trans_isTheta h.plus,
    (he.fun_comp L.minus).symm.trans_isTheta h.minus,
    (he.fun_comp fun x => B (L.transverseProj x) (L.transverseProj x)).symm.trans_isTheta
      h.transverse⟩

/-- **A lower bound fixes the exponents.** If the momentum `k` has scaling `s` and is bounded by
the scaling `t`, then `t ≤ s`, provided `Q ≠ 0`: each component of order `lam ^ e` is bounded by
`lam ^ e'` only if `e' ≤ e`. -/
theorem HasScalingLE.le_of_hasScaling (h' : HasScalingLE L t Q k) (h : HasScaling L s Q k)
    (hQ : Q ≠ 0) : t ≤ s := by
  refine ⟨?_, ?_, ?_⟩
  · exact (isBigO_const_mul_rpow_const_mul_rpow_nhdsGT_zero_iff hQ hQ).1
      (h.plus.symm.isBigO.trans h'.plus)
  · exact (isBigO_const_mul_rpow_const_mul_rpow_nhdsGT_zero_iff hQ hQ).1
      (h.minus.symm.isBigO.trans h'.minus)
  · have := (isBigO_const_mul_rpow_const_mul_rpow_nhdsGT_zero_iff
      (pow_ne_zero 2 hQ) (pow_ne_zero 2 hQ)).1
      (h.transverse.symm.isBigO.trans h'.transverse)
    linarith

/-- A family that vanishes eventually has no exact scaling at a nonzero hard scale. -/
theorem HasScaling.not_eventuallyEq_zero (h : HasScaling L s Q k) (hQ : Q ≠ 0) :
    ¬ k =ᶠ[𝓝[>] 0] 0 := by
  intro he
  have hzero : HasScalingLE L ⟨s.plus + 1, s.minus, s.transverse⟩ Q k :=
    hasScalingLE_zero.congr' he.symm
  have hle := Scaling.le_def.mp (hzero.le_of_hasScaling h hQ)
  linarith [hle.1]

/-- The scalings by which a momentum of scaling `s` is bounded are exactly those below `s`,
provided `Q ≠ 0`. -/
theorem HasScaling.hasScalingLE_iff (h : HasScaling L s Q k) (hQ : Q ≠ 0) :
    HasScalingLE L t Q k ↔ t ≤ s :=
  ⟨fun h' => h'.le_of_hasScaling h hQ, h.hasScalingLE.of_le⟩

/-- **Distinct scalings are disjoint.** A family of momenta has at most one scaling, provided
`Q ≠ 0`: no `lam`-dependent momentum has two different scalings. -/
theorem HasScaling.unique (h : HasScaling L s Q k) (h' : HasScaling L t Q k) (hQ : Q ≠ 0) :
    s = t :=
  le_antisymm (h.hasScalingLE.le_of_hasScaling h' hQ) (h'.hasScalingLE.le_of_hasScaling h hQ)

/-- The only scaling of a momentum of scaling `s` is `s`, provided `Q ≠ 0`. -/
theorem HasScaling.hasScaling_iff (h : HasScaling L s Q k) (hQ : Q ≠ 0) :
    HasScaling L t Q k ↔ t = s := by
  refine ⟨fun h' => (h.unique h' hQ).symm, ?_⟩
  rintro rfl
  exact h

/-- The product of the plus component of a momentum bounded by `s` and the minus component of a
momentum bounded by `t` is bounded: `2 k⁺ p⁻ = O(Q ^ 2 lam ^ (s⁺ + t⁻))`. For `p = k` this bounds
the longitudinal term `2 k⁺ k⁻` of the virtuality. -/
theorem HasScalingLE.isBigO_two_mul_plus_mul_minus (h : HasScalingLE L s Q k)
    (h' : HasScalingLE L t Q p) :
    (fun lam => 2 * L.plus (k lam) * L.minus (p lam)) =O[𝓝[>] 0]
      fun lam => Q ^ 2 * lam ^ (s.plus + t.minus) :=
  ((h.plus.const_mul_left 2).mul h'.minus).congr' .rfl
    (Real.const_mul_rpow_mul_const_mul_rpow_eventuallyEq_sq_nhdsGT_zero _ _ _)

/-- The product of the plus component of a momentum of scaling `s` and the minus component of a
momentum of scaling `t` has the order the scalings prescribe: `2 k⁺ p⁻ ≍ Q ^ 2 lam ^ (s⁺ + t⁻)`.
For `p = k` this is the order of the longitudinal term `2 k⁺ k⁻` of the virtuality. -/
theorem HasScaling.isTheta_two_mul_plus_mul_minus (h : HasScaling L s Q k)
    (h' : HasScaling L t Q p) :
    (fun lam => 2 * L.plus (k lam) * L.minus (p lam)) =Θ[𝓝[>] 0]
      fun lam => Q ^ 2 * lam ^ (s.plus + t.minus) :=
  ((h.plus.const_mul_left two_ne_zero).mul h'.minus).trans_eventuallyEq
    (Real.const_mul_rpow_mul_const_mul_rpow_eventuallyEq_sq_nhdsGT_zero _ _ _)

section IsRefl

variable (hB : B.IsRefl)
include hB

/-- **The virtuality bound.** A momentum bounded by the scaling `s` has virtuality
`k² = O(Q ^ 2 lam ^ virtExp s)`, since each of the two terms of `k² = 2 k⁺ k⁻ + k_T · k_T` is. -/
theorem HasScalingLE.isBigO_bilinForm_self (h : HasScalingLE L s Q k) :
    (fun lam => B (k lam) (k lam)) =O[𝓝[>] 0] fun lam => Q ^ 2 * lam ^ s.virtExp := by
  have hlong := (h.isBigO_two_mul_plus_mul_minus h).trans <|
    IsBigO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_le _ s.virtExp_le_plus_add_minus
  have htrans := h.transverse.trans <|
    IsBigO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_le _ s.virtExp_le_two_mul_transverse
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
    (IsLittleO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_lt _ hs).trans_isBigO hT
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
    (IsLittleO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_lt _ hs).trans_isBigO hlong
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

/-- For a reflexive bilinear form (`B.IsRefl`), if the longitudinal and transverse terms
divided by `Q ^ 2 * lam ^ s.virtExp` converge to limits with nonzero sum, the virtuality is
`Θ(Q ^ 2 * lam ^ s.virtExp)`.
This applies in particular when the longitudinal and transverse exponents coincide. -/
theorem isTheta_bilinForm_self_of_tendsto {a b : ℝ}
    (hlong : Tendsto (fun lam ↦
      (2 * L.plus (k lam) * L.minus (k lam)) / (Q ^ 2 * lam ^ s.virtExp)) (𝓝[>] 0) (𝓝 a))
    (htrans : Tendsto (fun lam ↦
      B (L.transverseProj (k lam)) (L.transverseProj (k lam)) / (Q ^ 2 * lam ^ s.virtExp))
      (𝓝[>] 0) (𝓝 b))
    (hne : a + b ≠ 0) :
    (fun lam ↦ B (k lam) (k lam)) =Θ[𝓝[>] 0] fun lam ↦ Q ^ 2 * lam ^ s.virtExp := by
  refine (isTheta_of_div_tendsto_nhds_ne_zero ?_ hne).symm
  simpa only [← add_div, ← L.bilinForm_self_eq_two_mul_plus_mul_minus_add hB] using hlong.add htrans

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

end IsRefl

/-! ### Sums of momenta

The transverse square of a sum contains the cross term `2 k_T · p_T`, which is bounded through the
Cauchy–Schwarz inequality on the transverse subspace; the statements are therefore made for a
symmetric form that is negative semidefinite there, as the Minkowski product is. -/

section IsSymm

variable (hB : B.IsSymm) (htr : ∀ w ∈ L.transverse, B w w ≤ 0)
include hB htr

/-- The transverse parts of momenta bounded by the scalings `t` and `s` have scalar product
`p_T · k_T = O(Q ^ 2 lam ^ (t_T + s_T))`, by the Cauchy–Schwarz inequality
`(p_T · k_T)² ≤ (p_T · p_T) (k_T · k_T)` on the negative semidefinite transverse subspace. -/
theorem HasScalingLE.isBigO_bilinForm_transverseProj (hp : HasScalingLE L t Q p)
    (hk : HasScalingLE L s Q k) :
    (fun lam => B (L.transverseProj (p lam)) (L.transverseProj (k lam))) =O[𝓝[>] 0]
      fun lam => Q ^ 2 * lam ^ (t.transverse + s.transverse) := by
  refine IsBigO.of_pow two_ne_zero ?_
  simp only [Pi.pow_def]
  have hcs : (fun lam => B (L.transverseProj (p lam)) (L.transverseProj (k lam)) ^ 2) =O[𝓝[>] 0]
      fun lam => B (L.transverseProj (p lam)) (L.transverseProj (p lam)) *
        B (L.transverseProj (k lam)) (L.transverseProj (k lam)) :=
    isBigO_of_le _ fun lam => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (L.sq_bilinForm_le_mul_of_mem_transverse hB htr
        (L.isProj_transverseProj.map_mem _) (L.isProj_transverseProj.map_mem _)).trans
        (Real.le_norm_self _)
  refine (hcs.trans (hp.transverse.mul hk.transverse)).congr' .rfl ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  have hpow : lam ^ (2 * t.transverse) * lam ^ (2 * s.transverse) =
      (lam ^ (t.transverse + s.transverse)) ^ 2 := by
    rw [← Real.rpow_add hlam, ← Real.rpow_mul_natCast hlam.le]
    ring_nf
  rw [mul_pow, ← hpow]
  ring

/-- **The addition law.** If `k` is bounded by the scaling `s` and `p` by the scaling `t`, then
`k + p` is bounded by the componentwise minimum `s ⊓ t`: each light-cone component of the sum is
no larger, in asymptotic magnitude, than the larger of the two. -/
theorem HasScalingLE.add (hk : HasScalingLE L s Q k) (hp : HasScalingLE L t Q p) :
    HasScalingLE L (s ⊓ t) Q (k + p) := by
  have hk' := hk.of_le (inf_le_left (b := t))
  have hp' := hp.of_le (inf_le_right (a := s))
  refine ⟨by simpa using hk'.plus.add hp'.plus, by simpa using hk'.minus.add hp'.minus, ?_⟩
  have hcross := hk'.isBigO_bilinForm_transverseProj hB htr hp'
  simp only [← two_mul] at hcross
  refine ((hk'.transverse.add (hcross.const_mul_left 2)).add hp'.transverse).congr_left
    fun lam => ?_
  simp only [Pi.add_apply, map_add, LinearMap.add_apply,
    hB.eq (L.transverseProj (p lam)) (L.transverseProj (k lam))]
  ring

/-- If `k` is bounded by the scaling `s` and `p` by the scaling `t`, then `k - p` is bounded by
the componentwise minimum `s ⊓ t`. -/
theorem HasScalingLE.sub (hk : HasScalingLE L s Q k) (hp : HasScalingLE L t Q p) :
    HasScalingLE L (s ⊓ t) Q (k - p) := by
  simpa [sub_eq_add_neg] using hk.add hB htr hp.neg

/-- A nonempty finite sum of momenta, the `i`-th bounded by the scaling `σ i`, is bounded by the
componentwise minimum of the `σ i`. -/
theorem HasScalingLE.sum {ι : Type*} {S : Finset ι} (hS : S.Nonempty) {σ : ι → Scaling}
    {k : ι → ℝ → V} (h : ∀ i ∈ S, HasScalingLE L (σ i) Q (k i)) :
    HasScalingLE L (S.inf' hS σ) Q (∑ i ∈ S, k i) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (Finset.mem_singleton_self a)
  | cons a S ha hS ih =>
    rw [Finset.inf'_cons hS, Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a S)).add hB htr
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

/-- A subleading transverse component leaves the order of the dominant transverse square
unchanged. The longitudinal orders do not enter this comparison. -/
theorem HasScaling.isTheta_bilinForm_transverseProj_add_of_lt (hk : HasScaling L s Q k)
    (hp : HasScalingLE L t Q p) (hst : s.transverse < t.transverse) :
    (fun lam => B (L.transverseProj (k lam + p lam)) (L.transverseProj (k lam + p lam))) =Θ[𝓝[>] 0]
      fun lam => Q ^ 2 * lam ^ (2 * s.transverse) := by
  have hcross := hk.hasScalingLE.isBigO_bilinForm_transverseProj hB htr hp
  have hcross' := hcross.trans_isLittleO
    (IsLittleO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_lt (Q ^ 2)
      (by linarith : 2 * s.transverse < s.transverse + t.transverse))
  have hp' := hp.transverse.trans_isLittleO
    (IsLittleO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_lt (Q ^ 2)
      (by linarith : 2 * s.transverse < 2 * t.transverse))
  refine Filter.EventuallyEq.trans_isTheta (.of_forall fun lam => ?_)
    (hk.transverse.add_isLittleO ((hcross'.const_mul_left 2).add hp'))
  simp only [map_add, LinearMap.add_apply, Pi.add_apply,
    hB.eq (L.transverseProj (p lam)) (L.transverseProj (k lam))]
  ring

omit hB htr in
/-- The order of a projected sum is the order of its unique dominant projected term. -/
theorem Scaling.isTheta_projected_sum_nhdsGT_zero_of_strict_min {ι : Type*} {S : Finset ι}
    (hne : S.Nonempty) {σ : ι → Scaling} {k : ι → ℝ → V}
    (proj : V →ₗ[ℝ] ℝ) (exponent : Scaling → ℝ)
    (hinf : ∀ s t, exponent (s ⊓ t) = min (exponent s) (exponent t))
    (hproj : ∀ i ∈ S, (fun lam => proj (k i lam)) =Θ[𝓝[>] 0]
      fun lam => Q * lam ^ exponent (σ i))
    (hstrict : ∃ i ∈ S, ∀ j ∈ S, j ≠ i → exponent (σ i) < exponent (σ j)) :
    (fun lam => proj (∑ j ∈ S, k j lam)) =Θ[𝓝[>] 0]
      fun lam => Q * lam ^ exponent (S.inf' hne σ) := by
  classical
  obtain ⟨i, hi, hlt⟩ := hstrict
  rw [Scaling.apply_inf'_eq_of_strict_min hne exponent hinf hi hlt]
  let f (j : ι) (lam : ℝ) := proj (k j lam)
  have hsmall : (∑ j ∈ S.erase i, f j) =o[𝓝[>] 0] fun lam => Q * lam ^ exponent (σ i) :=
    IsLittleO.sum fun j hj =>
      let ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
      (hproj j hjS).isBigO.trans_isLittleO
        (IsLittleO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_lt Q (hlt j hjS hji))
  refine Filter.EventuallyEq.trans_isTheta (.of_forall fun lam => ?_)
    ((hproj i hi).add_isLittleO hsmall)
  simpa only [Finset.sum_apply, Pi.add_apply, f, map_sum] using
    (Finset.add_sum_erase S (fun j => proj (k j lam)) hi).symm

/-- The order bound on a sum is sharp when each component has a unique dominant summand.
The dominant terms for the plus, minus and transverse components may be different. -/
theorem HasScaling.sum_of_strict_min {ι : Type*} {S : Finset ι}
    (hne : S.Nonempty) {σ : ι → Scaling} {k : ι → ℝ → V}
    (h : ∀ i ∈ S, HasScaling L (σ i) Q (k i))
    (hplus : ∃ i ∈ S, ∀ j ∈ S, j ≠ i → (σ i).plus < (σ j).plus)
    (hminus : ∃ i ∈ S, ∀ j ∈ S, j ≠ i → (σ i).minus < (σ j).minus)
    (htrans : ∃ i ∈ S, ∀ j ∈ S, j ≠ i → (σ i).transverse < (σ j).transverse) :
    HasScaling L (S.inf' hne σ) Q (fun lam => ∑ j ∈ S, k j lam) := by
  classical
  refine ⟨Scaling.isTheta_projected_sum_nhdsGT_zero_of_strict_min hne L.plus
    Scaling.plus Scaling.inf_plus (fun i hi => (h i hi).plus) hplus,
    Scaling.isTheta_projected_sum_nhdsGT_zero_of_strict_min hne L.minus
      Scaling.minus Scaling.inf_minus (fun i hi => (h i hi).minus) hminus, ?_⟩
  -- For the transverse square, compare the dominant momentum with the sum of the others.
  obtain ⟨e, he, hte⟩ := htrans
  rw [Scaling.apply_inf'_eq_of_strict_min hne Scaling.transverse Scaling.inf_transverse he hte]
  by_cases hr : (S.erase e).Nonempty
  · have hlt : (σ e).transverse < ((S.erase e).inf' hr σ).transverse := by
      rw [Scaling.inf'_transverse, Finset.lt_inf'_iff]
      intro j hj
      exact hte j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
    have hrest := HasScalingLE.sum hB htr hr fun l hl =>
      (h l (Finset.mem_of_mem_erase hl)).hasScalingLE
    refine Filter.EventuallyEq.trans_isTheta (.of_forall fun lam => ?_)
      ((h e he).isTheta_bilinForm_transverseProj_add_of_lt hB htr hrest hlt)
    simp only [Finset.sum_apply]
    rw [Finset.add_sum_erase S (fun j => k j lam) he]
  · have hS : S = {e} := by
      simpa [Finset.not_nonempty_iff_eq_empty.mp hr] using (Finset.insert_erase he).symm
    simpa [hS] using (h e he).transverse

omit hB htr in
/-- A finite sum that eventually vanishes and contains a momentum with exact scaling at a nonzero
hard scale must contain at least one other term. -/
theorem HasScaling.nonempty_erase_of_eventually_sum_eq_zero {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {k : ι → ℝ → V} {i : ι} (hi : HasScaling L s Q (k i)) (hiS : i ∈ S)
    (hsum : (fun lam => ∑ j ∈ S, k j lam) =ᶠ[𝓝[>] 0] 0) (hQ : Q ≠ 0) :
    (S.erase i).Nonempty := by
  by_contra h
  have hS : S = {i} := by
    simpa [Finset.not_nonempty_iff_eq_empty.mp h] using (Finset.insert_erase hiS).symm
  exact hi.not_eventuallyEq_zero hQ (by simpa [hS] using hsum)

/-- **Momentum conservation constrains the scalings.** If the momenta `k j`, `j ∈ S`, eventually
sum to zero, the momentum `k i` has scaling `σ i` and every other `k j` is bounded by `σ j`, then
`σ i` is at least the componentwise minimum of the other `σ j` (provided `Q ≠ 0` and `S` contains
at least one index other than `i`, i.e. `S.erase i` is nonempty): no light-cone
component of one momentum can be parametrically larger than the same component of all the others.
This is the condition momentum conservation imposes on the scalings of the lines at a vertex. -/
theorem HasScaling.inf'_erase_le_of_eventually_sum_eq_zero {ι : Type*} [DecidableEq ι]
    {S : Finset ι}
    {σ : ι → Scaling} {k : ι → ℝ → V} {i : ι} (hi : HasScaling L (σ i) Q (k i)) (hiS : i ∈ S)
    (hne : (S.erase i).Nonempty) (h : ∀ j ∈ S.erase i, HasScalingLE L (σ j) Q (k j))
    (hsum : (fun lam => ∑ j ∈ S, k j lam) =ᶠ[𝓝[>] 0] 0) (hQ : Q ≠ 0) :
    (S.erase i).inf' hne σ ≤ σ i := by
  have hki : -∑ j ∈ S.erase i, k j =ᶠ[𝓝[>] 0] k i := by
    filter_upwards [hsum] with lam hlam
    rw [Pi.neg_apply, Finset.sum_apply, neg_eq_iff_add_eq_zero, add_comm, Finset.add_sum_erase S
      (fun j => k j lam) hiS]
    exact hlam
  exact ((HasScalingLE.sum hB htr hne h).neg.congr' hki).le_of_hasScaling hi hQ

end IsSymm

end Infrared
end PerturbationTheory
end QFT
end EpsilonEridani
