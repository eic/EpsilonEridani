/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

/-!
# Rota–Baxter operators

A linear map `T : A → A` on a (non-unital, non-associative) `R`-algebra is a *Rota–Baxter
operator of weight `w`* if

`T x * T y = T (T x * y + x * T y + w • (x * y))`

for all `x y`. In perturbative renormalisation the operators of weight `-1` are the *subtraction
operators*. In that weight the identity reads `T x * T y + T (x * y) = T (T x * y + x * T y)`, and
it is what makes the counterterm map of the Bogoliubov recursion multiplicative in the algebraic
Birkhoff decomposition of a character of a connected graded Hopf algebra (Connes–Kreimer). The
pole-part projection on Laurent series in the dimensional regulator, the subtraction of minimal
subtraction, is such an operator.

This file proves the general facts about these operators that do not depend on the instance:

* the range of a Rota–Baxter operator of any weight is closed under multiplication;
* in weight `-1`, `id - T` is a Rota–Baxter operator together with `T`, so the range of `id - T`
  is closed under multiplication as well;
* an idempotent linear map is a Rota–Baxter operator of weight `-1` if and only if its range and its
  kernel are both closed under multiplication. Such an operator splits `A = T(A) ⊕ (id - T)(A)`
  into two multiplicatively closed submodules, which for minimal subtraction are the pole parts and
  the power series.

## Main definitions

* `EpsilonEridani.IsRotaBaxter w T`: `T` is a Rota–Baxter operator of weight `w`.
* `EpsilonEridani.IsRotaBaxter.rangeNonUnitalSubalgebra`: the range of a Rota–Baxter operator as a
  non-unital subalgebra.

## Main statements

* `EpsilonEridani.isRotaBaxter_neg_one_iff`: the weight `-1` identity in subtraction form.
* `EpsilonEridani.IsRotaBaxter.mul_mem_range`: the range of `T` is closed under multiplication.
* `EpsilonEridani.isRotaBaxter_id_sub_iff`: in weight `-1`, `id - T` is Rota–Baxter if and only if
  `T` is.
* `EpsilonEridani.isRotaBaxter_neg_one_iff_of_isIdempotentElem`: an idempotent `T` is Rota–Baxter of
  weight `-1` if and only if its range and its kernel are closed under multiplication.

## References

* G.-C. Rota, "Baxter algebras and combinatorial identities I", *Bull. Amer. Math. Soc.* **75**
  (1969) 325.
* L. Guo, *An Introduction to Rota–Baxter Algebra*, Surveys of Modern Mathematics **4**,
  International Press (2012), §1.1.
* A. Connes and D. Kreimer, "Renormalization in quantum field theory and the Riemann–Hilbert
  problem I", *Commun. Math. Phys.* **210** (2000) 249.
* K. Ebrahimi-Fard, L. Guo and D. Kreimer, "Spitzer's identity and the algebraic Birkhoff
  decomposition in pQFT", *J. Phys. A* **37** (2004) 11037. The splitting of `A` by an idempotent
  Rota–Baxter operator of weight `-1`.
-/

public section

namespace EpsilonEridani

open LinearMap

section Semiring

variable {R A : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]

/-- A linear map `T : A → A` is a *Rota–Baxter operator of weight `w`* if
`T x * T y = T (T x * y + x * T y + w • (x * y))` for all `x y`. The operators of weight `-1` are
the subtraction operators of perturbative renormalisation. -/
structure IsRotaBaxter (w : R) (T : A →ₗ[R] A) : Prop where
  /-- The Rota–Baxter identity of weight `w`. -/
  map_mul_map (x y : A) : T x * T y = T (T x * y + x * T y + w • (x * y))

namespace IsRotaBaxter

variable {w : R} {T : A →ₗ[R] A}

/-- The range of a Rota–Baxter operator is closed under multiplication. -/
theorem mul_mem_range (hT : IsRotaBaxter w T) {x y : A} (hx : x ∈ range T) (hy : y ∈ range T) :
    x * y ∈ range T := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨_, (hT.map_mul_map a b).symm⟩

end IsRotaBaxter

end Semiring

namespace IsRotaBaxter

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A] {w : R}
  {T : A →ₗ[R] A}

/-- The range of a Rota–Baxter operator, as a non-unital subalgebra. -/
def rangeNonUnitalSubalgebra (hT : IsRotaBaxter w T) : NonUnitalSubalgebra R A :=
  (range T).toNonUnitalSubalgebra fun _ _ => hT.mul_mem_range

@[simp]
theorem mem_rangeNonUnitalSubalgebra (hT : IsRotaBaxter w T) {x : A} :
    x ∈ hT.rangeNonUnitalSubalgebra ↔ x ∈ range T :=
  Iff.rfl

end IsRotaBaxter

section Ring

variable {R A : Type*} [Ring R] [NonUnitalNonAssocRing A] [Module R A] {T : A →ₗ[R] A}

/-- The Rota–Baxter identity of weight `-1` in subtraction form:
`T x * T y + T (x * y) = T (T x * y + x * T y)`. -/
theorem isRotaBaxter_neg_one_iff :
    IsRotaBaxter (-1 : R) T ↔ ∀ x y, T x * T y + T (x * y) = T (T x * y + x * T y) := by
  refine ⟨fun h x y => ?_, fun h => ⟨fun x y => ?_⟩⟩
  · rw [h.map_mul_map, neg_one_smul, map_add, map_neg, map_add, neg_add_cancel_right]
  · rw [neg_one_smul, map_add, map_neg, ← h, add_neg_cancel_right]

namespace IsRotaBaxter

/-- If `T` is a Rota–Baxter operator of weight `-1`, so is `id - T`. -/
theorem id_sub (hT : IsRotaBaxter (-1 : R) T) : IsRotaBaxter (-1 : R) (LinearMap.id - T) := by
  rw [isRotaBaxter_neg_one_iff] at hT ⊢
  intro x y
  have hxy : T x * T y = T (T x * y) + T (x * T y) - T (x * y) := by
    rw [← map_add, ← hT x y, add_sub_cancel_right]
  simp only [LinearMap.sub_apply, LinearMap.id_apply, sub_mul, mul_sub, map_sub, map_add, hxy]
  abel

/-- The kernel of an idempotent Rota–Baxter operator of weight `-1` is closed under
multiplication: it is the range of the Rota–Baxter operator `id - T`. -/
theorem mul_mem_ker (hT : IsRotaBaxter (-1 : R) T) (hT' : IsIdempotentElem T) {x y : A}
    (hx : x ∈ ker T) (hy : y ∈ ker T) : x * y ∈ ker T := by
  rw [LinearMap.IsIdempotentElem.ker_eq_range hT'] at hx hy ⊢
  exact hT.id_sub.mul_mem_range hx hy

end IsRotaBaxter

/-- In weight `-1`, `id - T` is a Rota–Baxter operator if and only if `T` is. -/
@[simp]
theorem isRotaBaxter_id_sub_iff :
    IsRotaBaxter (-1 : R) (LinearMap.id - T) ↔ IsRotaBaxter (-1 : R) T :=
  ⟨fun h => by simpa using h.id_sub, IsRotaBaxter.id_sub⟩

/-- An idempotent linear map is a Rota–Baxter operator of weight `-1` if and only if its range and
its kernel are both closed under multiplication. -/
theorem isRotaBaxter_neg_one_iff_of_isIdempotentElem (hT : IsIdempotentElem T) :
    IsRotaBaxter (-1 : R) T ↔
      (∀ x ∈ range T, ∀ y ∈ range T, x * y ∈ range T) ∧
        ∀ x ∈ ker T, ∀ y ∈ ker T, x * y ∈ ker T := by
  refine ⟨fun h => ⟨fun _ hx _ hy => h.mul_mem_range hx hy,
    fun _ hx _ hy => h.mul_mem_ker hT hx hy⟩, fun ⟨hran, hker⟩ => ⟨fun x y => ?_⟩⟩
  -- Split `x = T x + (x - T x)` and `y = T y + (y - T y)` along `range T ⊕ ker T`. The argument
  -- of `T` on the right is `T x * T y - (x - T x) * (y - T y)`; `T` fixes the first product and
  -- kills the second.
  have hsub : ∀ z, z - T z ∈ ker T := fun z => by
    rw [LinearMap.IsIdempotentElem.ker_eq_range hT]; exact ⟨z, rfl⟩
  have harg : T x * y + x * T y + (-1 : R) • (x * y) = T x * T y - (x - T x) * (y - T y) := by
    simp only [neg_one_smul, sub_mul, mul_sub]
    abel
  rw [harg, map_sub, mem_ker.mp (hker _ (hsub x) _ (hsub y)),
    (LinearMap.IsIdempotentElem.mem_range_iff hT).mp (hran _ ⟨x, rfl⟩ _ ⟨y, rfl⟩), sub_zero]

end Ring

end EpsilonEridani
