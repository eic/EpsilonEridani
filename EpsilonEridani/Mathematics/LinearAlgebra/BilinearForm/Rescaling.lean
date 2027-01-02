/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Analysis.Real.Sqrt
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Representation

/-!
# Rescaling vectors for bilinear forms

For a real bilinear form `B`, a vector `v` with `B v v ≠ 0` and a number `c` with `c / B v v ≥ 0`,
rescaling `v` by `√(c / B v v)` gives it the value `c`. With `c = B u u` this equalizes the norms of
two non-null spectator directions `u` and `v` of a Minkowski form whose norms have the same sign.
With `c = -1` a vector `x` of negative square, such as a spacelike vector in the signature
`(+,-,-,-)`, is rescaled by `(√(-B x x))⁻¹` to square `-1`.

Over an ordered field in which every nonnegative scalar is a square, one can also rescale a
negative direction to cancel the self-pairing of an orthogonal vector. The proof uses TauCeti's
`QuadraticMap.Represents.of_isSquare_div`.

## Main statements

* `LinearMap.BilinForm.exists_apply_add_smul_self_eq_zero`: a scalar multiple of an orthogonal
  negative direction can be added to a vector of nonnegative self-pairing to obtain zero
  self-pairing.

* `LinearMap.BilinForm.apply_smul_sqrt_div_self`:
  `B (√(c / B v v) • v) (√(c / B v v) • v) = c`.
* `LinearMap.BilinForm.apply_inv_sqrt_neg_smul_self`: a vector `x` with `B x x < 0`, divided by
  `√(-B x x)`, has square `-1`.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

/-- For a symmetric form over an ordered field in which every nonnegative scalar is a square,
a vector of nonnegative self-pairing can be made to have zero self-pairing by adding a multiple
of an orthogonal vector of negative self-pairing. -/
theorem exists_apply_add_smul_self_eq_zero {K V : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup V] [Module K V] (g : BilinForm K V)
    (hsq : ∀ {s : K}, 0 ≤ s → IsSquare s)
    (hg : g.IsSymm) {v w : V} (hv : 0 ≤ g v v) (hvw : g v w = 0) (hw : g w w < 0) :
    ∃ a : K, g (v + a • w) (v + a • w) = 0 := by
  let Q := g.toQuadraticMap.comp (LinearMap.toSpanSingleton K V w)
  have hrep : Q.Represents (g w w) :=
    (QuadraticMap.represents_iff _ _).2 ⟨1, by simp [Q, QuadraticMap.comp_apply]⟩
  obtain ⟨a, ha⟩ := (QuadraticMap.represents_iff _ _).1
    (hrep.of_isSquare_div hw.ne (hsq (div_nonneg_of_nonpos (neg_nonpos.mpr hv) hw.le)))
  have hcancel : g (a • w) (a • w) = -g v v := by
    simpa only [Q, QuadraticMap.comp_apply, LinearMap.toSpanSingleton_apply,
      LinearMap.BilinMap.toQuadraticMap_apply] using ha
  refine ⟨a, ?_⟩
  rw [hg.apply_add_self, hcancel, BilinForm.smul_right, hvw]
  ring

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Rescaling `v` by `√(c / B v v)` gives it the value `c` of `B`, when that ratio is
non-negative. -/
lemma apply_smul_sqrt_div_self (B : BilinForm ℝ V) {v : V} {c : ℝ} (hv : B v v ≠ 0)
    (h : 0 ≤ c / B v v) :
    B (√(c / B v v) • v) (√(c / B v v) • v) = c := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, Real.mul_self_sqrt h, div_mul_cancel₀ _ hv]

/-- A vector `x` of negative square, divided by `√(-B x x)`, has square `-1`. -/
theorem apply_inv_sqrt_neg_smul_self (B : BilinForm ℝ V) {x : V} (hx : B x x < 0) :
    B ((√(-B x x))⁻¹ • x) ((√(-B x x))⁻¹ • x) = -1 := by
  have hc : -1 / B x x = (-B x x)⁻¹ := by rw [inv_neg, neg_div, one_div]
  have h := B.apply_smul_sqrt_div_self (c := -1) hx.ne
    (div_nonneg_of_nonpos (by norm_num) hx.le)
  rwa [hc, Real.sqrt_inv] at h

end LinearMap.BilinForm
