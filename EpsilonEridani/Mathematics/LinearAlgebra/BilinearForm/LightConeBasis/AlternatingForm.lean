/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.LightConeBasis.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Hom

/-!
# Light-cone components of an alternating bilinear form

An antisymmetric tensor `F^{μν}`, such as the field strength of a gauge field at a point, is an
alternating bilinear form `F (u, v) = F_{μν} u^μ v^ν`. Relative to a light-cone basis `(n₊, n₋)`
(`LinearMap.BilinForm.LightConeBasis`), where `v⁺ = n₋ · v` and `v⁻ = n₊ · v`, an upper `+`
index is a contraction with `n₋` and an upper `-` index a contraction with `n₊`, so `F` has the
light-cone components

* `F^{+-} = F (n₋, n₊)`, a scalar (`LightConeBasis.plusMinus`);
* `F^{+i}`, the linear form `v ↦ F (n₋, v_T)` on the transverse parts (`plusTransverse`);
* `F^{-i}`, the linear form `v ↦ F (n₊, v_T)` on the transverse parts (`minusTransverse`);
* `F^{ij}`, the bilinear form `(u, v) ↦ F (u_T, v_T)` on the transverse parts
  (`purelyTransverse`).

The transverse indices are not written out: a component with a transverse index is a form on
`V` that only sees the transverse part `v_T` of its argument.

For an alternating form these components are a complete and independent set of data. Writing
`u = u⁺ n₊ + u⁻ n₋ + u_T` and using `F (n, n) = 0` and `F (u, v) = - F (v, u)`,

  `F (u, v) = F^{+-} (u⁻ v⁺ - u⁺ v⁻) + (u⁺ F^{-i}(v) - F^{-i}(u) v⁺)`
  `         + (u⁻ F^{+i}(v) - F^{+i}(u) v⁻) + F^{ij}(u, v)`,

which is `LightConeBasis.ofComponents` applied to the four components. Conversely
`ofComponents` builds from any scalar, any two linear forms and any bilinear form, alternating
on the transverse subspace, an alternating form with exactly the prescribed components. In four
dimensions, with a two-dimensional transverse subspace, this is the count `1 + 2 + 2 + 1 = 6` of
the components of an antisymmetric tensor.

Under the rescaled basis `L.rescale c = (c n₊, c⁻¹ n₋)`, which for `c = e^{-η}` changes the
components of vectors as a boost of rapidity `η` along the light-cone axis does
(`v^± ↦ e^{±η} v^±`), the four components are multiplied by `e^{η}`, `1`, `e^{-η}` and `1`
respectively. The exponent is the light-cone spin `1`, `0`, `-1`, `0` of `F^{+i}`, `F^{+-}`,
`F^{-i}` and `F^{ij}`, which with the mass dimension `2` of a field strength gives their
collinear twists `1`, `2`, `3`, `2`. In particular `F^{+i}` is the only good component of the
gluon field strength, the one entering the leading-twist gluon distributions and the
quark-gluon-quark correlators.

## Main definitions

* `LightConeBasis.plusMinus`, `LightConeBasis.plusTransverse`, `LightConeBasis.minusTransverse`,
  `LightConeBasis.purelyTransverse`: the light-cone components `F^{+-}`, `F^{+i}`, `F^{-i}` and
  `F^{ij}` of a bilinear form, each linear in the form.
* `LightConeBasis.ofComponents`: the bilinear form with prescribed light-cone components.

## Main statements

* `LightConeBasis.ofComponents_plusMinus_plusTransverse_minusTransverse_purelyTransverse`: an
  alternating form is determined by its four light-cone components, through `ofComponents`.
* `LightConeBasis.ext_of_isAlt`: two alternating forms with the same light-cone components are
  equal.
* `LightConeBasis.isAlt_ofComponents` with `plusMinus_ofComponents`,
  `plusTransverse_ofComponents`, `minusTransverse_ofComponents` and
  `purelyTransverse_ofComponents`: any light-cone components occur, for an alternating form.
* `LightConeBasis.plusMinus_rescale`, `LightConeBasis.plusTransverse_rescale`,
  `LightConeBasis.minusTransverse_rescale`, `LightConeBasis.purelyTransverse_rescale`: the
  scaling of the components under a boost along the light-cone axis.
* `LightConeBasis.plusTransverse_swap`, `LightConeBasis.minusTransverse_swap`,
  `LightConeBasis.plusMinus_swap`: exchanging `n₊` and `n₋` exchanges `F^{+i}` and `F^{-i}` and,
  for an alternating form, reverses the sign of `F^{+-}`.

## References

* J. B. Kogut and D. E. Soper, *Quantum electrodynamics in the infinite-momentum frame*,
  Phys. Rev. D1 (1970) 2901.
* R. L. Jaffe, *Spin, twist and hadron structure in deep inelastic processes*,
  arXiv:hep-ph/9602236.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011).
-/

public section

namespace LinearMap.BilinForm.LightConeBasis

open LinearMap (BilinForm)

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {B : BilinForm R V}
  (L : LightConeBasis B)

/-! ### The light-cone components -/

/-- The light-cone component `F^{+-} = F (n₋, n₊)` of a bilinear form. -/
def plusMinus : BilinForm R V →ₗ[R] R where
  toFun F := F L.nMinus L.nPlus
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The light-cone components `F^{+i}` of a bilinear form, as the linear form
`v ↦ F (n₋, v_T)`. -/
def plusTransverse : BilinForm R V →ₗ[R] V →ₗ[R] R where
  toFun F := F L.nMinus ∘ₗ L.transverseProj
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- The light-cone components `F^{-i}` of a bilinear form, as the linear form
`v ↦ F (n₊, v_T)`. -/
def minusTransverse : BilinForm R V →ₗ[R] V →ₗ[R] R where
  toFun F := F L.nPlus ∘ₗ L.transverseProj
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- The purely transverse components `F^{ij}` of a bilinear form, as the bilinear form
`(u, v) ↦ F (u_T, v_T)`. -/
def purelyTransverse : BilinForm R V →ₗ[R] BilinForm R V where
  toFun F := F.compl₁₂ L.transverseProj L.transverseProj
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable (F : BilinForm R V)

theorem plusMinus_apply : L.plusMinus F = F L.nMinus L.nPlus :=
  (rfl)

theorem plusTransverse_apply (v : V) : L.plusTransverse F v = F L.nMinus (L.transverseProj v) :=
  (rfl)

theorem minusTransverse_apply (v : V) : L.minusTransverse F v = F L.nPlus (L.transverseProj v) :=
  (rfl)

theorem purelyTransverse_apply (u v : V) :
    L.purelyTransverse F u v = F (L.transverseProj u) (L.transverseProj v) :=
  (rfl)

/-- The purely transverse components of an alternating form are alternating. -/
theorem isAlt_purelyTransverse {F : BilinForm R V} (hF : F.IsAlt) :
    (L.purelyTransverse F).IsAlt :=
  fun v => hF (L.transverseProj v)

/-- For an alternating form, `F (n₊, n₋) = - F^{+-}`. -/
theorem apply_nPlus_nMinus_eq_neg_plusMinus {F : BilinForm R V} (hF : F.IsAlt) :
    F L.nPlus L.nMinus = -L.plusMinus F :=
  (LinearMap.IsAlt.neg hF _ _).symm

/-! ### Exchanging `n₊` and `n₋` -/

@[simp]
theorem plusTransverse_swap : L.swap.plusTransverse = L.minusTransverse := by
  ext F v
  simp [plusTransverse_apply, minusTransverse_apply]

@[simp]
theorem minusTransverse_swap : L.swap.minusTransverse = L.plusTransverse := by
  ext F v
  simp [plusTransverse_apply, minusTransverse_apply]

@[simp]
theorem purelyTransverse_swap : L.swap.purelyTransverse = L.purelyTransverse := by
  ext F u v
  simp [purelyTransverse_apply]

/-- Exchanging `n₊` and `n₋` reverses the sign of `F^{+-}` for an alternating form. -/
theorem plusMinus_swap {F : BilinForm R V} (hF : F.IsAlt) :
    L.swap.plusMinus F = -L.plusMinus F := by
  simpa [plusMinus_apply] using L.apply_nPlus_nMinus_eq_neg_plusMinus hF

/-! ### Boost weights -/

/-- `F^{+-}` is invariant under a boost along the light-cone axis: it has light-cone spin `0`. -/
@[simp]
theorem plusMinus_rescale (c : Rˣ) : (L.rescale c).plusMinus = L.plusMinus := by
  ext F
  simp [plusMinus_apply]

/-- In the basis `(c n₊, c⁻¹ n₋)` `F^{+i}` is multiplied by `c⁻¹`, so by `e^{η}` under a boost of
rapidity `η` along the light-cone axis: it has light-cone spin `1`. -/
@[simp]
theorem plusTransverse_rescale (c : Rˣ) :
    (L.rescale c).plusTransverse = (↑c⁻¹ : R) • L.plusTransverse := by
  ext F v
  simp [plusTransverse_apply]

/-- In the basis `(c n₊, c⁻¹ n₋)` `F^{-i}` is multiplied by `c`, so by `e^{-η}` under a boost of
rapidity `η` along the light-cone axis: it has light-cone spin `-1`. -/
@[simp]
theorem minusTransverse_rescale (c : Rˣ) :
    (L.rescale c).minusTransverse = (c : R) • L.minusTransverse := by
  ext F v
  simp [minusTransverse_apply]

/-- `F^{ij}` is invariant under a boost along the light-cone axis: it has light-cone spin `0`. -/
@[simp]
theorem purelyTransverse_rescale (c : Rˣ) :
    (L.rescale c).purelyTransverse = L.purelyTransverse := by
  ext F u v
  simp [purelyTransverse_apply]

/-! ### Reconstruction from the light-cone components -/

/-- The bilinear form with light-cone components `F^{+-} = a`, `F^{+i} = α`, `F^{-i} = β` and
`F^{ij} = G`, where only the transverse parts of the arguments of `α`, `β` and `G` are used:

  `(u, v) ↦ a (u⁻ v⁺ - u⁺ v⁻) + (u⁺ β (v_T) - β (u_T) v⁺) + (u⁻ α (v_T) - α (u_T) v⁻)`
  `          + G (u_T, v_T)`.

It is alternating when `G` is alternating on the transverse subspace (`isAlt_ofComponents`),
and every alternating form is of this shape
(`ofComponents_plusMinus_plusTransverse_minusTransverse_purelyTransverse`). -/
def ofComponents (a : R) (α β : V →ₗ[R] R) (G : BilinForm R V) : BilinForm R V :=
  a • (linMulLin L.minus L.plus - linMulLin L.plus L.minus) +
    (linMulLin L.plus (β ∘ₗ L.transverseProj) - linMulLin (β ∘ₗ L.transverseProj) L.plus) +
    (linMulLin L.minus (α ∘ₗ L.transverseProj) - linMulLin (α ∘ₗ L.transverseProj) L.minus) +
    L.purelyTransverse G

variable (a : R) (α β : V →ₗ[R] R) (G : BilinForm R V)

theorem ofComponents_apply (u v : V) :
    L.ofComponents a α β G u v =
      a * (L.minus u * L.plus v - L.plus u * L.minus v) +
        (L.plus u * β (L.transverseProj v) - β (L.transverseProj u) * L.plus v) +
        (L.minus u * α (L.transverseProj v) - α (L.transverseProj u) * L.minus v) +
        G (L.transverseProj u) (L.transverseProj v) := by
  simp [ofComponents, purelyTransverse_apply]

@[simp]
theorem plusMinus_ofComponents : L.plusMinus (L.ofComponents a α β G) = a := by
  simp [plusMinus_apply, ofComponents_apply]

@[simp]
theorem plusTransverse_ofComponents :
    L.plusTransverse (L.ofComponents a α β G) = α ∘ₗ L.transverseProj := by
  ext v
  simp [plusTransverse_apply, ofComponents_apply]

@[simp]
theorem minusTransverse_ofComponents :
    L.minusTransverse (L.ofComponents a α β G) = β ∘ₗ L.transverseProj := by
  ext v
  simp [minusTransverse_apply, ofComponents_apply]

@[simp]
theorem purelyTransverse_ofComponents :
    L.purelyTransverse (L.ofComponents a α β G) = L.purelyTransverse G := by
  ext u v
  simp [purelyTransverse_apply, ofComponents_apply]

/-- `ofComponents a α β G` is alternating when `G` is alternating on the transverse subspace. -/
theorem isAlt_ofComponents {G : BilinForm R V} (hG : (L.purelyTransverse G).IsAlt) :
    (L.ofComponents a α β G).IsAlt := by
  intro v
  have := hG v
  simp only [purelyTransverse_apply] at this
  simp only [ofComponents_apply, this]
  ring

/-- **The light-cone decomposition of an alternating form.** An alternating bilinear form is
the form `ofComponents` built from its light-cone components `F^{+-}`, `F^{+i}`, `F^{-i}` and
`F^{ij}`. -/
theorem ofComponents_plusMinus_plusTransverse_minusTransverse_purelyTransverse
    {F : BilinForm R V} (hF : F.IsAlt) :
    L.ofComponents (L.plusMinus F) (L.plusTransverse F) (L.minusTransverse F)
      (L.purelyTransverse F) = F := by
  ext u v
  conv_rhs =>
    rw [← L.plus_smul_add_minus_smul_add_transverseProj_eq u,
      ← L.plus_smul_add_minus_smul_add_transverseProj_eq v]
  have h₁ := LinearMap.IsAlt.neg hF L.nPlus L.nMinus
  have h₂ := LinearMap.IsAlt.neg hF (L.transverseProj u) L.nPlus
  have h₃ := LinearMap.IsAlt.neg hF (L.transverseProj u) L.nMinus
  simp only [ofComponents_apply, plusMinus_apply, plusTransverse_apply, minusTransverse_apply,
    purelyTransverse_apply, transverseProj_transverseProj_eq, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hF.self_eq_zero, ← h₁, ← h₂, ← h₃]
  ring

/-- Two alternating forms with the same light-cone components are equal. -/
theorem ext_of_isAlt {F F' : BilinForm R V} (hF : F.IsAlt) (hF' : F'.IsAlt)
    (h₀ : L.plusMinus F = L.plusMinus F') (h₁ : L.plusTransverse F = L.plusTransverse F')
    (h₂ : L.minusTransverse F = L.minusTransverse F')
    (h₃ : L.purelyTransverse F = L.purelyTransverse F') : F = F' := by
  rw [← L.ofComponents_plusMinus_plusTransverse_minusTransverse_purelyTransverse hF,
    ← L.ofComponents_plusMinus_plusTransverse_minusTransverse_purelyTransverse hF', h₀, h₁, h₂, h₃]

end LinearMap.BilinForm.LightConeBasis
