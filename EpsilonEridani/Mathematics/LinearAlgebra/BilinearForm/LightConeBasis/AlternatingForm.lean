/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.LightConeBasis.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Hom

/-!
# Light-cone components of an alternating bilinear map

An antisymmetric tensor `F^{μν}`, such as the field strength of a gauge field at a point, is an
alternating bilinear map `F (u, v) = F_{μν} u^μ v^ν`. Its values lie in an `R`-module `M`: the
scalars for an abelian field strength, the colour algebra for the non-abelian field strength
`F^a_{μν} t^a`. Relative to a light-cone basis `(n₊, n₋)`
(`LinearMap.BilinForm.LightConeBasis`), where `v⁺ = n₋ · v` and `v⁻ = n₊ · v`, an upper `+`
index is a contraction with `n₋` and an upper `-` index a contraction with `n₊`, so `F` has the
light-cone components

* `F^{+-} = F (n₋, n₊)`, an element of `M` (`LightConeBasis.plusMinus`);
* `F^{+i}`, the linear map `v ↦ F (n₋, v_T)` on the transverse parts (`plusTransverse`);
* `F^{-i}`, the linear map `v ↦ F (n₊, v_T)` on the transverse parts (`minusTransverse`);
* `F^{ij}`, the bilinear map `(u, v) ↦ F (u_T, v_T)` on the transverse parts
  (`purelyTransverse`).

The transverse indices are not written out: a component with a transverse index is a map on
`V` that only sees the transverse part `v_T` of its argument.

For an alternating map these components are a complete and independent set of data. Writing
`u = u⁺ n₊ + u⁻ n₋ + u_T` and using `F (n, n) = 0` and `F (u, v) = - F (v, u)`,

  `F (u, v) = (u⁻ v⁺ - u⁺ v⁻) F^{+-} + (u⁺ F^{-i}(v) - v⁺ F^{-i}(u))`
  `         + (u⁻ F^{+i}(v) - v⁻ F^{+i}(u)) + F^{ij}(u, v)`,

which is `LightConeBasis.ofComponents` applied to the four components. Conversely, from any
`a : M`, any two linear maps `α`, `β` and any bilinear map `G` alternating on the transverse
subspace, `ofComponents` builds an alternating map with components `F^{+-} = a`,
`F^{+i} = α ∘ transverseProj`, `F^{-i} = β ∘ transverseProj` and `F^{ij} = G (·_T, ·_T)`; these
are exactly `a`, `α`, `β`, `G` when `α`, `β` and `G` only see transverse parts. In four
dimensions, with a two-dimensional transverse subspace, this is the count `1 + 2 + 2 + 1 = 6` of
the components of an antisymmetric tensor.

Under the rescaled basis `L.rescale c = (c n₊, c⁻¹ n₋)`, which for `c = e^{-η}` changes the
components of vectors as a boost of rapidity `η` along the light-cone axis does
(`v^± ↦ e^{±η} v^±`), the components `F^{+i}`, `F^{+-}`, `F^{-i}` and `F^{ij}` are multiplied
by `e^{η}`, `1`, `e^{-η}` and `1` respectively. The exponent is their light-cone spin `1`, `0`,
`-1`, `0`, which with the mass dimension `2` of a field strength gives their
collinear twists `1`, `2`, `3`, `2`. In particular `F^{+i}` is the only good component of the
gluon field strength, the one entering the leading-twist gluon distributions and the
quark-gluon-quark correlators.

## Main definitions

* `LightConeBasis.plusMinus`, `LightConeBasis.plusTransverse`, `LightConeBasis.minusTransverse`,
  `LightConeBasis.purelyTransverse`: the light-cone components `F^{+-}`, `F^{+i}`, `F^{-i}` and
  `F^{ij}` of a bilinear map, each linear in the map.
* `LightConeBasis.ofComponents`: the bilinear map with prescribed light-cone components.

## Main statements

* `LightConeBasis.ofComponents_plusMinus_plusTransverse_minusTransverse_purelyTransverse`: an
  alternating map is determined by its four light-cone components, through `ofComponents`.
* `LightConeBasis.ext_of_isAlt`: two alternating maps with the same light-cone components are
  equal.
* `LightConeBasis.isAlt_ofComponents` with `plusMinus_ofComponents`,
  `plusTransverse_ofComponents`, `minusTransverse_ofComponents` and
  `purelyTransverse_ofComponents`: any light-cone components occur, for an alternating map.
* `LightConeBasis.plusMinus_rescale`, `LightConeBasis.plusTransverse_rescale`,
  `LightConeBasis.minusTransverse_rescale`, `LightConeBasis.purelyTransverse_rescale`: the
  scaling of the components under a boost along the light-cone axis.
* `LightConeBasis.plusTransverse_swap`, `LightConeBasis.minusTransverse_swap`,
  `LightConeBasis.plusMinus_swap`: exchanging `n₊` and `n₋` exchanges `F^{+i}` and `F^{-i}` and,
  for an alternating map, reverses the sign of `F^{+-}`.

## References

* J. B. Kogut and D. E. Soper, *Quantum electrodynamics in the infinite-momentum frame*,
  Phys. Rev. D1 (1970) 2901.
* R. L. Jaffe, *Spin, twist and hadron structure in deep inelastic processes*,
  arXiv:hep-ph/9602236.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011).
-/

public section

namespace LinearMap.BilinForm.LightConeBasis

open LinearMap (BilinForm BilinMap)

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M]
  {B : BilinForm R V} (L : LightConeBasis B)

/-! ### The light-cone components -/

/-- The light-cone component `F^{+-} = F (n₋, n₊)` of a bilinear map. -/
def plusMinus : BilinMap R V M →ₗ[R] M where
  toFun F := F L.nMinus L.nPlus
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The light-cone components `F^{+i}` of a bilinear map, as the linear map
`v ↦ F (n₋, v_T)`. -/
def plusTransverse : BilinMap R V M →ₗ[R] V →ₗ[R] M where
  toFun F := F L.nMinus ∘ₗ L.transverseProj
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- The light-cone components `F^{-i}` of a bilinear map, as the linear map
`v ↦ F (n₊, v_T)`. -/
def minusTransverse : BilinMap R V M →ₗ[R] V →ₗ[R] M where
  toFun F := F L.nPlus ∘ₗ L.transverseProj
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- The purely transverse components `F^{ij}` of a bilinear map, as the bilinear map
`(u, v) ↦ F (u_T, v_T)`. -/
def purelyTransverse : BilinMap R V M →ₗ[R] BilinMap R V M where
  toFun F := F.compl₁₂ L.transverseProj L.transverseProj
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable (F : BilinMap R V M)

theorem plusMinus_apply : L.plusMinus F = F L.nMinus L.nPlus :=
  (rfl)

theorem plusTransverse_apply (v : V) : L.plusTransverse F v = F L.nMinus (L.transverseProj v) :=
  (rfl)

theorem minusTransverse_apply (v : V) : L.minusTransverse F v = F L.nPlus (L.transverseProj v) :=
  (rfl)

theorem purelyTransverse_apply (u v : V) :
    L.purelyTransverse F u v = F (L.transverseProj u) (L.transverseProj v) :=
  (rfl)

/-! ### The transverse components only see transverse parts -/

@[simp]
theorem plusTransverse_transverseProj_eq (v : V) :
    L.plusTransverse F (L.transverseProj v) = L.plusTransverse F v := by
  simp [plusTransverse_apply]

@[simp]
theorem minusTransverse_transverseProj_eq (v : V) :
    L.minusTransverse F (L.transverseProj v) = L.minusTransverse F v := by
  simp [minusTransverse_apply]

@[simp]
theorem purelyTransverse_transverseProj_left_eq (u v : V) :
    L.purelyTransverse F (L.transverseProj u) v = L.purelyTransverse F u v := by
  simp [purelyTransverse_apply]

@[simp]
theorem purelyTransverse_transverseProj_right_eq (u v : V) :
    L.purelyTransverse F u (L.transverseProj v) = L.purelyTransverse F u v := by
  simp [purelyTransverse_apply]

@[simp]
theorem plusTransverse_comp_transverseProj :
    L.plusTransverse F ∘ₗ L.transverseProj = L.plusTransverse F := by
  ext v
  simp

@[simp]
theorem minusTransverse_comp_transverseProj :
    L.minusTransverse F ∘ₗ L.transverseProj = L.minusTransverse F := by
  ext v
  simp

@[simp]
theorem purelyTransverse_purelyTransverse :
    L.purelyTransverse (L.purelyTransverse F) = L.purelyTransverse F := by
  ext u v
  rw [purelyTransverse_apply]
  simp

@[simp]
theorem plusTransverse_nPlus_eq_zero : L.plusTransverse F L.nPlus = 0 := by
  simp [plusTransverse_apply]

@[simp]
theorem plusTransverse_nMinus_eq_zero : L.plusTransverse F L.nMinus = 0 := by
  simp [plusTransverse_apply]

@[simp]
theorem minusTransverse_nPlus_eq_zero : L.minusTransverse F L.nPlus = 0 := by
  simp [minusTransverse_apply]

@[simp]
theorem minusTransverse_nMinus_eq_zero : L.minusTransverse F L.nMinus = 0 := by
  simp [minusTransverse_apply]

@[simp]
theorem purelyTransverse_nPlus_left_eq_zero : L.purelyTransverse F L.nPlus = 0 := by
  ext v
  simp [purelyTransverse_apply]

@[simp]
theorem purelyTransverse_nMinus_left_eq_zero : L.purelyTransverse F L.nMinus = 0 := by
  ext v
  simp [purelyTransverse_apply]

@[simp]
theorem purelyTransverse_nPlus_right_eq_zero (u : V) : L.purelyTransverse F u L.nPlus = 0 := by
  simp [purelyTransverse_apply]

@[simp]
theorem purelyTransverse_nMinus_right_eq_zero (u : V) : L.purelyTransverse F u L.nMinus = 0 := by
  simp [purelyTransverse_apply]

/-- The purely transverse components of an alternating map are alternating. -/
theorem isAlt_purelyTransverse {F : BilinMap R V M} (hF : F.IsAlt) :
    (L.purelyTransverse F).IsAlt := by
  intro v
  simpa [purelyTransverse_apply] using hF (L.transverseProj v)

/-! ### Exchanging `n₊` and `n₋` -/

@[simp]
theorem plusTransverse_swap :
    (L.swap.plusTransverse : BilinMap R V M →ₗ[R] V →ₗ[R] M) = L.minusTransverse := by
  ext F v
  simp [plusTransverse_apply, minusTransverse_apply]

@[simp]
theorem minusTransverse_swap :
    (L.swap.minusTransverse : BilinMap R V M →ₗ[R] V →ₗ[R] M) = L.plusTransverse := by
  ext F v
  simp [plusTransverse_apply, minusTransverse_apply]

@[simp]
theorem purelyTransverse_swap :
    (L.swap.purelyTransverse : BilinMap R V M →ₗ[R] BilinMap R V M) = L.purelyTransverse := by
  ext F u v
  simp [purelyTransverse_apply]

/-- Exchanging `n₊` and `n₋` reverses the sign of `F^{+-}` for an alternating map. -/
theorem plusMinus_swap {F : BilinMap R V M} (hF : F.IsAlt) :
    L.swap.plusMinus F = -L.plusMinus F := by
  rw [plusMinus_apply, plusMinus_apply, nPlus_swap, nMinus_swap]
  exact (hF.neg _ _).symm

/-! ### Boost weights -/

/-- `F^{+-}` is invariant under a boost along the light-cone axis: it has light-cone spin `0`. -/
@[simp]
theorem plusMinus_rescale (c : Rˣ) :
    ((L.rescale c).plusMinus : BilinMap R V M →ₗ[R] M) = L.plusMinus := by
  ext F
  simp [plusMinus_apply, smul_smul]

/-- In the basis `(c n₊, c⁻¹ n₋)` `F^{+i}` is multiplied by `c⁻¹`, so by `e^{η}` under a boost of
rapidity `η` along the light-cone axis: it has light-cone spin `1`. -/
@[simp]
theorem plusTransverse_rescale (c : Rˣ) :
    ((L.rescale c).plusTransverse : BilinMap R V M →ₗ[R] V →ₗ[R] M) =
      (↑c⁻¹ : R) • L.plusTransverse := by
  ext F v
  simp [plusTransverse_apply]

/-- In the basis `(c n₊, c⁻¹ n₋)` `F^{-i}` is multiplied by `c`, so by `e^{-η}` under a boost of
rapidity `η` along the light-cone axis: it has light-cone spin `-1`. -/
@[simp]
theorem minusTransverse_rescale (c : Rˣ) :
    ((L.rescale c).minusTransverse : BilinMap R V M →ₗ[R] V →ₗ[R] M) =
      (c : R) • L.minusTransverse := by
  ext F v
  simp [minusTransverse_apply]

/-- `F^{ij}` is invariant under a boost along the light-cone axis: it has light-cone spin `0`. -/
@[simp]
theorem purelyTransverse_rescale (c : Rˣ) :
    ((L.rescale c).purelyTransverse : BilinMap R V M →ₗ[R] BilinMap R V M) =
      L.purelyTransverse := by
  ext F u v
  simp [purelyTransverse_apply]

/-! ### Reconstruction from the light-cone components -/

/-- The bilinear map with light-cone components `F^{+-} = a`, `F^{+i} = α ∘ transverseProj`,
`F^{-i} = β ∘ transverseProj` and `F^{ij} = G (·_T, ·_T)`:

  `(u, v) ↦ (u⁻ v⁺ - u⁺ v⁻) • a + (u⁺ • β (v_T) - v⁺ • β (u_T))`
  `          + (u⁻ • α (v_T) - v⁻ • α (u_T)) + G (u_T, v_T)`.

These are exactly `a`, `α`, `β` and `G` when `α`, `β` and `G` only see the transverse parts of
their arguments. It is alternating when `G` is alternating on the transverse subspace
(`isAlt_ofComponents`), and every alternating map is of this shape
(`ofComponents_plusMinus_plusTransverse_minusTransverse_purelyTransverse`). -/
def ofComponents (a : M) (α β : V →ₗ[R] M) (G : BilinMap R V M) : BilinMap R V M :=
  (linMulLin L.minus L.plus - linMulLin L.plus L.minus).compr₂ (LinearMap.toSpanSingleton R M a) +
    (L.plus.smulRight (β ∘ₗ L.transverseProj) - (L.plus.smulRight (β ∘ₗ L.transverseProj)).flip) +
    (L.minus.smulRight (α ∘ₗ L.transverseProj) -
      (L.minus.smulRight (α ∘ₗ L.transverseProj)).flip) +
    L.purelyTransverse G

variable (a : M) (α β : V →ₗ[R] M) (G : BilinMap R V M)

theorem ofComponents_apply (u v : V) :
    L.ofComponents a α β G u v =
      (L.minus u * L.plus v - L.plus u * L.minus v) • a +
        (L.plus u • β (L.transverseProj v) - L.plus v • β (L.transverseProj u)) +
        (L.minus u • α (L.transverseProj v) - L.minus v • α (L.transverseProj u)) +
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
theorem isAlt_ofComponents {G : BilinMap R V M} (hG : (L.purelyTransverse G).IsAlt) :
    (L.ofComponents a α β G).IsAlt := by
  intro v
  have := hG v
  simp only [purelyTransverse_apply] at this
  simp [ofComponents_apply, this, mul_comm]

/-- **The light-cone decomposition of an alternating map.** An alternating bilinear map is
the map `ofComponents` built from its light-cone components `F^{+-}`, `F^{+i}`, `F^{-i}` and
`F^{ij}`. -/
theorem ofComponents_plusMinus_plusTransverse_minusTransverse_purelyTransverse
    {F : BilinMap R V M} (hF : F.IsAlt) :
    L.ofComponents (L.plusMinus F) (L.plusTransverse F) (L.minusTransverse F)
      (L.purelyTransverse F) = F := by
  ext u v
  conv_rhs =>
    rw [← L.plus_smul_add_minus_smul_add_transverseProj_eq u,
      ← L.plus_smul_add_minus_smul_add_transverseProj_eq v]
  have h₁ := LinearMap.IsAlt.neg hF L.nPlus L.nMinus
  have h₂ := LinearMap.IsAlt.neg hF (L.transverseProj u) L.nPlus
  have h₃ := LinearMap.IsAlt.neg hF (L.transverseProj u) L.nMinus
  simp only [ofComponents_apply, plusTransverse_transverseProj_eq,
    minusTransverse_transverseProj_eq, purelyTransverse_transverseProj_left_eq,
    purelyTransverse_transverseProj_right_eq]
  simp only [plusMinus_apply, plusTransverse_apply, minusTransverse_apply, purelyTransverse_apply,
    map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hF.self_eq_zero, ← h₁, ← h₂,
    ← h₃]
  module

/-- Two alternating maps with the same light-cone components are equal. -/
theorem ext_of_isAlt {F F' : BilinMap R V M} (hF : F.IsAlt) (hF' : F'.IsAlt)
    (h₀ : L.plusMinus F = L.plusMinus F') (h₁ : L.plusTransverse F = L.plusTransverse F')
    (h₂ : L.minusTransverse F = L.minusTransverse F')
    (h₃ : L.purelyTransverse F = L.purelyTransverse F') : F = F' := by
  rw [← L.ofComponents_plusMinus_plusTransverse_minusTransverse_purelyTransverse hF,
    ← L.ofComponents_plusMinus_plusTransverse_minusTransverse_purelyTransverse hF', h₀, h₁, h₂, h₃]

end LinearMap.BilinForm.LightConeBasis
