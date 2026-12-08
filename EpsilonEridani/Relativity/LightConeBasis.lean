/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.LightConeBasis
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.VolumeForm
public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct

/-!
# The standard light-cone basis of Minkowski space

The light-cone basis `n± = (e₀ ± eᵢ)/√2` of `d + 1`-dimensional Minkowski space along a spatial
axis `i` is `LightConeBasis.minkowskiAxis i`, a light-cone basis in the sense of
`EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.LightConeBasis`. Its light-cone components
are the combinations `v⁺ = (v⁰ + vⁱ)/√2` and `v⁻ = (v⁰ - vⁱ)/√2` of the time and `i`-th spatial
components of a vector (`minkowskiAxis_plus_apply`, `minkowskiAxis_minus_apply`), and a vector is
transverse exactly when those two components vanish (`mem_transverse_minkowskiAxis_iff`).

The Minkowski product is symmetric
(`EpsilonEridani.isSymm_toBilinForm_minkowskiProduct` in
`Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions`), so the reflexive-form results
of the general theory, in particular the splitting of the scalar product into light-cone
components and the self-adjointness of the transverse projector, apply to it.

For any light-cone basis of Minkowski space the transverse subspace, the range of the transverse
projector (`LightConeBasis.isProj_transverseProj.range`), has dimension `d - 1`
(`finrank_transverse_minkowskiProduct_add_one_eq`), so the transverse projector has rank two in
four dimensions (`finrank_transverse_minkowskiProduct_eq_two`). This is the kinematic frame of
transverse-momentum-dependent and higher-twist factorisation: transverse momenta `k_T` are the
transverse parts of momenta with respect to such a basis.

The transverse antisymmetric tensor `ε_{T μν} = ε_{μνρσ} n₊^ρ n₋^σ` of a light-cone basis of
Minkowski space, with its second index raised, has components
`(ε_T u)^μ = η^{μμ} ε(u, e_μ, n₊, n₋)` (`transverseEpsRaise_minkowskiProduct_apply`) and pairs as
`⟪ε_T u, v⟫ₘ = ε_T(u, v) = ε(u, v, n₊, n₋)` (`minkowskiProduct_transverseEpsRaise`). In four
dimensions, built from the volume form `EpsilonEridani.minkowskiVolumeForm` (`ε^{0123} = +1`,
`EpsilonEridani.Relativity.Tensors.RealTensor.Vector.VolumeForm`), it squares to minus the
transverse projector, `ε_T^{μν} ε_{Tν}{}^{ρ} = -g_T^{μρ}`
(`transverseEpsRaise_minkowskiVolumeForm_comp_self_apply`): it is a
rotation by a right angle of the transverse plane. For an alternating four-form with another
normalisation `c = ε(e₀, e₁, e₂, e₃)` the square is `-c²` times the projector
(`transverseEpsRaise_minkowskiProduct_comp_self`), so the identity is insensitive to the sign
convention chosen for the Levi-Civita tensor. This is the tensor in which the T-odd structures of
transverse-momentum-dependent distributions are written.

## Main definitions

* `LightConeBasis.minkowskiAxis i`: the standard light-cone basis `(n₊, n₋)`, `n± = (e₀ ± eᵢ)/√2`,
  of Minkowski space.

## Main statements

* `LightConeBasis.minkowskiAxis_plus_apply`, `LightConeBasis.minkowskiAxis_minus_apply`:
  the light-cone components `v± = (v⁰ ± vⁱ)/√2`.
* `LightConeBasis.mem_transverse_minkowskiAxis_iff`: a vector is transverse to the standard
  light-cone basis along axis `i` iff its time and `i`-th spatial components vanish.
* `LightConeBasis.minkowskiProduct_nPlus_eq_minus`,
  `LightConeBasis.minkowskiProduct_nMinus_eq_plus`,
  `LightConeBasis.minkowskiProduct_eq_plus_mul_minus_add`: for any light-cone basis of Minkowski
  space, `n₊ · v = v⁻`, `n₋ · v = v⁺` and `u · v = u⁺ v⁻ + u⁻ v⁺ + u_T · v_T`.
* `LightConeBasis.finrank_transverse_minkowskiProduct_add_one_eq`: in `d + 1`-dimensional
  Minkowski space the transverse projector of any light-cone basis has rank `d - 1`.
* `LightConeBasis.finrank_transverse_minkowskiProduct_eq_two`: in four-dimensional Minkowski
  space the transverse projector has rank two.
* `LightConeBasis.transverseEpsRaise_minkowskiProduct_apply`: the components
  `(ε_T u)^μ = η^{μμ} ε(u, e_μ, n₊, n₋)` of the raised transverse antisymmetric tensor.
* `LightConeBasis.minkowskiProduct_transverseEpsRaise`: its characteristic property
  `⟪ε_T u, v⟫ₘ = ε_T(u, v)`.
* `LightConeBasis.transverseEpsRaise_minkowskiVolumeForm_comp_self_apply`,
  `LightConeBasis.transverseEpsRaise_minkowskiVolumeForm_comp_self`: the transverse antisymmetric
  tensor squares to minus the transverse projector, `ε_T ∘ ε_T = -g_T`.
* `LightConeBasis.transverseEpsRaise_minkowskiProduct_comp_self`: for an alternating four-form
  with normalisation `c = ε(e₀, e₁, e₂, e₃)`, the square is `-c²` times the transverse projector.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011).
* P. J. Mulders and R. D. Tangerman, *The complete tree-level result up to order 1/Q for
  polarized deep-inelastic leptoproduction*, Nucl. Phys. B461 (1996) 197.
-/

public section

namespace LinearMap.BilinForm

/-! ### The standard light-cone basis of Minkowski space -/

section Minkowski

open Lorentz Vector
open Module

variable {d : ℕ}

namespace LightConeBasis

/-- The vector `(e₀ + s eᵢ)/√2`; both standard light-cone vectors are of this form. -/
private noncomputable def axisVector (i : Fin d) (s : ℝ) : Vector d :=
  (√2)⁻¹ • (basis (Sum.inl 0) + s • basis (Sum.inr i))

private theorem minkowskiProduct_axisVector_left (i : Fin d) (s : ℝ) (v : Vector d) :
    ⟪axisVector i s, v⟫ₘ = (v.timeComponent - s * v.spatialPart i) / √2 := by
  simp only [axisVector, map_smul, map_add, _root_.add_apply,
    FunLike.coe_smul, Pi.smul_apply, minkowskiProduct_basis_left,
    minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i, smul_eq_mul]
  ring

private theorem axisVector_timeComponent (i : Fin d) (s : ℝ) :
    timeComponent (axisVector i s) = (√2)⁻¹ := by
  simp [axisVector, basis_apply]

private theorem axisVector_spatialPart (i : Fin d) (s : ℝ) :
    spatialPart (axisVector i s) i = (√2)⁻¹ * s := by
  simp [axisVector, basis_apply]

private theorem minkowskiProduct_axisVector (i : Fin d) (s t : ℝ) :
    ⟪axisVector i s, axisVector i t⟫ₘ = (1 - s * t) / 2 := by
  have h : (√2)⁻¹ * (√2)⁻¹ = 2⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
  rw [minkowskiProduct_axisVector_left, axisVector_timeComponent, axisVector_spatialPart]
  -- The left-hand side is `(1 - s * t) * ((√2)⁻¹ * (√2)⁻¹)`.
  linear_combination (1 - s * t) * h

/-- The standard light-cone basis `n± = (e₀ ± eᵢ)/√2` of `d + 1`-dimensional Minkowski space,
along the spatial axis `i`. -/
noncomputable def minkowskiAxis (i : Fin d) :
    LightConeBasis (minkowskiProduct (d := d)).toBilinForm where
  nPlus := axisVector i 1
  nMinus := axisVector i (-1)
  nPlus_nPlus_eq_zero := by norm_num [minkowskiProduct_axisVector]
  nMinus_nMinus_eq_zero := by norm_num [minkowskiProduct_axisVector]
  nPlus_nMinus_eq_one := by norm_num [minkowskiProduct_axisVector]
  nMinus_nPlus_eq_one := by norm_num [minkowskiProduct_axisVector]

/- The structure projections of `minkowskiAxis i`, holding by unfolding the definition. -/
private theorem minkowskiAxis_nPlus_eq (i : Fin d) : (minkowskiAxis i).nPlus = axisVector i 1 :=
  rfl

private theorem minkowskiAxis_nMinus_eq (i : Fin d) :
    (minkowskiAxis i).nMinus = axisVector i (-1) :=
  rfl

theorem minkowskiAxis_nPlus_eq_smul_add (i : Fin d) :
    (minkowskiAxis i).nPlus = (√2)⁻¹ • (basis (Sum.inl 0) + basis (Sum.inr i)) := by
  rw [minkowskiAxis_nPlus_eq, axisVector, one_smul]

theorem minkowskiAxis_nMinus_eq_smul_sub (i : Fin d) :
    (minkowskiAxis i).nMinus = (√2)⁻¹ • (basis (Sum.inl 0) - basis (Sum.inr i)) := by
  rw [minkowskiAxis_nMinus_eq, axisVector, neg_one_smul, _root_.sub_eq_add_neg]

/-- The plus component in the standard basis, `v⁺ = (v⁰ + vⁱ)/√2`. -/
@[simp low]
theorem minkowskiAxis_plus_apply (i : Fin d) (v : Vector d) :
    (minkowskiAxis i).plus v = (v.timeComponent + v.spatialPart i) / √2 := by
  rw [plus_apply, ContinuousLinearMap.toBilinForm_apply, minkowskiAxis_nMinus_eq,
    minkowskiProduct_axisVector_left, neg_one_mul, sub_neg_eq_add]

/-- The minus component in the standard basis, `v⁻ = (v⁰ - vⁱ)/√2`. -/
@[simp low]
theorem minkowskiAxis_minus_apply (i : Fin d) (v : Vector d) :
    (minkowskiAxis i).minus v = (v.timeComponent - v.spatialPart i) / √2 := by
  rw [minus_apply, ContinuousLinearMap.toBilinForm_apply, minkowskiAxis_nPlus_eq,
    minkowskiProduct_axisVector_left, one_mul]

/-- A vector is transverse to the standard light-cone basis along axis `i` iff its time and
`i`-th spatial components vanish. -/
@[simp high]
theorem mem_transverse_minkowskiAxis_iff (i : Fin d) (v : Vector d) :
    v ∈ (minkowskiAxis i).transverse ↔ v.timeComponent = 0 ∧ v.spatialPart i = 0 := by
  have h : √2 ≠ 0 := by positivity
  rw [mem_transverse_iff, minkowskiAxis_plus_apply, minkowskiAxis_minus_apply, div_eq_zero_iff,
    div_eq_zero_iff, or_iff_left h, or_iff_left h]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- For any light-cone basis of Minkowski space, `n₊ · v = v⁻`. -/
@[simp]
theorem minkowskiProduct_nPlus_eq_minus (L : LightConeBasis (minkowskiProduct (d := d)).toBilinForm)
    (v : Vector d) : ⟪L.nPlus, v⟫ₘ = L.minus v := by
  rw [minus_apply, ContinuousLinearMap.toBilinForm_apply]

/-- For any light-cone basis of Minkowski space, `n₋ · v = v⁺`. -/
@[simp]
theorem minkowskiProduct_nMinus_eq_plus (L : LightConeBasis (minkowskiProduct (d := d)).toBilinForm)
    (v : Vector d) : ⟪L.nMinus, v⟫ₘ = L.plus v := by
  rw [plus_apply, ContinuousLinearMap.toBilinForm_apply]

/-- For any light-cone basis of Minkowski space, `v · n₊ = v⁻`. -/
@[simp]
theorem minkowskiProduct_nPlus_right_eq_minus
    (L : LightConeBasis (minkowskiProduct (d := d)).toBilinForm) (v : Vector d) :
    ⟪v, L.nPlus⟫ₘ = L.minus v := by
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    L.bilinForm_nPlus_right_eq_minus EpsilonEridani.isSymm_toBilinForm_minkowskiProduct.isRefl v

/-- For any light-cone basis of Minkowski space, `v · n₋ = v⁺`. -/
@[simp]
theorem minkowskiProduct_nMinus_right_eq_plus
    (L : LightConeBasis (minkowskiProduct (d := d)).toBilinForm) (v : Vector d) :
    ⟪v, L.nMinus⟫ₘ = L.plus v := by
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    L.bilinForm_nMinus_right_eq_plus EpsilonEridani.isSymm_toBilinForm_minkowskiProduct.isRefl v

/-- The Minkowski product in light-cone components, `u · v = u⁺ v⁻ + u⁻ v⁺ + u_T · v_T`. -/
theorem minkowskiProduct_eq_plus_mul_minus_add
    (L : LightConeBasis (minkowskiProduct (d := d)).toBilinForm) (u v : Vector d) :
    ⟪u, v⟫ₘ = L.plus u * L.minus v + L.minus u * L.plus v +
      ⟪L.transverseProj u, L.transverseProj v⟫ₘ := by
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    L.bilinForm_eq_plus_mul_minus_add EpsilonEridani.isSymm_toBilinForm_minkowskiProduct.isRefl u v

/-- For any light-cone basis of `d + 1`-dimensional Minkowski space the transverse subspace, the
range of the transverse projector (`L.isProj_transverseProj.range`), has dimension `d - 1`. -/
theorem finrank_transverse_minkowskiProduct_add_one_eq
    (L : LightConeBasis (minkowskiProduct (d := d)).toBilinForm) :
    finrank ℝ L.transverse + 1 = d := by
  have h := L.finrank_transverse_add_two_eq
  rw [finrank_eq_card_basis basis, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
  omega

/-- In four-dimensional Minkowski space the transverse projector of any light-cone basis has
rank two. -/
theorem finrank_transverse_minkowskiProduct_eq_two
    (L : LightConeBasis (minkowskiProduct (d := 3)).toBilinForm) :
    finrank ℝ L.transverse = 2 := by
  have h := L.finrank_transverse_minkowskiProduct_add_one_eq
  omega

/-! ### The light-cone relations in the Minkowski product

These four relations are deliberately not `@[simp]` lemmas: `simp` already proves each of them
from the component relations `minkowskiProduct_nPlus_eq_minus`, `minkowskiProduct_nMinus_eq_plus`,
`minkowskiProduct_nPlus_right_eq_minus` and `minkowskiProduct_nMinus_right_eq_plus` together with
`minus_nPlus_eq_zero`, `plus_nMinus_eq_zero`, `plus_nPlus_eq_one` and `minus_nMinus_eq_one`, so
adding them to the simp set is redundant (the `simpNF` linter rejects them as duplicates). -/

section Relations

variable (L : LightConeBasis (minkowskiProduct (d := d)).toBilinForm)

/-- `n₊` is light-like: `⟪n₊, n₊⟫ₘ = 0`. -/
theorem minkowskiProduct_nPlus_nPlus_eq_zero : ⟪L.nPlus, L.nPlus⟫ₘ = 0 := by
  rw [← ContinuousLinearMap.toBilinForm_apply, L.nPlus_nPlus_eq_zero]

/-- `n₋` is light-like: `⟪n₋, n₋⟫ₘ = 0`. -/
theorem minkowskiProduct_nMinus_nMinus_eq_zero : ⟪L.nMinus, L.nMinus⟫ₘ = 0 := by
  rw [← ContinuousLinearMap.toBilinForm_apply, L.nMinus_nMinus_eq_zero]

/-- `⟪n₊, n₋⟫ₘ = 1`. -/
theorem minkowskiProduct_nPlus_nMinus_eq_one : ⟪L.nPlus, L.nMinus⟫ₘ = 1 := by
  rw [← ContinuousLinearMap.toBilinForm_apply, L.nPlus_nMinus_eq_one]

/-- `⟪n₋, n₊⟫ₘ = 1`. -/
theorem minkowskiProduct_nMinus_nPlus_eq_one : ⟪L.nMinus, L.nPlus⟫ₘ = 1 := by
  rw [← ContinuousLinearMap.toBilinForm_apply, L.nMinus_nPlus_eq_one]

end Relations

/-! ### The transverse antisymmetric tensor -/

section TransverseEps

open EpsilonEridani (nondegenerate_toBilinForm_minkowskiProduct
  minkowskiVolumeForm minkowskiVolumeFormRaise minkowskiVolumeFormRaise_minkowskiVolumeFormRaise)

/-- The raised transverse antisymmetric tensor of Minkowski space in components, for any
alternating four-form `ε`: `(E u)^μ = η^{μμ} ε(u, e_μ, n₊, n₋)`. -/
theorem transverseEpsRaise_minkowskiProduct_apply
    (L : LightConeBasis (minkowskiProduct (d := d)).toBilinForm) (ε : Vector d [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (u : Vector d) (μ : Fin 1 ⊕ Fin d) :
    L.transverseEpsRaise ε nondegenerate_toBilinForm_minkowskiProduct u μ =
      minkowskiMatrix μ μ * ε ![u, basis μ, L.nPlus, L.nMinus] := by
  rw [transverseEpsRaise_def, AlternatingMap.bilinMapRaise_minkowskiProduct_apply]

/-- The characteristic property of the raised transverse antisymmetric tensor of Minkowski space,
stated with the Minkowski product: `⟪E u, v⟫ₘ = ε_T(u, v)`, which `transverseEps_apply` unfolds to
`ε(u, v, n₊, n₋)`. The right-hand side is kept as `transverseEps`, so that `simp` goes on to use its
alternation and vanishing lemmas. -/
@[simp]
theorem minkowskiProduct_transverseEpsRaise
    (L : LightConeBasis (minkowskiProduct (d := d)).toBilinForm) (ε : Vector d [⋀^Fin 4]→ₗ[ℝ] ℝ)
    (u v : Vector d) :
    ⟪L.transverseEpsRaise ε nondegenerate_toBilinForm_minkowskiProduct u, v⟫ₘ =
      L.transverseEps ε u v := by
  rw [transverseEpsRaise_def, AlternatingMap.minkowskiProduct_bilinMapRaise, transverseEps_def]

variable (L : LightConeBasis (minkowskiProduct (d := 3)).toBilinForm)

/-- At the volume form, the raised transverse antisymmetric tensor of a light-cone basis of
four-dimensional Minkowski space is the contraction `minkowskiVolumeFormRaise n₊ n₋` of the volume
form with `n₊` and `n₋`. -/
theorem transverseEpsRaise_minkowskiVolumeForm_eq_minkowskiVolumeFormRaise :
    L.transverseEpsRaise minkowskiVolumeForm nondegenerate_toBilinForm_minkowskiProduct =
      minkowskiVolumeFormRaise L.nPlus L.nMinus := by
  -- Both are `minkowskiVolumeForm.bilinMapRaise ![n₊, n₋]`.
  rw [transverseEpsRaise_def, EpsilonEridani.minkowskiVolumeFormRaise_def]

/-- The transverse antisymmetric tensor of Minkowski space squares to minus the transverse
projector, `ε_T^{μν} ε_{Tν}{}^{ρ} = -g_T^{μρ}`. -/
@[simp]
theorem transverseEpsRaise_minkowskiVolumeForm_comp_self_apply
    (u : Vector 3) :
    L.transverseEpsRaise minkowskiVolumeForm nondegenerate_toBilinForm_minkowskiProduct
      (L.transverseEpsRaise minkowskiVolumeForm nondegenerate_toBilinForm_minkowskiProduct u) =
      -L.transverseProj u := by
  simp only [transverseEpsRaise_minkowskiVolumeForm_eq_minkowskiVolumeFormRaise,
    minkowskiVolumeFormRaise_minkowskiVolumeFormRaise, minkowskiProduct_nPlus_nPlus_eq_zero,
    minkowskiProduct_nMinus_nMinus_eq_zero, minkowskiProduct_nPlus_nMinus_eq_one,
    transverseProj_apply,
    plus_apply, minus_apply, ContinuousLinearMap.toBilinForm_apply]
  module

/-- The transverse antisymmetric tensor of Minkowski space squares to minus the transverse
projector, as an identity of endomorphisms: `ε_T ∘ ε_T = -g_T`. -/
theorem transverseEpsRaise_minkowskiVolumeForm_comp_self :
    L.transverseEpsRaise minkowskiVolumeForm nondegenerate_toBilinForm_minkowskiProduct ∘ₗ
      L.transverseEpsRaise minkowskiVolumeForm nondegenerate_toBilinForm_minkowskiProduct =
      -L.transverseProj :=
  LinearMap.ext (L.transverseEpsRaise_minkowskiVolumeForm_comp_self_apply)

/-- For any alternating four-form `ε` on four-dimensional Minkowski space, with normalisation
`c = ε(e₀, e₁, e₂, e₃)`, the raised transverse antisymmetric tensor squares to `-c²` times the
transverse projector. In particular the square does not depend on the sign convention for `ε`. -/
theorem transverseEpsRaise_minkowskiProduct_comp_self_apply
    (ε : Vector 3 [⋀^Fin 4]→ₗ[ℝ] ℝ) (u : Vector 3) :
    L.transverseEpsRaise ε nondegenerate_toBilinForm_minkowskiProduct
      (L.transverseEpsRaise ε nondegenerate_toBilinForm_minkowskiProduct u) =
      -(ε basisFin4 ^ 2) • L.transverseProj u := by
  set c := ε basisFin4 with hc
  have hε : ε = -c • minkowskiVolumeForm := ε.eq_smul_minkowskiVolumeForm
  rw [hε]
  simp only [transverseEpsRaise_smul, LinearMap.smul_apply, map_smul,
    transverseEpsRaise_minkowskiVolumeForm_comp_self_apply]
  module

/-- For any alternating four-form `ε` on four-dimensional Minkowski space, with normalisation
`c = ε(e₀, e₁, e₂, e₃)`, `E ∘ E = -c² g_T`; for the volume form, `c = -1` and `ε_T ∘ ε_T = -g_T`. -/
theorem transverseEpsRaise_minkowskiProduct_comp_self (ε : Vector 3 [⋀^Fin 4]→ₗ[ℝ] ℝ) :
    L.transverseEpsRaise ε nondegenerate_toBilinForm_minkowskiProduct ∘ₗ
      L.transverseEpsRaise ε nondegenerate_toBilinForm_minkowskiProduct =
      -(ε basisFin4 ^ 2) • L.transverseProj :=
  LinearMap.ext (L.transverseEpsRaise_minkowskiProduct_comp_self_apply ε)

end TransverseEps

end LightConeBasis

end Minkowski

end LinearMap.BilinForm
