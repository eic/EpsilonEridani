/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.LightConeBasis.Basic
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.LightFront
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.VolumeForm
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.Rapidity
public import Physlib.Relativity.Causality.TimeLike
public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
import TauCeti.Analysis.InnerProductSpace.Positive.Definite

/-!
# The standard light-cone basis of Minkowski space

The light-cone basis `n± = (e₀ ± eᵢ)/√2` of `d + 1`-dimensional Minkowski space along a spatial
axis `i` is `LightConeBasis.minkowskiAxis i`, a light-cone basis in the sense of
`EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.LightConeBasis.Basic`. Its light-cone
components are the combinations `v⁺ = (v⁰ + vⁱ)/√2` and `v⁻ = (v⁰ - vⁱ)/√2` of the time and `i`-th
spatial components of a vector (`minkowskiAxis_plus_apply`, `minkowskiAxis_minus_apply`), and a
vector is transverse exactly when those two components vanish (`mem_transverse_minkowskiAxis_iff`).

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

The transverse subspace is spacelike: a nonzero transverse vector is orthogonal to the timelike
vector `n₊ + n₋`, so it has negative square (`minkowskiProduct_self_neg_of_mem_transverse`, from
Physlib's `Lorentz.Vector.minkowskiProduct_self_neg_of_timeLike_orthogonal`). Hence
`k² = 2 k⁺ k⁻ + k_T · k_T` with `k_T · k_T ≤ 0`, and `k_T · k_T = 0` only for `k_T = 0`. This
gives the bound `k² ≤ 2 k⁺ k⁻`, with equality exactly for `k_T = 0`; the minus component
`k⁻ = (k² - k_T · k_T) / (2 k⁺)` of a momentum with `k⁺ ≠ 0`, which on the mass shell `k² = m²` is
`(|k_T|² + m²) / (2 k⁺)`; and the description of the light-like vectors with `k⁻ = 0` as the
multiples of `n₊`. These are the facts about the light-cone decomposition of a loop momentum that
the classification of its momentum regions by the scaling of `(k⁺, k⁻, k_T)` rests on.

A boost with speed `β` along the axis `i` acts diagonally on the light-cone components of the
standard basis along that axis: it multiplies `k⁺` by `e^{-ψ}` and `k⁻` by `e^{ψ}`, where
`ψ = artanh β` is the rapidity of the boost, and leaves `k_T` unchanged
(`minkowskiAxis_plus_boost`, `minkowskiAxis_minus_boost`, `minkowskiAxis_transverseProj_boost`).
The rapidity along the axis is `y = ½ log (k⁺ / k⁻)` for `k⁺ k⁻ > 0`
(`Lorentz.Vector.rapidity_single_eq_half_log_minkowskiAxis`), so the boost lowers it by `ψ`, as
`Lorentz.Vector.rapidity_boost_single` states. Physlib's boost lowers rapidities; the boost raising
them by `ψ` (`Lorentz.Vector.rapidity_inv_boost_tanh_single`) and acting by
`(k⁺, k⁻, k_T) ↦ (e^{ψ} k⁺, e^{-ψ} k⁻, k_T)` (`minkowskiAxis_plus_inv_boost_tanh`,
`minkowskiAxis_minus_inv_boost_tanh`, `minkowskiAxis_transverseProj_inv_boost_tanh`), is the
inverse of the boost with speed `tanh ψ`, that is the boost with speed `-tanh ψ`
(`LorentzGroup.boost_inverse`).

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

* `EpsilonEridani.TransverseFrame`: orthonormal coordinates on the common Minkowski orthogonal
  complement of two four-vectors.
* `EpsilonEridani.TransverseFrame.ofNull`: a frame for a null direction and a companion with unit
  pairing.

## Main statements

* `LightConeBasis.minkowskiAxis_plus_apply`, `LightConeBasis.minkowskiAxis_minus_apply`:
  the light-cone components `v± = (v⁰ ± vⁱ)/√2`.
* `LightConeBasis.minkowskiAxis_two_plus_eq_plusComponent`,
  `LightConeBasis.minkowskiAxis_two_minus_eq_minusComponent`: the case of the `z`-axis.
* `LightConeBasis.minkowskiAxis_two_nPlus_eq_ofLightFront`,
  `LightConeBasis.minkowskiAxis_two_nMinus_eq_ofLightFront`: the basis vectors along the `z`-axis
  in light-front components.
* `LightConeBasis.mem_transverse_minkowskiAxis_iff`: a vector is transverse to the standard
  light-cone basis along axis `i` iff its time and `i`-th spatial components vanish.
* `LightConeBasis.minkowskiProduct_nPlus_eq_minus`,
  `LightConeBasis.minkowskiProduct_nMinus_eq_plus`,
  `LightConeBasis.minkowskiProduct_eq_plus_mul_minus_add`: for any light-cone basis of Minkowski
  space, `n₊ · v = v⁻`, `n₋ · v = v⁺` and `u · v = u⁺ v⁻ + u⁻ v⁺ + u_T · v_T`.
* `EpsilonEridani.sum_minkowskiMatrix_smul_eq_add_transverseProj`
  splits a bilinear contraction with the inverse metric into longitudinal and transverse terms.
* `LightConeBasis.transverseProj_eq_neg_sum_minkowskiProduct_smul`,
  `EpsilonEridani.sum_minkowskiMatrix_smul_transverseProj_eq_neg_sum`: the transverse projector and
  the transverse contraction in an orthonormal frame of the transverse subspace.
* `EpsilonEridani.sum_minkowskiMatrix_smul_eq_neg_sum_of_null`: the metric contraction of a
  bilinear map that vanishes along a light-like vector `n` is minus its sum over any orthonormal
  frame orthogonal to `n`.
* `LightConeBasis.finrank_transverse_minkowskiProduct_add_one_eq`: in `d + 1`-dimensional
  Minkowski space the transverse projector of any light-cone basis has rank `d - 1`.
* `LightConeBasis.finrank_transverse_minkowskiProduct_eq_two`: in four-dimensional Minkowski
  space the transverse projector has rank two.
* `LightConeBasis.minkowskiProduct_self_neg_of_mem_transverse`,
  `LightConeBasis.minkowskiProduct_self_nonpos_of_mem_transverse`: transverse vectors are
  spacelike or zero.
* `LightConeBasis.minkowskiProduct_transverseProj_self_nonpos`,
  `LightConeBasis.minkowskiProduct_transverseProj_self_eq_zero_iff`: `k_T · k_T ≤ 0`, with
  equality only for `k_T = 0`.
* `LightConeBasis.minkowskiProduct_self_eq_two_mul_plus_mul_minus_add`: `k² = 2 k⁺ k⁻ + k_T · k_T`.
* `LightConeBasis.minkowskiProduct_self_le_two_mul_plus_mul_minus`,
  `LightConeBasis.minkowskiProduct_self_eq_two_mul_plus_mul_minus_iff`: `k² ≤ 2 k⁺ k⁻`, with
  equality exactly when `k_T = 0`.
* `LightConeBasis.minus_eq_minkowskiProduct_self_sub_div_of_plus_ne_zero`: the minus component
  `k⁻ = (k² - k_T · k_T) / (2 k⁺)`.
* `LightConeBasis.minkowskiProduct_self_eq_zero_iff_eq_plus_smul_nPlus_of_minus_eq_zero`,
  `LightConeBasis.minkowskiProduct_self_eq_zero_and_minus_eq_zero_iff`: the light-like vectors
  with `k⁻ = 0` are the multiples of `n₊`.
* `LightConeBasis.minkowskiAxis_plus_boost`, `LightConeBasis.minkowskiAxis_minus_boost`,
  `LightConeBasis.minkowskiAxis_transverseProj_boost`: the boost with speed `β` along the axis,
  of rapidity `ψ = artanh β`, acts by `(k⁺, k⁻, k_T) ↦ (e^{-ψ} k⁺, e^{ψ} k⁻, k_T)`.
* `LightConeBasis.minkowskiAxis_plus_inv_boost_tanh`,
  `LightConeBasis.minkowskiAxis_minus_inv_boost_tanh`,
  `LightConeBasis.minkowskiAxis_transverseProj_inv_boost_tanh`: the inverse of the boost with
  speed `tanh ψ`, which raises rapidities by `ψ`, acts by
  `(k⁺, k⁻, k_T) ↦ (e^{ψ} k⁺, e^{-ψ} k⁻, k_T)`.
* `Lorentz.Vector.rapidity_single_eq_half_log_minkowskiAxis`: the rapidity along the axis is
  `½ log (k⁺ / k⁻)`.
* `Lorentz.Vector.log_div_le_rapidity_sub_rapidity_single_minkowskiAxis`: two vectors with
  transverse masses at least `m_u`, `m_v` are separated in rapidity by at least
  `log (m_u m_v / (2 u⁺ v⁻))`.
* `Lorentz.Vector.rapidity_sub_rapidity_single_minkowskiAxis_le_log_div`: and by at most
  `log (2 v⁺ u⁻ / (m_u m_v))`.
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

/-- Along the `z`-axis, `n₊` is the four-vector with light-front components `(1, 0, 0)`. -/
theorem minkowskiAxis_two_nPlus_eq_ofLightFront :
    (minkowskiAxis (2 : Fin 3)).nPlus = EpsilonEridani.LightFront.ofLightFront 1 0 0 := by
  rw [minkowskiAxis_nPlus_eq_smul_add]
  apply Lorentz.Vector.ext_lightFront
  · simp [plusComponent_def]
  · simp [minusComponent_def]
  · ext i
    fin_cases i <;> simp

/-- Along the `z`-axis, `n₋` is the four-vector with light-front components `(0, 1, 0)`. -/
theorem minkowskiAxis_two_nMinus_eq_ofLightFront :
    (minkowskiAxis (2 : Fin 3)).nMinus = EpsilonEridani.LightFront.ofLightFront 0 1 0 := by
  rw [minkowskiAxis_nMinus_eq_smul_sub]
  apply Lorentz.Vector.ext_lightFront
  · simp [plusComponent_def]
    ring
  · simp [minusComponent_def]
    field_simp
    norm_num
  · ext i
    fin_cases i <;> simp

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

/-- The linear form `v ↦ v⁺` of the `z`-axis is the light-front plus component. -/
@[simp]
theorem minkowskiAxis_two_plus_eq_plusComponent (v : Vector 3) :
    (minkowskiAxis (2 : Fin 3)).plus v = plusComponent v := by
  rw [minkowskiAxis_plus_apply, plusComponent_def]

/-- The linear form `v ↦ v⁻` of the `z`-axis is the light-front minus component. -/
@[simp]
theorem minkowskiAxis_two_minus_eq_minusComponent (v : Vector 3) :
    (minkowskiAxis (2 : Fin 3)).minus v = minusComponent v := by
  rw [minkowskiAxis_minus_apply, minusComponent_def]

/-- The plus component of a time-longitudinal vector along its spatial axis. -/
theorem minkowskiAxis_plus_ofTimeAndSpatial_single (i : Fin d) (E z : ℝ) :
    (minkowskiAxis i).plus (ofTimeAndSpatial E (EuclideanSpace.single i z)) = (E + z) / √2 := by
  simp [minkowskiAxis_plus_apply]

/-- The minus component of a time-longitudinal vector along its spatial axis. -/
theorem minkowskiAxis_minus_ofTimeAndSpatial_single (i : Fin d) (E z : ℝ) :
    (minkowskiAxis i).minus (ofTimeAndSpatial E (EuclideanSpace.single i z)) = (E - z) / √2 := by
  simp [minkowskiAxis_minus_apply]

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
  rw [Lorentz.Vector.finrank_eq] at h
  omega

/-- In four-dimensional Minkowski space the transverse projector of any light-cone basis has
rank two. -/
theorem finrank_transverse_minkowskiProduct_eq_two
    (L : LightConeBasis (minkowskiProduct (d := 3)).toBilinForm) :
    finrank ℝ L.transverse = 2 := by
  have h := L.finrank_transverse_minkowskiProduct_add_one_eq
  omega

/-! ### Transverse vectors are spacelike -/

/-- **A nonzero transverse vector is spacelike.** For any light-cone basis of Minkowski space, a
nonzero vector of the transverse subspace has negative square: it is orthogonal to the timelike
vector `n₊ + n₋`. -/
theorem minkowskiProduct_self_neg_of_mem_transverse
    (L : LightConeBasis (minkowskiProduct (d := d)).toBilinForm) {w : Vector d}
    (hw : w ∈ L.transverse) (hw0 : w ≠ 0) : ⟪w, w⟫ₘ < 0 := by
  -- `n₊ + n₋` is timelike, `(n₊ + n₋)² = 2`, and `w` is orthogonal to it
  have ht : causalCharacter (L.nPlus + L.nMinus) = .timeLike := by
    rw [timeLike_iff_norm_sq_pos]
    simp only [map_add, _root_.add_apply, minkowskiProduct_nPlus_eq_minus,
      minkowskiProduct_nMinus_eq_plus, minus_nPlus_eq_zero, minus_nMinus_eq_one,
      plus_nPlus_eq_one, plus_nMinus_eq_zero]
    norm_num
  refine minkowskiProduct_self_neg_of_timeLike_orthogonal ht hw0 ?_
  rw [mem_transverse_iff] at hw
  simp [minkowskiProduct_nPlus_eq_minus, minkowskiProduct_nMinus_eq_plus, hw.1, hw.2]

/-- For any light-cone basis of Minkowski space, the Minkowski product is negative semidefinite
on the transverse subspace. This is the hypothesis `∀ w ∈ L.transverse, B w w ≤ 0` of the
general results on light-cone bases, such as
`LinearMap.BilinForm.LightConeBasis.bilinForm_nonneg_of_plus_nonneg_of_minus_nonneg`. -/
theorem minkowskiProduct_self_nonpos_of_mem_transverse
    (L : LightConeBasis (minkowskiProduct (d := d)).toBilinForm) {w : Vector d}
    (hw : w ∈ L.transverse) : ⟪w, w⟫ₘ ≤ 0 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  · exact (L.minkowskiProduct_self_neg_of_mem_transverse hw hw0).le

/-- The transverse part of a vector is spacelike or zero: `k_T · k_T ≤ 0`. -/
theorem minkowskiProduct_transverseProj_self_nonpos
    (L : LightConeBasis (minkowskiProduct (d := d)).toBilinForm) (v : Vector d) :
    ⟪L.transverseProj v, L.transverseProj v⟫ₘ ≤ 0 :=
  L.minkowskiProduct_self_nonpos_of_mem_transverse (L.isProj_transverseProj.map_mem v)

/-- The square of the transverse part of a vector vanishes only when the transverse part does:
`k_T · k_T = 0 ↔ k_T = 0`. -/
@[simp]
theorem minkowskiProduct_transverseProj_self_eq_zero_iff
    (L : LightConeBasis (minkowskiProduct (d := d)).toBilinForm) (v : Vector d) :
    ⟪L.transverseProj v, L.transverseProj v⟫ₘ = 0 ↔ L.transverseProj v = 0 := by
  refine ⟨fun h => by_contra fun h0 => ?_, fun h => by simp [h]⟩
  exact (L.minkowskiProduct_self_neg_of_mem_transverse (L.isProj_transverseProj.map_mem v) h0).ne h

/-! ### The square of a vector in light-cone components -/

/-- The square of a vector in light-cone components, `k² = 2 k⁺ k⁻ + k_T · k_T`, for any
light-cone basis of Minkowski space. -/
theorem minkowskiProduct_self_eq_two_mul_plus_mul_minus_add
    (L : LightConeBasis (minkowskiProduct (d := d)).toBilinForm) (v : Vector d) :
    ⟪v, v⟫ₘ = 2 * L.plus v * L.minus v + ⟪L.transverseProj v, L.transverseProj v⟫ₘ := by
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    L.bilinForm_self_eq_two_mul_plus_mul_minus_add
      EpsilonEridani.isSymm_toBilinForm_minkowskiProduct.isRefl v

/-- The square of a vector is at most twice the product of its light-cone components,
`k² ≤ 2 k⁺ k⁻`, since its transverse part is spacelike or zero. -/
theorem minkowskiProduct_self_le_two_mul_plus_mul_minus
    (L : LightConeBasis (minkowskiProduct (d := d)).toBilinForm) (v : Vector d) :
    ⟪v, v⟫ₘ ≤ 2 * L.plus v * L.minus v := by
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    L.bilinForm_self_le_two_mul_plus_mul_minus
      EpsilonEridani.isSymm_toBilinForm_minkowskiProduct.isRefl
      (fun _ hw => L.minkowskiProduct_self_nonpos_of_mem_transverse hw) v

/-- The bound `k² ≤ 2 k⁺ k⁻` is an equality exactly when the transverse part vanishes. -/
theorem minkowskiProduct_self_eq_two_mul_plus_mul_minus_iff
    (L : LightConeBasis (minkowskiProduct (d := d)).toBilinForm) (v : Vector d) :
    ⟪v, v⟫ₘ = 2 * L.plus v * L.minus v ↔ L.transverseProj v = 0 := by
  rw [L.minkowskiProduct_self_eq_two_mul_plus_mul_minus_add v, add_eq_left,
    minkowskiProduct_transverseProj_self_eq_zero_iff]

/-- **The minus component of a momentum from its square.** For `k⁺ ≠ 0`,
`k⁻ = (k² - k_T · k_T) / (2 k⁺)`; on the mass shell `k² = m²` this is the relation
`k⁻ = (|k_T|² + m²) / (2 k⁺)`, with `|k_T|² = -k_T · k_T ≥ 0`. -/
theorem minus_eq_minkowskiProduct_self_sub_div_of_plus_ne_zero
    (L : LightConeBasis (minkowskiProduct (d := d)).toBilinForm) {v : Vector d}
    (hv : L.plus v ≠ 0) :
    L.minus v = (⟪v, v⟫ₘ - ⟪L.transverseProj v, L.transverseProj v⟫ₘ) / (2 * L.plus v) := by
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    L.minus_eq_bilinForm_self_sub_div_of_plus_ne_zero
      EpsilonEridani.isSymm_toBilinForm_minkowskiProduct.isRefl hv

/-! ### Light-like vectors along a light-cone direction -/

/-- **A light-like vector with vanishing minus component lies along `n₊`.** For a vector with
`k⁻ = 0`, `k² = k_T · k_T`, which vanishes only for `k_T = 0`; so `k` is light-like exactly when
`k = k⁺ n₊`. -/
theorem minkowskiProduct_self_eq_zero_iff_eq_plus_smul_nPlus_of_minus_eq_zero
    (L : LightConeBasis (minkowskiProduct (d := d)).toBilinForm) {v : Vector d}
    (hv : L.minus v = 0) : ⟪v, v⟫ₘ = 0 ↔ v = L.plus v • L.nPlus := by
  rw [L.minkowskiProduct_self_eq_two_mul_plus_mul_minus_add v, hv]
  constructor
  · intro h
    have hT : L.transverseProj v = 0 := by simpa using h
    simpa [hv, hT] using (L.plus_smul_add_minus_smul_add_transverseProj_eq v).symm
  · intro h
    rw [h]
    simp

/-- **The light-like vectors with vanishing minus component are the multiples of `n₊`.** -/
theorem minkowskiProduct_self_eq_zero_and_minus_eq_zero_iff
    (L : LightConeBasis (minkowskiProduct (d := d)).toBilinForm) (v : Vector d) :
    ⟪v, v⟫ₘ = 0 ∧ L.minus v = 0 ↔ ∃ c : ℝ, v = c • L.nPlus := by
  constructor
  · rintro ⟨h, hv⟩
    exact ⟨_, (L.minkowskiProduct_self_eq_zero_iff_eq_plus_smul_nPlus_of_minus_eq_zero hv).1 h⟩
  · rintro ⟨c, rfl⟩
    have h := L.nPlus_nPlus_eq_zero
    rw [ContinuousLinearMap.toBilinForm_apply] at h
    simp [h]

/-! ### Boosts along the axis of the standard light-cone basis -/

/-- The time component of the transverse part along the standard light-cone basis vanishes. -/
@[simp]
theorem minkowskiAxis_transverseProj_apply_inl (i : Fin d) (v : Vector d) (μ : Fin 1) :
    (minkowskiAxis i).transverseProj v (Sum.inl μ) = 0 := by
  obtain rfl : μ = 0 := Subsingleton.elim _ _
  exact ((mem_transverse_minkowskiAxis_iff i _).1
    ((minkowskiAxis i).isProj_transverseProj.map_mem v)).1

/-- The `i`-th spatial component of the transverse part along the standard light-cone basis along
axis `i` vanishes. -/
@[simp]
theorem minkowskiAxis_transverseProj_apply_inr_self (i : Fin d) (v : Vector d) :
    (minkowskiAxis i).transverseProj v (Sum.inr i) = 0 := by
  rw [← spatialPart_apply_eq_toCoord]
  exact ((mem_transverse_minkowskiAxis_iff i _).1
    ((minkowskiAxis i).isProj_transverseProj.map_mem v)).2

/-- The transverse projector of the standard light-cone basis along axis `i` keeps every spatial
component `vʲ`, `j ≠ i`; the time and `i`-th components of the transverse part vanish
(`mem_transverse_minkowskiAxis_iff`). -/
@[simp]
theorem minkowskiAxis_transverseProj_apply_inr_of_ne {i j : Fin d} (hji : j ≠ i)
    (v : Vector d) :
    (minkowskiAxis i).transverseProj v (Sum.inr j) = v (Sum.inr j) := by
  rw [transverseProj_apply, minkowskiAxis_nPlus_eq_smul_add, minkowskiAxis_nMinus_eq_smul_sub]
  simp [basis_apply, Ne.symm hji]

/-- **A boost along the axis rescales the plus component by `e^{-ψ}`.** The boost with speed
`β`, `|β| < 1`, along the spatial axis `i` multiplies the plus component along that axis by
`γ β (1 - β) = e^{-ψ}`, where `ψ = artanh β` is the rapidity of the boost, by which it lowers
the rapidity of every vector with `|vⁱ| < |v⁰|` (`Lorentz.Vector.rapidity_boost_single`). -/
@[simp]
theorem minkowskiAxis_plus_boost (i : Fin d) {β : ℝ} (hβ : |β| < 1) (v : Vector d) :
    (minkowskiAxis i).plus (LorentzGroup.boost i β hβ • v) =
      Real.exp (-Real.artanh β) * (minkowskiAxis i).plus v := by
  rw [minkowskiAxis_plus_apply, minkowskiAxis_plus_apply,
    ← LorentzGroup.γ_mul_one_sub_eq_exp_neg_artanh hβ]
  rw [spatialPart_apply_eq_toCoord, spatialPart_apply_eq_toCoord]
  simp only [timeComponent, boost_time_eq, boost_inr_self_eq]
  ring

/-- **A boost along the axis rescales the minus component by `e^{ψ}`.** The boost with speed
`β`, `|β| < 1`, along the spatial axis `i` multiplies the minus component along that axis by
`γ β (1 + β) = e^{ψ}`, where `ψ = artanh β` is the rapidity of the boost. -/
@[simp]
theorem minkowskiAxis_minus_boost (i : Fin d) {β : ℝ} (hβ : |β| < 1) (v : Vector d) :
    (minkowskiAxis i).minus (LorentzGroup.boost i β hβ • v) =
      Real.exp (Real.artanh β) * (minkowskiAxis i).minus v := by
  rw [minkowskiAxis_minus_apply, minkowskiAxis_minus_apply,
    ← LorentzGroup.γ_mul_one_add_eq_exp_artanh hβ]
  rw [spatialPart_apply_eq_toCoord, spatialPart_apply_eq_toCoord]
  simp only [timeComponent, boost_time_eq, boost_inr_self_eq]
  ring

/-- **A boost along the axis leaves the transverse part unchanged.** -/
@[simp]
theorem minkowskiAxis_transverseProj_boost (i : Fin d) {β : ℝ} (hβ : |β| < 1) (v : Vector d) :
    (minkowskiAxis i).transverseProj (LorentzGroup.boost i β hβ • v) =
      (minkowskiAxis i).transverseProj v := by
  ext μ
  rcases μ with μ | j
  · simp
  · rcases eq_or_ne j i with rfl | hji
    · simp
    · rw [minkowskiAxis_transverseProj_apply_inr_of_ne hji,
        minkowskiAxis_transverseProj_apply_inr_of_ne hji, boost_inr_other_eq i j hji]

/-- **The inverse boost of rapidity `ψ` along the axis rescales the plus component by
`e^{ψ}`.** The inverse of the boost with speed `tanh ψ` along the spatial axis `i`, which is the
boost with speed `-tanh ψ` (`LorentzGroup.boost_inverse`) and raises rapidities along the axis by
`ψ` (`Lorentz.Vector.rapidity_inv_boost_tanh_single`), multiplies the plus component by `e^{ψ}`. -/
@[simp]
theorem minkowskiAxis_plus_inv_boost_tanh (i : Fin d) (ψ : ℝ) (v : Vector d) :
    (minkowskiAxis i).plus ((LorentzGroup.boost i (Real.tanh ψ) (Real.abs_tanh_lt_one ψ))⁻¹ • v) =
      Real.exp ψ * (minkowskiAxis i).plus v := by
  rw [LorentzGroup.boost_inverse, minkowskiAxis_plus_boost, Real.artanh_neg_eq_neg_artanh,
    Real.artanh_tanh, neg_neg]

/-- **The inverse boost of rapidity `ψ` along the axis rescales the minus component by
`e^{-ψ}`.** The inverse of the boost with speed `tanh ψ` along the spatial axis `i`, the boost with
speed `-tanh ψ`, multiplies the minus component by `e^{-ψ}`. -/
@[simp]
theorem minkowskiAxis_minus_inv_boost_tanh (i : Fin d) (ψ : ℝ) (v : Vector d) :
    (minkowskiAxis i).minus ((LorentzGroup.boost i (Real.tanh ψ) (Real.abs_tanh_lt_one ψ))⁻¹ • v) =
      Real.exp (-ψ) * (minkowskiAxis i).minus v := by
  rw [LorentzGroup.boost_inverse, minkowskiAxis_minus_boost, Real.artanh_neg_eq_neg_artanh,
    Real.artanh_tanh]

/-- **The inverse boost of rapidity `ψ` along the axis leaves the transverse part unchanged.** -/
@[simp]
theorem minkowskiAxis_transverseProj_inv_boost_tanh (i : Fin d) (ψ : ℝ) (v : Vector d) :
    (minkowskiAxis i).transverseProj
        ((LorentzGroup.boost i (Real.tanh ψ) (Real.abs_tanh_lt_one ψ))⁻¹ • v) =
      (minkowskiAxis i).transverseProj v := by
  rw [LorentzGroup.boost_inverse, minkowskiAxis_transverseProj_boost]

/-! ### The transverse antisymmetric tensor -/

section TransverseEps

open EpsilonEridani (nondegenerate_toBilinForm_minkowskiProduct
  minkowskiVolumeForm minkowskiVolumeForm_bilinMapRaise_comp_self_apply)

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

/-- The transverse antisymmetric tensor of Minkowski space squares to minus the transverse
projector, `ε_T^{μν} ε_{Tν}{}^{ρ} = -g_T^{μρ}`. -/
@[simp]
theorem transverseEpsRaise_minkowskiVolumeForm_comp_self_apply
    (u : Vector 3) :
    L.transverseEpsRaise minkowskiVolumeForm nondegenerate_toBilinForm_minkowskiProduct
      (L.transverseEpsRaise minkowskiVolumeForm nondegenerate_toBilinForm_minkowskiProduct u) =
      -L.transverseProj u := by
  simp only [transverseEpsRaise_def, minkowskiVolumeForm_bilinMapRaise_comp_self_apply,
    minkowskiProduct_nPlus_eq_minus, minkowskiProduct_nMinus_eq_plus, minus_nPlus_eq_zero,
    plus_nMinus_eq_zero, minus_nMinus_eq_one, transverseProj_apply]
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
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, ε = c • minkowskiVolumeForm := ⟨_, ε.eq_smul_minkowskiVolumeForm⟩
  simp only [transverseEpsRaise_smul, LinearMap.smul_apply, map_smul,
    transverseEpsRaise_minkowskiVolumeForm_comp_self_apply, smul_apply,
    EpsilonEridani.minkowskiVolumeForm_basisFin4_eq_neg_one]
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

namespace EpsilonEridani

open LinearMap.BilinForm
open Lorentz.Vector (minkowskiProduct basis)

variable {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
  (L : LightConeBasis (minkowskiProduct (d := d)).toBilinForm)
  (B : LinearMap.BilinMap ℝ (Lorentz.Vector d) E)

/-- Projecting the second slot of a bilinear map removes both longitudinal terms
from its contraction with the inverse Minkowski metric. -/
theorem sum_minkowskiMatrix_smul_transverseProj_right :
    ∑ μ : Fin 1 ⊕ Fin d, minkowskiMatrix μ μ • B (basis μ) (L.transverseProj (basis μ)) =
      (∑ μ : Fin 1 ⊕ Fin d, minkowskiMatrix μ μ • B (basis μ) (basis μ)) -
        B L.nMinus L.nPlus - B L.nPlus L.nMinus := by
  simp only [L.transverseProj_apply, map_sub, map_smul, smul_sub, Finset.sum_sub_distrib,
    ← L.minkowskiProduct_nMinus_eq_plus, ← L.minkowskiProduct_nPlus_eq_minus,
    sum_minkowskiMatrix_smul_minkowskiProduct_smul]

/-- The inverse Minkowski metric splits into its two null pairings and the contraction
of the transverse projections in both slots. -/
theorem sum_minkowskiMatrix_smul_eq_add_transverseProj :
    ∑ μ : Fin 1 ⊕ Fin d, minkowskiMatrix μ μ • B (basis μ) (basis μ) =
      B L.nMinus L.nPlus + B L.nPlus L.nMinus +
        ∑ μ : Fin 1 ⊕ Fin d, minkowskiMatrix μ μ •
          B (L.transverseProj (basis μ)) (L.transverseProj (basis μ)) := by
  have h := sum_minkowskiMatrix_smul_transverseProj_right L (B.flip.comp L.transverseProj)
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, L.transverseProj_nMinus_eq_zero,
    L.transverseProj_nPlus_eq_zero, map_zero, LinearMap.zero_apply, sub_zero,
    sum_minkowskiMatrix_smul_transverseProj_right L B] at h
  rw [h]
  abel

/-- An orthonormal frame `e i · e j = -δ_{ij}` of the transverse subspace, with as many vectors
as there are transverse directions, expands the transverse projector:
`v_T = -∑ i, (e i · v) e i`. -/
theorem _root_.LinearMap.BilinForm.LightConeBasis.transverseProj_eq_neg_sum_minkowskiProduct_smul
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hι : Fintype.card ι + 1 = d)
    {e : ι → Lorentz.Vector d} (he : ∀ i, e i ∈ L.transverse)
    (hee : ∀ i j, minkowskiProduct (e i) (e j) = if i = j then -1 else 0) (v : Lorentz.Vector d) :
    L.transverseProj v = -∑ i, minkowskiProduct (e i) v • e i := by
  have hpv (i : ι) : minkowskiProduct (e i) v = minkowskiProduct (e i) (L.transverseProj v) := by
    obtain ⟨hp, hm⟩ := L.mem_transverse_iff.1 (he i)
    rw [L.minkowskiProduct_eq_plus_mul_minus_add, hp, hm, L.isProj_transverseProj.map_id _ (he i)]
    simp
  have hli : LinearIndependent ℝ fun i => (⟨e i, he i⟩ : L.transverse) :=
    .of_comp L.transverse.subtype <| linearIndependent_of_iIsOrtho
      (B := (minkowskiProduct (d := d)).toBilinForm)
      (iIsOrtho_def.2 fun i j hij => by simp [hee, hij]) fun i => by simp [hee]
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by
    have := L.finrank_transverse_minkowskiProduct_add_one_eq
    omega)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (hspan ▸ Submodule.mem_top : (⟨_, L.isProj_transverseProj.map_mem v⟩ : L.transverse) ∈ _)
  have hc' : ∑ i, c i • e i = L.transverseProj v := by simpa using congrArg Subtype.val hc
  simp only [hpv, ← hc']
  simp [map_sum, hee]

/-- The contraction of the transverse projections of the coordinate basis is minus the sum over
an orthonormal frame of the transverse subspace. -/
theorem sum_minkowskiMatrix_smul_transverseProj_eq_neg_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι + 1 = d) {e : ι → Lorentz.Vector d} (he : ∀ i, e i ∈ L.transverse)
    (hee : ∀ i j, minkowskiProduct (e i) (e j) = if i = j then -1 else 0) :
    ∑ μ : Fin 1 ⊕ Fin d, minkowskiMatrix μ μ •
        B (L.transverseProj (basis μ)) (L.transverseProj (basis μ)) = -∑ i, B (e i) (e i) := by
  have h (i : ι) := sum_minkowskiMatrix_smul_minkowskiProduct_smul (B.comp L.transverseProj)
    (e i) (e i)
  simp only [LinearMap.comp_apply, L.isProj_transverseProj.map_id _ (he _)] at h
  have hB (μ : Fin 1 ⊕ Fin d) : B (L.transverseProj (basis μ)) (L.transverseProj (basis μ)) =
      -∑ i, minkowskiProduct (e i) (basis μ) • B (L.transverseProj (basis μ)) (e i) := by
    simpa only [map_neg, map_sum, map_smul] using
      congrArg (B (L.transverseProj (basis μ)))
        (L.transverseProj_eq_neg_sum_minkowskiProduct_smul hι he hee (basis μ))
  simp only [hB, smul_neg, Finset.smul_sum, Finset.sum_neg_distrib, ← h]
  rw [Finset.sum_comm]

/-- **The polarisation sum of a transverse coupling.** Let `n` be a light-like vector and `B` a
bilinear map that vanishes when either argument is `n`, as the square of an amplitude that satisfies
the Ward identity for a gauge boson of momentum `n`. Then the contraction of `B` with the inverse
Minkowski metric is minus the sum of `B` over any orthonormal frame `e i · e j = -δ_{ij}` of
vectors orthogonal to `n`, with as many vectors as there are transverse directions. In particular
the sum over the frame does not depend on the frame, and the frame need not be orthogonal to a
second light-like vector. -/
theorem sum_minkowskiMatrix_smul_eq_neg_sum_of_null {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : Fintype.card ι + 1 = d) {n : Lorentz.Vector d} (hn0 : n ≠ 0)
    (hn : minkowskiProduct n n = 0) {e : ι → Lorentz.Vector d}
    (hne : ∀ i, minkowskiProduct (e i) n = 0)
    (hee : ∀ i j, minkowskiProduct (e i) (e j) = if i = j then -1 else 0)
    {B : LinearMap.BilinMap ℝ (Lorentz.Vector d) E} (hBl : B n = 0) (hBr : B.flip n = 0) :
    ∑ μ : Fin 1 ⊕ Fin d, minkowskiMatrix μ μ • B (basis μ) (basis μ) = -∑ i, B (e i) (e i) := by
  obtain ⟨x, hx⟩ : ∃ x, minkowskiProduct x n ≠ 0 := by
    by_contra! h
    exact hn0 (nondegenerate_toBilinForm_minkowskiProduct.2 n h)
  obtain ⟨L, rfl, he⟩ := LightConeBasis.exists_nMinus_eq_and_forall_mem_transverse
    isSymm_toBilinForm_minkowskiProduct hn hx hne
    (iIsOrtho_def.2 fun i j hij => by simp [hee, hij]) fun i => by simp [hee]
  have hr (v : Lorentz.Vector d) : B v L.nMinus = 0 := by simpa using congrArg (· v) hBr
  rw [sum_minkowskiMatrix_smul_eq_add_transverseProj L,
    sum_minkowskiMatrix_smul_transverseProj_eq_neg_sum L B hι he hee]
  simp [hBl, hr]

end EpsilonEridani

/-! ### The rapidity in light-cone components -/

namespace Lorentz.Vector

open LinearMap.BilinForm.LightConeBasis

/-- **The rapidity along a coordinate axis is half the logarithm of the ratio of the light-cone
components along it.** For a vector with `v⁺ v⁻ > 0` along the axis `i`, that is inside the
light cone along the axis in either time direction, `y = ½ log (v⁺ / v⁻)`. By
`LinearMap.BilinForm.LightConeBasis.minkowskiAxis_plus_boost` and
`LinearMap.BilinForm.LightConeBasis.minkowskiAxis_minus_boost`, a boost of rapidity `ψ` along the
axis multiplies `v⁺ / v⁻` by `e^{-2ψ}`, so it shifts this rapidity by `-ψ`, as
`Lorentz.Vector.rapidity_boost_single` states. -/
theorem rapidity_single_eq_half_log_minkowskiAxis {d : ℕ} (i : Fin d) {v : Vector d}
    (hv : 0 < (minkowskiAxis i).plus v * (minkowskiAxis i).minus v) :
    v.rapidity (EuclideanSpace.single i 1) =
      1 / 2 * Real.log ((minkowskiAxis i).plus v / (minkowskiAxis i).minus v) := by
  have hs0 : √2 ≠ 0 := by positivity
  rw [minkowskiAxis_plus_apply, minkowskiAxis_minus_apply] at hv ⊢
  -- `v⁺ v⁻ = ((v⁰)² - (vⁱ)²) / 2`, so `v` is inside the light cone along the axis
  have hprod : (v.timeComponent + v.spatialPart i) / √2 * ((v.timeComponent - v.spatialPart i) / √2)
      = (v.timeComponent ^ 2 - v.spatialPart i ^ 2) / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt zero_le_two]
    ring
  have hlt : |v.spatialPart i| < |v.timeComponent| := sq_lt_sq.1 (by nlinarith)
  rw [rapidity_eq_half_log (by simpa [EuclideanSpace.inner_single_right] using hlt)]
  simp only [PiLp.norm_single, norm_one, one_mul, EuclideanSpace.inner_single_right,
    conj_trivial]
  rw [div_div_div_cancel_right₀ hs0]

/-- **A lower bound on a rapidity difference from transverse masses.** Along the axis `i`, let
`u` and `v` have transverse masses at least `m_u > 0` and `m_v > 0`, in the form
`m_u² ≤ 2 u⁺ u⁻ = (u⁰)² - (uⁱ)²` and `m_v² ≤ 2 v⁺ v⁻`, with `u⁺ > 0` and `v⁻ > 0`. Then `v` lies
at least `log (m_u m_v / (2 u⁺ v⁻))` higher in rapidity than `u`. Since
`y = ½ log (k⁺ / k⁻)`, this is the statement that a small plus momentum of `u` and a small minus
momentum of `v` separate them in rapidity. By
`LinearMap.BilinForm.LightConeBasis.minkowskiProduct_self_le_two_mul_plus_mul_minus`, invariant
masses `m_u² ≤ ⟪u, u⟫ₘ` and `m_v² ≤ ⟪v, v⟫ₘ` suffice. -/
theorem log_div_le_rapidity_sub_rapidity_single_minkowskiAxis {d : ℕ} (i : Fin d) {u v : Vector d}
    {mu mv : ℝ} (hmu : 0 < mu) (hmv : 0 < mv) (hup : 0 < (minkowskiAxis i).plus u)
    (hvm : 0 < (minkowskiAxis i).minus v)
    (hu : mu ^ 2 ≤ 2 * (minkowskiAxis i).plus u * (minkowskiAxis i).minus u)
    (hv : mv ^ 2 ≤ 2 * (minkowskiAxis i).plus v * (minkowskiAxis i).minus v) :
    Real.log (mu * mv / (2 * (minkowskiAxis i).plus u * (minkowskiAxis i).minus v)) ≤
      v.rapidity (EuclideanSpace.single i 1) - u.rapidity (EuclideanSpace.single i 1) := by
  have hum := ((minkowskiAxis i).plus_pos_iff_minus_pos_of_sq_le hmu.ne' hu).1 hup
  have hvp := ((minkowskiAxis i).plus_pos_iff_minus_pos_of_sq_le hmv.ne' hv).2 hvm
  set up := (minkowskiAxis i).plus u
  set um := (minkowskiAxis i).minus u
  set vp := (minkowskiAxis i).plus v
  set vm := (minkowskiAxis i).minus v
  have hu' : 0 < up * um := mul_pos hup hum
  have hv' : 0 < vp * vm := mul_pos hvp hvm
  rw [rapidity_single_eq_half_log_minkowskiAxis i hv',
    rapidity_single_eq_half_log_minkowskiAxis i hu', ← mul_sub,
    ← Real.log_div (by positivity) (by positivity)]
  -- the square of the bound is at most the ratio `(v⁺ / v⁻) / (u⁺ / u⁻)`
  have hsq : (mu * mv / (2 * up * vm)) ^ 2 ≤ vp / vm / (up / um) := by
    rw [div_pow, div_div_div_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul hu hv (by positivity) (by positivity)
    nlinarith [mul_pos hup hvm]
  have := Real.log_le_log (by positivity) hsq
  rw [Real.log_pow] at this
  push_cast at this
  linarith

/-- **An upper bound on a rapidity difference from transverse masses.** Along the axis `i`, let
`u` and `v` have transverse masses at least `m_u > 0` and `m_v > 0`, in the form
`m_u² ≤ 2 u⁺ u⁻` and `m_v² ≤ 2 v⁺ v⁻`, with `u⁻ > 0` and `v⁺ > 0`. Then `v` lies at most
`log (2 v⁺ u⁻ / (m_u m_v))` higher in rapidity than `u`. Since `y = ½ log (k⁺ / k⁻)`, this is the
statement that the rapidity of `v` is bounded above by its plus momentum and that of `u` below by
its minus momentum. It is `Lorentz.Vector.log_div_le_rapidity_sub_rapidity_single_minkowskiAxis`
with `u` and `v` exchanged. -/
theorem rapidity_sub_rapidity_single_minkowskiAxis_le_log_div {d : ℕ} (i : Fin d) {u v : Vector d}
    {mu mv : ℝ} (hmu : 0 < mu) (hmv : 0 < mv) (hum : 0 < (minkowskiAxis i).minus u)
    (hvp : 0 < (minkowskiAxis i).plus v)
    (hu : mu ^ 2 ≤ 2 * (minkowskiAxis i).plus u * (minkowskiAxis i).minus u)
    (hv : mv ^ 2 ≤ 2 * (minkowskiAxis i).plus v * (minkowskiAxis i).minus v) :
    v.rapidity (EuclideanSpace.single i 1) - u.rapidity (EuclideanSpace.single i 1) ≤
      Real.log (2 * (minkowskiAxis i).plus v * (minkowskiAxis i).minus u / (mu * mv)) := by
  have h := log_div_le_rapidity_sub_rapidity_single_minkowskiAxis i hmv hmu hvp hum hv hu
  rw [← inv_div, Real.log_inv, mul_comm mu mv]
  linarith

end Lorentz.Vector

namespace EpsilonEridani

open Lorentz.Vector
open scoped InnerProductSpace

/-- Orthonormal transverse coordinates for two Lorentz vectors.
The negative Minkowski pairing on their common orthogonal complement is the Euclidean
inner product used in the transverse Fourier phase. -/
@[ext]
structure TransverseFrame {d : ℕ} (n P : Lorentz.Vector (d + 1)) where
  /-- The coordinate equivalence onto the full Minkowski transverse plane. -/
  toLinearEquiv : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ]
    minkowskiProduct.toBilinForm.orthogonal (Submodule.span ℝ {n, P})
  /-- In these coordinates the Minkowski pairing is the negative Euclidean inner product. -/
  minkowskiProduct_eq (b c : EuclideanSpace ℝ (Fin d)) :
    ⟪(toLinearEquiv b : Lorentz.Vector (d + 1)), (toLinearEquiv c : Lorentz.Vector (d + 1))⟫ₘ =
      -⟪b, c⟫_ℝ

variable {d : ℕ} {n P : Lorentz.Vector (d + 1)}

attribute [simp] TransverseFrame.minkowskiProduct_eq

/-- Transverse frame vectors are orthogonal to the first spanning vector. -/
@[simp]
theorem TransverseFrame.minkowskiProduct_n_left_eq_zero (e : TransverseFrame n P)
    (b : EuclideanSpace ℝ (Fin d)) : ⟪n, (e.toLinearEquiv b : Lorentz.Vector (d + 1))⟫ₘ = 0 := by
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    (LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mp (e.toLinearEquiv b).property).1

/-- Transverse frame vectors are orthogonal to the second spanning vector. -/
@[simp]
theorem TransverseFrame.minkowskiProduct_p_left_eq_zero (e : TransverseFrame n P)
    (b : EuclideanSpace ℝ (Fin d)) : ⟪P, (e.toLinearEquiv b : Lorentz.Vector (d + 1))⟫ₘ = 0 := by
  simpa only [ContinuousLinearMap.toBilinForm_apply] using
    (LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mp (e.toLinearEquiv b).property).2

/-- Change from the coordinates of `e'` to those of `e` on the same transverse plane. -/
noncomputable def TransverseFrame.changeFrame (e e' : TransverseFrame n P) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  (e'.toLinearEquiv.trans e.toLinearEquiv.symm).isometryOfInner fun x y => by
    simp only [LinearEquiv.trans_apply]
    apply neg_injective
    rw [← e.minkowskiProduct_eq, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      e'.minkowskiProduct_eq]

/-- After changing coordinates, the two frame maps represent the same Lorentz vector. -/
@[simp]
theorem TransverseFrame.toLinearEquiv_changeFrame (e e' : TransverseFrame n P)
    (b : EuclideanSpace ℝ (Fin d)) :
    e.toLinearEquiv (e.changeFrame e' b) = e'.toLinearEquiv b := by
  simp [TransverseFrame.changeFrame]

/-- Changing between identical frames is the identity. -/
@[simp]
theorem TransverseFrame.changeFrame_self (e : TransverseFrame n P) :
    e.changeFrame e = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin d)) := by
  refine LinearIsometryEquiv.ext fun b => ?_
  apply e.toLinearEquiv.injective
  simp

/-- The inverse coordinate change exchanges the two frames. -/
@[simp]
theorem TransverseFrame.changeFrame_symm (e e' : TransverseFrame n P) :
    (e.changeFrame e').symm = e'.changeFrame e := by
  refine LinearIsometryEquiv.ext fun b => ?_
  apply e'.toLinearEquiv.injective
  rw [toLinearEquiv_changeFrame, ← e.toLinearEquiv_changeFrame e' ((e.changeFrame e').symm b),
    LinearIsometryEquiv.apply_symm_apply]

/-- Successive coordinate changes compose to a direct change between the endpoint frames. -/
@[simp]
theorem TransverseFrame.changeFrame_trans (e e' e'' : TransverseFrame n P) :
    (e'.changeFrame e'').trans (e.changeFrame e') = e.changeFrame e'' := by
  refine LinearIsometryEquiv.ext fun b => ?_
  apply e.toLinearEquiv.injective
  simp

/-- Choose orthonormal coordinates on the common orthogonal complement of a null vector
and a companion with unit Minkowski pairing, using TauCeti's
`TauCeti.exists_linearEquiv_inner_eq_of_posDef`. -/
noncomputable def TransverseFrame.ofNull (n P : Lorentz.Vector (d + 1)) (hn : ⟪n, n⟫ₘ = 0)
    (hnP : ⟪n, P⟫ₘ = 1) : TransverseFrame n P := by
  letI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hn' : minkowskiProduct.toBilinForm n n = 0 := by
    simpa only [ContinuousLinearMap.toBilinForm_apply] using hn
  have hnP' : minkowskiProduct.toBilinForm n P = 1 := by
    simpa only [ContinuousLinearMap.toBilinForm_apply] using hnP
  have hPn := (isSymm_toBilinForm_minkowskiProduct.eq P n).trans hnP'
  let L := lightConeBasisOfNull n P hn' hnP' hPn
  let B := -(minkowskiProduct.toBilinForm.restrict L.transverse)
  have hdim :
      Module.finrank ℝ L.transverse = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa using Nat.add_right_cancel L.finrank_transverse_minkowskiProduct_add_one_eq
  have hpos : B.toQuadraticMap.PosDef := by
    intro w hw
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, B, LinearMap.BilinForm.neg_apply,
      LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
      ContinuousLinearMap.toBilinForm_apply]
    exact neg_pos.mpr (L.minkowskiProduct_self_neg_of_mem_transverse w.property
      (fun hw0 => hw (Subtype.ext hw0)))
  have hsymm : B.IsSymm := (isSymm_toBilinForm_minkowskiProduct.restrict L.transverse).neg
  have hex := TauCeti.exists_linearEquiv_inner_eq_of_posDef hdim hpos hsymm
  let φ := hex.choose
  have hφ := hex.choose_spec
  have htransverse := transverse_lightConeBasisOfNull n P hn' hnP' hPn
  refine ⟨φ.symm.trans (LinearEquiv.ofEq _ _ htransverse), ?_⟩
  intro x y
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.coe_ofEq_apply]
  have h := hφ (φ.symm x) (φ.symm y)
  rw [φ.apply_symm_apply, φ.apply_symm_apply] at h
  simp only [B, LinearMap.BilinForm.neg_apply, LinearMap.BilinForm.restrict_apply,
    LinearMap.domRestrict_apply, ContinuousLinearMap.toBilinForm_apply] at h
  exact neg_eq_iff_eq_neg.mp h.symm

/-- The Cartesian transverse frame of the standard light-front null direction and a
longitudinal momentum with nonzero plus component. -/
noncomputable def TransverseFrame.ofLightFront {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    TransverseFrame (LightFront.ofLightFront 0 1 0) (LightFront.ofLightFront a b 0) where
  toLinearEquiv := LightFront.lightFrontTransverseEquiv ha b
  minkowskiProduct_eq k l := by
    change ⟪(LightFront.lightFrontTransverseEquiv ha b k : Lorentz.Vector 3),
      (LightFront.lightFrontTransverseEquiv ha b l : Lorentz.Vector 3)⟫ₘ = -⟪k, l⟫_ℝ
    simp only [LightFront.lightFrontTransverseEquiv_apply,
      LightFront.minkowskiProduct_ofLightFront_left, LightFront.transversePart_ofLightFront,
      zero_mul, zero_add, zero_sub]

/-- The Cartesian frame embeds each transverse vector with zero longitudinal components. -/
@[simp]
theorem TransverseFrame.ofLightFront_toLinearEquiv_apply {a : ℝ} (ha : a ≠ 0)
    (b : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    ((TransverseFrame.ofLightFront ha b).toLinearEquiv k : Lorentz.Vector 3) =
      LightFront.ofLightFront 0 0 k :=
  LightFront.lightFrontTransverseEquiv_apply ha b k

end EpsilonEridani
