/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.Relativity.Fermions.Dirac.GammaMatrices
public import EpsilonEridani.Relativity.Fermions.Dirac.BasicExtensions
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import EpsilonEridani.Relativity.CliffordAlgebraExtensions
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-!
# Extensions of Clifford multiplication on Dirac spinors

Consequences of Physlib's Clifford relation `Fermion.Dirac.gammaMatrix_anticomm`,
`/v /w + /w /v = 2 (v · w)`, where `/v` is `Fermion.Dirac.gammaMatrix v`:

* Clifford multiplication by Minkowski-orthogonal vectors anticommutes,
  `v · w = 0 → /v /w = -(/w /v)`
  (`gammaMatrix_mul_gammaMatrix_eq_neg_mul_of_minkowskiProduct_eq_zero`);
* Clifford multiplication by a null vector squares to zero, `v · v = 0 → /v /v = 0`
  (`gammaMatrix_mul_self_eq_zero_of_minkowskiProduct_self_eq_zero`);
* the Dirac operator factorises the Klein–Gordon operator, `(/v + m)(/v - m) = v · v - m²`
  (`gammaMatrix_add_smul_one_mul_gammaMatrix_sub_smul_one`);
* since `γ⁵` anticommutes with every `/v`, `(/u γ⁵)(/v γ⁵) = -(/u /v)`
  (`gammaMatrix_mul_gamma5_mul_gammaMatrix_mul_gamma5`);
* for Minkowski-orthogonal `u, v`, `/u γ⁵` and `/v γ⁵` anticommute
  (`gammaMatrix_mul_gamma5_mul_gammaMatrix_mul_gamma5_eq_neg_mul_of_minkowskiProduct_eq_zero`);
* `/v γ⁵` anticommutes with `γ⁵` (`gammaMatrix_mul_gamma5_mul_gamma5_eq_neg_gamma5_mul`);
* `γ⁵` and each `γ^μ` are invertible (`isUnit_gamma5`, `isUnit_gamma`), and so is `/v` for a
  non-null `v`, `v · v ≠ 0` (`isUnit_gammaMatrix_of_minkowskiProduct_self_ne_zero`).

The real Clifford algebra of `EpsilonEridani.minkowskiQuadraticForm` in four spacetime dimensions
acts on Dirac spinors via
`EpsilonEridani.diracCliffordRepresentation`, which sends each vector generator to
its Clifford multiplication endomorphism. Over the complex numbers, the Clifford
multiplications generate all Dirac endomorphisms (`adjoin_range_gammaMatrix_eq_top`).

The spin tensor `σ^{vw} = (i/2) [/v, /w]` is bundled as the real-bilinear map
`EpsilonEridani.sigmaMatrix`, applied as `σ^{vw} = sigmaMatrix v w`; it is antisymmetric
(`sigmaMatrix_swap`) and equals `i (/v /w - v · w)`
(`sigmaMatrix_eq_I_smul_gammaMatrix_mul_sub`), so for Minkowski-orthogonal `v, w` it is
`i /v /w` (`sigmaMatrix_eq_I_smul_gammaMatrix_mul_of_minkowskiProduct_eq_zero`). The spin tensor
commutes with `γ⁵` (`commute_gamma5_sigmaMatrix`) and gives the tensor (transversity) projection
`i σ^{j+} γ⁵` of a quark bilinear. An algebra homomorphism transporting `/v` also transports both
arguments of the spin tensor (`map_sigmaMatrix_of_map_gammaMatrix`). The Dirac representation of
the complexified Clifford algebra induces `diracLorentzTransport` for every Minkowski isometry.

Chirality acts by opposite signs on the two Weyl summands
(`EpsilonEridani.Dirac.gamma5_apply_mk`) and commutes with the spin representation
(`commute_rep_gamma5`).

For the vector bilinear, `EpsilonEridani.vectorSpinInsertion` gives the real-linear map
`v ↦ γ⁰ /v`, whose matrix in the chiral basis is Hermitian. Consequently `γ⁰` is self-adjoint
and the Dirac conjugate `γ⁰ /v† γ⁰` of Clifford multiplication is `/v`
(`EpsilonEridani.chiralAdjoint_gammaMatrix`). Likewise `γ⁵` is self-adjoint
(`EpsilonEridani.chiralAdjoint_gamma5`), and real in the chiral basis
(`EpsilonEridani.chiralConj_gamma5`), and the spin tensor is its own Dirac conjugate,
`σ^{vw}† = γ⁰ σ^{vw} γ⁰` (`EpsilonEridani.chiralAdjoint_sigmaMatrix`).
-/

public section

namespace Fermion.Dirac

open scoped Lorentz.Vector

/-- Clifford multiplication by Minkowski-orthogonal vectors anticommutes. -/
theorem gammaMatrix_mul_gammaMatrix_eq_neg_mul_of_minkowskiProduct_eq_zero
    {v w : Lorentz.Vector} (h : ⟪v, w⟫ₘ = 0) :
    gammaMatrix v * gammaMatrix w = -(gammaMatrix w * gammaMatrix v) :=
  eq_neg_of_add_eq_zero_left (by simp [gammaMatrix_anticomm, h])

/-- Clifford multiplication by a null vector squares to zero. -/
theorem gammaMatrix_mul_self_eq_zero_of_minkowskiProduct_self_eq_zero {v : Lorentz.Vector}
    (h : ⟪v, v⟫ₘ = 0) : gammaMatrix v * gammaMatrix v = 0 := by
  simp [gammaMatrix_mul_self, h]

/-- The Dirac operator factorises the Klein–Gordon operator, `(/v + m)(/v - m) = v · v - m²`. -/
theorem gammaMatrix_add_smul_one_mul_gammaMatrix_sub_smul_one (v : Lorentz.Vector) (m : ℝ) :
    (gammaMatrix v + m • 1) * (gammaMatrix v - m • 1) =
      (⟪v, v⟫ₘ - m ^ 2) • (1 : Module.End ℂ Dirac) := by
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    gammaMatrix_mul_self]
  module

/-- Clifford multiplication followed by chirality multiplies like Clifford multiplication up to
sign, `(/u γ⁵)(/v γ⁵) = -(/u /v)`. -/
theorem gammaMatrix_mul_gamma5_mul_gammaMatrix_mul_gamma5 (u v : Lorentz.Vector) :
    gammaMatrix u * gamma5 * (gammaMatrix v * gamma5) = -(gammaMatrix u * gammaMatrix v) := by
  rw [mul_assoc, ← mul_assoc gamma5, gamma5_mul_gammaMatrix]
  simp only [neg_mul, mul_neg, mul_assoc, gamma5_mul_self, mul_one]

/-- For Minkowski-orthogonal `u` and `v`, `/u γ⁵` and `/v γ⁵` anticommute. -/
theorem
    gammaMatrix_mul_gamma5_mul_gammaMatrix_mul_gamma5_eq_neg_mul_of_minkowskiProduct_eq_zero
    {u v : Lorentz.Vector} (h : ⟪u, v⟫ₘ = 0) :
    gammaMatrix u * gamma5 * (gammaMatrix v * gamma5) =
      -(gammaMatrix v * gamma5 * (gammaMatrix u * gamma5)) := by
  rw [gammaMatrix_mul_gamma5_mul_gammaMatrix_mul_gamma5,
    gammaMatrix_mul_gamma5_mul_gammaMatrix_mul_gamma5,
    gammaMatrix_mul_gammaMatrix_eq_neg_mul_of_minkowskiProduct_eq_zero h]

/-- Clifford multiplication followed by chirality anticommutes with chirality,
`(/v γ⁵) γ⁵ = -(γ⁵ (/v γ⁵))`. -/
theorem gammaMatrix_mul_gamma5_mul_gamma5_eq_neg_gamma5_mul (v : Lorentz.Vector) :
    gammaMatrix v * gamma5 * gamma5 = -(gamma5 * (gammaMatrix v * gamma5)) := by
  rw [← mul_assoc, gamma5_mul_gammaMatrix, neg_mul, neg_neg]

/-- Chirality is invertible: `γ⁵` is its own inverse. -/
theorem isUnit_gamma5 : IsUnit (gamma5 : Module.End ℂ Dirac) :=
  ⟨⟨gamma5, gamma5, gamma5_mul_self, gamma5_mul_self⟩, rfl⟩

/-- Each gamma endomorphism is invertible: `γ^μ` squares to `±1`. -/
theorem isUnit_gamma (μ : Fin 1 ⊕ Fin 3) : IsUnit (gamma μ) := by
  rcases μ with i | i
  · obtain rfl := Subsingleton.elim i 0
    exact ⟨⟨_, _, gamma_inl_zero_mul_self, gamma_inl_zero_mul_self⟩, rfl⟩
  · exact ⟨⟨gamma (Sum.inr i), -gamma (Sum.inr i), by rw [mul_neg, gamma_inr_mul_self, neg_neg],
      by rw [neg_mul, gamma_inr_mul_self, neg_neg]⟩, rfl⟩

/-- Clifford multiplication by a non-null vector is invertible, with inverse `(v · v)⁻¹ /v`. -/
theorem isUnit_gammaMatrix_of_minkowskiProduct_self_ne_zero {v : Lorentz.Vector}
    (h : ⟪v, v⟫ₘ ≠ 0) : IsUnit (gammaMatrix v) :=
  ⟨⟨gammaMatrix v, (⟪v, v⟫ₘ⁻¹ : ℝ) • gammaMatrix v,
    by rw [mul_smul_comm, gammaMatrix_mul_self, smul_smul, inv_mul_cancel₀ h, one_smul],
    by rw [smul_mul_assoc, gammaMatrix_mul_self, smul_smul, inv_mul_cancel₀ h, one_smul]⟩, rfl⟩

end Fermion.Dirac

namespace EpsilonEridani

open Fermion Fermion.Dirac Matrix MatrixGroups
open scoped Lorentz.Vector

namespace Dirac

/-- Chirality acts with signs `(-1, +1)` on the two Weyl summands of a Dirac spinor. -/
@[simp] theorem gamma5_apply_mk (l : LeftHandedWeyl) (r : DualRightHandedWeyl) :
    gamma5 ⟨l, r⟩ = ⟨-l, r⟩ := by
  let f : Module.End ℂ Dirac := decomposeLinEquiv.symm.toLinearMap ∘ₗ
    ((-LinearMap.id : Module.End ℂ LeftHandedWeyl).prodMap
      (LinearMap.id : Module.End ℂ DualRightHandedWeyl)) ∘ₗ decomposeLinEquiv.toLinearMap
  have f_apply_mk (l : LeftHandedWeyl) (r : DualRightHandedWeyl) : f ⟨l, r⟩ = ⟨-l, r⟩ := by
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      decomposeLinEquiv_apply_mk, LinearMap.prodMap_apply, LinearMap.neg_apply, LinearMap.id_apply]
    rw [← decomposeLinEquiv_apply_mk, LinearEquiv.symm_apply_apply]
  have hf : gamma5 = f := by
    apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
    rw [gamma5_toMatrix]
    rw [eq_comm, Module.Basis.toMatrix_eq_diagonal_iff]
    refine Fin.addCases (m := 2) (n := 2) ?_ ?_
    · intro k
      have hk : (![(-1 : ℂ), -1, 1, 1] : Fin 4 → ℂ) (Fin.castAdd 2 k) = -1 := by
        fin_cases k <;> rfl
      rw [hk, chiralBasis_cast_add]
      simp [f_apply_mk]
    · intro k
      have hk : (![(-1 : ℂ), -1, 1, 1] : Fin 4 → ℂ) (Fin.natAdd 2 k) = 1 := by
        fin_cases k <;> rfl
      rw [hk, chiralBasis_nat_add]
      simp [f_apply_mk]
  rw [hf, f_apply_mk]

end Dirac

/-- The proper orthochronous Lorentz spin representation commutes with chirality. -/
theorem commute_rep_gamma5 (g : SL(2, ℂ)) : Commute (rep g) gamma5 := by
  apply LinearMap.ext
  rintro ⟨l, r⟩
  simp [mul_apply_eq_comp, rep_apply_mk]

open spaceTime γ in
/-- The slashed real Lorentz vectors generate the complex algebra of Dirac endomorphisms. -/
theorem adjoin_range_gammaMatrix_eq_top :
    Algebra.adjoin ℂ (Set.range gammaMatrix) = ⊤ := by
  classical
  let S := (Algebra.adjoin ℂ (Set.range gammaMatrix)).map endEquivMatrix.toAlgHom
  have hγ : diracAlgebra ≤ S.restrictScalars ℝ := by
    apply Algebra.adjoin_le
    rintro _ ⟨μ, rfl⟩
    refine Subalgebra.mem_map.mpr ⟨gamma μ, Algebra.subset_adjoin ?_, rfl⟩
    refine ⟨minkowskiMatrix μ μ • Lorentz.Vector.basis μ, ?_⟩
    rw [map_smul, gammaMatrix_basis, smul_smul]
    cases μ <;> simp [minkowskiMatrix.as_diagonal]
  have hspan : Submodule.span ℂ (Set.range γProd) = ⊤ :=
    linearIndependent_complex_γProd.span_eq_top_of_card_eq_finrank
      (by simp [Module.finrank_matrix])
  have htop : S = ⊤ := by
    rw [← Algebra.toSubmodule_eq_top, eq_top_iff, ← hspan]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun s => hγ (γProd_mem_diracAlgebra s))
  apply Subalgebra.map_injective (f := endEquivMatrix.toAlgHom) endEquivMatrix.injective
  rw [Algebra.map_top, (AlgHom.range_eq_top _).mpr endEquivMatrix.surjective]
  exact htop

/-- The Dirac representation of the real Clifford algebra of Minkowski space. -/
noncomputable def diracCliffordRepresentation :
    CliffordAlgebra (minkowskiQuadraticForm (d := 3)) →ₐ[ℝ] Module.End ℂ Dirac :=
  CliffordAlgebra.lift (minkowskiQuadraticForm (d := 3)) ⟨gammaMatrix, fun v => by
    simpa only [Algebra.algebraMap_eq_smul_one, minkowskiQuadraticForm_apply] using
      gammaMatrix_mul_self v⟩

/-- The Clifford vector generators act by the corresponding slashed vectors. -/
@[simp] theorem diracCliffordRepresentation_ι (v : Lorentz.Vector) :
    diracCliffordRepresentation (CliffordAlgebra.ι minkowskiQuadraticForm v) = gammaMatrix v :=
  CliffordAlgebra.lift_ι_apply _ _ v

open scoped TensorProduct

/-- The Dirac representation identifies the complexified Minkowski Clifford algebra with
the algebra of complex endomorphisms of Dirac spinors. -/
noncomputable def diracCliffordRepresentationComplex :
    (ℂ ⊗[ℝ] CliffordAlgebra (minkowskiQuadraticForm (d := 3))) ≃ₐ[ℂ] Module.End ℂ Dirac := by
  let f := AlgHom.liftEquiv ℝ ℂ _ (Module.End ℂ Dirac) diracCliffordRepresentation
  have hf : Function.Surjective f := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_range_gammaMatrix_eq_top]
    exact Algebra.adjoin_le fun _ ⟨v, hv⟩ =>
      ⟨1 ⊗ₜ[ℝ] CliffordAlgebra.ι minkowskiQuadraticForm v, by simp [f, hv]⟩
  have hdim : Module.finrank ℂ (ℂ ⊗[ℝ] CliffordAlgebra (minkowskiQuadraticForm (d := 3))) =
      Module.finrank ℂ (Module.End ℂ Dirac) := by
    rw [Module.finrank_baseChange, CliffordAlgebra.finrank_eq_two_pow,
      Module.finrank_eq_card_basis Lorentz.Vector.basis, endEquivMatrix.toLinearEquiv.finrank_eq]
    norm_num [Module.finrank_matrix, Fintype.card_sum]
  exact AlgEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hf, hf⟩

/-- On a pure tensor, the complexified representation scales the real Clifford action. -/
@[simp] theorem diracCliffordRepresentationComplex_tmul (z : ℂ)
    (a : CliffordAlgebra (minkowskiQuadraticForm (d := 3))) :
    diracCliffordRepresentationComplex (z ⊗ₜ[ℝ] a) = z • diracCliffordRepresentation a :=
  AlgHom.liftEquiv_tmul diracCliffordRepresentation z a

/-- The vector generators in the complexified Clifford algebra act by slashed vectors. -/
theorem diracCliffordRepresentationComplex_one_tmul_ι (v : Lorentz.Vector) :
    diracCliffordRepresentationComplex (1 ⊗ₜ[ℝ] CliffordAlgebra.ι minkowskiQuadraticForm v) =
      gammaMatrix v := by
  simp

/-- A Minkowski isometry acts on Dirac endomorphisms through the complexified Clifford algebra. -/
noncomputable def diracLorentzTransport
    (L : (minkowskiQuadraticForm (d := 3)).IsometryEquiv
      (minkowskiQuadraticForm (d := 3))) :
    Module.End ℂ Dirac ≃ₐ[ℂ] Module.End ℂ Dirac :=
  diracCliffordRepresentationComplex.symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ)
      (CliffordAlgebra.equivOfIsometry L)).trans diracCliffordRepresentationComplex)

/-- The identity Minkowski isometry acts as the identity on Dirac endomorphisms. -/
@[simp] theorem diracLorentzTransport_refl :
    diracLorentzTransport (QuadraticMap.IsometryEquiv.refl minkowskiQuadraticForm) =
      AlgEquiv.refl := by
  ext A : 1
  simp [diracLorentzTransport]

/-- Successive Minkowski isometries act by successive transports on Dirac endomorphisms. -/
@[simp] theorem diracLorentzTransport_trans
    (L M : (minkowskiQuadraticForm (d := 3)).IsometryEquiv
      (minkowskiQuadraticForm (d := 3))) :
    diracLorentzTransport (L.trans M) =
      (diracLorentzTransport L).trans (diracLorentzTransport M) := by
  have hrefl : (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ).trans AlgEquiv.refl = AlgEquiv.refl := by
    ext x : 1
    rfl
  have h := Algebra.TensorProduct.congr_trans (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ)
    (AlgEquiv.refl : ℂ ≃ₐ[ℂ] ℂ) (CliffordAlgebra.equivOfIsometry L)
    (CliffordAlgebra.equivOfIsometry M)
  rw [hrefl, CliffordAlgebra.equivOfIsometry_trans] at h
  ext A : 1
  simp only [diracLorentzTransport, AlgEquiv.trans_apply, h, AlgEquiv.symm_apply_apply]

/-- The inverse Minkowski isometry reverses transport on Dirac endomorphisms. -/
@[simp] theorem diracLorentzTransport_symm
    (L : (minkowskiQuadraticForm (d := 3)).IsometryEquiv
      (minkowskiQuadraticForm (d := 3))) :
    (diracLorentzTransport L).symm = diracLorentzTransport L.symm := by
  ext A : 1
  simp [diracLorentzTransport, ← Algebra.TensorProduct.congr_symm]

/-- Transport by a Minkowski isometry acts on the vector argument of Clifford multiplication. -/
@[simp] theorem diracLorentzTransport_gammaMatrix
    (L : (minkowskiQuadraticForm (d := 3)).IsometryEquiv
      (minkowskiQuadraticForm (d := 3)))
    (v : Lorentz.Vector) :
    diracLorentzTransport L (gammaMatrix v) = gammaMatrix (L v) := by
  rw [← diracCliffordRepresentationComplex_one_tmul_ι v]
  simp only [diracLorentzTransport, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
    AlgEquiv.coe_refl, id_eq, CliffordAlgebra.equivOfIsometry_apply, CliffordAlgebra.map_apply_ι,
    QuadraticMap.IsometryEquiv.toIsometry_apply]
  exact diracCliffordRepresentationComplex_one_tmul_ι (L v)

/-! ### The spin tensor `σ^{μν}` -/

/-- The spin tensor `σ^{vw} = (i/2) [/v, /w]` contracted with two Lorentz vectors, as a
real-bilinear map: `sigmaMatrix` is real-linear in each of `v` and `w`. Half of it,
`σ^{vw}/2 = (i/4) [/v, /w]`, is the generator of Lorentz transformations on Dirac spinors in
the plane of `v` and `w`. -/
noncomputable def sigmaMatrix : Lorentz.Vector →ₗ[ℝ] Lorentz.Vector →ₗ[ℝ] Module.End ℂ Dirac :=
  (Complex.I / 2) • ((LinearMap.mul ℝ (Module.End ℂ Dirac)).compl₁₂ gammaMatrix gammaMatrix -
      ((LinearMap.mul ℝ (Module.End ℂ Dirac)).compl₁₂ gammaMatrix gammaMatrix).flip)

theorem sigmaMatrix_def (v w : Lorentz.Vector) :
    sigmaMatrix v w =
      (Complex.I / 2) • (gammaMatrix v * gammaMatrix w - gammaMatrix w * gammaMatrix v) :=
  (rfl)

/-- The spin tensor vanishes on a repeated vector, `σ^{vv} = 0`. -/
@[simp]
theorem sigmaMatrix_self (v : Lorentz.Vector) : sigmaMatrix v v = 0 := by
  rw [sigmaMatrix_def, sub_self, smul_zero]

/-- The spin tensor is antisymmetric, `σ^{wv} = -σ^{vw}`. -/
theorem sigmaMatrix_swap (v w : Lorentz.Vector) : sigmaMatrix w v = -sigmaMatrix v w := by
  rw [sigmaMatrix_def, sigmaMatrix_def, ← smul_neg, neg_sub]

/-- The spin tensor in terms of the Clifford product, `σ^{vw} = i (/v /w - v · w)`. -/
theorem sigmaMatrix_eq_I_smul_gammaMatrix_mul_sub (v w : Lorentz.Vector) :
    sigmaMatrix v w =
      Complex.I • (gammaMatrix v * gammaMatrix w - ⟪v, w⟫ₘ • (1 : Module.End ℂ Dirac)) := by
  have h := gammaMatrix_anticomm w v
  rw [Lorentz.Vector.minkowskiProduct_symm] at h
  rw [sigmaMatrix_def, eq_sub_of_add_eq h]
  simp only [← Complex.coe_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  module

/-- For Minkowski-orthogonal vectors the commutator is twice the product,
`σ^{vw} = i /v /w`. -/
theorem sigmaMatrix_eq_I_smul_gammaMatrix_mul_of_minkowskiProduct_eq_zero {v w : Lorentz.Vector}
    (h : ⟪v, w⟫ₘ = 0) :
    sigmaMatrix v w = Complex.I • (gammaMatrix v * gammaMatrix w) := by
  rw [sigmaMatrix_eq_I_smul_gammaMatrix_mul_sub, h, zero_smul, sub_zero]

/-- An algebra homomorphism transporting Clifford multiplication transports the spin tensor
by the same map on both vector arguments. -/
theorem map_sigmaMatrix_of_map_gammaMatrix
    (e : Module.End ℂ Dirac →ₐ[ℂ] Module.End ℂ Dirac) (L : Lorentz.Vector → Lorentz.Vector)
    (h : ∀ v, e (gammaMatrix v) = gammaMatrix (L v)) (v w : Lorentz.Vector) :
    e (sigmaMatrix v w) = sigmaMatrix (L v) (L w) := by
  simp only [sigmaMatrix_def, map_smul, map_sub, map_mul, h]

/-- Transport by a Minkowski isometry acts on both vector arguments of the spin tensor. -/
@[simp] theorem diracLorentzTransport_sigmaMatrix
    (L : (minkowskiQuadraticForm (d := 3)).IsometryEquiv
      (minkowskiQuadraticForm (d := 3)))
    (v w : Lorentz.Vector) :
    diracLorentzTransport L (sigmaMatrix v w) = sigmaMatrix (L v) (L w) :=
  map_sigmaMatrix_of_map_gammaMatrix (diracLorentzTransport L).toAlgHom L
    (diracLorentzTransport_gammaMatrix L) v w

/-- The spin endomorphism `γ⁰ γ·v` used in the vector bilinear. -/
noncomputable def vectorSpinInsertion : Lorentz.Vector →ₗ[ℝ] Module.End ℂ Dirac :=
  (LinearMap.mulLeft ℝ (gamma (Sum.inl 0))).comp gammaMatrix

theorem vectorSpinInsertion_apply (v : Lorentz.Vector) :
    vectorSpinInsertion v = gamma (Sum.inl 0) * gammaMatrix v := (rfl)

/-- A real rescaling of the vector rescales its spin insertion by the corresponding complex
scalar. -/
theorem vectorSpinInsertion_smul (c : ℝ) (v : Lorentz.Vector) :
    vectorSpinInsertion (c • v) = (c : ℂ) • vectorSpinInsertion v := by
  rw [map_smul, Complex.coe_smul]

/-- The chiral matrix of the time gamma interchanges the left and right Weyl components. -/
theorem gamma_inl_zero_toMatrix :
    LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0)) =
      (fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 (0 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm := by
  have ht : gammaMatrix (Lorentz.Vector.basis (Sum.inl 0)) = gamma (Sum.inl 0) := by
    simp [gammaMatrix_basis]
  rw [← ht, gammaMatrix_toMatrix]
  simp [Lorentz.Vector.basis_apply, PauliMatrix.pauliMatrix_inl_zero_eq_one]

/-- The time gamma matrix in the chiral basis squares to the identity. -/
@[simp↓]
theorem toMatrix_gamma_inl_zero_mul_self :
    LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0)) *
      LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0)) = 1 := by
  rw [← LinearMap.toMatrix_mul, gamma_inl_zero_mul_self, LinearMap.toMatrix_one]

/-- The chiral matrix of `γ⁰ γ·v` is Hermitian for every real Lorentz vector `v`. -/
theorem isHermitian_vectorSpinInsertion (v : Lorentz.Vector) :
    (LinearMap.toMatrix chiralBasis chiralBasis (vectorSpinInsertion v)).IsHermitian := by
  rw [vectorSpinInsertion_apply, LinearMap.toMatrix_mul, gamma_inl_zero_toMatrix,
    gammaMatrix_toMatrix, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [zero_mul, one_mul, zero_add, add_zero]
  apply IsHermitian.submatrix
  simp [IsHermitian, fromBlocks_conjTranspose, conjTranspose_sum, conjTranspose_smul,
    PauliMatrix.pauliMatrix_selfAdjoint]

/-- The vector insertion is fixed by the chiral adjoint. -/
@[simp]
theorem chiralAdjoint_vectorSpinInsertion (v : Lorentz.Vector) :
    chiralAdjoint (vectorSpinInsertion v) = vectorSpinInsertion v := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  rw [Module.End.toMatrix_chiralAdjoint, (isHermitian_vectorSpinInsertion v).eq]

/-- The time gamma `γ⁰` is fixed by the chiral adjoint. -/
@[simp]
theorem chiralAdjoint_gamma_inl_zero : chiralAdjoint (gamma (Sum.inl 0)) = gamma (Sum.inl 0) := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  rw [Module.End.toMatrix_chiralAdjoint, gamma_inl_zero_toMatrix, conjTranspose_submatrix,
    fromBlocks_conjTranspose]
  simp

/-- The Dirac conjugate of Clifford multiplication is itself: the chiral adjoint of `/v` is
`γ⁰ /v γ⁰`. -/
@[simp]
theorem chiralAdjoint_gammaMatrix (v : Lorentz.Vector) :
    chiralAdjoint (gammaMatrix v) = gamma (Sum.inl 0) * gammaMatrix v * gamma (Sum.inl 0) := by
  have h := chiralAdjoint_vectorSpinInsertion v
  rw [vectorSpinInsertion_apply, Module.End.chiralAdjoint_mul, chiralAdjoint_gamma_inl_zero] at h
  rw [← h, mul_assoc, gamma_inl_zero_mul_self, mul_one]

/-- Chirality is self-adjoint: `γ⁵` is fixed by the chiral adjoint. -/
@[simp]
theorem chiralAdjoint_gamma5 : chiralAdjoint gamma5 = gamma5 := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  rw [Module.End.toMatrix_chiralAdjoint, gamma5_toMatrix, diagonal_conjTranspose]
  congr 1
  ext i
  fin_cases i <;> simp

/-- Chirality is real in the chiral basis. -/
@[simp]
theorem chiralConj_gamma5 : chiralConj gamma5 = gamma5 := by
  apply (LinearMap.toMatrix chiralBasis chiralBasis).injective
  rw [Module.End.toMatrix_chiralConj, gamma5_toMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The Dirac conjugate of the spin tensor is itself: the chiral adjoint of `σ^{vw}` is
`γ⁰ σ^{vw} γ⁰`. -/
@[simp]
theorem chiralAdjoint_sigmaMatrix (v w : Lorentz.Vector) :
    chiralAdjoint (sigmaMatrix v w) =
      gamma (Sum.inl 0) * sigmaMatrix v w * gamma (Sum.inl 0) := by
  simp only [sigmaMatrix_def, map_sub, chiralAdjoint_smul, Module.End.chiralAdjoint_mul,
    chiralAdjoint_gammaMatrix, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc]
  simp only [← mul_assoc, gamma_inl_zero_mul_self, one_mul, star_div₀, Complex.star_def,
    Complex.conj_I, star_ofNat]
  module

/-- The spin tensor `σ^{vw}` commutes with `γ⁵`. -/
theorem commute_gamma5_sigmaMatrix (v w : Lorentz.Vector) :
    Commute gamma5 (sigmaMatrix v w) := by
  simp only [Commute, SemiconjBy, sigmaMatrix_def, mul_smul_comm, smul_mul_assoc, mul_sub,
    sub_mul, ← mul_assoc, gamma5_mul_gammaMatrix, neg_mul]
  simp only [mul_assoc, gamma5_mul_gammaMatrix, mul_neg, neg_neg]

end EpsilonEridani
