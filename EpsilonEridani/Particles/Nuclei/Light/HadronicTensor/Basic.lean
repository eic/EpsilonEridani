/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Nuclei.Light.PolarizationTriad
public import EpsilonEridani.QFT.Scattering.DIS.Tensors.ParityOdd
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.TargetMass
public import TauCeti.LinearAlgebra.BilinearForm.TracelessSelfAdjoint
import EpsilonEridani.Mathematics.Algebra.Module.Submodule.LinearMapExtensions

/-!
# The tensor-polarized hadronic tensor of a spin-one target

The hadronic tensor of a spin-one target contains, beyond the unpolarized and vector-polarized
terms it shares with a target of spin one half, terms linear in the tensor polarization of the
target. This file defines the four tensor structures of these terms and the four structure
functions `b₁`, `b₂`, `b₃`, `b₄` that multiply them, in the normalization of Hoodbhoy, Jaffe and
Manohar. `HadronicTensor.Completeness` shows that there are no others.

## The tensor polarization

A tensor polarization of a target of momentum `p` is a symmetric traceless tensor orthogonal to
`p`. It is represented here by an endomorphism `A` in TauCeti's
`g.tracelessSelfAdjointSubmodule p`: self-adjoint for the metric, traceless, and annihilating `p`.
The tensor itself is `T(v, w) = g (A v) w`. For a pure state with polarization vector `E`, where
`E·p = 0` and `E*·E = -M²`, it is

  `T_{μν} = Re (E*_μ E_ν) + (M² g_{μν} - p_μ p_ν) / 3`.

`PolarizationTriad.tensorPolarization` of `EpsilonEridani.Particles.Nuclei.Light.PolarizationTriad`
builds `A` from a spin-one density matrix.

## Conventions

With `ν = p·q`, the metric in the `+---` convention, and hats denoting the operations
`ĝ_{μν} = g_{μν} - q_μ q_ν / q²` and `X̂_μ = X_μ - (X·q / q²) q_μ` that make each structure
conserved when `g q q ≠ 0`, the tensor-polarized part of the hadronic tensor is

  `-b₁ r_{μν} + (b₂/6) (s + t + u)_{μν} + (b₃/2) (s - u)_{μν} + (b₄/2) (s - t)_{μν}`,

  `r_{μν} = T(q, q) ĝ_{μν} / ν²`,  `s_{μν} = 2 T(q, q) p̂_μ p̂_ν / ν³`,
  `t_{μν} = (p̂_μ T̂(q)_ν + p̂_ν T̂(q)_μ) / ν²`,  `u_{μν} = 2 T̂_{μν} / ν`.

The hats are the totalized `g.orthogonalProjectionCompl q`: for `g q q ≠ 0` the projection onto
the `g`-orthogonal complement of `q`, and for null `q` the identity, in which case the structures
above need not be conserved. The conservation theorems below accordingly assume `g q q ≠ 0`.

Substituting `T` for a pure state gives the expressions of the references. The mass is kept
throughout: no scaling limit is taken.

## Main definitions

* `tensorStructureR`, `tensorStructureS`, `tensorStructureT`, `tensorStructureU`: the structures
  `r`, `s`, `t`, `u`, linear in the tensor polarization.
* `tensorNumeratorR`, `tensorNumeratorS`, `tensorNumeratorT`, `tensorNumeratorU`: the same
  structures without the powers of `p·q`, the factors `2` of `s` and `u`, and the sign of `r`, so
  that `r = -R / ν²`, `s = 2 S / ν³`, `t = T / ν²` and `u = 2 U / ν`, and their combination
  `fromTensorNumerators`.
* `fromB1B2B3B4`: the tensor-polarized part of the hadronic tensor with given `b₁`, `b₂`, `b₃`,
  `b₄`.
* `tensorPolarizedFamilies`: the families of tensors linear in the tensor polarization that are
  covariant, conserved and symmetric.
* `Witness.polarizationTriadFour`: the polarization vectors of a target in four-dimensional
  Minkowski space, with quantization axis along the probe.

## Main results

* `domRestrict_fromB1B2B3B4_mem_tensorPolarizedFamilies`: the four structures are covariant,
  conserved and symmetric.
* `fromB1B2B3B4_apply_of_spectator`, `fromB1B2B3B4_apply_pTransverse_of_spectator`,
  `fromB1B2B3B4_apply_pTransverse_self`: the components on the spectator directions and on `p_T`.
* `fromB1B2B3B4_zero_projection_sub_average`: the difference between the transverse component of
  the hadronic tensor, divided by `M²`, at zero spin projection along the probe and its average over
  the spin projections `±1` is `b₁`, up to explicit corrections in `M²`.

## References

* P. Hoodbhoy, R. L. Jaffe and A. Manohar, *Novel effects in deep inelastic scattering from
  spin-one hadrons*, Nucl. Phys. B312 (1989) 571.
* W. Cosyn, Yu-Bing Dong, S. Kumano and M. Sargsian, *Tensor-polarized structure function `b₁` in
  the standard convolution description of the deuteron*, Phys. Rev. D 95 (2017) 074036,
  arXiv:1702.05337, eqs. (1)-(3), for the current-conserving form of the four structures.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Nuclei.SpinOne

open QFT.Scattering.DIS
open Kinematics (Bilin DisKinematics)
open Tensors.Hadronic
open LinearMap.BilinForm (linMulLin linMulLin_apply)
open Module (End)

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-! ### The four tensor structures -/

/-- The numerator `-T(q, q) ĝ_{μν}` of the structure `-r`, for the tensor polarization
`T(v, w) = g (A v) w`. The metric `-ĝ = q ⊗ q / q² - g` is `transverseMetric g K`. -/
def tensorNumeratorR (g : Bilin V) (K : DisKinematics V) : End ℝ V →ₗ[ℝ] Bilin V :=
  (g.flip K.q ∘ₗ LinearMap.applyₗ K.q).smulRight (transverseMetric g K)

/-- The numerator `T(q, q) p̂_μ p̂_ν` of the structure `s`, without its factor `2`, for the tensor
polarization `T(v, w) = g (A v) w`, with `p̂` the transverse target momentum `pTransverse g K`. -/
def tensorNumeratorS (g : Bilin V) (K : DisKinematics V) : End ℝ V →ₗ[ℝ] Bilin V :=
  (g.flip K.q ∘ₗ LinearMap.applyₗ K.q).smulRight
    (linMulLin (g (pTransverse g K)) (g (pTransverse g K)))

/-- The numerator `p̂_μ T̂(q)_ν + p̂_ν T̂(q)_μ` of the structure `t`, for the tensor polarization
`T(v, w) = g (A v) w`, with `T̂(q)` the covector `T(q, ·) ∘ g.orthogonalProjectionCompl K.q`.
For `g q q ≠ 0` this is the part of `T(q, ·)` orthogonal to `q`; for null `q` the totalized
`g.orthogonalProjectionCompl K.q` is the identity. -/
def tensorNumeratorT (g : Bilin V) (K : DisKinematics V) : End ℝ V →ₗ[ℝ] Bilin V where
  toFun A := linMulLin (g (pTransverse g K)) (g (A K.q) ∘ₗ g.orthogonalProjectionCompl K.q) +
    linMulLin (g (A K.q) ∘ₗ g.orthogonalProjectionCompl K.q) (g (pTransverse g K))
  map_add' A B := by
    ext v w
    simp only [LinearMap.add_apply, linMulLin_apply, LinearMap.comp_apply, map_add]
    ring
  map_smul' c A := by
    ext v w
    simp only [LinearMap.add_apply, LinearMap.smul_apply, linMulLin_apply, LinearMap.comp_apply,
      map_smul, smul_eq_mul, RingHom.id_apply]
    ring

/-- The numerator `T̂_{μν}` of the structure `u`, without its factor `2`, for the tensor
polarization `T(v, w) = g (A v) w`, with
`T̂(v, w) = T (g.orthogonalProjectionCompl K.q v) (g.orthogonalProjectionCompl K.q w)`.
For `g q q ≠ 0` this is the part of `T` orthogonal to `q` in both slots; for null `q` the
totalized `g.orthogonalProjectionCompl K.q` is the identity. -/
def tensorNumeratorU (g : Bilin V) (K : DisKinematics V) : End ℝ V →ₗ[ℝ] Bilin V where
  toFun A := (g.compLeft A).comp (g.orthogonalProjectionCompl K.q)
    (g.orthogonalProjectionCompl K.q)
  map_add' A B := by
    ext v w
    simp
  map_smul' c A := by
    ext v w
    simp

/-- Pointwise value of the numerator of `r`. -/
lemma tensorNumeratorR_apply (g : Bilin V) (K : DisKinematics V) (A : End ℝ V) (v w : V) :
    tensorNumeratorR g K A v w = g (A K.q) K.q * transverseMetric g K v w := by
  simp only [tensorNumeratorR, LinearMap.smul_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, LinearMap.BilinForm.flip_apply, smul_eq_mul]

/-- Pointwise value of the numerator of `s`. -/
lemma tensorNumeratorS_apply (g : Bilin V) (K : DisKinematics V) (A : End ℝ V) (v w : V) :
    tensorNumeratorS g K A v w =
      g (A K.q) K.q * (g (pTransverse g K) v * g (pTransverse g K) w) := by
  simp only [tensorNumeratorS, LinearMap.smul_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, LinearMap.BilinForm.flip_apply,
    linMulLin_apply, smul_eq_mul]

/-- Pointwise value of the numerator of `t`. -/
lemma tensorNumeratorT_apply (g : Bilin V) (K : DisKinematics V) (A : End ℝ V) (v w : V) :
    tensorNumeratorT g K A v w =
      g (pTransverse g K) v * g (A K.q) (g.orthogonalProjectionCompl K.q w) +
        g (pTransverse g K) w * g (A K.q) (g.orthogonalProjectionCompl K.q v) := by
  simp only [tensorNumeratorT, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    linMulLin_apply, LinearMap.comp_apply]
  ring

/-- Pointwise value of the numerator of `u`. -/
lemma tensorNumeratorU_apply (g : Bilin V) (K : DisKinematics V) (A : End ℝ V) (v w : V) :
    tensorNumeratorU g K A v w =
      g (A (g.orthogonalProjectionCompl K.q v)) (g.orthogonalProjectionCompl K.q w) := by
  simp [tensorNumeratorU]

/-- The structure `r_{μν} = T(q, q) ĝ_{μν} / (p·q)²`, for the tensor polarization
`T(v, w) = g (A v) w`. Its metric `ĝ = g - q ⊗ q / q²` is `-transverseMetric g K`. -/
def tensorStructureR (g : Bilin V) (K : DisKinematics V) : End ℝ V →ₗ[ℝ] Bilin V :=
  -(g K.p K.q ^ 2)⁻¹ • tensorNumeratorR g K

/-- The structure `s_{μν} = 2 T(q, q) p̂_μ p̂_ν / (p·q)³`, for the tensor polarization
`T(v, w) = g (A v) w`, with `p̂` the transverse target momentum `pTransverse g K`. -/
def tensorStructureS (g : Bilin V) (K : DisKinematics V) : End ℝ V →ₗ[ℝ] Bilin V :=
  (2 / g K.p K.q ^ 3) • tensorNumeratorS g K

/-- The structure `t_{μν} = (p̂_μ T̂(q)_ν + p̂_ν T̂(q)_μ) / (p·q)²`, with the numerator
`tensorNumeratorT`. -/
def tensorStructureT (g : Bilin V) (K : DisKinematics V) : End ℝ V →ₗ[ℝ] Bilin V :=
  (g K.p K.q ^ 2)⁻¹ • tensorNumeratorT g K

/-- The structure `u_{μν} = 2 T̂_{μν} / (p·q)`, with the numerator `tensorNumeratorU`. -/
def tensorStructureU (g : Bilin V) (K : DisKinematics V) : End ℝ V →ₗ[ℝ] Bilin V :=
  (2 / g K.p K.q) • tensorNumeratorU g K

/-- Pointwise value of the structure `r`. -/
lemma tensorStructureR_apply (g : Bilin V) (K : DisKinematics V) (A : End ℝ V) (v w : V) :
    tensorStructureR g K A v w =
      -(g (A K.q) K.q / g K.p K.q ^ 2) * transverseMetric g K v w := by
  simp only [tensorStructureR, LinearMap.smul_apply, tensorNumeratorR_apply, smul_eq_mul]
  ring

/-- Pointwise value of the structure `s`. -/
lemma tensorStructureS_apply (g : Bilin V) (K : DisKinematics V) (A : End ℝ V) (v w : V) :
    tensorStructureS g K A v w =
      2 * g (A K.q) K.q / g K.p K.q ^ 3 * (g (pTransverse g K) v * g (pTransverse g K) w) := by
  simp only [tensorStructureS, LinearMap.smul_apply, tensorNumeratorS_apply, smul_eq_mul]
  ring

/-- Pointwise value of the structure `t`. -/
lemma tensorStructureT_apply (g : Bilin V) (K : DisKinematics V) (A : End ℝ V) (v w : V) :
    tensorStructureT g K A v w =
      (g (pTransverse g K) v * g (A K.q) (g.orthogonalProjectionCompl K.q w) +
        g (pTransverse g K) w * g (A K.q) (g.orthogonalProjectionCompl K.q v)) /
          g K.p K.q ^ 2 := by
  simp only [tensorStructureT, LinearMap.smul_apply, tensorNumeratorT_apply, smul_eq_mul]
  ring

/-- Pointwise value of the structure `u`. -/
lemma tensorStructureU_apply (g : Bilin V) (K : DisKinematics V) (A : End ℝ V) (v w : V) :
    tensorStructureU g K A v w =
      2 / g K.p K.q * g (A (g.orthogonalProjectionCompl K.q v))
        (g.orthogonalProjectionCompl K.q w) := by
  simp only [tensorStructureU, LinearMap.smul_apply, tensorNumeratorU_apply, smul_eq_mul]

/-- The combination of the four numerators with coefficients `x₁`, `x₂`, `x₃`, `x₄`. Unlike the
structures `r`, `s`, `t`, `u` the numerators do not involve powers of `p·q`, so this family is of
use at `p·q = 0` too. -/
def fromTensorNumerators (g : Bilin V) (K : DisKinematics V) (x₁ x₂ x₃ x₄ : ℝ) :
    End ℝ V →ₗ[ℝ] Bilin V :=
  x₁ • tensorNumeratorR g K + x₂ • tensorNumeratorS g K + x₃ • tensorNumeratorT g K
    + x₄ • tensorNumeratorU g K

/-- `fromTensorNumerators` unfolded to its definition. -/
lemma fromTensorNumerators_def (g : Bilin V) (K : DisKinematics V) (x₁ x₂ x₃ x₄ : ℝ) :
    fromTensorNumerators g K x₁ x₂ x₃ x₄ = x₁ • tensorNumeratorR g K + x₂ • tensorNumeratorS g K
      + x₃ • tensorNumeratorT g K + x₄ • tensorNumeratorU g K := (rfl)

/-- Pointwise value of the combination of the four numerators. -/
lemma fromTensorNumerators_apply (g : Bilin V) (K : DisKinematics V) (x₁ x₂ x₃ x₄ : ℝ)
    (A : End ℝ V) (v w : V) :
    fromTensorNumerators g K x₁ x₂ x₃ x₄ A v w =
      x₁ * tensorNumeratorR g K A v w + x₂ * tensorNumeratorS g K A v w
        + x₃ * tensorNumeratorT g K A v w + x₄ * tensorNumeratorU g K A v w := by
  simp only [fromTensorNumerators_def, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]

/-- The combination of the four numerators vanishes when all coefficients do. -/
@[simp]
lemma fromTensorNumerators_zero_zero_zero_zero (g : Bilin V) (K : DisKinematics V) :
    fromTensorNumerators g K 0 0 0 0 = 0 := by
  simp only [fromTensorNumerators_def, zero_smul, add_zero]

/-- The combination of the four numerators is additive in the coefficients. -/
lemma fromTensorNumerators_add (g : Bilin V) (K : DisKinematics V)
    (x₁ x₂ x₃ x₄ x₁' x₂' x₃' x₄' : ℝ) :
    fromTensorNumerators g K (x₁ + x₁') (x₂ + x₂') (x₃ + x₃') (x₄ + x₄') =
      fromTensorNumerators g K x₁ x₂ x₃ x₄ + fromTensorNumerators g K x₁' x₂' x₃' x₄' := by
  simp only [fromTensorNumerators_def]
  module

/-- The combination of the four numerators scales with the coefficients. -/
lemma fromTensorNumerators_smul (g : Bilin V) (K : DisKinematics V) (c x₁ x₂ x₃ x₄ : ℝ) :
    fromTensorNumerators g K (c * x₁) (c * x₂) (c * x₃) (c * x₄) =
      c • fromTensorNumerators g K x₁ x₂ x₃ x₄ := by
  simp only [fromTensorNumerators_def]
  module

/-! ### Covariant, conserved and symmetric families -/

/-- The families of tensors linear in the tensor polarization of a target that can occur in its
hadronic tensor: those that are covariant, meaning that an isometry fixing `p` and `q` carries the
value at `A` to the value at the transformed polarization, conserved, and symmetric. Covariance
includes the reflections, and so parity. The transformed polarization `A'` of `A` under `f` is
characterized by `f ∘ A = A' ∘ f`. Symmetry expresses invariance under time reversal; conservation
in the second slot follows from it. -/
def tensorPolarizedFamilies (g : Bilin V) (K : DisKinematics V) :
    Submodule ℝ (g.tracelessSelfAdjointSubmodule K.p →ₗ[ℝ] Bilin V) where
  carrier := {Φ | (∀ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K f →
      ∀ A A' : g.tracelessSelfAdjointSubmodule K.p, f ∘ₗ (A : End ℝ V) = (A' : End ℝ V) ∘ₗ f →
        ∀ v w, Φ A' (f v) (f w) = Φ A v w) ∧
    (∀ A v, Φ A K.q v = 0) ∧ ∀ A, (Φ A).IsSymm}
  add_mem' := by
    rintro Φ Ψ ⟨h₁, h₂, h₃⟩ ⟨h₁', h₂', h₃'⟩
    refine ⟨fun f hf A A' h v w => ?_, fun A v => ?_, fun A => (h₃ A).add (h₃' A)⟩
    · simp only [LinearMap.add_apply, h₁ f hf A A' h, h₁' f hf A A' h]
    · simp only [LinearMap.add_apply, h₂, h₂', add_zero]
  zero_mem' := ⟨by simp, by simp, fun _ => ⟨by simp⟩⟩
  smul_mem' := by
    rintro c Φ ⟨h₁, h₂, h₃⟩
    refine ⟨fun f hf A A' h v w => ?_, fun A v => ?_, fun A => (h₃ A).smul c⟩
    · simp only [LinearMap.smul_apply, h₁ f hf A A' h]
    · simp only [LinearMap.smul_apply, h₂, smul_zero]

variable {g : Bilin V} {K : DisKinematics V}

/-- Membership in `tensorPolarizedFamilies`: covariance, conservation and symmetry. -/
@[simp]
lemma mem_tensorPolarizedFamilies_iff
    {Φ : g.tracelessSelfAdjointSubmodule K.p →ₗ[ℝ] Bilin V} :
    Φ ∈ tensorPolarizedFamilies g K ↔
      (∀ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K f →
        ∀ A A' : g.tracelessSelfAdjointSubmodule K.p, f ∘ₗ (A : End ℝ V) = (A' : End ℝ V) ∘ₗ f →
          ∀ v w, Φ A' (f v) (f w) = Φ A v w) ∧
      (∀ A v, Φ A K.q v = 0) ∧ ∀ A, (Φ A).IsSymm := Iff.rfl

/-- A family in `tensorPolarizedFamilies` is conserved in the second slot too, by symmetry. -/
lemma apply_apply_q_eq_zero_of_mem_tensorPolarizedFamilies
    {Φ : g.tracelessSelfAdjointSubmodule K.p →ₗ[ℝ] Bilin V} (hΦ : Φ ∈ tensorPolarizedFamilies g K)
    (A : g.tracelessSelfAdjointSubmodule K.p) (v : V) : Φ A v K.q = 0 := by
  obtain ⟨-, hcons, hsymm⟩ := mem_tensorPolarizedFamilies_iff.mp hΦ
  rw [(hsymm A).eq, hcons]

variable (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0)
include hSymm hQ2

/-- The numerator of the structure `r` is covariant, conserved and symmetric. -/
theorem domRestrict_tensorNumeratorR_mem_tensorPolarizedFamilies :
    (tensorNumeratorR g K).domRestrict _ ∈ tensorPolarizedFamilies g K := by
  refine mem_tensorPolarizedFamilies_iff.mpr
    ⟨fun f hf A A' h v w => ?_, fun A v => ?_, fun A => ⟨fun v w => ?_⟩⟩
  · simp only [LinearMap.domRestrict_apply, tensorNumeratorR_apply, hf.apply_q_q_of_comp_eq h,
      transverseMetric_isLorentzCovariant g K f hf v w]
  · simp only [LinearMap.domRestrict_apply, tensorNumeratorR_apply,
      transverseMetric_conserved_left g K hQ2, mul_zero]
  · simp only [LinearMap.domRestrict_apply, tensorNumeratorR_apply,
      (transverseMetric_isSymm g K hSymm).eq v w]

omit hSymm in
/-- The numerator of the structure `s` is covariant, conserved and symmetric. -/
theorem domRestrict_tensorNumeratorS_mem_tensorPolarizedFamilies :
    (tensorNumeratorS g K).domRestrict _ ∈ tensorPolarizedFamilies g K := by
  refine mem_tensorPolarizedFamilies_iff.mpr
    ⟨fun f hf A A' h v w => ?_, fun A v => ?_, fun A => ⟨fun v w => ?_⟩⟩
  · simp only [LinearMap.domRestrict_apply, tensorNumeratorS_apply, hf.apply_q_q_of_comp_eq h,
      pairing_invariant_of_fixed g K hf (stabilizer_fixes_pTransverse g K hf)]
  · simp only [LinearMap.domRestrict_apply, tensorNumeratorS_apply,
      pTransverse_orthogonal_q g K hQ2, zero_mul, mul_zero]
  · simp only [LinearMap.domRestrict_apply, tensorNumeratorS_apply,
      mul_comm (g (pTransverse g K) v)]

omit hSymm in
/-- The numerator of the structure `t` is covariant, conserved and symmetric. -/
theorem domRestrict_tensorNumeratorT_mem_tensorPolarizedFamilies :
    (tensorNumeratorT g K).domRestrict _ ∈ tensorPolarizedFamilies g K := by
  refine mem_tensorPolarizedFamilies_iff.mpr
    ⟨fun f hf A A' h v w => ?_, fun A v => ?_, fun A => ⟨fun v w => ?_⟩⟩
  · simp only [LinearMap.domRestrict_apply, tensorNumeratorT_apply,
      ← hf.isOrthogonal.map_orthogonalProjectionCompl_of_map_eq_self hf.fixes_right,
      hf.apply_q_apply_of_comp_eq h,
      pairing_invariant_of_fixed g K hf (stabilizer_fixes_pTransverse g K hf)]
  · simp only [LinearMap.domRestrict_apply, tensorNumeratorT_apply,
      pTransverse_orthogonal_q g K hQ2, g.orthogonalProjectionCompl_apply_self hQ2, map_zero,
      zero_mul, mul_zero, add_zero]
  · simp only [LinearMap.domRestrict_apply, tensorNumeratorT_apply]
    ring

/-- The numerator of the structure `u` is covariant, conserved and symmetric. -/
theorem domRestrict_tensorNumeratorU_mem_tensorPolarizedFamilies :
    (tensorNumeratorU g K).domRestrict _ ∈ tensorPolarizedFamilies g K := by
  refine mem_tensorPolarizedFamilies_iff.mpr
    ⟨fun f hf A A' h v w => ?_, fun A v => ?_, fun A => ⟨fun v w => ?_⟩⟩
  · simp only [LinearMap.domRestrict_apply, tensorNumeratorU_apply,
      ← hf.isOrthogonal.map_orthogonalProjectionCompl_of_map_eq_self hf.fixes_right,
      hf.isOrthogonal.apply_apply_of_comp_eq h]
  · simp only [LinearMap.domRestrict_apply, tensorNumeratorU_apply,
      g.orthogonalProjectionCompl_apply_self hQ2, map_zero, LinearMap.zero_apply]
  · have hA := (LinearMap.BilinForm.mem_tracelessSelfAdjointSubmodule_iff.mp A.property).1
    simp only [LinearMap.domRestrict_apply, tensorNumeratorU_apply]
    rw [hA, hSymm.eq (g.orthogonalProjectionCompl K.q v)]

omit hSymm hQ2

/-- Every combination of the four numerators is covariant, conserved and symmetric. -/
theorem domRestrict_fromTensorNumerators_mem_tensorPolarizedFamilies (hSymm : g.IsSymm)
    (hQ2 : g K.q K.q ≠ 0) (x₁ x₂ x₃ x₄ : ℝ) :
    (fromTensorNumerators g K x₁ x₂ x₃ x₄).domRestrict _ ∈ tensorPolarizedFamilies g K := by
  simp only [fromTensorNumerators_def, LinearMap.domRestrict_add, LinearMap.domRestrict_smul]
  exact add_mem (add_mem (add_mem
    (Submodule.smul_mem _ x₁ (domRestrict_tensorNumeratorR_mem_tensorPolarizedFamilies hSymm hQ2))
    (Submodule.smul_mem _ x₂ (domRestrict_tensorNumeratorS_mem_tensorPolarizedFamilies hQ2)))
    (Submodule.smul_mem _ x₃ (domRestrict_tensorNumeratorT_mem_tensorPolarizedFamilies hQ2)))
    (Submodule.smul_mem _ x₄ (domRestrict_tensorNumeratorU_mem_tensorPolarizedFamilies hSymm hQ2))

/-- The structure `r` is covariant, conserved and symmetric. -/
theorem domRestrict_tensorStructureR_mem_tensorPolarizedFamilies (hSymm : g.IsSymm)
    (hQ2 : g K.q K.q ≠ 0) : (tensorStructureR g K).domRestrict _ ∈ tensorPolarizedFamilies g K := by
  rw [tensorStructureR, LinearMap.domRestrict_smul]
  exact Submodule.smul_mem _ _ (domRestrict_tensorNumeratorR_mem_tensorPolarizedFamilies hSymm hQ2)

/-- The structure `s` is covariant, conserved and symmetric. -/
theorem domRestrict_tensorStructureS_mem_tensorPolarizedFamilies (hQ2 : g K.q K.q ≠ 0) :
    (tensorStructureS g K).domRestrict _ ∈ tensorPolarizedFamilies g K := by
  rw [tensorStructureS, LinearMap.domRestrict_smul]
  exact Submodule.smul_mem _ _ (domRestrict_tensorNumeratorS_mem_tensorPolarizedFamilies hQ2)

/-- The structure `t` is covariant, conserved and symmetric. -/
theorem domRestrict_tensorStructureT_mem_tensorPolarizedFamilies (hQ2 : g K.q K.q ≠ 0) :
    (tensorStructureT g K).domRestrict _ ∈ tensorPolarizedFamilies g K := by
  rw [tensorStructureT, LinearMap.domRestrict_smul]
  exact Submodule.smul_mem _ _ (domRestrict_tensorNumeratorT_mem_tensorPolarizedFamilies hQ2)

/-- The structure `u` is covariant, conserved and symmetric. -/
theorem domRestrict_tensorStructureU_mem_tensorPolarizedFamilies (hSymm : g.IsSymm)
    (hQ2 : g K.q K.q ≠ 0) : (tensorStructureU g K).domRestrict _ ∈ tensorPolarizedFamilies g K := by
  rw [tensorStructureU, LinearMap.domRestrict_smul]
  exact Submodule.smul_mem _ _ (domRestrict_tensorNumeratorU_mem_tensorPolarizedFamilies hSymm hQ2)

/-! ### Components of a combination of the numerators -/

/-- Between two spectator directions, orthogonal to `p` and `q`, only the numerators of `r` and `u`
contribute. -/
lemma fromTensorNumerators_apply_of_spectator (x₁ x₂ x₃ x₄ : ℝ) (A : End ℝ V) {e e' : V}
    (hSymm : g.IsSymm) (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0)
    (hqe' : g K.q e' = 0) (hTe' : g (pTransverse g K) e' = 0) :
    fromTensorNumerators g K x₁ x₂ x₃ x₄ A e e' =
      -x₁ * g (A K.q) K.q * g e e' + x₄ * g (A e) e' := by
  simp only [fromTensorNumerators_apply, tensorNumeratorR_apply, tensorNumeratorS_apply,
    tensorNumeratorT_apply, tensorNumeratorU_apply,
    transverseMetric_apply, hqe, hTe, hTe',
    g.orthogonalProjectionCompl_apply_of_orthogonal ((hSymm.eq e K.q).trans hqe),
    g.orthogonalProjectionCompl_apply_of_orthogonal ((hSymm.eq e' K.q).trans hqe')]
  ring

/-- On `(p_T, e)`, for a spectator direction `e` orthogonal to `p` and `q`, only the numerators of
`t` and `u` contribute. Of the properties of a tensor polarization only `A p = 0` is used. -/
lemma fromTensorNumerators_apply_pTransverse_of_spectator (x₁ x₂ x₃ x₄ : ℝ) {A : End ℝ V}
    (h0 : A K.p = 0) (hSymm : g.IsSymm) {e : V} (hqe : g K.q e = 0)
    (hTe : g (pTransverse g K) e = 0) :
    fromTensorNumerators g K x₁ x₂ x₃ x₄ A (pTransverse g K) e =
      (x₃ * g (pTransverse g K) (pTransverse g K) - x₄ * (g K.p K.q / g K.q K.q))
        * g (A K.q) e := by
  simp only [fromTensorNumerators_apply, tensorNumeratorR_apply, tensorNumeratorS_apply,
    tensorNumeratorT_apply, tensorNumeratorU_apply,
    orthogonalProjectionCompl_pTransverse,
    g.orthogonalProjectionCompl_apply_of_orthogonal ((hSymm.eq e K.q).trans hqe), hTe,
    transverseMetric_apply, hqe, map_pTransverse_of_map_p_eq_zero g h0, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  ring

/-- On `(p_T, p_T)`, the longitudinal polarization direction of the virtual photon, all four
numerators contribute. -/
lemma fromTensorNumerators_apply_pTransverse_self (x₁ x₂ x₃ x₄ : ℝ) {A : End ℝ V}
    (hsa : g.IsSelfAdjoint A) (h0 : A K.p = 0) (hSymm : g.IsSymm) :
    fromTensorNumerators g K x₁ x₂ x₃ x₄ A (pTransverse g K) (pTransverse g K) =
      (-x₁ * g (pTransverse g K) (pTransverse g K)
        + x₂ * g (pTransverse g K) (pTransverse g K) ^ 2
        - 2 * x₃ * g (pTransverse g K) (pTransverse g K) * (g K.p K.q / g K.q K.q)
        + x₄ * (g K.p K.q / g K.q K.q) ^ 2) * g (A K.q) K.q := by
  have hq : g (A K.q) (pTransverse g K) = -(g K.p K.q / g K.q K.q) * g (A K.q) K.q := by
    rw [hsa, hSymm.eq, map_pTransverse_of_map_p_eq_zero g h0, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
  have hTT : transverseMetric g K (pTransverse g K) (pTransverse g K) =
      -g (pTransverse g K) (pTransverse g K) := by
    rcases eq_or_ne (g K.q K.q) 0 with hQ2 | hQ2
    · simp [transverseMetric_apply, hQ2]
    · exact transverseMetric_pTransverse_self g K hSymm hQ2
  simp only [fromTensorNumerators_apply, tensorNumeratorR_apply, tensorNumeratorS_apply,
    tensorNumeratorT_apply, tensorNumeratorU_apply,
    orthogonalProjectionCompl_pTransverse, hTT, hq, map_pTransverse_of_map_p_eq_zero g h0, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  ring

/-! ### The four structure functions -/

/-- The tensor-polarized part of the hadronic tensor of a spin-one target with structure functions
`b₁`, `b₂`, `b₃`, `b₄` in the normalization of Hoodbhoy, Jaffe and Manohar,

  `-b₁ r + (b₂/6) (s + t + u) + (b₃/2) (s - u) + (b₄/2) (s - t)`,

as a function of the tensor polarization (`fromB1B2B3B4_apply`). In this normalization the leading
function `b₁` is, up to corrections in `M²`, the transverse component of the hadronic tensor
divided by `M²` at zero spin projection along the probe minus its average over the spin projections
`±1` (`fromB1B2B3B4_zero_projection_sub_average`). -/
def fromB1B2B3B4 (g : Bilin V) (K : DisKinematics V) (b₁ b₂ b₃ b₄ : ℝ) : End ℝ V →ₗ[ℝ] Bilin V :=
  (-b₁) • tensorStructureR g K + (b₂ / 6 + b₃ / 2 + b₄ / 2) • tensorStructureS g K
    + (b₂ / 6 - b₄ / 2) • tensorStructureT g K + (b₂ / 6 - b₃ / 2) • tensorStructureU g K

/-- The tensor-polarized part of the hadronic tensor, collected by structure. -/
lemma fromB1B2B3B4_def (g : Bilin V) (K : DisKinematics V) (b₁ b₂ b₃ b₄ : ℝ) :
    fromB1B2B3B4 g K b₁ b₂ b₃ b₄ = (-b₁) • tensorStructureR g K
      + (b₂ / 6 + b₃ / 2 + b₄ / 2) • tensorStructureS g K
      + (b₂ / 6 - b₄ / 2) • tensorStructureT g K
      + (b₂ / 6 - b₃ / 2) • tensorStructureU g K := (rfl)

/-- The tensor-polarized part of the hadronic tensor in terms of the four numerators, with the
normalization by powers of `p·q` in the coefficients. -/
lemma fromB1B2B3B4_eq_fromTensorNumerators (g : Bilin V) (K : DisKinematics V) (b₁ b₂ b₃ b₄ : ℝ) :
    fromB1B2B3B4 g K b₁ b₂ b₃ b₄ = fromTensorNumerators g K (b₁ / g K.p K.q ^ 2)
      ((b₂ / 6 + b₃ / 2 + b₄ / 2) * (2 / g K.p K.q ^ 3)) ((b₂ / 6 - b₄ / 2) / g K.p K.q ^ 2)
      ((b₂ / 6 - b₃ / 2) * (2 / g K.p K.q)) := by
  simp only [fromB1B2B3B4, tensorStructureR, tensorStructureS, tensorStructureT, tensorStructureU,
    fromTensorNumerators_def, div_eq_mul_inv]
  module

/-- Pointwise value of the tensor-polarized part of the hadronic tensor, in the form of Hoodbhoy,
Jaffe and Manohar. -/
lemma fromB1B2B3B4_apply (g : Bilin V) (K : DisKinematics V) (b₁ b₂ b₃ b₄ : ℝ) (A : End ℝ V)
    (v w : V) :
    fromB1B2B3B4 g K b₁ b₂ b₃ b₄ A v w = -b₁ * tensorStructureR g K A v w
      + b₂ / 6 * (tensorStructureS g K A v w + tensorStructureT g K A v w
        + tensorStructureU g K A v w)
      + b₃ / 2 * (tensorStructureS g K A v w - tensorStructureU g K A v w)
      + b₄ / 2 * (tensorStructureS g K A v w - tensorStructureT g K A v w) := by
  simp only [fromB1B2B3B4, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The tensor-polarized part of the hadronic tensor vanishes when the four structure functions
do. -/
@[simp]
lemma fromB1B2B3B4_zero_zero_zero_zero (g : Bilin V) (K : DisKinematics V) :
    fromB1B2B3B4 g K 0 0 0 0 = 0 := by
  simp [fromB1B2B3B4_def]

/-- The tensor-polarized part of the hadronic tensor is additive in the structure functions. -/
lemma fromB1B2B3B4_add (g : Bilin V) (K : DisKinematics V) (b₁ b₂ b₃ b₄ b₁' b₂' b₃' b₄' : ℝ) :
    fromB1B2B3B4 g K (b₁ + b₁') (b₂ + b₂') (b₃ + b₃') (b₄ + b₄') =
      fromB1B2B3B4 g K b₁ b₂ b₃ b₄ + fromB1B2B3B4 g K b₁' b₂' b₃' b₄' := by
  simp only [fromB1B2B3B4_def]
  module

/-- The tensor-polarized part of the hadronic tensor scales with the structure functions. -/
lemma fromB1B2B3B4_smul (g : Bilin V) (K : DisKinematics V) (c b₁ b₂ b₃ b₄ : ℝ) :
    fromB1B2B3B4 g K (c * b₁) (c * b₂) (c * b₃) (c * b₄) = c • fromB1B2B3B4 g K b₁ b₂ b₃ b₄ := by
  simp only [fromB1B2B3B4_def]
  module

/-- Between two spectator directions, orthogonal to `p` and `q`, only `r` and `u` contribute to the
tensor-polarized part of the hadronic tensor. -/
lemma fromB1B2B3B4_apply_of_spectator (b₁ b₂ b₃ b₄ : ℝ) (A : End ℝ V) {e e' : V}
    (hSymm : g.IsSymm) (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0)
    (hqe' : g K.q e' = 0) (hTe' : g (pTransverse g K) e' = 0) :
    fromB1B2B3B4 g K b₁ b₂ b₃ b₄ A e e' = -b₁ * g (A K.q) K.q / g K.p K.q ^ 2 * g e e'
      + (b₂ / 6 - b₃ / 2) * (2 / g K.p K.q) * g (A e) e' := by
  rw [fromB1B2B3B4_eq_fromTensorNumerators,
    fromTensorNumerators_apply_of_spectator _ _ _ _ _ hSymm hqe hTe hqe' hTe']
  ring

/-- On `(p_T, e)`, for a spectator direction `e` orthogonal to `p` and `q`, only `t` and `u`
contribute to the tensor-polarized part of the hadronic tensor. Of the properties of a tensor
polarization only `A p = 0` is used. -/
lemma fromB1B2B3B4_apply_pTransverse_of_spectator (b₁ b₂ b₃ b₄ : ℝ) {A : End ℝ V}
    (h0 : A K.p = 0) (hSymm : g.IsSymm) (hpq : g K.p K.q ≠ 0) {e : V} (hqe : g K.q e = 0)
    (hTe : g (pTransverse g K) e = 0) :
    fromB1B2B3B4 g K b₁ b₂ b₃ b₄ A (pTransverse g K) e =
      ((b₂ / 6 - b₄ / 2) * (g (pTransverse g K) (pTransverse g K) / g K.p K.q ^ 2)
        - (b₂ / 6 - b₃ / 2) * (2 / g K.q K.q)) * g (A K.q) e := by
  rw [fromB1B2B3B4_eq_fromTensorNumerators,
    fromTensorNumerators_apply_pTransverse_of_spectator _ _ _ _ h0 hSymm hqe hTe]
  field_simp

/-- The component of the tensor-polarized part of the hadronic tensor on `(p_T, p_T)`, the
longitudinal polarization direction of the virtual photon. All four structures contribute. -/
lemma fromB1B2B3B4_apply_pTransverse_self (b₁ b₂ b₃ b₄ : ℝ) {A : End ℝ V}
    (hsa : g.IsSelfAdjoint A) (h0 : A K.p = 0) (hSymm : g.IsSymm) :
    fromB1B2B3B4 g K b₁ b₂ b₃ b₄ A (pTransverse g K) (pTransverse g K) =
      (-b₁ * g (pTransverse g K) (pTransverse g K) / g K.p K.q ^ 2
        + (b₂ / 6 + b₃ / 2 + b₄ / 2) * (2 * g (pTransverse g K) (pTransverse g K) ^ 2
          / g K.p K.q ^ 3)
        - (b₂ / 6 - b₄ / 2) * (2 * g (pTransverse g K) (pTransverse g K)
          / (g K.p K.q * g K.q K.q))
        + (b₂ / 6 - b₃ / 2) * (2 * g K.p K.q / g K.q K.q ^ 2)) * g (A K.q) K.q := by
  rw [fromB1B2B3B4_eq_fromTensorNumerators,
    fromTensorNumerators_apply_pTransverse_self _ _ _ _ hsa h0 hSymm]
  rcases eq_or_ne (g K.p K.q) 0 with hpq | hpq
  · simp [hpq]
  · field_simp

/-- The tensor-polarized part of the hadronic tensor is covariant, conserved and symmetric for every
choice of the structure functions. -/
theorem domRestrict_fromB1B2B3B4_mem_tensorPolarizedFamilies (hSymm : g.IsSymm)
    (hQ2 : g K.q K.q ≠ 0) (b₁ b₂ b₃ b₄ : ℝ) :
    (fromB1B2B3B4 g K b₁ b₂ b₃ b₄).domRestrict _ ∈ tensorPolarizedFamilies g K := by
  rw [fromB1B2B3B4_eq_fromTensorNumerators]
  exact domRestrict_fromTensorNumerators_mem_tensorPolarizedFamilies hSymm hQ2 _ _ _ _

/-! ### Spin projections along the probe -/

/-- **The combination of spin projections that measures `b₁`.** Take the third polarization vector
along the probe, so that `single 2 2 1` is the state of zero spin projection along it, and the
equal mixture of `single 0 0 1` and `single 1 1 1` is the equal mixture of the states of spin
projection `±1`, whose tensor is the average below because `tensorPolarization` is linear. The
difference between the two in the transverse component `W(e, e) / M²` of the hadronic tensor, for
`e` a transverse polarization vector, is

  `(1 + M² Q² / (p·q)²) b₁ - (M² / (p·q)) (b₂/6 - b₃/2)`.

The unpolarized and vector-polarized parts of the hadronic tensor, which this file does not
include, are the same in the two states or antisymmetric, and drop out. -/
theorem fromB1B2B3B4_zero_projection_sub_average (E : PolarizationTriad g K.p) (hSymm : g.IsSymm)
    (hM : g K.p K.p ≠ 0) (hpq : g K.p K.q ≠ 0)
    (hq : K.q ∈ Submodule.span ℝ {K.p, E.e 2}) (b₁ b₂ b₃ b₄ : ℝ) {i : Fin 3} (hi : i ≠ 2) :
    let W (k : Fin 3) : Bilin V :=
      fromB1B2B3B4 g K b₁ b₂ b₃ b₄ (E.tensorPolarization (Matrix.single k k 1))
    (W 2 (E.e i) (E.e i) - (W 0 (E.e i) (E.e i) + W 1 (E.e i) (E.e i)) / 2) / K.M2 g =
      (1 + K.M2 g * K.Q2 g / g K.p K.q ^ 2) * b₁
        - K.M2 g / g K.p K.q * (b₂ / 6 - b₃ / 2) := by
  intro W
  have hqi : g K.q (E.e i) = 0 := E.apply_e_eq_zero_of_mem_span hq hi
  have hTi : g (pTransverse g K) (E.e i) = 0 := by
    rw [pTransverse_pairing, E.p_orthogonal, hqi, mul_zero, sub_zero]
  have hq0 : g (E.e 0) K.q = 0 := by
    rw [hSymm.eq, E.apply_e_eq_zero_of_mem_span hq (by decide)]
  have hq1 : g (E.e 1) K.q = 0 := by
    rw [hSymm.eq, E.apply_e_eq_zero_of_mem_span hq (by decide)]
  have hq2 : g (E.e 2) K.q ^ 2 = g K.p K.q ^ 2 + K.M2 g * K.Q2 g := by
    rw [E.apply_e_sq_of_mem_span hSymm hq, DisKinematics.M2_def, DisKinematics.Q2_def]
    ring
  have hTqq (k : Fin 3) : g (E.tensorPolarization (Matrix.single k k 1) K.q) K.q =
      ((if k = 2 then 1 else 0) - 1 / 3) * g (E.e 2) K.q ^ 2 := by
    rw [E.apply_tensorPolarization_single_same_apply]
    fin_cases k <;> simp [Fin.sum_univ_three, hq0, hq1] <;> ring
  have hTii (k : Fin 3) : g (E.tensorPolarization (Matrix.single k k 1) (E.e i)) (E.e i) =
      ((if k = i then 1 else 0) - 1 / 3) * K.M2 g ^ 2 := by
    rw [E.apply_tensorPolarization_single_same_apply, DisKinematics.M2_def]
    fin_cases k <;> fin_cases i <;> simp [E.pairing] <;> ring
  have hM' : K.M2 g ≠ 0 := by rwa [DisKinematics.M2_def]
  have hii : g (E.e i) (E.e i) = -K.M2 g := by simp [E.pairing, DisKinematics.M2_def]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    simp only [W, fromB1B2B3B4_apply_of_spectator _ _ _ _ _ hSymm hqi hTi hqi hTi, hTqq, hTii,
      hii, hq2, Fin.reduceEq, ite_true, ite_false]
    field_simp
    ring

/-! ### Witness -/

namespace Witness

open Kinematics.Witness (gFour gFour_isSymm)
open Tensors.Hadronic.Witness (kFour)

/-- A triad of polarization vectors for the witness target momentum `p = (1, 0, 0, -4/5)`, of mass
`M = 3/5`, whose third vector lies in the plane of `p` and `q`. -/
def polarizationTriadFour : PolarizationTriad gFour kFour.p where
  e := ![![0, 3 / 5, 0, 0], ![0, 0, 3 / 5, 0], ![4 / 5, 0, 0, -1]]
  p_orthogonal i := by fin_cases i <;> norm_num
  pairing i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The polarization vectors of `polarizationTriadFour`. -/
@[simp]
lemma polarizationTriadFour_e : polarizationTriadFour.e =
    ![![0, 3 / 5, 0, 0], ![0, 0, 3 / 5, 0], ![4 / 5, 0, 0, -1]] := (rfl)

/-- The third vector of `polarizationTriadFour` is a quantization axis along the probe. -/
lemma q_mem_span_polarizationTriadFour :
    kFour.q ∈ Submodule.span ℝ {kFour.p, polarizationTriadFour.e 2} :=
  Submodule.mem_span_pair.mpr ⟨20 / 9, -(25 / 9), by
    ext i
    fin_cases i <;> norm_num [polarizationTriadFour_e]⟩

-- The combination of spin projections that measures `b₁`, at `M² = 9/25`, `Q² = 1`, `p·q = 4/5`.
example (b₁ b₂ b₃ b₄ : ℝ) :
    let W (k : Fin 3) := fromB1B2B3B4 gFour kFour b₁ b₂ b₃ b₄
      (polarizationTriadFour.tensorPolarization (Matrix.single k k 1))
    let e := polarizationTriadFour.e 0
    (W 2 e e - (W 0 e e + W 1 e e) / 2) / kFour.M2 gFour =
      25 / 16 * b₁ - 9 / 20 * (b₂ / 6 - b₃ / 2) := by
  intro W e
  rw [fromB1B2B3B4_zero_projection_sub_average polarizationTriadFour gFour_isSymm (by norm_num)
    (by norm_num) q_mem_span_polarizationTriadFour _ _ _ _ (by decide)]
  norm_num [Kinematics.DisKinematics.M2_def, Kinematics.DisKinematics.Q2_def]

end Witness

end EpsilonEridani.Particles.Nuclei.SpinOne
