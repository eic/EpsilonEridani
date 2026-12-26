/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.TracelessProduct
public import EpsilonEridani.QFT.Scattering.DIS.Tensors.Basic
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.TargetMass
public import EpsilonEridani.Particles.Nuclei.Light.SpinDensityMatrix
public import TauCeti.LinearAlgebra.BilinearForm.TracelessSelfAdjoint
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Orthogonal.Expansion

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

`PolarizationTriad.tensorPolarization` builds `A` from a spin-one density matrix, and depends on
it only through the tensor polarization `Spin.tensorPolarization` of
`EpsilonEridani.Particles.Nuclei.Light.SpinDensityMatrix`.

## Conventions

With `ν = p·q`, the metric in the `+---` convention, and hats denoting the projections
`ĝ_{μν} = g_{μν} - q_μ q_ν / q²` and `X̂_μ = X_μ - (X·q / q²) q_μ` that make each structure
conserved, the tensor-polarized part of the hadronic tensor is

  `-b₁ r_{μν} + (b₂/6) (s + t + u)_{μν} + (b₃/2) (s - u)_{μν} + (b₄/2) (s - t)_{μν}`,

  `r_{μν} = T(q, q) ĝ_{μν} / ν²`,  `s_{μν} = 2 T(q, q) p̂_μ p̂_ν / ν³`,
  `t_{μν} = (p̂_μ T̂(q)_ν + p̂_ν T̂(q)_μ) / ν²`,  `u_{μν} = 2 T̂_{μν} / ν`.

Substituting `T` for a pure state gives the expressions of the references. The mass is kept
throughout: no scaling limit is taken.

## Main definitions

* `tensorStructureR`, `tensorStructureS`, `tensorStructureT`, `tensorStructureU`: the structures
  `r`, `s`, `t`, `u`, linear in the tensor polarization.
* `fromB1B2B3B4`: the tensor-polarized part of the hadronic tensor with given `b₁`, `b₂`, `b₃`,
  `b₄`.
* `tensorPolarizedFamilies`: the families of tensors linear in the tensor polarization that are
  covariant, conserved and symmetric.
* `PolarizationTriad`: three orthogonal polarization vectors of a target, normalized to `-M²`.

## Main results

* `domRestrict_fromB1B2B3B4_mem_tensorPolarizedFamilies`: the four structures are covariant,
  conserved and symmetric.
* `fromB1B2B3B4_apply_of_spectator`, `fromB1B2B3B4_apply_pTransverse_of_spectator`,
  `fromB1B2B3B4_apply_pTransverse_self`: the components on the spectator directions and on `p_T`.
* `PolarizationTriad.tensorPolarization_single_same`: the tensor polarization of the pure state with
  polarization vector `eₖ` is the symmetric traceless product of `eₖ` with itself, the tensor
  `T_{μν}` above.
* `fromB1B2B3B4_zero_projection_sub_average`: the difference between the transverse component of
  the hadronic tensor at zero spin projection along the probe and its average over the spin
  projections `±1` is `b₁`, up to explicit corrections in `M²`.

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

/-- The structure `r_{μν} = T(q, q) ĝ_{μν} / (p·q)²`, for the tensor polarization
`T(v, w) = g (A v) w`. Its metric `ĝ = g - q ⊗ q / q²` is `-transverseMetric g K`. -/
def tensorStructureR (g : Bilin V) (K : DisKinematics V) : End ℝ V →ₗ[ℝ] Bilin V :=
  -(g K.p K.q ^ 2)⁻¹ • (g.flip K.q ∘ₗ LinearMap.applyₗ K.q).smulRight (transverseMetric g K)

/-- The structure `s_{μν} = 2 T(q, q) p̂_μ p̂_ν / (p·q)³`, for the tensor polarization
`T(v, w) = g (A v) w`, with `p̂` the transverse target momentum `pTransverse g K`. -/
def tensorStructureS (g : Bilin V) (K : DisKinematics V) : End ℝ V →ₗ[ℝ] Bilin V :=
  (2 / g K.p K.q ^ 3) • (g.flip K.q ∘ₗ LinearMap.applyₗ K.q).smulRight
    (linMulLin (g (pTransverse g K)) (g (pTransverse g K)))

/-- The structure `t_{μν} = (p̂_μ T̂(q)_ν + p̂_ν T̂(q)_μ) / (p·q)²`, for the tensor polarization
`T(v, w) = g (A v) w`, with `T̂(q)` the part of `T(q, ·)` orthogonal to `q`. -/
def tensorStructureT (g : Bilin V) (K : DisKinematics V) : End ℝ V →ₗ[ℝ] Bilin V where
  toFun A := (g K.p K.q ^ 2)⁻¹ •
    (linMulLin (g (pTransverse g K)) (g (A K.q) ∘ₗ g.orthogonalProjectionCompl K.q) +
      linMulLin (g (A K.q) ∘ₗ g.orthogonalProjectionCompl K.q) (g (pTransverse g K)))
  map_add' A B := by
    ext v w
    simp only [LinearMap.add_apply, LinearMap.smul_apply, linMulLin_apply, LinearMap.comp_apply,
      map_add, smul_eq_mul]
    ring
  map_smul' c A := by
    ext v w
    simp only [LinearMap.add_apply, LinearMap.smul_apply, linMulLin_apply, LinearMap.comp_apply,
      map_smul, smul_eq_mul, RingHom.id_apply]
    ring

/-- The structure `u_{μν} = 2 T̂_{μν} / (p·q)`, for the tensor polarization `T(v, w) = g (A v) w`,
with `T̂` the part of `T` orthogonal to `q` in both slots. -/
def tensorStructureU (g : Bilin V) (K : DisKinematics V) : End ℝ V →ₗ[ℝ] Bilin V where
  toFun A := (2 / g K.p K.q) • (g.compLeft A).comp (g.orthogonalProjectionCompl K.q)
    (g.orthogonalProjectionCompl K.q)
  map_add' A B := by
    ext v w
    simp [mul_add]
  map_smul' c A := by
    ext v w
    simp [mul_left_comm]

/-- Pointwise value of the structure `r`. -/
lemma tensorStructureR_apply (g : Bilin V) (K : DisKinematics V) (A : End ℝ V) (v w : V) :
    tensorStructureR g K A v w =
      -(g (A K.q) K.q / g K.p K.q ^ 2) * transverseMetric g K v w := by
  simp only [tensorStructureR, LinearMap.smul_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, LinearMap.BilinForm.flip_apply, smul_eq_mul]
  ring

/-- Pointwise value of the structure `s`. -/
lemma tensorStructureS_apply (g : Bilin V) (K : DisKinematics V) (A : End ℝ V) (v w : V) :
    tensorStructureS g K A v w =
      2 * g (A K.q) K.q / g K.p K.q ^ 3 * (g (pTransverse g K) v * g (pTransverse g K) w) := by
  simp only [tensorStructureS, LinearMap.smul_apply, LinearMap.smulRight_apply,
    LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, LinearMap.BilinForm.flip_apply,
    linMulLin_apply, smul_eq_mul]
  ring

/-- Pointwise value of the structure `t`. -/
lemma tensorStructureT_apply (g : Bilin V) (K : DisKinematics V) (A : End ℝ V) (v w : V) :
    tensorStructureT g K A v w =
      (g (pTransverse g K) v * g (A K.q) (g.orthogonalProjectionCompl K.q w) +
        g (pTransverse g K) w * g (A K.q) (g.orthogonalProjectionCompl K.q v)) /
          g K.p K.q ^ 2 := by
  simp only [tensorStructureT, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
    LinearMap.add_apply, linMulLin_apply, LinearMap.comp_apply, smul_eq_mul]
  ring

/-- Pointwise value of the structure `u`. -/
lemma tensorStructureU_apply (g : Bilin V) (K : DisKinematics V) (A : End ℝ V) (v w : V) :
    tensorStructureU g K A v w =
      2 / g K.p K.q * g (A (g.orthogonalProjectionCompl K.q v))
        (g.orthogonalProjectionCompl K.q w) := by
  simp [tensorStructureU]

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

private lemma apply_q_apply_of_comp_eq {f : V →ₗ[ℝ] V} (hf : IsKinematicStabilizer g K f)
    {A A' : End ℝ V} (h : f ∘ₗ A = A' ∘ₗ f) (w : V) : g (A' K.q) (f w) = g (A K.q) w := by
  simpa only [hf.fixes_right] using hf.isOrthogonal.apply_apply_of_comp_eq h K.q w

private lemma apply_q_q_of_comp_eq {f : V →ₗ[ℝ] V} (hf : IsKinematicStabilizer g K f)
    {A A' : End ℝ V} (h : f ∘ₗ A = A' ∘ₗ f) : g (A' K.q) K.q = g (A K.q) K.q := by
  simpa only [hf.fixes_right] using apply_q_apply_of_comp_eq hf h K.q

variable (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0)
include hSymm hQ2

/-- The structure `r` is covariant, conserved and symmetric. -/
theorem domRestrict_tensorStructureR_mem_tensorPolarizedFamilies :
    (tensorStructureR g K).domRestrict _ ∈ tensorPolarizedFamilies g K := by
  refine mem_tensorPolarizedFamilies_iff.mpr
    ⟨fun f hf A A' h v w => ?_, fun A v => ?_, fun A => ⟨fun v w => ?_⟩⟩
  · simp only [LinearMap.domRestrict_apply, tensorStructureR_apply, apply_q_q_of_comp_eq hf h,
      transverseMetric_isLorentzCovariant g K f hf v w]
  · simp only [LinearMap.domRestrict_apply, tensorStructureR_apply,
      transverseMetric_conserved_left g K hQ2, mul_zero]
  · simp only [LinearMap.domRestrict_apply, tensorStructureR_apply,
      (transverseMetric_isSymm g K hSymm).eq v w]

omit hSymm in
/-- The structure `s` is covariant, conserved and symmetric. -/
theorem domRestrict_tensorStructureS_mem_tensorPolarizedFamilies :
    (tensorStructureS g K).domRestrict _ ∈ tensorPolarizedFamilies g K := by
  refine mem_tensorPolarizedFamilies_iff.mpr
    ⟨fun f hf A A' h v w => ?_, fun A v => ?_, fun A => ⟨fun v w => ?_⟩⟩
  · simp only [LinearMap.domRestrict_apply, tensorStructureS_apply, apply_q_q_of_comp_eq hf h,
      pairing_invariant_of_fixed g K hf (stabilizer_fixes_pTransverse g K hf)]
  · simp only [LinearMap.domRestrict_apply, tensorStructureS_apply,
      pTransverse_orthogonal_q g K hQ2, zero_mul, mul_zero]
  · simp only [LinearMap.domRestrict_apply, tensorStructureS_apply,
      mul_comm (g (pTransverse g K) v)]

omit hSymm in
/-- The structure `t` is covariant, conserved and symmetric. -/
theorem domRestrict_tensorStructureT_mem_tensorPolarizedFamilies :
    (tensorStructureT g K).domRestrict _ ∈ tensorPolarizedFamilies g K := by
  refine mem_tensorPolarizedFamilies_iff.mpr
    ⟨fun f hf A A' h v w => ?_, fun A v => ?_, fun A => ⟨fun v w => ?_⟩⟩
  · simp only [LinearMap.domRestrict_apply, tensorStructureT_apply,
      ← hf.isOrthogonal.map_orthogonalProjectionCompl_of_map_eq_self hf.fixes_right,
      apply_q_apply_of_comp_eq hf h,
      pairing_invariant_of_fixed g K hf (stabilizer_fixes_pTransverse g K hf)]
  · simp only [LinearMap.domRestrict_apply, tensorStructureT_apply,
      pTransverse_orthogonal_q g K hQ2, g.orthogonalProjectionCompl_apply_self hQ2, map_zero,
      zero_mul, mul_zero, add_zero, zero_div]
  · simp only [LinearMap.domRestrict_apply, tensorStructureT_apply]
    ring

/-- The structure `u` is covariant, conserved and symmetric. -/
theorem domRestrict_tensorStructureU_mem_tensorPolarizedFamilies :
    (tensorStructureU g K).domRestrict _ ∈ tensorPolarizedFamilies g K := by
  refine mem_tensorPolarizedFamilies_iff.mpr
    ⟨fun f hf A A' h v w => ?_, fun A v => ?_, fun A => ⟨fun v w => ?_⟩⟩
  · simp only [LinearMap.domRestrict_apply, tensorStructureU_apply,
      ← hf.isOrthogonal.map_orthogonalProjectionCompl_of_map_eq_self hf.fixes_right,
      hf.isOrthogonal.apply_apply_of_comp_eq h]
  · simp only [LinearMap.domRestrict_apply, tensorStructureU_apply,
      g.orthogonalProjectionCompl_apply_self hQ2, map_zero, LinearMap.zero_apply, mul_zero]
  · have hA := (LinearMap.BilinForm.mem_tracelessSelfAdjointSubmodule_iff.mp A.property).1
    simp only [LinearMap.domRestrict_apply, tensorStructureU_apply]
    rw [hA, hSymm.eq (g.orthogonalProjectionCompl K.q v)]

omit hSymm hQ2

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
lemma fromB1B2B3B4_zero (g : Bilin V) (K : DisKinematics V) : fromB1B2B3B4 g K 0 0 0 0 = 0 := by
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
  simp only [fromB1B2B3B4_apply, tensorStructureR_apply, tensorStructureS_apply,
    tensorStructureT_apply, tensorStructureU_apply, transverseMetric_apply, hqe, hTe, hTe',
    g.orthogonalProjectionCompl_apply_of_orthogonal ((hSymm.eq e K.q).trans hqe),
    g.orthogonalProjectionCompl_apply_of_orthogonal ((hSymm.eq e' K.q).trans hqe')]
  ring

/-- A tensor polarization `A` annihilates `p`, so its value on the transverse target momentum is a
multiple of its value on the probe momentum. -/
private lemma apply_pTransverse_eq {A : End ℝ V} (h : A K.p = 0) :
    A (pTransverse g K) = -(g K.p K.q / g K.q K.q) • A K.q := by
  rw [pTransverse_eq_sub_smul, map_sub, map_smul, h, zero_sub, neg_smul]

/-- On `(p_T, e)`, for a spectator direction `e` orthogonal to `p` and `q`, only `t` and `u`
contribute to the tensor-polarized part of the hadronic tensor. Of the properties of a tensor
polarization only `A p = 0` is used. -/
lemma fromB1B2B3B4_apply_pTransverse_of_spectator (b₁ b₂ b₃ b₄ : ℝ) {A : End ℝ V}
    (h0 : A K.p = 0) (hSymm : g.IsSymm) (hpq : g K.p K.q ≠ 0) {e : V} (hqe : g K.q e = 0)
    (hTe : g (pTransverse g K) e = 0) :
    fromB1B2B3B4 g K b₁ b₂ b₃ b₄ A (pTransverse g K) e =
      ((b₂ / 6 - b₄ / 2) * (g (pTransverse g K) (pTransverse g K) / g K.p K.q ^ 2)
        - (b₂ / 6 - b₃ / 2) * (2 / g K.q K.q)) * g (A K.q) e := by
  have hν : 2 / g K.p K.q * (g K.p K.q / g K.q K.q) = 2 / g K.q K.q := by
    rw [div_mul_div_cancel₀ hpq]
  simp only [fromB1B2B3B4_apply, tensorStructureR_apply, tensorStructureS_apply,
    tensorStructureT_apply, tensorStructureU_apply, orthogonalProjectionCompl_pTransverse,
    g.orthogonalProjectionCompl_apply_of_orthogonal ((hSymm.eq e K.q).trans hqe), hTe,
    transverseMetric_apply, hqe, apply_pTransverse_eq h0, map_smul, LinearMap.smul_apply,
    smul_eq_mul, ← hν]
  ring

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
  have hq : g (A K.q) (pTransverse g K) = -(g K.p K.q / g K.q K.q) * g (A K.q) K.q := by
    rw [hsa, hSymm.eq, apply_pTransverse_eq h0, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hTT : transverseMetric g K (pTransverse g K) (pTransverse g K) =
      -g (pTransverse g K) (pTransverse g K) := by
    rcases eq_or_ne (g K.q K.q) 0 with hQ2 | hQ2
    · simp [transverseMetric_apply, hQ2]
    · exact transverseMetric_pTransverse_self g K hSymm hQ2
  simp only [fromB1B2B3B4_apply, tensorStructureR_apply, tensorStructureS_apply,
    tensorStructureT_apply, tensorStructureU_apply, orthogonalProjectionCompl_pTransverse, hTT, hq,
    apply_pTransverse_eq h0, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rcases eq_or_ne (g K.p K.q) 0 with hpq | hpq
  · simp [hpq]
  · field_simp
    ring

/-- The tensor-polarized part of the hadronic tensor is covariant, conserved and symmetric for every
choice of the structure functions. -/
theorem domRestrict_fromB1B2B3B4_mem_tensorPolarizedFamilies (hSymm : g.IsSymm)
    (hQ2 : g K.q K.q ≠ 0) (b₁ b₂ b₃ b₄ : ℝ) :
    (fromB1B2B3B4 g K b₁ b₂ b₃ b₄).domRestrict _ ∈ tensorPolarizedFamilies g K := by
  have hR := domRestrict_tensorStructureR_mem_tensorPolarizedFamilies hSymm hQ2
  have hS := domRestrict_tensorStructureS_mem_tensorPolarizedFamilies (g := g) hQ2
  have hT := domRestrict_tensorStructureT_mem_tensorPolarizedFamilies (g := g) hQ2
  have hU := domRestrict_tensorStructureU_mem_tensorPolarizedFamilies hSymm hQ2
  have h : (fromB1B2B3B4 g K b₁ b₂ b₃ b₄).domRestrict (g.tracelessSelfAdjointSubmodule K.p) =
      (-b₁) • (tensorStructureR g K).domRestrict _
        + (b₂ / 6 + b₃ / 2 + b₄ / 2) • (tensorStructureS g K).domRestrict _
        + (b₂ / 6 - b₄ / 2) • (tensorStructureT g K).domRestrict _
        + (b₂ / 6 - b₃ / 2) • (tensorStructureU g K).domRestrict _ :=
    LinearMap.ext fun A => by
      simp only [fromB1B2B3B4_def, LinearMap.domRestrict_apply, LinearMap.add_apply,
        LinearMap.smul_apply]
  rw [h]
  exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ hR) (Submodule.smul_mem _ _ hS))
    (Submodule.smul_mem _ _ hT)) (Submodule.smul_mem _ _ hU)

/-! ### The tensor polarization of a spin density matrix -/

/-- Three mutually orthogonal polarization vectors of a target of momentum `p`: the Cartesian basis
of its spin space, embedded in the space orthogonal to `p` and normalized to `-p² = -M²`. -/
@[ext]
structure PolarizationTriad (g : Bilin V) (p : V) where
  /-- The polarization vectors. -/
  e : Fin 3 → V
  /-- The polarization vectors are orthogonal to the target momentum. -/
  p_orthogonal (i : Fin 3) : g p (e i) = 0
  /-- The polarization vectors are orthogonal to each other and have norm `-p²`. -/
  pairing (i j : Fin 3) : g (e i) (e j) = if i = j then -g p p else 0

namespace PolarizationTriad

variable {p : V} (E : PolarizationTriad g p) (ρ : Matrix (Fin 3) (Fin 3) ℂ)

/-- The tensor polarization of a target in the spin state `ρ`, a density matrix in the Cartesian
basis: `-(1/3) ∑ᵢⱼ Pᵢⱼ eᵢ ⊗ eⱼ`, with `Pᵢⱼ` the components `Spin.tensorPolarization` of `ρ`. The
trace of `ρ` and its vector polarization do not enter. It is real-linear in `ρ`, so that the tensor
polarization of a mixture is the mixture of the tensor polarizations. -/
def tensorPolarization : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] End ℝ V where
  toFun ρ := -(1 / 3 : ℝ) • ∑ i, ∑ j, (Spin.tensorPolarization Spin.spinOneMatrix ρ i j).re •
    (g (E.e i)).smulRight (E.e j)
  map_add' ρ σ := by
    simp only [Spin.tensorPolarization_def, Matrix.add_mul, Matrix.trace_add, Complex.add_re,
      add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' c ρ := by
    simp only [Spin.tensorPolarization_def, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re,
      smul_assoc, ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]

/-- The tensor polarization of `ρ` as an endomorphism. -/
lemma tensorPolarization_eq_sum :
    E.tensorPolarization ρ = -(1 / 3 : ℝ) • ∑ i, ∑ j,
      (Spin.tensorPolarization Spin.spinOneMatrix ρ i j).re • (g (E.e i)).smulRight (E.e j) :=
  (rfl)

/-- The value of the tensor polarization of `ρ` on a vector. -/
lemma tensorPolarization_apply (v : V) :
    E.tensorPolarization ρ v = -(1 / 3 : ℝ) • ∑ i, ∑ j,
      ((Spin.tensorPolarization Spin.spinOneMatrix ρ i j).re * g (E.e i) v) • E.e j := by
  simp [tensorPolarization_eq_sum, LinearMap.sum_apply, smul_smul]

/-- The tensor polarization of `ρ` as a tensor: the real symmetric part `∑ᵢⱼ Re ρᵢⱼ eᵢ ⊗ eⱼ` of the
density matrix with its trace part `(tr ρ / 3) ∑ᵢ eᵢ ⊗ eᵢ` removed. -/
lemma apply_tensorPolarization_apply (v w : V) :
    g (E.tensorPolarization ρ v) w =
      (∑ i, ∑ j, (ρ i j).re * (g (E.e i) v * g (E.e j) w + g (E.e j) v * g (E.e i) w)) / 2
        - ρ.trace.re / 3 * ∑ i, g (E.e i) v * g (E.e i) w := by
  simp only [tensorPolarization_apply, Spin.tensorPolarization_spinOneMatrix, Fin.sum_univ_three,
    Matrix.trace_fin_three]
  simp
  ring

/-- The tensor polarization of the pure state with polarization vector `eₖ`, as a tensor. -/
lemma apply_tensorPolarization_single_same_apply (k : Fin 3) (v w : V) :
    g (E.tensorPolarization (Matrix.single k k 1) v) w =
      g (E.e k) v * g (E.e k) w - (∑ i, g (E.e i) v * g (E.e i) w) / 3 := by
  rw [apply_tensorPolarization_apply]
  fin_cases k <;> simp [Fin.sum_univ_three, Matrix.single_apply] <;> ring

/-- The tensor polarization of the pure state with polarization vector `eₖ`, on a vector. -/
lemma tensorPolarization_single_same_apply (k : Fin 3) (v : V) :
    E.tensorPolarization (Matrix.single k k 1) v =
      g (E.e k) v • E.e k - (1 / 3 : ℝ) • ∑ i, g (E.e i) v • E.e i := by
  simp only [tensorPolarization_apply, Spin.tensorPolarization_spinOneMatrix, Fin.sum_univ_three,
    Matrix.trace_fin_three]
  fin_cases k <;> simp <;> module

/-- Completeness of the polarization vectors in four dimensions: `∑ᵢ eᵢ ⊗ eᵢ = p ⊗ p - p²`. -/
lemma sum_apply_smul_e (hSymm : g.IsSymm) (hp : g p p ≠ 0) (hV : Module.finrank ℝ V = 4) (v : V) :
    ∑ i, g (E.e i) v • E.e i = g p v • p - g p p • v := by
  have hortho : g.iIsOrtho ![p, E.e 0, E.e 1, E.e 2] := by
    refine LinearMap.BilinForm.iIsOrtho_def.mpr fun i j hij => ?_
    fin_cases i <;> fin_cases j <;>
      simp [E.p_orthogonal, E.pairing, hSymm.eq _ p] at hij ⊢
  have h₀ (i : Fin 4) :
      g (![p, E.e 0, E.e 1, E.e 2] i) (![p, E.e 0, E.e 1, E.e 2] i) ≠ 0 := by
    fin_cases i <;> simp [E.pairing, hp]
  obtain ⟨b, hb⟩ := hortho.exists_basis_coe_eq h₀ (by rw [hV, Fintype.card_fin])
  have h := LinearMap.BilinForm.iIsOrtho.sum_div_smul_basis (b := b) (hb ▸ hortho) (hb ▸ h₀) v
  simp only [hb, Fin.sum_univ_four, Matrix.cons_val, E.pairing, ite_true] at h
  rw [Fin.sum_univ_three]
  linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (-g p p) • h

/-- **The tensor polarization of a pure state.** In four dimensions it is the symmetric traceless
product `E ⊗ E + (M² - p ⊗ p) / 3` of the polarization vector `E = eₖ` with itself. -/
theorem tensorPolarization_single_same (hSymm : g.IsSymm) (hp : g p p ≠ 0)
    (hV : Module.finrank ℝ V = 4) (k : Fin 3) :
    E.tensorPolarization (Matrix.single k k 1) = g.tracelessProduct p (E.e k) (E.e k) := by
  ext v
  rw [tensorPolarization_single_same_apply, E.sum_apply_smul_e hSymm hp hV,
    LinearMap.BilinForm.tracelessProduct_apply_apply, hV, E.pairing, ite_eq_left rfl]
  match_scalars <;> field_simp <;> ring

/-- The tensor polarization of `ρ` is self-adjoint, traceless and annihilates the target
momentum. -/
theorem tensorPolarization_mem_tracelessSelfAdjointSubmodule [FiniteDimensional ℝ V]
    (hSymm : g.IsSymm) :
    E.tensorPolarization ρ ∈ g.tracelessSelfAdjointSubmodule p := by
  refine LinearMap.BilinForm.mem_tracelessSelfAdjointSubmodule_iff.mpr ⟨fun v w => ?_, ?_, ?_⟩
  · rw [← hSymm.eq (E.tensorPolarization ρ w), apply_tensorPolarization_apply,
      apply_tensorPolarization_apply]
    simp only [Fin.sum_univ_three]
    ring
  · have h := congrArg Complex.re (Spin.sum_tensorPolarization_self Spin.spinOneMatrix ρ)
    simp only [Fin.sum_univ_three, Complex.add_re, Complex.zero_re] at h
    simp only [tensorPolarization_eq_sum, map_smul, map_add, LinearMap.trace_smulRight, E.pairing,
      Fin.sum_univ_three, smul_eq_mul, Fin.reduceEq, ite_true, ite_false]
    linear_combination (g p p / 3) * h
  · simp [tensorPolarization_apply, hSymm.eq _ p, E.p_orthogonal]

end PolarizationTriad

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
  obtain ⟨a, c, hac⟩ := Submodule.mem_span_pair.mp hq
  have hqi : g K.q (E.e i) = 0 := by
    simp [← hac, E.p_orthogonal, E.pairing, hi.symm]
  have hTi : g (pTransverse g K) (E.e i) = 0 := by
    rw [pTransverse_pairing, E.p_orthogonal, hqi, mul_zero, sub_zero]
  have hq0 : g (E.e 0) K.q = 0 := by
    rw [hSymm.eq]
    simp [← hac, E.p_orthogonal, E.pairing]
  have hq1 : g (E.e 1) K.q = 0 := by
    rw [hSymm.eq]
    simp [← hac, E.p_orthogonal, E.pairing]
  have hq2 : g (E.e 2) K.q ^ 2 = g K.p K.q ^ 2 + K.M2 g * K.Q2 g := by
    simp only [DisKinematics.M2_def, DisKinematics.Q2_def, ← hac, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, E.pairing, E.p_orthogonal,
      hSymm.eq _ K.p, ite_true]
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

end EpsilonEridani.Particles.Nuclei.SpinOne
