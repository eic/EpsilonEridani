/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Nuclei.Light.HadronicTensor.Completeness
public import EpsilonEridani.QFT.Scattering.DIS.Polarized.Tensor.Completeness

/-!
# The hadronic tensor of a spin-one target has exactly eight structure functions

The spin state of a spin-one target of momentum `p` is described by its normalization `c`, which is
`1` for a state of unit trace, its spin vector `s`, with `s·p = 0`, and its tensor polarization `A`,
an element of TauCeti's `g.tracelessSelfAdjointSubmodule p`. The hadronic tensor is linear in the
triple `(c, s, A)`. This file assembles it from the unpolarized tensor `fromF1F2`, the
vector-polarized tensor `fromG1G2LinearMap` and the tensor-polarized tensor `fromB1B2B3B4`,

  `W(c, s, A) = c W[F₁, F₂] + W[g₁, g₂](s) + W[b₁, b₂, b₃, b₄](A)`,

and shows that this is the general form for a massive target in nondegenerate four-dimensional
kinematics: every linear family that is covariant, conserved and invariant under time reversal then
has unique structure functions `F₁`, `F₂`, `g₁`, `g₂`, `b₁`, `b₂`, `b₃`, `b₄`. At vanishing tensor
polarization the tensor is that of a target of spin one half with the same `F₁`, `F₂`, `g₁`, `g₂`.

As in `Polarized.Tensor.Basic`, tensors are real bilinear forms: the symmetric part is the real part
of the hadronic tensor, and the antisymmetric part is its imaginary part, with the factor `i`
divided out.

## Hypotheses

The results hold in nondegenerate four-dimensional kinematics: `g` is symmetric, `q² ≠ 0`,
`p·q ≠ 0`, `p_T² ≠ 0`, and there is a `SpectatorPlane`, which forces the dimension to be four. The
dimension count needs `p² ≠ 0` in addition. The existence and uniqueness of the eight structure
functions need a volume form `ε ≠ 0` and `p² > 0`, a massive target, because `g₁` and `g₂` are
normalized with the target mass `M = √(p²)`.

## Main definitions

* `hadronicTensorFamilies`: the covariant, conserved and time-reversal invariant families of tensors
  linear in `(c, s, A)`.
* `hadronicTensor`: the hadronic tensor with given structure functions.
* `hadronicStructureFunctionsEquiv`: the eight structure functions as linear coordinates on
  `hadronicTensorFamilies`.

## Main results

* `mem_hadronicTensorFamilies_iff_components`: a family is of this kind exactly when its
  unpolarized, vector-polarized and tensor-polarized parts satisfy the corresponding conditions.
* `eq_hadronicTensor_iff`: a family is `hadronicTensor` exactly when its three parts are the
  corresponding decompositions.
* `hadronicTensor_apply_one_zero_zero`, `hadronicTensor_apply_one_S_zero`: the reduction to the
  decompositions of an unpolarized target and of a polarized target of spin one half.
* `hadronicTensor_mem_hadronicTensorFamilies`: the tensor built from eight structure functions is
  such a family.
* `existsUnique_eq_hadronicTensor`: existence and uniqueness of the eight structure functions.
* `hadronicTensor_inj`: the hadronic tensor determines its eight structure functions.
* `finrank_hadronicTensorFamilies`: the families form a space of dimension eight.
* `Witness.finrank_hadronicTensorFamilies_kFour`: the hypotheses hold on explicit kinematics in
  four-dimensional Minkowski space.

## References

* P. Hoodbhoy, R. L. Jaffe and A. Manohar, *Novel effects in deep inelastic scattering from
  spin-one hadrons*, Nucl. Phys. B312 (1989) 571.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Nuclei.SpinOne

open QFT.Scattering.DIS
open Kinematics (Bilin DisKinematics)
open Tensors.Hadronic
open Polarized
open Module (End)

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-! ### Covariant, conserved and time-reversal invariant families -/

/-- The families of tensors linear in the normalization `c`, the spin vector `s` and the tensor
polarization `A` of a spin-one target that can occur as its hadronic tensor: those that are
covariant, conserved, and invariant under time reversal. Covariance means that an isometry `f`
fixing `p` and `q` carries the value at `(c, s, A)` to the value at the transformed spin state, with
`s` transforming as an axial vector and the transformed tensor polarization `A'` characterized by
`f ∘ A = A' ∘ f`; it includes the reflections, and so parity. Time reversal exchanges the two slots
and reverses the spin vector. -/
def hadronicTensorFamilies (g : Bilin V) (K : DisKinematics V) :
    Submodule ℝ
      (ℝ × LinearMap.ker (g K.p) × g.tracelessSelfAdjointSubmodule K.p →ₗ[ℝ] Bilin V) where
  carrier := {Φ | (∀ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K f →
      ∀ (c : ℝ) (s s' : LinearMap.ker (g K.p)) (A A' : g.tracelessSelfAdjointSubmodule K.p),
        (s' : V) = LinearMap.det f • f s → f ∘ₗ (A : End ℝ V) = (A' : End ℝ V) ∘ₗ f →
          ∀ v w, Φ (c, s', A') (f v) (f w) = Φ (c, s, A) v w) ∧
    (∀ x v, Φ x K.q v = 0) ∧ ∀ c s A v w, Φ (c, s, A) v w = Φ (c, -s, A) w v}
  add_mem' := by
    rintro Φ Ψ ⟨h₁, h₂, h₃⟩ ⟨h₁', h₂', h₃'⟩
    refine ⟨fun f hf c s s' A A' hs hA v w => ?_, fun x v => ?_, fun c s A v w => ?_⟩
    · simp only [LinearMap.add_apply, h₁ f hf c s s' A A' hs hA, h₁' f hf c s s' A A' hs hA]
    · simp only [LinearMap.add_apply, h₂, h₂', add_zero]
    · simp only [LinearMap.add_apply, h₃ c s, h₃' c s]
  zero_mem' := ⟨by simp, by simp, by simp⟩
  smul_mem' := by
    rintro r Φ ⟨h₁, h₂, h₃⟩
    refine ⟨fun f hf c s s' A A' hs hA v w => ?_, fun x v => ?_, fun c s A v w => ?_⟩
    · simp only [LinearMap.smul_apply, h₁ f hf c s s' A A' hs hA]
    · simp only [LinearMap.smul_apply, h₂, smul_zero]
    · simp only [LinearMap.smul_apply, h₃ c s]

variable {g : Bilin V} {K : DisKinematics V}
  {Φ : ℝ × LinearMap.ker (g K.p) × g.tracelessSelfAdjointSubmodule K.p →ₗ[ℝ] Bilin V}

/-- Membership in `hadronicTensorFamilies`: covariance, conservation and time reversal. -/
@[simp]
lemma mem_hadronicTensorFamilies_iff :
    Φ ∈ hadronicTensorFamilies g K ↔
      (∀ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K f →
        ∀ (c : ℝ) (s s' : LinearMap.ker (g K.p)) (A A' : g.tracelessSelfAdjointSubmodule K.p),
          (s' : V) = LinearMap.det f • f s → f ∘ₗ (A : End ℝ V) = (A' : End ℝ V) ∘ₗ f →
            ∀ v w, Φ (c, s', A') (f v) (f w) = Φ (c, s, A) v w) ∧
      (∀ x v, Φ x K.q v = 0) ∧ ∀ c s A v w, Φ (c, s, A) v w = Φ (c, -s, A) w v := Iff.rfl

/-- A family in `hadronicTensorFamilies` is conserved in the second slot too, by time reversal. -/
lemma apply_apply_q_eq_zero_of_mem_hadronicTensorFamilies (hΦ : Φ ∈ hadronicTensorFamilies g K)
    (x : ℝ × LinearMap.ker (g K.p) × g.tracelessSelfAdjointSubmodule K.p) (v : V) :
    Φ x v K.q = 0 := by
  obtain ⟨-, hcons, hT⟩ := mem_hadronicTensorFamilies_iff.mp hΦ
  rw [hT x.1 x.2.1 x.2.2, hcons]

/-- A linear family is the sum of its unpolarized, vector-polarized and tensor-polarized parts. -/
private lemma apply_eq_sum (Φ : ℝ × LinearMap.ker (g K.p) × g.tracelessSelfAdjointSubmodule K.p
      →ₗ[ℝ] Bilin V) (c : ℝ) (s : LinearMap.ker (g K.p)) (A : g.tracelessSelfAdjointSubmodule K.p) :
    Φ (c, s, A) = c • Φ (1, 0, 0) + Φ (0, s, 0) + Φ (0, 0, A) := by
  rw [← map_smul, ← map_add, ← map_add]
  simp

/-- The vector-polarized part of a linear family, evaluated at a spin vector. -/
private lemma comp_inr_comp_inl_apply (Φ : ℝ × LinearMap.ker (g K.p) ×
      g.tracelessSelfAdjointSubmodule K.p →ₗ[ℝ] Bilin V) (s : LinearMap.ker (g K.p)) :
    (Φ ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ LinearMap.inl ℝ _ _) s = Φ (0, s, 0) := by
  simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]

/-- The tensor-polarized part of a linear family, evaluated at a tensor polarization. -/
private lemma comp_inr_comp_inr_apply (Φ : ℝ × LinearMap.ker (g K.p) ×
      g.tracelessSelfAdjointSubmodule K.p →ₗ[ℝ] Bilin V) (A : g.tracelessSelfAdjointSubmodule K.p) :
    (Φ ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ LinearMap.inr ℝ _ _) A = Φ (0, 0, A) := by
  simp only [LinearMap.comp_apply, LinearMap.inr_apply]

/-- **The three parts of the hadronic tensor.** A family is covariant, conserved and time-reversal
invariant exactly when its unpolarized part is a covariant, conserved and symmetric tensor, its
vector-polarized part is a covariant, conserved and alternating family, and its tensor-polarized
part is a covariant, conserved and symmetric family. -/
theorem mem_hadronicTensorFamilies_iff_components :
    Φ ∈ hadronicTensorFamilies g K ↔ Assumptions g K (Φ (1, 0, 0)) ∧
      Φ ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ LinearMap.inl ℝ _ _ ∈ vectorPolarizedFamilies g K ∧
      Φ ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ LinearMap.inr ℝ _ _ ∈ tensorPolarizedFamilies g K := by
  constructor
  · intro hΦ
    obtain ⟨hcov, hcons, hT⟩ := mem_hadronicTensorFamilies_iff.mp hΦ
    have hcons' := apply_apply_q_eq_zero_of_mem_hadronicTensorFamilies hΦ
    refine ⟨⟨fun f hf v w => ?_, hcons _, hcons' _, ⟨fun v w => ?_⟩⟩, ?_, ?_⟩
    · exact hcov f hf 1 0 0 0 0 (by simp) (by simp) v w
    · simpa using hT 1 0 0 v w
    · rw [mem_vectorPolarizedFamilies_iff]
      simp only [comp_inr_comp_inl_apply]
      refine ⟨fun f hf s s' h v w => ?_, fun s v => hcons _ v, fun s v => ?_⟩
      · exact hcov f hf 0 s s' 0 0 h (by simp) v w
      · have h := hT 0 s 0 v v
        have hneg : ((0, -s, 0) : ℝ × LinearMap.ker (g K.p) × g.tracelessSelfAdjointSubmodule K.p) =
            -(0, s, 0) := by simp
        rw [hneg, map_neg, LinearMap.neg_apply, LinearMap.neg_apply] at h
        exact self_eq_neg.mp h
    · rw [mem_tensorPolarizedFamilies_iff]
      simp only [comp_inr_comp_inr_apply]
      refine ⟨fun f hf A A' h v w => ?_, fun A v => hcons _ v, fun A => ⟨fun v w => ?_⟩⟩
      · exact hcov f hf 0 0 0 A A' (by simp) h v w
      · simpa using hT 0 0 A v w
  · rintro ⟨hF, hG, hB⟩
    obtain ⟨hGcov, hGcons, hGalt⟩ := mem_vectorPolarizedFamilies_iff.mp hG
    obtain ⟨hBcov, hBcons, hBsymm⟩ := mem_tensorPolarizedFamilies_iff.mp hB
    simp only [comp_inr_comp_inl_apply] at hGcov hGcons hGalt
    simp only [comp_inr_comp_inr_apply] at hBcov hBcons hBsymm
    refine mem_hadronicTensorFamilies_iff.mpr
      ⟨fun f hf c s s' A A' hs hA v w => ?_, fun x v => ?_, fun c s A v w => ?_⟩
    · simp only [apply_eq_sum Φ c, LinearMap.add_apply, LinearMap.smul_apply,
        hF.covariant f hf v w, hGcov f hf s s' hs, hBcov f hf A A' hA]
    · obtain ⟨c, s, A⟩ := x
      simp only [apply_eq_sum Φ c, LinearMap.add_apply, LinearMap.smul_apply, hF.conserved_left,
        hGcons, hBcons, smul_zero, add_zero]
    · have hneg : ((0, -s, 0) : ℝ × LinearMap.ker (g K.p) × g.tracelessSelfAdjointSubmodule K.p) =
          -(0, s, 0) := by simp
      simp only [apply_eq_sum Φ c, LinearMap.add_apply, LinearMap.smul_apply, hneg, map_neg,
        LinearMap.neg_apply, (hGalt s).neg_eq, hF.symm.eq v w, (hBsymm A).eq v w]

/-! ### The hadronic tensor with given structure functions -/

/-- The hadronic tensor of a spin-one target with structure functions `F₁`, `F₂`, `g₁`, `g₂`, `b₁`,
`b₂`, `b₃`, `b₄`, as a linear function of the normalization, the spin vector and the tensor
polarization of the target (`hadronicTensor_apply`). The coefficient `F₂` is the dimensionless one,
which multiplies `p_T ⊗ p_T / (p·q)`, with `p_T = pTransverse g K` the transverse target momentum;
the vector-polarized part is normalized as in `fromG1G2` and the tensor-polarized part as in
Hoodbhoy, Jaffe and Manohar. The alternating form `ε` fixes the orientation. -/
def hadronicTensor (g : Bilin V) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (K : DisKinematics V)
    (F₁ F₂ g₁ g₂ b₁ b₂ b₃ b₄ : ℝ) :
    ℝ × LinearMap.ker (g K.p) × g.tracelessSelfAdjointSubmodule K.p →ₗ[ℝ] Bilin V :=
  (LinearMap.toSpanSingleton ℝ (Bilin V) (fromF1F2 g K F₁ (F₂ / g K.p K.q))).coprod
    (((fromG1G2LinearMap g ε K g₁ g₂).domRestrict _).coprod
      ((fromB1B2B3B4 g K b₁ b₂ b₃ b₄).domRestrict _))

variable (g K) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (F₁ F₂ g₁ g₂ b₁ b₂ b₃ b₄ : ℝ)

/-- The hadronic tensor as the sum of its unpolarized, vector-polarized and tensor-polarized
terms. -/
lemma hadronicTensor_apply
    (x : ℝ × LinearMap.ker (g K.p) × g.tracelessSelfAdjointSubmodule K.p) :
    hadronicTensor g ε K F₁ F₂ g₁ g₂ b₁ b₂ b₃ b₄ x =
      x.1 • fromF1F2 g K F₁ (F₂ / g K.p K.q) + fromG1G2LinearMap g ε K g₁ g₂ x.2.1
        + fromB1B2B3B4 g K b₁ b₂ b₃ b₄ x.2.2 := by
  simp only [hadronicTensor, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
    LinearMap.domRestrict_apply, add_assoc]

/-- **The terms independent of the polarization are the unpolarized decomposition**: the hadronic
tensor of an unpolarized spin-one target is that of `F₁` and `F₂`. -/
@[simp]
theorem hadronicTensor_apply_one_zero_zero :
    hadronicTensor g ε K F₁ F₂ g₁ g₂ b₁ b₂ b₃ b₄ (1, 0, 0) =
      fromF1F2 g K F₁ (F₂ / g K.p K.q) := by
  simp only [hadronicTensor_apply, one_smul, ZeroMemClass.coe_zero, map_zero, add_zero]

/-- **The terms linear in the spin vector are the polarized decomposition**: without tensor
polarization, the hadronic tensor of a spin-one target with spin vector `S` is that of a target of
spin one half with the same `F₁`, `F₂`, `g₁`, `g₂`. -/
theorem hadronicTensor_apply_one_S_zero {g : Bilin V} (hSymm : g.IsSymm)
    (K : PolarizedKinematics g) :
    hadronicTensor g ε K.toDisKinematics F₁ F₂ g₁ g₂ b₁ b₂ b₃ b₄
        (1, ⟨K.S, LinearMap.mem_ker.mpr ((hSymm.eq _ _).trans K.spin_orthogonal)⟩, 0) =
      fromF1F2 g K.toDisKinematics F₁ (F₂ / g K.p K.q) + fromG1G2 ε K g₁ g₂ := by
  simp only [hadronicTensor_apply, one_smul, ZeroMemClass.coe_zero, map_zero, add_zero,
    fromG1G2LinearMap_apply_S]

/-- The hadronic tensor vanishes when all eight structure functions do. -/
@[simp]
lemma hadronicTensor_zero : hadronicTensor g ε K 0 0 0 0 0 0 0 0 = 0 := by
  refine LinearMap.ext fun x => ?_
  simp only [hadronicTensor_apply, zero_div, fromF1F2_zero_zero, fromG1G2LinearMap_zero_zero,
    fromB1B2B3B4_zero_zero_zero_zero, LinearMap.zero_apply, smul_zero, add_zero]

/-- The hadronic tensor is additive in the structure functions. -/
lemma hadronicTensor_add (F₁' F₂' g₁' g₂' b₁' b₂' b₃' b₄' : ℝ) :
    hadronicTensor g ε K (F₁ + F₁') (F₂ + F₂') (g₁ + g₁') (g₂ + g₂') (b₁ + b₁') (b₂ + b₂')
        (b₃ + b₃') (b₄ + b₄') =
      hadronicTensor g ε K F₁ F₂ g₁ g₂ b₁ b₂ b₃ b₄
        + hadronicTensor g ε K F₁' F₂' g₁' g₂' b₁' b₂' b₃' b₄' := by
  refine LinearMap.ext fun x => ?_
  simp only [hadronicTensor_apply, LinearMap.add_apply, fromG1G2LinearMap_add, fromB1B2B3B4_add,
    fromF1F2_add, add_div]
  module

/-- The hadronic tensor scales with the structure functions. -/
lemma hadronicTensor_smul (r : ℝ) :
    hadronicTensor g ε K (r * F₁) (r * F₂) (r * g₁) (r * g₂) (r * b₁) (r * b₂) (r * b₃) (r * b₄) =
      r • hadronicTensor g ε K F₁ F₂ g₁ g₂ b₁ b₂ b₃ b₄ := by
  refine LinearMap.ext fun x => ?_
  simp only [hadronicTensor_apply, LinearMap.smul_apply, fromG1G2LinearMap_smul,
    fromB1B2B3B4_smul, fromF1F2_smul, mul_div_assoc]
  module

variable {g K ε F₁ F₂ g₁ g₂ b₁ b₂ b₃ b₄}

/-- A linear family is the hadronic tensor with given structure functions exactly when its three
parts are the corresponding decompositions. -/
theorem eq_hadronicTensor_iff : Φ = hadronicTensor g ε K F₁ F₂ g₁ g₂ b₁ b₂ b₃ b₄ ↔
    Φ (1, 0, 0) = fromF1F2 g K F₁ (F₂ / g K.p K.q) ∧
      Φ ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ LinearMap.inl ℝ _ _ =
        (fromG1G2LinearMap g ε K g₁ g₂).domRestrict _ ∧
      Φ ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ LinearMap.inr ℝ _ _ =
        (fromB1B2B3B4 g K b₁ b₂ b₃ b₄).domRestrict _ := by
  -- `hadronicTensor` is a `coprod`, so equality is equality on each factor; a linear map out of `ℝ`
  -- is determined by its value at `1`.
  rw [hadronicTensor, LinearMap.prod_ext_iff, LinearMap.coprod_inl, LinearMap.coprod_inr,
    LinearMap.prod_ext_iff, LinearMap.coprod_inl, LinearMap.coprod_inr, LinearMap.comp_assoc,
    LinearMap.comp_assoc, LinearMap.ext_ring_iff, LinearMap.toSpanSingleton_apply_one,
    LinearMap.comp_apply, LinearMap.inl_apply, Prod.mk_zero_zero]

/-- The hadronic tensor is covariant, conserved and time-reversal invariant for every choice of the
eight structure functions, in a four-dimensional space with a symmetric nondegenerate metric, for
`q² ≠ 0`. -/
theorem hadronicTensor_mem_hadronicTensorFamilies (hdim : Module.finrank ℝ V = 4)
    (hnd : g.Nondegenerate) (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0) :
    hadronicTensor g ε K F₁ F₂ g₁ g₂ b₁ b₂ b₃ b₄ ∈ hadronicTensorFamilies g K := by
  obtain ⟨hF, hG, hB⟩ := eq_hadronicTensor_iff.mp
    (rfl : hadronicTensor g ε K F₁ F₂ g₁ g₂ b₁ b₂ b₃ b₄ = _)
  rw [mem_hadronicTensorFamilies_iff_components, hF, hG, hB]
  exact ⟨assumptions_fromF1F2 g K hSymm hQ2 _ _,
    domRestrict_fromG1G2LinearMap_mem_vectorPolarizedFamilies hdim hnd ε g₁ g₂,
    domRestrict_fromB1B2B3B4_mem_tensorPolarizedFamilies hSymm hQ2 b₁ b₂ b₃ b₄⟩

section Completeness

variable (hε : ε ≠ 0) (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0) (hpq : g K.p K.q ≠ 0)
  (hM : 0 < K.M2 g) (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) (hP : SpectatorPlane g K)
include hε hSymm hQ2 hpq hM hTT hP

/-- **Completeness and uniqueness of the spin-one hadronic tensor decomposition.** A family of
tensors linear in the normalization, the spin vector and the tensor polarization of a spin-one
target that is covariant, conserved and time-reversal invariant is the hadronic tensor with unique
structure functions `F₁`, `F₂`, `g₁`, `g₂`, `b₁`, `b₂`, `b₃`, `b₄`. This holds for a massive target
in nondegenerate four-dimensional kinematics, as listed in the module docstring. -/
theorem existsUnique_eq_hadronicTensor (hΦ : Φ ∈ hadronicTensorFamilies g K) :
    ∃! x : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ × ℝ × ℝ, Φ = hadronicTensor g ε K x.1.1 x.1.2 x.2.1.1 x.2.1.2
      x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  obtain ⟨hF, hG, hB⟩ := mem_hadronicTensorFamilies_iff_components.mp hΦ
  have hM' : g K.p K.p ≠ 0 := by rw [← DisKinematics.M2_def]; exact hM.ne'
  have hLI := (uniquenessAssumptionsOfSpectator hSymm hQ2 hTT hP.q_orthogonal_e₁
    hP.pT_orthogonal_e₁ hP.e₁_self_ne_zero).linearIndependent
  have hF' := hF.eq_fromF1F2_projected_of_spectatorPlane hP hSymm hQ2 hTT
  obtain ⟨c, hc, hc'⟩ :=
    existsUnique_eq_domRestrict_fromG1G2LinearMap hε hSymm hQ2 hpq hM hTT hP hG
  obtain ⟨b, hb, hb'⟩ := existsUnique_eq_domRestrict_fromB1B2B3B4 hSymm hQ2 hpq hM' hTT hP hB
  refine ⟨((projectedF1 g hP.e₁ (Φ (1, 0, 0)),
    projectedF2Coeff g K hP.e₁ (Φ (1, 0, 0)) * g K.p K.q), c, b),
    eq_hadronicTensor_iff.mpr ⟨?_, hc, hb⟩, fun x hx => ?_⟩
  · rwa [mul_div_cancel_right₀ _ hpq]
  · obtain ⟨hxF, hxG, hxB⟩ := eq_hadronicTensor_iff.mp hx
    obtain ⟨h₁, h₂⟩ := (fromF1F2_inj g K hLI).mp (hxF.symm.trans hF')
    exact Prod.ext (Prod.ext h₁ ((div_eq_iff hpq).mp h₂)) (Prod.ext (hc' _ hxG) (hb' _ hxB))

/-- The hadronic tensor determines its eight structure functions, for a massive target in
nondegenerate four-dimensional kinematics. -/
theorem hadronicTensor_inj {F₁' F₂' g₁' g₂' b₁' b₂' b₃' b₄' : ℝ} :
    hadronicTensor g ε K F₁ F₂ g₁ g₂ b₁ b₂ b₃ b₄ =
        hadronicTensor g ε K F₁' F₂' g₁' g₂' b₁' b₂' b₃' b₄' ↔
      F₁ = F₁' ∧ F₂ = F₂' ∧ g₁ = g₁' ∧ g₂ = g₂' ∧ b₁ = b₁' ∧ b₂ = b₂' ∧ b₃ = b₃' ∧ b₄ = b₄' := by
  refine ⟨fun h => ?_, fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ => by
    rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]⟩
  have hmem := hadronicTensor_mem_hadronicTensorFamilies (ε := ε) (F₁ := F₁) (F₂ := F₂) (g₁ := g₁)
    (g₂ := g₂) (b₁ := b₁) (b₂ := b₂) (b₃ := b₃) (b₄ := b₄) (hP.finrank_eq_four hQ2 hTT)
    (hP.nondegenerate hQ2 hTT) hSymm hQ2
  have key := (existsUnique_eq_hadronicTensor hε hSymm hQ2 hpq hM hTT hP hmem).unique
    (y₁ := ((F₁, F₂), (g₁, g₂), b₁, b₂, b₃, b₄))
    (y₂ := ((F₁', F₂'), (g₁', g₂'), b₁', b₂', b₃', b₄')) rfl h
  simpa only [Prod.mk.injEq, and_assoc] using key

/-- **The structure functions as coordinates.** Sending the eight structure functions
`((F₁, F₂), (g₁, g₂), (b₁, b₂, b₃, b₄))` to `hadronicTensor` is a linear equivalence onto the
covariant, conserved and time-reversal invariant families. -/
def hadronicStructureFunctionsEquiv :
    ((ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ × ℝ × ℝ) ≃ₗ[ℝ] hadronicTensorFamilies g K :=
  LinearEquiv.ofBijective
    { toFun x := ⟨hadronicTensor g ε K x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
        x.2.2.2.2.2, hadronicTensor_mem_hadronicTensorFamilies (hP.finrank_eq_four hQ2 hTT)
          (hP.nondegenerate hQ2 hTT) hSymm hQ2⟩
      map_add' x y := Subtype.ext <| by
        simp only [Prod.fst_add, Prod.snd_add, hadronicTensor_add, Submodule.coe_add]
      map_smul' r x := Subtype.ext <| by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hadronicTensor_smul,
          Submodule.coe_smul, RingHom.id_apply] } <|
    (Function.bijective_iff_existsUnique _).mpr fun Φ => by
      obtain ⟨x, hx, huniq⟩ :=
        existsUnique_eq_hadronicTensor hε hSymm hQ2 hpq hM hTT hP Φ.property
      exact ⟨x, Subtype.ext hx.symm, fun y hy => huniq y (congrArg Subtype.val hy).symm⟩

/-- The family with given structure functions. -/
@[simp]
lemma coe_hadronicStructureFunctionsEquiv_apply (x : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ × ℝ × ℝ) :
    (hadronicStructureFunctionsEquiv hε hSymm hQ2 hpq hM hTT hP x :
      ℝ × LinearMap.ker (g K.p) × g.tracelessSelfAdjointSubmodule K.p →ₗ[ℝ] Bilin V) =
        hadronicTensor g ε K x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
          x.2.2.2.2.2 := (rfl)

end Completeness

/-! ### The dimension count -/

section Dimension

variable (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0)
  (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) (hP : SpectatorPlane g K)

/-- The sum of an unpolarized tensor, a vector-polarized family and a tensor-polarized family is
covariant, conserved and time-reversal invariant. -/
private lemma coprod_mem_hadronicTensorFamilies {F : Bilin V}
    {G : LinearMap.ker (g K.p) →ₗ[ℝ] Bilin V}
    {B : g.tracelessSelfAdjointSubmodule K.p →ₗ[ℝ] Bilin V} (hF : Assumptions g K F)
    (hG : G ∈ vectorPolarizedFamilies g K) (hB : B ∈ tensorPolarizedFamilies g K) :
    (LinearMap.toSpanSingleton ℝ (Bilin V) F).coprod (G.coprod B) ∈ hadronicTensorFamilies g K := by
  rw [mem_hadronicTensorFamilies_iff_components, ← LinearMap.comp_assoc, LinearMap.coprod_inr,
    LinearMap.coprod_inl, ← LinearMap.comp_assoc, LinearMap.coprod_inr, LinearMap.coprod_inr]
  refine ⟨?_, hG, hB⟩
  simpa only [LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, one_smul, map_zero,
    add_zero] using hF

/-- The families of `hadronicTensorFamilies` as triples of an unpolarized tensor, given by its two
coefficients, a vector-polarized family and a tensor-polarized family. -/
private def componentsEquiv :
    ((ℝ × ℝ) × vectorPolarizedFamilies g K × tensorPolarizedFamilies g K) ≃ₗ[ℝ]
      hadronicTensorFamilies g K :=
  LinearEquiv.ofBijective
    { toFun x := ⟨(LinearMap.toSpanSingleton ℝ (Bilin V) (fromF1F2 g K x.1.1 x.1.2)).coprod
          ((x.2.1 : LinearMap.ker (g K.p) →ₗ[ℝ] Bilin V).coprod x.2.2),
        coprod_mem_hadronicTensorFamilies (assumptions_fromF1F2 g K hSymm hQ2 _ _) x.2.1.property
          x.2.2.property⟩
      map_add' x y := Subtype.ext <| LinearMap.ext fun z => by
        simp only [Prod.fst_add, Prod.snd_add, fromF1F2_add, Submodule.coe_add, LinearMap.add_apply,
          LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply]
        module
      map_smul' r x := Subtype.ext <| LinearMap.ext fun z => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, fromF1F2_smul, Submodule.coe_smul,
          LinearMap.smul_apply, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
          RingHom.id_apply]
        module } <| by
    constructor
    · intro x y h
      have h' := congrArg Subtype.val h
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prod_ext_iff, LinearMap.coprod_inl,
        LinearMap.coprod_inr, LinearMap.ext_ring_iff, LinearMap.toSpanSingleton_apply_one] at h'
      obtain ⟨hF, hG, hB⟩ := h'
      have hLI := (uniquenessAssumptionsOfSpectator hSymm hQ2 hTT hP.q_orthogonal_e₁
        hP.pT_orthogonal_e₁ hP.e₁_self_ne_zero).linearIndependent
      exact Prod.ext (Prod.ext_iff.mpr ((fromF1F2_inj g K hLI).mp hF))
        (Prod.ext (Subtype.ext hG) (Subtype.ext hB))
    · rintro ⟨Φ, hΦ⟩
      obtain ⟨hF, hG, hB⟩ := mem_hadronicTensorFamilies_iff_components.mp hΦ
      refine ⟨((projectedF1 g hP.e₁ (Φ (1, 0, 0)), projectedF2Coeff g K hP.e₁ (Φ (1, 0, 0))),
        ⟨_, hG⟩, ⟨_, hB⟩), Subtype.ext <| LinearMap.ext fun ⟨c, s, A⟩ => ?_⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.coprod_apply,
        LinearMap.toSpanSingleton_apply, comp_inr_comp_inl_apply, comp_inr_comp_inr_apply,
        ← hF.eq_fromF1F2_projected_of_spectatorPlane hP hSymm hQ2 hTT]
      rw [apply_eq_sum Φ c, add_assoc]

include hSymm hQ2 hTT hP

/-- **A spin-one target has eight structure functions**: the covariant, conserved and time-reversal
invariant tensors linear in its spin state form a space of dimension eight. This needs `p² ≠ 0`
but not `p² > 0`; the other hypotheses are listed in the module docstring. -/
theorem finrank_hadronicTensorFamilies (hpq : g K.p K.q ≠ 0) (hM : g K.p K.p ≠ 0) :
    Module.finrank ℝ (hadronicTensorFamilies g K) = 8 := by
  obtain ⟨b, -⟩ := hP.exists_basis_coe_eq hQ2 hTT
  have e := ((LinearEquiv.refl ℝ (ℝ × ℝ)).prodCongr
    ((spinStructuresEquiv b.det_ne_zero hSymm hQ2 hM hTT hP).prodCongr
      (tensorStructureFunctionsEquiv hSymm hQ2 hpq hM hTT hP))).trans
        (componentsEquiv hSymm hQ2 hTT hP)
  rw [← e.finrank_eq]
  simp

end Dimension

/-! ### Witness -/

namespace Witness

open Kinematics.Witness (gFour gFour_isSymm)
open Tensors.Hadronic.Witness (kFour spectatorPlaneFour)

/-- On the four-dimensional witness kinematics a spin-one target has eight structure functions. -/
theorem finrank_hadronicTensorFamilies_kFour :
    Module.finrank ℝ (hadronicTensorFamilies gFour kFour) = 8 :=
  finrank_hadronicTensorFamilies gFour_isSymm (by simp) (by simp) spectatorPlaneFour
    (by norm_num) (by norm_num)

end Witness

end EpsilonEridani.Particles.Nuclei.SpinOne
