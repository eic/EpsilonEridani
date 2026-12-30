/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Polarized.Tensor.Uniqueness
public import EpsilonEridani.QFT.Scattering.DIS.Tensors.ParityOdd
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The vector-polarized hadronic tensor has exactly two structure functions

The part of the hadronic tensor that is linear in the spin vector `s` of the target, a vector
orthogonal to the target momentum `p`, is a family `s ↦ W(s)` of alternating conserved tensors. It
is covariant under the isometries fixing `p` and the probe momentum `q`, with `s` transforming as an
axial vector. This file shows that, for a massive target in nondegenerate four-dimensional
kinematics, every such family is `fromG1G2LinearMap g ε K g₁ g₂` for exactly one pair of numbers
`g₁`, `g₂`, the same for all spin vectors.

`Polarized.Tensor.Uniqueness` treats one spin vector at a time, and needs `S·q ≠ 0` there: at a
transverse spin only the sum `g₁ + g₂` can be read off. Here the family is considered as a whole, so
that longitudinal and transverse spin vectors together determine both functions. The spin of the
target enters only through its spin vector, and the result applies to the vector polarization of a
target of any spin.

The formalization follows that of the tensor polarization of a spin-one target in
`Particles.Nuclei.Light.HadronicTensor`: `vectorPolarizedFamilies` and the completeness, coordinate
and dimension statements are modelled on `SpinOne.tensorPolarizedFamilies`,
`SpinOne.existsUnique_eq_domRestrict_fromB1B2B3B4`, `SpinOne.tensorStructureFunctionsEquiv` and
`SpinOne.finrank_tensorPolarizedFamilies`.

Let `z` be the part of `q` orthogonal to `p`, let `p_T` be the transverse target momentum, and let
`e₁`, `e₂` be the two spectator directions. The reflections in the spectators leave two independent
components, `W(z)(e₁, e₂)` for the longitudinal and `W(e₁)(p_T, e₂)` for the transverse spin vector.

## Hypotheses

The results hold in nondegenerate four-dimensional kinematics: `V` has dimension four, `g` is
symmetric and nondegenerate, `q² ≠ 0` and `p_T² ≠ 0`. A `SpectatorPlane`, whose two norms may have
either sign, then exists (`nonempty_spectatorPlane`). The dimension count and the completeness of
the two spin structures need `p² ≠ 0` in addition. The structure functions `g₁` and `g₂` are
normalized with the target mass `M = √(p²)` and with `p·q`, so their existence and uniqueness need
`p² > 0`, a massive target, and `p·q ≠ 0`. Statements about coefficients also need a volume form
`ε ≠ 0`; the dimension count does not refer to one.

## Main definitions

* `spinStructuresEquiv`: the coefficients of the two spin structures as linear coordinates on the
  covariant, conserved and alternating families `vectorPolarizedFamilies`.
* `vectorStructureFunctionsEquiv`: `g₁` and `g₂` as linear coordinates on these families.

## Main results

* `eq_of_components_eq`: such a family is determined by its longitudinal and its transverse
  component.
* `existsUnique_eq_domRestrict_smul_add_smul`: every such family is a unique combination of the two
  spin structures.
* `existsUnique_eq_domRestrict_fromG1G2LinearMap`: every such family has unique `g₁` and `g₂`.
* `domRestrict_fromG1G2LinearMap_inj`: the family determines `g₁` and `g₂`.
* `finrank_vectorPolarizedFamilies`: these families form a space of dimension two.

## References

* M. Anselmino, A. Efremov and E. Leader, *The theory and phenomenology of polarized deep
  inelastic scattering*, Phys. Rept. **261** (1995) 1; arXiv:hep-ph/9501369, §§2–3.
-/

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Polarized

open Kinematics (Bilin DisKinematics)
open Tensors.Hadronic

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-! ### The two components of a covariant family -/

variable {g : Bilin V} {K : DisKinematics V}

section Components

variable (hSymm : g.IsSymm) (hP : SpectatorPlane g K)
include hSymm

variable {Φ : LinearMap.ker (g K.p) →ₗ[ℝ] Bilin V} (hΦ : Φ ∈ vectorPolarizedFamilies g K)
include hΦ

/-- The value at the spin `s` on vectors orthogonal to a spectator `u`, with `s` orthogonal to `u`
too, vanishes: the reflection in `u` reverses the axial vector `s` only. -/
private lemma apply_eq_zero_of_orthogonal {u : V} (hqu : g K.q u = 0)
    (hTu : g (pTransverse g K) u = 0) (hu : g u u ≠ 0) {s : LinearMap.ker (g K.p)} {v w : V}
    [FiniteDimensional ℝ V] (hs : g u s = 0) (hv : g u v = 0) (hw : g u w = 0) : Φ s v w = 0 := by
  have hf : IsKinematicStabilizer g K (g.reflection u) := g.isPairStabilizer_reflection hSymm u
    (apply_p_eq_zero_of_spectator g K hSymm hqu hTu) (by rw [hSymm.eq, hqu])
  have h := (mem_vectorPolarizedFamilies_iff.mp hΦ).1 _ hf s (-s) (by
    rw [g.det_reflection hu, g.reflection_apply_of_orthogonal _ _ hs, Submodule.coe_neg,
      neg_one_smul]) v w
  rw [map_neg, LinearMap.neg_apply, LinearMap.neg_apply] at h
  exact g.apply_eq_zero_of_neg_apply_reflection_eq two_ne_zero h hv hw

/-- The value at a spin `u` along a spectator vanishes on `(v, u)` for `v` orthogonal to `u`: the
reflection in `u` leaves the axial vector `u` in place and reverses the argument `u`. -/
private lemma apply_apply_self_eq_zero [FiniteDimensional ℝ V] {u : LinearMap.ker (g K.p)}
    (hqu : g K.q u = 0) (hTu : g (pTransverse g K) u = 0) (hu : g u u ≠ 0) {v : V}
    (hv : g u v = 0) : Φ u v u = 0 := by
  have hf : IsKinematicStabilizer g K (g.reflection (u : V)) := g.isPairStabilizer_reflection hSymm
    _ (apply_p_eq_zero_of_spectator g K hSymm hqu hTu) (by rw [hSymm.eq, hqu])
  have h := (mem_vectorPolarizedFamilies_iff.mp hΦ).1 _ hf u u (by
    rw [g.det_reflection hu, g.reflection_apply_self _ hu, smul_neg, neg_one_smul, neg_neg]) v u
  exact Bilin.apply_eq_zero_of_apply_eq_self_of_apply_eq_neg h
    (g.reflection_apply_of_orthogonal _ _ hv) (g.reflection_apply_self _ hu)

/-- At a spin along the first spectator the family vanishes on `(v, e₁)` for `v` orthogonal to
`e₁`. -/
private lemma apply_e₁_apply_e₁_eq_zero [FiniteDimensional ℝ V] {v : V} (hv : g hP.e₁ v = 0) :
    Φ ⟨hP.e₁, hP.p_orthogonal_e₁⟩ v hP.e₁ = 0 :=
  apply_apply_self_eq_zero hSymm hΦ (u := ⟨hP.e₁, hP.p_orthogonal_e₁⟩) hP.q_orthogonal_e₁
    hP.pT_orthogonal_e₁ hP.e₁_self_ne_zero hv

/-- At a spin along the second spectator the family vanishes on `(v, e₂)` for `v` orthogonal to
`e₂`. -/
private lemma apply_e₂_apply_e₂_eq_zero [FiniteDimensional ℝ V] {v : V} (hv : g hP.e₂ v = 0) :
    Φ ⟨hP.e₂, hP.p_orthogonal_e₂⟩ v hP.e₂ = 0 :=
  apply_apply_self_eq_zero hSymm hΦ (u := ⟨hP.e₂, hP.p_orthogonal_e₂⟩) hP.q_orthogonal_e₂
    hP.pT_orthogonal_e₂ hP.e₂_self_ne_zero hv

/-- Exchanging the two spectators between the spin and the argument reverses the sign of the
transverse component. -/
private lemma apply_pTransverse_swap [FiniteDimensional ℝ V] :
    Φ ⟨hP.e₂, hP.p_orthogonal_e₂⟩ (pTransverse g K) hP.e₁ =
      -Φ ⟨hP.e₁, hP.p_orthogonal_e₁⟩ (pTransverse g K) hP.e₂ := by
  -- The component `Φ u (p_T, u)` vanishes at `u = e₁`, `u = e₂` and `u = e₁ + c e₂`.
  obtain ⟨c, hc, hN⟩ := hP.exists_add_smul_self_ne_zero
  have hTc : g (pTransverse g K) (hP.e₁ + c • hP.e₂) = 0 := by
    simpa using hP.pT_orthogonal_smul_add_smul 1 c
  have k₁ := apply_e₁_apply_e₁_eq_zero hSymm hP hΦ ((hSymm.eq _ _).trans hP.pT_orthogonal_e₁)
  have k₂ := apply_e₂_apply_e₂_eq_zero hSymm hP hΦ ((hSymm.eq _ _).trans hP.pT_orthogonal_e₂)
  have k₃ := apply_apply_self_eq_zero hSymm hΦ
    (u := ⟨hP.e₁, hP.p_orthogonal_e₁⟩ + c • ⟨hP.e₂, hP.p_orthogonal_e₂⟩)
    (by simpa using hP.q_orthogonal_smul_add_smul 1 c) hTc hN ((hSymm.eq _ _).trans hTc)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    Submodule.coe_add, Submodule.coe_smul] at k₃
  exact mul_left_cancel₀ hc (by linear_combination k₃ - k₁ - c ^ 2 * k₂)

/-- A covariant family is zero if its longitudinal component `W(z)(e₁, e₂)` and its transverse
component `W(e₁)(p_T, e₂)` vanish. -/
private lemma eq_zero_of_components_eq_zero (hQ2 : g K.q K.q ≠ 0) (hM : g K.p K.p ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) {z : LinearMap.ker (g K.p)}
    (hz : (z : V) = g.orthogonalProjectionCompl K.p K.q) (hL : Φ z hP.e₁ hP.e₂ = 0)
    (hT : Φ ⟨hP.e₁, hP.p_orthogonal_e₁⟩ (pTransverse g K) hP.e₂ = 0) : Φ = 0 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ (hP.finrank_eq_four hQ2 hTT)
  obtain ⟨-, hcons, halt⟩ := mem_vectorPolarizedFamilies_iff.mp hΦ
  have h₂₁ : g hP.e₂ hP.e₁ = 0 := by rw [hSymm.eq, hP.e₁_orthogonal_e₂]
  have hT₁ : g hP.e₁ (pTransverse g K) = 0 := by rw [hSymm.eq, hP.pT_orthogonal_e₁]
  have hT₂ : g hP.e₂ (pTransverse g K) = 0 := by rw [hSymm.eq, hP.pT_orthogonal_e₂]
  have hz₁ : g hP.e₁ z = 0 := by rw [hz, hSymm.eq, hP.orthogonalProjectionCompl_orthogonal_e₁]
  have hz₂ : g hP.e₂ z = 0 := by rw [hz, hSymm.eq, hP.orthogonalProjectionCompl_orthogonal_e₂]
  -- A tensor in the family vanishes with its three components on the frame.
  have hext {s : LinearMap.ker (g K.p)} (hs₁ : Φ s (pTransverse g K) hP.e₁ = 0)
      (hs₂ : Φ s (pTransverse g K) hP.e₂ = 0) (hs₁₂ : Φ s hP.e₁ hP.e₂ = 0) : Φ s = 0 :=
    hP.eq_of_isAlt_of_apply_eq (halt s) LinearMap.BilinForm.isAlt_zero (hcons s) (by simp)
      (by simpa using hs₁) (by simpa using hs₂) (by simpa using hs₁₂)
  have hΦz : Φ z = 0 := hext
    (apply_eq_zero_of_orthogonal hSymm hΦ hP.q_orthogonal_e₂ hP.pT_orthogonal_e₂
      hP.e₂_self_ne_zero hz₂ hT₂ h₂₁)
    (apply_eq_zero_of_orthogonal hSymm hΦ hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁
      hP.e₁_self_ne_zero hz₁ hT₁ hP.e₁_orthogonal_e₂) hL
  have hΦ₁ : Φ ⟨hP.e₁, hP.p_orthogonal_e₁⟩ = 0 :=
    hext (apply_e₁_apply_e₁_eq_zero hSymm hP hΦ hT₁) hT (by
      rw [← (halt _).neg_eq, apply_e₁_apply_e₁_eq_zero hSymm hP hΦ hP.e₁_orthogonal_e₂, neg_zero])
  have hΦ₂ : Φ ⟨hP.e₂, hP.p_orthogonal_e₂⟩ = 0 :=
    hext (by rw [apply_pTransverse_swap hSymm hP hΦ, hT, neg_zero])
      (apply_e₂_apply_e₂_eq_zero hSymm hP hΦ hT₂) (apply_e₂_apply_e₂_eq_zero hSymm hP hΦ h₂₁)
  refine LinearMap.ext fun s => ?_
  obtain ⟨b, c₁, c₂, hs⟩ := hP.exists_eq_of_apply_p_eq_zero hSymm hM s.property
  have hs' : s = b • z + c₁ • ⟨hP.e₁, hP.p_orthogonal_e₁⟩ + c₂ • ⟨hP.e₂, hP.p_orthogonal_e₂⟩ :=
    Subtype.ext (by simp [hs, hz])
  rw [hs', map_add, map_add, map_smul, map_smul, map_smul, hΦz, hΦ₁, hΦ₂]
  simp

/-- **A vector-polarized family has two components.** Two covariant, conserved and alternating
families that agree on the longitudinal component `W(z)(e₁, e₂)`, with `z` the part of `q`
orthogonal to `p`, and on the transverse component `W(e₁)(p_T, e₂)` are equal. -/
public theorem eq_of_components_eq {Ψ : LinearMap.ker (g K.p) →ₗ[ℝ] Bilin V}
    (hΨ : Ψ ∈ vectorPolarizedFamilies g K) (hQ2 : g K.q K.q ≠ 0) (hM : g K.p K.p ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) {z : LinearMap.ker (g K.p)}
    (hz : (z : V) = g.orthogonalProjectionCompl K.p K.q)
    (hL : Φ z hP.e₁ hP.e₂ = Ψ z hP.e₁ hP.e₂)
    (hT : Φ ⟨hP.e₁, hP.p_orthogonal_e₁⟩ (pTransverse g K) hP.e₂ =
      Ψ ⟨hP.e₁, hP.p_orthogonal_e₁⟩ (pTransverse g K) hP.e₂) : Φ = Ψ := by
  have h := eq_zero_of_components_eq_zero hSymm hP
    (add_mem hΦ (Submodule.smul_mem _ (-1 : ℝ) hΨ)) hQ2 hM hTT hz (by simp [hL]) (by simp [hT])
  refine LinearMap.ext fun s => LinearMap.ext₂ fun v w => ?_
  have h' := LinearMap.congr_fun₂ (LinearMap.congr_fun h s) v w
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul] at h'
  linarith

end Components

/-! ### Existence and uniqueness of the coefficients -/

/-- The longitudinal and transverse components `A` and `B` determine the two coefficients, with
`μ = p²`, `κ = q²` and `ν = p·q`. -/
private lemma existsUnique_coefficients {ω μ κ ν : ℝ} (hω : ω ≠ 0) (hμ : μ ≠ 0)
    (hD : κ * μ - ν ^ 2 ≠ 0) (A B : ℝ) :
    ∃! a : ℝ × ℝ, A = ω * (ν / μ * a.1 + κ * a.2) ∧ B = ω * (a.1 + ν * a.2) := by
  have hdet : IsUnit (!![ν / μ, κ; 1, ν]).det := by
    rw [Matrix.det_fin_two_of, isUnit_iff_ne_zero]
    intro h
    field_simp at h
    exact hD (by linear_combination -h)
  have h (a : ℝ × ℝ) : Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin 2)) _ hdet ![a.1, a.2] =
      ![ν / μ * a.1 + κ * a.2, a.1 + ν * a.2] := by
    ext i
    fin_cases i <;> simp [Matrix.toLinearEquiv_apply, Matrix.toLin_eq_toLin', Matrix.mulVec,
      dotProduct, Fin.sum_univ_two]
  refine ((finTwoArrowEquiv ℝ).symm.existsUnique_congr fun {a} => ?_).mpr
    ((Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin 2)) _ hdet).bijective.existsUnique
      ![A / ω, B / ω])
  rw [finTwoArrowEquiv_symm_apply, h]
  simp [eq_div_iff hω, mul_comm ω, eq_comm (a := A), eq_comm (a := B)]

public section

variable {ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ}

section Unnormalized

variable (hdim : Module.finrank ℝ V = 4) (hnd : g.Nondegenerate) (hε : ε ≠ 0) (hSymm : g.IsSymm)
  (hQ2 : g K.q K.q ≠ 0) (hM : g K.p K.p ≠ 0)
  (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0)
include hdim hnd hε hSymm hQ2 hM hTT

/-- **Completeness of the two spin structures.** A family of tensors linear in the spin vector that
is covariant, conserved and alternating is a unique combination of the two spin structures. Without
the normalization of `g₁` and `g₂` this needs `p² ≠ 0` only, and no condition on `p·q`; the other
hypotheses are listed in the module docstring. -/
theorem existsUnique_eq_domRestrict_smul_add_smul
    {Φ : LinearMap.ker (g K.p) →ₗ[ℝ] Bilin V} (hΦ : Φ ∈ vectorPolarizedFamilies g K) :
    ∃! a : ℝ × ℝ, Φ = (a.1 • spinStructureOneLinearMap ε K
      + a.2 • spinStructureTwoLinearMap g ε K).domRestrict _ := by
  obtain ⟨hP⟩ := nonempty_spectatorPlane hdim hnd hSymm hQ2 hTT
  have hω : ε ![hP.e₁, hP.e₂, K.p, K.q] ≠ 0 := by
    rw [← aOfAlt_apply]
    exact aOfAlt_apply_e₁_e₂_ne_zero hε hP
  have hD : g K.q K.q * g K.p K.p - g K.p K.q ^ 2 ≠ 0 := by
    rw [← q_sq_mul_pTransverse_self g K hSymm hQ2]
    exact mul_ne_zero hQ2 hTT
  let z : LinearMap.ker (g K.p) :=
    ⟨_, (hSymm.eq _ _).trans (g.apply_orthogonalProjectionCompl_eq_zero hM K.q)⟩
  have hL (a : ℝ × ℝ) := smul_add_smul_spinStructures_apply_orthogonalProjectionCompl hSymm ε K
    hP.e₁ hP.e₂ a.1 a.2
  have hT (a : ℝ × ℝ) := smul_add_smul_spinStructures_apply_pTransverse ε K
    ((hSymm.eq _ _).trans hP.q_orthogonal_e₁) hP.e₂ a.1 a.2
  -- The two components of the family determine it, and they determine the two coefficients.
  refine (existsUnique_congr fun a => ⟨fun h => ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ => ?_⟩).mpr
    (existsUnique_coefficients hω hM hD (Φ z hP.e₁ hP.e₂)
      (Φ ⟨hP.e₁, hP.p_orthogonal_e₁⟩ (pTransverse g K) hP.e₂))
  · rw [h, LinearMap.domRestrict_apply, hL]
  · rw [h, LinearMap.domRestrict_apply, hT]
  · exact eq_of_components_eq hSymm hP hΦ
      (domRestrict_smul_add_smul_mem_vectorPolarizedFamilies hdim hnd ε K a.1 a.2) hQ2 hM hTT
      (z := z) rfl (by rw [h₁, LinearMap.domRestrict_apply, hL])
      (by rw [h₂, LinearMap.domRestrict_apply, hT])

/-- **The coefficients of the two spin structures as coordinates.** Sending `(a₁, a₂)` to the
combination of the two spin structures is a linear equivalence onto the covariant, conserved and
alternating tensors linear in the spin vector. -/
def spinStructuresEquiv : (ℝ × ℝ) ≃ₗ[ℝ] vectorPolarizedFamilies g K :=
  LinearEquiv.ofBijective
    { toFun a := ⟨_, domRestrict_smul_add_smul_mem_vectorPolarizedFamilies hdim hnd ε K a.1 a.2⟩
      map_add' a a' := Subtype.ext <| LinearMap.ext fun s => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, LinearMap.domRestrict_apply,
          LinearMap.add_apply, LinearMap.smul_apply]
        module
      map_smul' r a := Subtype.ext <| LinearMap.ext fun s => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Submodule.coe_smul,
          RingHom.id_apply, LinearMap.domRestrict_apply, LinearMap.add_apply, LinearMap.smul_apply]
        module } <|
    (Function.bijective_iff_existsUnique _).mpr fun Φ => by
      obtain ⟨a, ha, huniq⟩ :=
        existsUnique_eq_domRestrict_smul_add_smul hdim hnd hε hSymm hQ2 hM hTT Φ.property
      exact ⟨a, Subtype.ext ha.symm, fun a' ha' => huniq a' (congrArg Subtype.val ha').symm⟩

/-- The family with given coefficients of the two spin structures. -/
@[simp]
lemma coe_spinStructuresEquiv_apply (a : ℝ × ℝ) :
    (spinStructuresEquiv hdim hnd hε hSymm hQ2 hM hTT a : LinearMap.ker (g K.p) →ₗ[ℝ] Bilin V) =
      (a.1 • spinStructureOneLinearMap ε K + a.2 • spinStructureTwoLinearMap g ε K).domRestrict _ :=
  (rfl)

omit hε in
/-- **The vector-polarized families form a space of dimension two.** Besides nondegenerate
kinematics this needs `p² ≠ 0`, and no condition on `p·q`. For a massive target with `p·q ≠ 0` the
structure functions `g₁` and `g₂` are coordinates on this space
(`vectorStructureFunctionsEquiv`). -/
theorem finrank_vectorPolarizedFamilies :
    Module.finrank ℝ (vectorPolarizedFamilies g K) = 2 := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hdim
  rw [← (spinStructuresEquiv hdim hnd (Module.finBasisOfFinrankEq ℝ V hdim).det_ne_zero hSymm hQ2
    hM hTT).finrank_eq]
  simp

end Unnormalized

variable (hdim : Module.finrank ℝ V = 4) (hnd : g.Nondegenerate) (hε : ε ≠ 0) (hSymm : g.IsSymm)
  (hQ2 : g K.q K.q ≠ 0) (hpq : g K.p K.q ≠ 0) (hM : 0 < K.M2 g)
  (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0)

/-- **The structure functions as coordinates.** Sending `(g₁, g₂)` to `fromG1G2LinearMap` is a
linear equivalence onto the covariant, conserved and alternating tensors linear in the spin
vector. -/
def vectorStructureFunctionsEquiv : (ℝ × ℝ) ≃ₗ[ℝ] vectorPolarizedFamilies g K :=
  have hm : √(K.M2 g) ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
  ((LinearEquiv.smulOfNeZero ℝ ℝ (√(K.M2 g) / g K.p K.q) (div_ne_zero hm hpq)).prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ (√(K.M2 g) / g K.p K.q ^ 2)
      (div_ne_zero hm (pow_ne_zero 2 hpq)))).trans
    (spinStructuresEquiv hdim hnd hε hSymm hQ2
      (by rw [← DisKinematics.M2_def]; exact hM.ne') hTT)

/-- The family with given `g₁` and `g₂`. -/
@[simp]
lemma coe_vectorStructureFunctionsEquiv_apply (c : ℝ × ℝ) :
    (vectorStructureFunctionsEquiv hdim hnd hε hSymm hQ2 hpq hM hTT c :
      LinearMap.ker (g K.p) →ₗ[ℝ] Bilin V) = (fromG1G2LinearMap g ε K c.1 c.2).domRestrict _ := by
  rw [vectorStructureFunctionsEquiv, LinearEquiv.trans_apply, coe_spinStructuresEquiv_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.smulOfNeZero_apply, LinearEquiv.smulOfNeZero_apply,
    smul_eq_mul, smul_eq_mul, fromG1G2LinearMap_def]

include hdim hnd hε hSymm hQ2 hpq hM hTT

/-- **Completeness of the vector-polarized tensor structures.** A family of tensors linear in the
spin vector of a target that is covariant, conserved and alternating is given by unique structure
functions `g₁`, `g₂`, the same for all spin vectors. This holds for a massive target in
nondegenerate four-dimensional kinematics, as listed in the module docstring. -/
theorem existsUnique_eq_domRestrict_fromG1G2LinearMap
    {Φ : LinearMap.ker (g K.p) →ₗ[ℝ] Bilin V} (hΦ : Φ ∈ vectorPolarizedFamilies g K) :
    ∃! c : ℝ × ℝ, Φ = (fromG1G2LinearMap g ε K c.1 c.2).domRestrict _ := by
  simpa only [Subtype.ext_iff, coe_vectorStructureFunctionsEquiv_apply, eq_comm] using
    (vectorStructureFunctionsEquiv hdim hnd hε hSymm hQ2 hpq hM hTT).bijective.existsUnique ⟨Φ, hΦ⟩

/-- The vector-polarized family determines its structure functions `g₁` and `g₂`, for a massive
target in nondegenerate four-dimensional kinematics. -/
theorem domRestrict_fromG1G2LinearMap_inj {g₁ g₂ g₁' g₂' : ℝ} :
    (fromG1G2LinearMap g ε K g₁ g₂).domRestrict (LinearMap.ker (g K.p)) =
      (fromG1G2LinearMap g ε K g₁' g₂').domRestrict _ ↔ g₁ = g₁' ∧ g₂ = g₂' := by
  rw [← Prod.mk_inj,
    ← (vectorStructureFunctionsEquiv hdim hnd hε hSymm hQ2 hpq hM hTT).injective.eq_iff,
    Subtype.ext_iff, coe_vectorStructureFunctionsEquiv_apply,
    coe_vectorStructureFunctionsEquiv_apply]

end

end EpsilonEridani.QFT.Scattering.DIS.Polarized
