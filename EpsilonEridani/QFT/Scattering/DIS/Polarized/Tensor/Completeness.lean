/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Polarized.Tensor.Uniqueness
public import EpsilonEridani.QFT.Scattering.DIS.Tensors.ParityOdd

/-!
# The vector-polarized hadronic tensor has exactly two structure functions

The part of the hadronic tensor that is linear in the spin vector `s` of the target, a vector
orthogonal to the target momentum `p`, is a family `s ↦ W(s)` of alternating conserved tensors. It
is covariant under the isometries fixing `p` and the probe momentum `q`, with `s` transforming as an
axial vector. This file shows that every such family is `fromG1G2LinearMap g ε K g₁ g₂` for exactly
one pair of numbers `g₁`, `g₂`, the same for all spin vectors.

`Polarized.Tensor.Uniqueness` treats one spin vector at a time, and needs `S·q ≠ 0` there: at a
transverse spin only the sum `g₁ + g₂` can be read off. Here the family is considered as a whole, so
that longitudinal and transverse spin vectors together determine both functions. The spin of the
target enters only through its spin vector, and the result applies to the vector polarization of a
target of any spin.

Let `z` be the part of `q` orthogonal to `p`, let `p_T` be the transverse target momentum, and let
`e₁`, `e₂` be the two spectator directions. The reflections in the spectators leave two independent
components, `W(z)(e₁, e₂)` for the longitudinal and `W(e₁)(p_T, e₂)` for the transverse spin vector.

## Main definitions

* `vectorPolarizedFamilies`: the covariant, conserved and alternating families of tensors linear in
  the spin vector.
* `vectorStructureFunctionsEquiv`: `g₁` and `g₂` as linear coordinates on these families.

## Main results

* `domRestrict_fromG1G2LinearMap_mem_vectorPolarizedFamilies`: the tensor built from `g₁` and `g₂`
  is such a family.
* `existsUnique_eq_domRestrict_fromG1G2LinearMap`: every such family has unique `g₁` and `g₂`.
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

public section

/-! ### Covariant, conserved and alternating families -/

/-- The families of tensors linear in the spin vector `s` of a target, `s·p = 0`, that can occur in
its hadronic tensor: those that are covariant, meaning that an isometry `f` fixing `p` and `q`
carries the value at `s` to the value at the transformed spin vector `det f • f s`, conserved, and
alternating. Covariance includes the reflections, and so parity, under which spin is an axial
vector. Alternation expresses invariance under time reversal; conservation in the second slot
follows from it. -/
def vectorPolarizedFamilies (g : Bilin V) (K : DisKinematics V) :
    Submodule ℝ (LinearMap.ker (g K.p) →ₗ[ℝ] Bilin V) where
  carrier := {Φ | (∀ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K f →
      ∀ s s' : LinearMap.ker (g K.p), (s' : V) = LinearMap.det f • f s →
        ∀ v w, Φ s' (f v) (f w) = Φ s v w) ∧
    (∀ s v, Φ s K.q v = 0) ∧ ∀ s, (Φ s).IsAlt}
  add_mem' := by
    rintro Φ Ψ ⟨h₁, h₂, h₃⟩ ⟨h₁', h₂', h₃'⟩
    refine ⟨fun f hf s s' h v w => ?_, fun s v => ?_, fun s => (h₃ s).add (h₃' s)⟩
    · simp only [LinearMap.add_apply, h₁ f hf s s' h, h₁' f hf s s' h]
    · simp only [LinearMap.add_apply, h₂, h₂', add_zero]
  zero_mem' := ⟨by simp, by simp, fun _ => LinearMap.BilinForm.isAlt_zero⟩
  smul_mem' := by
    rintro c Φ ⟨h₁, h₂, h₃⟩
    refine ⟨fun f hf s s' h v w => ?_, fun s v => ?_, fun s => (h₃ s).smul c⟩
    · simp only [LinearMap.smul_apply, h₁ f hf s s' h]
    · simp only [LinearMap.smul_apply, h₂, smul_zero]

variable {g : Bilin V} {K : DisKinematics V}

/-- Membership in `vectorPolarizedFamilies`: covariance, conservation and alternation. -/
@[simp]
lemma mem_vectorPolarizedFamilies_iff {Φ : LinearMap.ker (g K.p) →ₗ[ℝ] Bilin V} :
    Φ ∈ vectorPolarizedFamilies g K ↔
      (∀ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K f →
        ∀ s s' : LinearMap.ker (g K.p), (s' : V) = LinearMap.det f • f s →
          ∀ v w, Φ s' (f v) (f w) = Φ s v w) ∧
      (∀ s v, Φ s K.q v = 0) ∧ ∀ s, (Φ s).IsAlt := Iff.rfl

/-- A family in `vectorPolarizedFamilies` is conserved in the second slot too, by alternation. -/
lemma apply_apply_q_eq_zero_of_mem_vectorPolarizedFamilies
    {Φ : LinearMap.ker (g K.p) →ₗ[ℝ] Bilin V} (hΦ : Φ ∈ vectorPolarizedFamilies g K)
    (s : LinearMap.ker (g K.p)) (v : V) : Φ s v K.q = 0 := by
  obtain ⟨-, hcons, halt⟩ := mem_vectorPolarizedFamilies_iff.mp hΦ
  rw [← (halt s).neg_eq, hcons, neg_zero]

/-- The tensor built from `g₁` and `g₂` is covariant, conserved and alternating, in a
four-dimensional space with a nondegenerate metric. -/
theorem domRestrict_fromG1G2LinearMap_mem_vectorPolarizedFamilies
    (hdim : Module.finrank ℝ V = 4) (hnd : g.Nondegenerate) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (g₁ g₂ : ℝ) :
    (fromG1G2LinearMap g ε K g₁ g₂).domRestrict _ ∈ vectorPolarizedFamilies g K := by
  refine mem_vectorPolarizedFamilies_iff.mpr ⟨fun f hf s s' h v w => ?_, fun s v => ?_, fun s => ?_⟩
  · simp only [LinearMap.domRestrict_apply, h, fromG1G2LinearMap_apply, LinearMap.add_apply,
      LinearMap.smul_apply, spinStructureOneLinearMap_axialCovariant hdim hnd ε K hf,
      spinStructureTwoLinearMap_axialCovariant hdim hnd ε K hf]
  · rw [LinearMap.domRestrict_apply, fromG1G2LinearMap_conserved_left]
  · exact isAlt_fromG1G2LinearMap g ε K g₁ g₂ s

end

/-! ### The two components of a covariant family -/

variable {g : Bilin V} {K : DisKinematics V}

section Components

variable (hSymm : g.IsSymm) (hP : SpectatorPlane g K)
include hSymm

private lemma apply_p_e₁ : g K.p hP.e₁ = 0 := by
  rw [hSymm.eq, apply_p_eq_zero_of_spectator g K hSymm hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁]

private lemma apply_p_e₂ : g K.p hP.e₂ = 0 := by
  rw [hSymm.eq, apply_p_eq_zero_of_spectator g K hSymm hP.q_orthogonal_e₂ hP.pT_orthogonal_e₂]

private lemma apply_p_z (hM : g K.p K.p ≠ 0) :
    g K.p (g.orthogonalProjectionCompl K.p K.q) = 0 := by
  rw [hSymm.eq, g.apply_orthogonalProjectionCompl_eq_zero hM]

/-- A vector orthogonal to `p` is a combination of the part of `q` orthogonal to `p` and the two
spectators. -/
private lemma exists_eq_of_apply_p_eq_zero (hM : g K.p K.p ≠ 0) {s : V} (hs : g K.p s = 0) :
    ∃ b c₁ c₂ : ℝ, s = b • g.orthogonalProjectionCompl K.p K.q + c₁ • hP.e₁ + c₂ • hP.e₂ := by
  obtain ⟨a, b, c₁, c₂, rfl⟩ := hP.span s
  refine ⟨b - a * (g K.p K.q / g K.q K.q), c₁, c₂, ?_⟩
  simp only [pTransverse_eq_sub_smul, map_add, map_sub, map_smul, smul_eq_mul,
    apply_p_e₁ hSymm hP, apply_p_e₂ hSymm hP] at hs
  simp only [pTransverse_eq_sub_smul, LinearMap.BilinForm.orthogonalProjectionCompl_apply,
    hSymm.eq K.q K.p]
  have ha : a = -((b - a * (g K.p K.q / g K.q K.q)) * (g K.p K.q / g K.p K.p)) := by
    rw [← mul_div_assoc, eq_neg_iff_add_eq_zero, ← mul_right_inj' hM]
    field_simp
    linear_combination hs
  match_scalars <;> first | ring1 | linear_combination ha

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
  rw [g.reflection_apply_of_orthogonal _ _ hv, g.reflection_apply_of_orthogonal _ _ hw, map_neg,
    LinearMap.neg_apply, LinearMap.neg_apply] at h
  linarith

/-- The value at a spin `u` along a spectator vanishes on `(v, u)` for `v` orthogonal to `u`: the
reflection in `u` leaves the axial vector `u` in place and reverses the argument `u`. -/
private lemma apply_apply_self_eq_zero [FiniteDimensional ℝ V] {u : LinearMap.ker (g K.p)}
    (hqu : g K.q u = 0) (hTu : g (pTransverse g K) u = 0) (hu : g u u ≠ 0) {v : V}
    (hv : g u v = 0) : Φ u v u = 0 := by
  have hf : IsKinematicStabilizer g K (g.reflection (u : V)) := g.isPairStabilizer_reflection hSymm
    _ (apply_p_eq_zero_of_spectator g K hSymm hqu hTu) (by rw [hSymm.eq, hqu])
  have h := (mem_vectorPolarizedFamilies_iff.mp hΦ).1 _ hf u u (by
    rw [g.det_reflection hu, g.reflection_apply_self _ hu, smul_neg, neg_one_smul, neg_neg]) v u
  rw [g.reflection_apply_of_orthogonal _ _ hv, g.reflection_apply_self _ hu, map_neg] at h
  linarith

/-- Exchanging the two spectators between the spin and the argument reverses the sign of the
transverse component. -/
private lemma apply_pTransverse_swap [FiniteDimensional ℝ V]
    {s₁ s₂ : LinearMap.ker (g K.p)} (h₁ : (s₁ : V) = hP.e₁) (h₂ : (s₂ : V) = hP.e₂) :
    Φ s₂ (pTransverse g K) hP.e₁ = -Φ s₁ (pTransverse g K) hP.e₂ := by
  -- The component `Φ u (p_T, u)` vanishes at `u = e₁`, `u = e₂` and `u = e₁ + c e₂`.
  have key {u : LinearMap.ker (g K.p)} (hqu : g K.q u = 0) (hTu : g (pTransverse g K) u = 0)
      (hu : g u u ≠ 0) : Φ u (pTransverse g K) u = 0 :=
    apply_apply_self_eq_zero hSymm hΦ hqu hTu hu (by rw [hSymm.eq, hTu])
  obtain ⟨c, hc, hN⟩ := hP.exists_add_smul_self_ne_zero hSymm
  have k₁ := key (u := s₁) (by rw [h₁, hP.q_orthogonal_e₁]) (by rw [h₁, hP.pT_orthogonal_e₁])
    (by rw [h₁]; exact hP.e₁_self_ne_zero)
  have k₂ := key (u := s₂) (by rw [h₂, hP.q_orthogonal_e₂]) (by rw [h₂, hP.pT_orthogonal_e₂])
    (by rw [h₂]; exact hP.e₂_self_ne_zero)
  have k₃ := key (u := s₁ + c • s₂)
    (by simpa [h₁, h₂] using hP.q_orthogonal_smul_add_smul 1 c)
    (by simpa [h₁, h₂] using hP.pT_orthogonal_smul_add_smul 1 c)
    (by simpa only [Submodule.coe_add, Submodule.coe_smul, h₁, h₂] using hN)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    Submodule.coe_add, Submodule.coe_smul, h₁, h₂] at k₁ k₂ k₃
  exact mul_left_cancel₀ hc (by linear_combination k₃ - k₁ - c ^ 2 * k₂)

/-- A covariant family is zero if its longitudinal component `W(z)(e₁, e₂)` and its transverse
component `W(e₁)(p_T, e₂)` vanish. -/
private lemma eq_zero_of_components_eq_zero (hQ2 : g K.q K.q ≠ 0) (hM : g K.p K.p ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) {sz s₁ : LinearMap.ker (g K.p)}
    (hz : (sz : V) = g.orthogonalProjectionCompl K.p K.q) (h₁ : (s₁ : V) = hP.e₁)
    (hL : Φ sz hP.e₁ hP.e₂ = 0) (hT : Φ s₁ (pTransverse g K) hP.e₂ = 0) : Φ = 0 := by
  have : FiniteDimensional ℝ V :=
    Module.finite_of_finrank_pos (by rw [hP.finrank_eq_four hQ2 hTT]; norm_num)
  obtain ⟨-, hcons, halt⟩ := mem_vectorPolarizedFamilies_iff.mp hΦ
  let s₂ : LinearMap.ker (g K.p) := ⟨hP.e₂, apply_p_e₂ hSymm hP⟩
  have h₂ : (s₂ : V) = hP.e₂ := rfl
  have h₂₁ : g hP.e₂ hP.e₁ = 0 := by rw [hSymm.eq, hP.e₁_orthogonal_e₂]
  have hT₁ : g hP.e₁ (pTransverse g K) = 0 := by rw [hSymm.eq, hP.pT_orthogonal_e₁]
  have hT₂ : g hP.e₂ (pTransverse g K) = 0 := by rw [hSymm.eq, hP.pT_orthogonal_e₂]
  have hz₁ : g hP.e₁ sz = 0 := by
    simp [hz, hSymm.eq hP.e₁, LinearMap.BilinForm.orthogonalProjectionCompl_apply,
      hP.q_orthogonal_e₁, apply_p_e₁ hSymm hP]
  have hz₂ : g hP.e₂ sz = 0 := by
    simp [hz, hSymm.eq hP.e₂, LinearMap.BilinForm.orthogonalProjectionCompl_apply,
      hP.q_orthogonal_e₂, apply_p_e₂ hSymm hP]
  -- A tensor in the family vanishes with its three components on the frame.
  have hext {s : LinearMap.ker (g K.p)} (hs₁ : Φ s (pTransverse g K) hP.e₁ = 0)
      (hs₂ : Φ s (pTransverse g K) hP.e₂ = 0) (hs₁₂ : Φ s hP.e₁ hP.e₂ = 0) : Φ s = 0 :=
    hP.eq_of_isAlt_of_apply_eq (halt s) LinearMap.BilinForm.isAlt_zero (hcons s) (by simp)
      (by simpa using hs₁) (by simpa using hs₂) (by simpa using hs₁₂)
  have key₁ {v : V} (hv : g hP.e₁ v = 0) : Φ s₁ v hP.e₁ = 0 := by
    simpa only [h₁] using apply_apply_self_eq_zero hSymm hΦ (u := s₁)
      (by rw [h₁, hP.q_orthogonal_e₁]) (by rw [h₁, hP.pT_orthogonal_e₁])
      (by rw [h₁]; exact hP.e₁_self_ne_zero) (by rwa [h₁])
  have key₂ {v : V} (hv : g hP.e₂ v = 0) : Φ s₂ v hP.e₂ = 0 :=
    apply_apply_self_eq_zero hSymm hΦ (u := s₂) hP.q_orthogonal_e₂ hP.pT_orthogonal_e₂
      hP.e₂_self_ne_zero hv
  have hΦz : Φ sz = 0 := hext
    (apply_eq_zero_of_orthogonal hSymm hΦ hP.q_orthogonal_e₂ hP.pT_orthogonal_e₂
      hP.e₂_self_ne_zero hz₂ hT₂ h₂₁)
    (apply_eq_zero_of_orthogonal hSymm hΦ hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁
      hP.e₁_self_ne_zero hz₁ hT₁ hP.e₁_orthogonal_e₂) hL
  have hΦ₁ : Φ s₁ = 0 := hext (key₁ hT₁) hT (by
    rw [← (halt s₁).neg_eq, key₁ hP.e₁_orthogonal_e₂, neg_zero])
  have hΦ₂ : Φ s₂ = 0 := hext (by rw [apply_pTransverse_swap hSymm hP hΦ h₁ h₂, hT, neg_zero])
    (key₂ hT₂) (key₂ h₂₁)
  refine LinearMap.ext fun s => ?_
  obtain ⟨b, c₁, c₂, hs⟩ := exists_eq_of_apply_p_eq_zero hSymm hP hM s.property
  have hs' : s = b • sz + c₁ • s₁ + c₂ • s₂ := Subtype.ext (by simp [hs, hz, h₁, h₂])
  rw [hs', map_add, map_add, map_smul, map_smul, map_smul, hΦz, hΦ₁, hΦ₂]
  simp

/-- Two covariant families that agree on the longitudinal component `W(z)(e₁, e₂)` and on the
transverse component `W(e₁)(p_T, e₂)` are equal. -/
private lemma eq_of_components_eq {Ψ : LinearMap.ker (g K.p) →ₗ[ℝ] Bilin V}
    (hΨ : Ψ ∈ vectorPolarizedFamilies g K) (hQ2 : g K.q K.q ≠ 0) (hM : g K.p K.p ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) {sz s₁ : LinearMap.ker (g K.p)}
    (hz : (sz : V) = g.orthogonalProjectionCompl K.p K.q) (h₁ : (s₁ : V) = hP.e₁)
    (hL : Φ sz hP.e₁ hP.e₂ = Ψ sz hP.e₁ hP.e₂)
    (hT : Φ s₁ (pTransverse g K) hP.e₂ = Ψ s₁ (pTransverse g K) hP.e₂) : Φ = Ψ := by
  have h := eq_zero_of_components_eq_zero hSymm hP
    (add_mem hΦ (Submodule.smul_mem _ (-1 : ℝ) hΨ)) hQ2 hM hTT hz h₁ (by simp [hL]) (by simp [hT])
  refine LinearMap.ext fun s => LinearMap.ext₂ fun v w => ?_
  have h' := LinearMap.congr_fun₂ (LinearMap.congr_fun h s) v w
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul] at h'
  linarith

end Components

/-! ### The components of the tensor built from `g₁` and `g₂` -/

section fromG1G2

variable (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)

/-- The first structure at a spin along the first spectator, on `(p_T, e₂)`. -/
private lemma spinStructureOneLinearMap_e₁_apply (e₁ e₂ : V) :
    spinStructureOneLinearMap ε K e₁ (pTransverse g K) e₂ = aOfAlt ε K e₁ e₂ := by
  have hperm : ![K.p, e₂, K.q, e₁] = ![e₁, e₂, K.p, K.q] ∘ c[0, 2, 3] := by
    ext1 i
    fin_cases i <;> rfl
  have hsign : Equiv.Perm.sign (c[0, 2, 3] : Equiv.Perm (Fin 4)) = 1 := by decide
  rw [pTransverse_eq_sub_smul, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    spinStructureOneLinearMap_conserved_left, smul_zero, sub_zero, spinStructureOneLinearMap_apply,
    AlternatingMap.bilinMap_apply, aOfAlt_apply, hperm, ε.map_perm, hsign, one_smul]

/-- The first structure at the spin `p`, on the two spectators. -/
private lemma spinStructureOneLinearMap_p_apply (e₁ e₂ : V) :
    spinStructureOneLinearMap ε K K.p e₁ e₂ = -aOfAlt ε K e₁ e₂ := by
  have hperm : ![e₁, e₂, K.q, K.p] = ![e₁, e₂, K.p, K.q] ∘ Equiv.swap 2 3 := by
    ext1 i
    fin_cases i <;> rfl
  rw [spinStructureOneLinearMap_apply, AlternatingMap.bilinMap_apply, aOfAlt_apply, hperm,
    ε.map_swap _ (by decide)]

/-- At a transverse spin the tensor built from `g₁` and `g₂` sees only `g₁ + g₂`. -/
private lemma fromG1G2LinearMap_e₁_apply {e₁ : V} (e₂ : V) (he : g e₁ K.q = 0) (g₁ g₂ : ℝ) :
    fromG1G2LinearMap g ε K g₁ g₂ e₁ (pTransverse g K) e₂ =
      √(K.M2 g) * aOfAlt ε K e₁ e₂ / g K.p K.q * (g₁ + g₂) := by
  rw [fromG1G2LinearMap_apply_of_apply_q_eq_zero g ε K g₁ g₂ he, LinearMap.smul_apply,
    LinearMap.smul_apply, spinStructureOneLinearMap_e₁_apply, smul_eq_mul]
  ring

/-- The tensor built from `g₁` and `g₂` at the longitudinal spin `z`, on the two spectators. -/
private lemma fromG1G2LinearMap_z_apply (e₁ e₂ : V) (hSymm : g.IsSymm) (hM : g K.p K.p ≠ 0)
    (hpq : g K.p K.q ≠ 0) (g₁ g₂ : ℝ) :
    fromG1G2LinearMap g ε K g₁ g₂ (g.orthogonalProjectionCompl K.p K.q) e₁ e₂ =
      √(K.M2 g) * aOfAlt ε K e₁ e₂ *
        (g₁ / g K.p K.p + g K.q K.q / g K.p K.q ^ 2 * g₂) := by
  simp only [fromG1G2LinearMap_apply, spinStructureTwoLinearMap_apply,
    LinearMap.BilinForm.orthogonalProjectionCompl_apply, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, spinStructureOneLinearMap_apply_q,
    spinStructureOneLinearMap_p_apply, LinearMap.zero_apply, hSymm.eq K.q K.p]
  field_simp
  ring

/-- The volume form does not vanish on the frame of a `SpectatorPlane`. -/
private lemma aOfAlt_e₁_e₂_ne_zero {ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ} (hε : ε ≠ 0) (hP : SpectatorPlane g K)
    (hQ2 : g K.q K.q ≠ 0) (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) :
    aOfAlt ε K hP.e₁ hP.e₂ ≠ 0 := by
  obtain ⟨b, hb⟩ := hP.exists_basis_coe_eq hQ2 hTT
  have hperm : ![pTransverse g K, hP.e₂, K.q, hP.e₁] =
      ![pTransverse g K, K.q, hP.e₁, hP.e₂] ∘ c[1, 3, 2] := by
    ext1 i
    fin_cases i <;> rfl
  rw [← spinStructureOneLinearMap_e₁_apply (g := g), spinStructureOneLinearMap_apply,
    AlternatingMap.bilinMap_apply, hperm, ε.map_perm, ← hb]
  exact (smul_ne_zero_iff_ne _).mpr ((ε.map_basis_ne_zero_iff b).mpr hε)

end fromG1G2

/-! ### Existence and uniqueness of `g₁` and `g₂` -/

/-- The longitudinal and transverse components `A` and `B` determine `g₁` and `g₂`, with `μ = p²`,
`κ = q²` and `ν = p·q`. -/
private lemma existsUnique_coefficients {m μ κ ν : ℝ} (hm : m ≠ 0) (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (hD : κ * μ - ν ^ 2 ≠ 0) (A B : ℝ) :
    ∃! c : ℝ × ℝ, A = m * (c.1 / μ + κ / ν ^ 2 * c.2) ∧ B = m / ν * (c.1 + c.2) := by
  obtain ⟨D, hDe⟩ : ∃ D, D = κ * μ - ν ^ 2 := ⟨_, rfl⟩
  rw [← hDe] at hD
  refine ⟨(B * ν / m - (A * μ - B * ν) * ν ^ 2 / (m * D), (A * μ - B * ν) * ν ^ 2 / (m * D)),
    ⟨?_, ?_⟩, ?_⟩
  · field_simp
    rw [hDe]
    ring
  · field_simp
    ring
  · rintro ⟨c₁, c₂⟩ ⟨rfl, rfl⟩
    have hc₂ : c₂ = (m * (c₁ / μ + κ / ν ^ 2 * c₂) * μ - m / ν * (c₁ + c₂) * ν) * ν ^ 2 /
        (m * D) := by
      field_simp
      rw [hDe]
      ring
    refine Prod.ext ?_ hc₂
    simp only [← hc₂]
    field_simp
    ring

public section

variable {ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ} (hε : ε ≠ 0) (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0)
  (hpq : g K.p K.q ≠ 0) (hM : 0 < K.M2 g) (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0)
  (hP : SpectatorPlane g K)
include hε hSymm hQ2 hpq hM hTT hP

/-- **Completeness of the vector-polarized tensor structures.** A family of tensors linear in the
spin vector of a target that is covariant, conserved and alternating is given by unique structure
functions `g₁`, `g₂`, the same for all spin vectors. -/
theorem existsUnique_eq_domRestrict_fromG1G2LinearMap
    {Φ : LinearMap.ker (g K.p) →ₗ[ℝ] Bilin V} (hΦ : Φ ∈ vectorPolarizedFamilies g K) :
    ∃! c : ℝ × ℝ, Φ = (fromG1G2LinearMap g ε K c.1 c.2).domRestrict _ := by
  have hM' : g K.p K.p ≠ 0 := by rw [← DisKinematics.M2_def]; exact hM.ne'
  have hm : √(K.M2 g) ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
  have hω := aOfAlt_e₁_e₂_ne_zero hε hP hQ2 hTT
  have hD : g K.q K.q * g K.p K.p - g K.p K.q ^ 2 ≠ 0 := by
    rw [← q_sq_mul_pTransverse_self g K hSymm hQ2]
    exact mul_ne_zero hQ2 hTT
  let sz : LinearMap.ker (g K.p) := ⟨_, apply_p_z hSymm hM'⟩
  let s₁ : LinearMap.ker (g K.p) := ⟨_, apply_p_e₁ hSymm hP⟩
  have hL (c : ℝ × ℝ) := fromG1G2LinearMap_z_apply ε hP.e₁ hP.e₂ hSymm hM' hpq c.1 c.2
  have hT (c : ℝ × ℝ) := fromG1G2LinearMap_e₁_apply ε hP.e₂
    ((hSymm.eq _ _).trans hP.q_orthogonal_e₁) c.1 c.2
  -- The two components of the family determine it, and they determine `g₁` and `g₂`.
  have hiff (c : ℝ × ℝ) : Φ = (fromG1G2LinearMap g ε K c.1 c.2).domRestrict _ ↔
      Φ sz hP.e₁ hP.e₂ = √(K.M2 g) * aOfAlt ε K hP.e₁ hP.e₂ *
          (c.1 / g K.p K.p + g K.q K.q / g K.p K.q ^ 2 * c.2) ∧
        Φ s₁ (pTransverse g K) hP.e₂ =
          √(K.M2 g) * aOfAlt ε K hP.e₁ hP.e₂ / g K.p K.q * (c.1 + c.2) := by
    refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ => ?_⟩
    · rw [h, LinearMap.domRestrict_apply, hL]
    · rw [h, LinearMap.domRestrict_apply, hT]
    · exact eq_of_components_eq hSymm hP hΦ
        (domRestrict_fromG1G2LinearMap_mem_vectorPolarizedFamilies (hP.finrank_eq_four hQ2 hTT)
          (hP.nondegenerate hSymm hQ2 hTT) ε c.1 c.2) hQ2 hM' hTT (sz := sz) (s₁ := s₁) rfl rfl
        (by rw [h₁, LinearMap.domRestrict_apply, hL]) (by rw [h₂, LinearMap.domRestrict_apply, hT])
  simp only [hiff]
  exact existsUnique_coefficients (mul_ne_zero hm hω) hM' hpq hD _ _

/-- **The structure functions as coordinates.** Sending `(g₁, g₂)` to `fromG1G2LinearMap` is a
linear equivalence onto the covariant, conserved and alternating tensors linear in the spin
vector. -/
def vectorStructureFunctionsEquiv : (ℝ × ℝ) ≃ₗ[ℝ] vectorPolarizedFamilies g K :=
  LinearEquiv.ofBijective
    { toFun c := ⟨_, domRestrict_fromG1G2LinearMap_mem_vectorPolarizedFamilies
        (hP.finrank_eq_four hQ2 hTT) (hP.nondegenerate hSymm hQ2 hTT) ε c.1 c.2⟩
      map_add' c c' := Subtype.ext <| LinearMap.ext fun s => by
        simp only [Prod.fst_add, Prod.snd_add, fromG1G2LinearMap_add, Submodule.coe_add,
          LinearMap.domRestrict_apply, LinearMap.add_apply]
      map_smul' r c := Subtype.ext <| LinearMap.ext fun s => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, fromG1G2LinearMap_smul,
          Submodule.coe_smul, RingHom.id_apply, LinearMap.domRestrict_apply,
          LinearMap.smul_apply] } <|
    (Function.bijective_iff_existsUnique _).mpr fun Φ => by
      obtain ⟨c, hc, huniq⟩ :=
        existsUnique_eq_domRestrict_fromG1G2LinearMap hε hSymm hQ2 hpq hM hTT hP Φ.property
      exact ⟨c, Subtype.ext hc.symm, fun c' hc' => huniq c' (congrArg Subtype.val hc').symm⟩

/-- The family with given `g₁` and `g₂`. -/
@[simp]
lemma coe_vectorStructureFunctionsEquiv_apply (c : ℝ × ℝ) :
    (vectorStructureFunctionsEquiv hε hSymm hQ2 hpq hM hTT hP c :
      LinearMap.ker (g K.p) →ₗ[ℝ] Bilin V) = (fromG1G2LinearMap g ε K c.1 c.2).domRestrict _ :=
  (rfl)

omit hε in
/-- **A target has two vector-polarized structure functions**: the covariant, conserved and
alternating tensors linear in the spin vector form a space of dimension two. -/
theorem finrank_vectorPolarizedFamilies :
    Module.finrank ℝ (vectorPolarizedFamilies g K) = 2 := by
  obtain ⟨b, -⟩ := hP.exists_basis_coe_eq hQ2 hTT
  rw [← (vectorStructureFunctionsEquiv b.det_ne_zero hSymm hQ2 hpq hM hTT hP).finrank_eq]
  simp

end

end EpsilonEridani.QFT.Scattering.DIS.Polarized
