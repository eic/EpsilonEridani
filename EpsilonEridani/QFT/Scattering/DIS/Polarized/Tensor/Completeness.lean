/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Polarized.Tensor.Uniqueness
public import EpsilonEridani.QFT.Scattering.DIS.Tensors.LeviCivita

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

Let `z` be the part of `q` orthogonal to `p`, let `p_T` be the transverse target momentum, and let
`e₁`, `e₂` be the two spectator directions. The reflections in the spectators leave two independent
components, `W(z)(e₁, e₂)` for the longitudinal and `W(e₁)(p_T, e₂)` for the transverse spin vector.

## Hypotheses

The results hold in nondegenerate four-dimensional kinematics: `g` is symmetric, `q² ≠ 0`,
`p_T² ≠ 0`, and there is a `SpectatorPlane`, which forces the dimension to be four. The norms of the
two spectators may have either sign. The dimension count and the completeness of the two spin
structures need `p² ≠ 0` in addition. The structure functions `g₁` and `g₂` are normalized with the
target mass `M = √(p²)` and with `p·q`, so their existence and uniqueness need `p² > 0`, a massive
target, and `p·q ≠ 0`. Statements about coefficients also need a volume form `ε ≠ 0`; the dimension
count does not refer to one.

## Main definitions

* `vectorPolarizedFamilies`: the covariant, conserved and alternating families of tensors linear in
  the spin vector.
* `spinStructuresEquiv`: the coefficients of the two spin structures as linear coordinates on these
  families.
* `vectorStructureFunctionsEquiv`: `g₁` and `g₂` as linear coordinates on these families.

## Main results

* `existsUnique_eq_domRestrict_smul_add_smul`: every such family is a unique combination of the two
  spin structures.
* `domRestrict_fromG1G2LinearMap_mem_vectorPolarizedFamilies`: the tensor built from `g₁` and `g₂`
  is such a family.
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

/-- Every combination of the two spin structures is covariant, conserved and alternating, in a
four-dimensional space with a nondegenerate metric. -/
theorem domRestrict_smul_add_smul_mem_vectorPolarizedFamilies
    (hdim : Module.finrank ℝ V = 4) (hnd : g.Nondegenerate) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (a₁ a₂ : ℝ) :
    (a₁ • spinStructureOneLinearMap ε K + a₂ • spinStructureTwoLinearMap g ε K).domRestrict _ ∈
      vectorPolarizedFamilies g K := by
  refine mem_vectorPolarizedFamilies_iff.mpr ⟨fun f hf s s' h v w => ?_, fun s v => ?_, fun s => ?_⟩
  · simp only [LinearMap.domRestrict_apply, h, LinearMap.add_apply, LinearMap.smul_apply,
      spinStructureOneLinearMap_axialCovariant hdim hnd ε K hf,
      spinStructureTwoLinearMap_axialCovariant hdim hnd ε K hf]
  · simp only [LinearMap.domRestrict_apply, LinearMap.add_apply, LinearMap.smul_apply,
      spinStructureOneLinearMap_conserved_left, spinStructureTwoLinearMap_conserved_left,
      smul_zero, add_zero]
  · exact ((isAlt_spinStructureOneLinearMap ε K s).smul a₁).add
      ((isAlt_spinStructureTwoLinearMap g ε K s).smul a₂)

/-- The tensor built from `g₁` and `g₂` is covariant, conserved and alternating, in a
four-dimensional space with a nondegenerate metric. -/
theorem domRestrict_fromG1G2LinearMap_mem_vectorPolarizedFamilies
    (hdim : Module.finrank ℝ V = 4) (hnd : g.Nondegenerate) (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ) (g₁ g₂ : ℝ) :
    (fromG1G2LinearMap g ε K g₁ g₂).domRestrict _ ∈ vectorPolarizedFamilies g K := by
  rw [fromG1G2LinearMap_def]
  exact domRestrict_smul_add_smul_mem_vectorPolarizedFamilies hdim hnd ε _ _

end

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
  let s₂ : LinearMap.ker (g K.p) := ⟨hP.e₂, hP.p_orthogonal_e₂ hSymm⟩
  have h₂ : (s₂ : V) = hP.e₂ := rfl
  have h₂₁ : g hP.e₂ hP.e₁ = 0 := by rw [hSymm.eq, hP.e₁_orthogonal_e₂]
  have hT₁ : g hP.e₁ (pTransverse g K) = 0 := by rw [hSymm.eq, hP.pT_orthogonal_e₁]
  have hT₂ : g hP.e₂ (pTransverse g K) = 0 := by rw [hSymm.eq, hP.pT_orthogonal_e₂]
  have hz₁ : g hP.e₁ sz = 0 := by
    rw [hz, hSymm.eq, hP.orthogonalProjectionCompl_orthogonal_e₁ hSymm]
  have hz₂ : g hP.e₂ sz = 0 := by
    rw [hz, hSymm.eq, hP.orthogonalProjectionCompl_orthogonal_e₂ hSymm]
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
  obtain ⟨b, c₁, c₂, hs⟩ := hP.exists_eq_of_apply_p_eq_zero hSymm hM s.property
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

/-! ### The components of the two spin structures -/

section SpinStructures

variable (ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ)

/-- At the spin `p` the first structure is the parity-odd structure, up to sign. -/
@[simp]
public lemma spinStructureOneLinearMap_apply_p :
    spinStructureOneLinearMap ε K K.p = -aOfAlt ε K := by
  have hswap : ![K.q, K.p] = ![K.p, K.q] ∘ Equiv.swap 0 1 := by
    ext1 i
    fin_cases i <;> rfl
  refine LinearMap.ext₂ fun v w => ?_
  rw [spinStructureOneLinearMap_apply, hswap, ε.bilinMap_comp_swap _ (by decide),
    LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply,
    AlternatingMap.bilinMap_apply, aOfAlt_apply]

/-- The first structure at a spin along the first spectator, on `(p_T, e₂)`. -/
private lemma spinStructureOneLinearMap_apply_e₁ (e₁ e₂ : V) :
    spinStructureOneLinearMap ε K e₁ (pTransverse g K) e₂ = aOfAlt ε K e₁ e₂ := by
  have hperm : ![K.p, e₂, K.q, e₁] = ![e₁, e₂, K.p, K.q] ∘ c[0, 2, 3] := by
    ext1 i
    fin_cases i <;> rfl
  have hsign : Equiv.Perm.sign (c[0, 2, 3] : Equiv.Perm (Fin 4)) = 1 := by decide
  rw [pTransverse_eq_sub_smul, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    spinStructureOneLinearMap_conserved_left, smul_zero, sub_zero, spinStructureOneLinearMap_apply,
    AlternatingMap.bilinMap_apply, aOfAlt_apply, hperm, ε.map_perm, hsign, one_smul]

/-- A combination of the two structures at a spin along the first spectator, on `(p_T, e₂)`. -/
private lemma smul_add_smul_apply_e₁ {e₁ : V} (e₂ : V) (he : g e₁ K.q = 0) (a₁ a₂ : ℝ) :
    (a₁ • spinStructureOneLinearMap ε K + a₂ • spinStructureTwoLinearMap g ε K) e₁
        (pTransverse g K) e₂ = aOfAlt ε K e₁ e₂ * (a₁ + g K.p K.q * a₂) := by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, spinStructureTwoLinearMap_apply, he,
    zero_smul, sub_zero, map_smul, spinStructureOneLinearMap_apply_e₁, smul_eq_mul]
  ring

/-- A combination of the two structures at the longitudinal spin `z`, on the two spectators. -/
private lemma smul_add_smul_apply_z (e₁ e₂ : V) (hSymm : g.IsSymm) (hM : g K.p K.p ≠ 0)
    (a₁ a₂ : ℝ) :
    (a₁ • spinStructureOneLinearMap ε K + a₂ • spinStructureTwoLinearMap g ε K)
        (g.orthogonalProjectionCompl K.p K.q) e₁ e₂ =
      aOfAlt ε K e₁ e₂ * (g K.p K.q / g K.p K.p * a₁ + g K.q K.q * a₂) := by
  simp only [spinStructureTwoLinearMap_apply, LinearMap.BilinForm.orthogonalProjectionCompl_apply,
    map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.neg_apply, smul_eq_mul, spinStructureOneLinearMap_apply_q,
    spinStructureOneLinearMap_apply_p, LinearMap.zero_apply, hSymm.eq K.q K.p]
  field_simp
  ring

end SpinStructures

/-! ### Existence and uniqueness of the coefficients -/

/-- The longitudinal and transverse components `A` and `B` determine the two coefficients, with
`μ = p²`, `κ = q²` and `ν = p·q`. -/
private lemma existsUnique_coefficients {ω μ κ ν : ℝ} (hω : ω ≠ 0) (hμ : μ ≠ 0)
    (hD : κ * μ - ν ^ 2 ≠ 0) (A B : ℝ) :
    ∃! a : ℝ × ℝ, A = ω * (ν / μ * a.1 + κ * a.2) ∧ B = ω * (a.1 + ν * a.2) := by
  -- `field_simp` treats the determinant as an atom.
  obtain ⟨D, hDe⟩ : ∃ D, D = κ * μ - ν ^ 2 := ⟨_, rfl⟩
  rw [← hDe] at hD
  refine ⟨((κ * μ * B - ν * μ * A) / (ω * D), (μ * A - ν * B) / (ω * D)), ⟨?_, ?_⟩, ?_⟩
  · field_simp
    rw [hDe]
    ring
  · field_simp
    rw [hDe]
    ring
  · rintro ⟨a₁, a₂⟩ ⟨rfl, rfl⟩
    refine Prod.ext ?_ ?_ <;>
    · field_simp
      rw [hDe]
      ring

public section

variable {ε : V [⋀^Fin 4]→ₗ[ℝ] ℝ}

section Unnormalized

variable (hε : ε ≠ 0) (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0) (hM : g K.p K.p ≠ 0)
  (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) (hP : SpectatorPlane g K)
include hε hSymm hQ2 hM hTT hP

/-- **Completeness of the two spin structures.** A family of tensors linear in the spin vector that
is covariant, conserved and alternating is a unique combination of the two spin structures. Without
the normalization of `g₁` and `g₂` this needs `p² ≠ 0` only, and no condition on `p·q`; the other
hypotheses are listed in the module docstring. -/
theorem existsUnique_eq_domRestrict_smul_add_smul
    {Φ : LinearMap.ker (g K.p) →ₗ[ℝ] Bilin V} (hΦ : Φ ∈ vectorPolarizedFamilies g K) :
    ∃! a : ℝ × ℝ, Φ = (a.1 • spinStructureOneLinearMap ε K
      + a.2 • spinStructureTwoLinearMap g ε K).domRestrict _ := by
  have hω := aOfAlt_apply_e₁_e₂_ne_zero hε hP hQ2 hTT
  have hD : g K.q K.q * g K.p K.p - g K.p K.q ^ 2 ≠ 0 := by
    rw [← q_sq_mul_pTransverse_self g K hSymm hQ2]
    exact mul_ne_zero hQ2 hTT
  let sz : LinearMap.ker (g K.p) :=
    ⟨_, (hSymm.eq _ _).trans (g.apply_orthogonalProjectionCompl_eq_zero hM K.q)⟩
  let s₁ : LinearMap.ker (g K.p) := ⟨_, hP.p_orthogonal_e₁ hSymm⟩
  have hL (a : ℝ × ℝ) := smul_add_smul_apply_z ε hP.e₁ hP.e₂ hSymm hM a.1 a.2
  have hT (a : ℝ × ℝ) := smul_add_smul_apply_e₁ ε hP.e₂
    ((hSymm.eq _ _).trans hP.q_orthogonal_e₁) a.1 a.2
  -- The two components of the family determine it, and they determine the two coefficients.
  have hiff (a : ℝ × ℝ) : Φ = (a.1 • spinStructureOneLinearMap ε K
        + a.2 • spinStructureTwoLinearMap g ε K).domRestrict _ ↔
      Φ sz hP.e₁ hP.e₂ = aOfAlt ε K hP.e₁ hP.e₂ *
          (g K.p K.q / g K.p K.p * a.1 + g K.q K.q * a.2) ∧
        Φ s₁ (pTransverse g K) hP.e₂ =
          aOfAlt ε K hP.e₁ hP.e₂ * (a.1 + g K.p K.q * a.2) := by
    refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ => ?_⟩
    · rw [h, LinearMap.domRestrict_apply, hL]
    · rw [h, LinearMap.domRestrict_apply, hT]
    · exact eq_of_components_eq hSymm hP hΦ
        (domRestrict_smul_add_smul_mem_vectorPolarizedFamilies (hP.finrank_eq_four hQ2 hTT)
          (hP.nondegenerate hQ2 hTT) ε a.1 a.2) hQ2 hM hTT (sz := sz) (s₁ := s₁) rfl rfl
        (by rw [h₁, LinearMap.domRestrict_apply, hL]) (by rw [h₂, LinearMap.domRestrict_apply, hT])
  simp only [hiff]
  exact existsUnique_coefficients hω hM hD _ _

/-- **The coefficients of the two spin structures as coordinates.** Sending `(a₁, a₂)` to the
combination of the two spin structures is a linear equivalence onto the covariant, conserved and
alternating tensors linear in the spin vector. -/
def spinStructuresEquiv : (ℝ × ℝ) ≃ₗ[ℝ] vectorPolarizedFamilies g K :=
  LinearEquiv.ofBijective
    { toFun a := ⟨_, domRestrict_smul_add_smul_mem_vectorPolarizedFamilies
        (hP.finrank_eq_four hQ2 hTT) (hP.nondegenerate hQ2 hTT) ε a.1 a.2⟩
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
        existsUnique_eq_domRestrict_smul_add_smul hε hSymm hQ2 hM hTT hP Φ.property
      exact ⟨a, Subtype.ext ha.symm, fun a' ha' => huniq a' (congrArg Subtype.val ha').symm⟩

/-- The family with given coefficients of the two spin structures. -/
@[simp]
lemma coe_spinStructuresEquiv_apply (a : ℝ × ℝ) :
    (spinStructuresEquiv hε hSymm hQ2 hM hTT hP a : LinearMap.ker (g K.p) →ₗ[ℝ] Bilin V) =
      (a.1 • spinStructureOneLinearMap ε K + a.2 • spinStructureTwoLinearMap g ε K).domRestrict _ :=
  (rfl)

omit hε in
/-- **A target has two vector-polarized structure functions**: the covariant, conserved and
alternating tensors linear in the spin vector form a space of dimension two. This needs `p² ≠ 0`
only, and no condition on `p·q`; the other hypotheses are listed in the module docstring. -/
theorem finrank_vectorPolarizedFamilies :
    Module.finrank ℝ (vectorPolarizedFamilies g K) = 2 := by
  obtain ⟨b, -⟩ := hP.exists_basis_coe_eq hQ2 hTT
  rw [← (spinStructuresEquiv b.det_ne_zero hSymm hQ2 hM hTT hP).finrank_eq]
  simp

end Unnormalized

variable (hε : ε ≠ 0) (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0)
  (hpq : g K.p K.q ≠ 0) (hM : 0 < K.M2 g) (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0)
  (hP : SpectatorPlane g K)

/-- **The structure functions as coordinates.** Sending `(g₁, g₂)` to `fromG1G2LinearMap` is a
linear equivalence onto the covariant, conserved and alternating tensors linear in the spin
vector. -/
def vectorStructureFunctionsEquiv : (ℝ × ℝ) ≃ₗ[ℝ] vectorPolarizedFamilies g K :=
  have hm : √(K.M2 g) ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
  ((LinearEquiv.smulOfNeZero ℝ ℝ (√(K.M2 g) / g K.p K.q) (div_ne_zero hm hpq)).prodCongr
    (LinearEquiv.smulOfNeZero ℝ ℝ (√(K.M2 g) / g K.p K.q ^ 2)
      (div_ne_zero hm (pow_ne_zero 2 hpq)))).trans
    (spinStructuresEquiv hε hSymm hQ2
      (by rw [← DisKinematics.M2_def]; exact hM.ne') hTT hP)

/-- The family with given `g₁` and `g₂`. -/
@[simp]
lemma coe_vectorStructureFunctionsEquiv_apply (c : ℝ × ℝ) :
    (vectorStructureFunctionsEquiv hε hSymm hQ2 hpq hM hTT hP c :
      LinearMap.ker (g K.p) →ₗ[ℝ] Bilin V) = (fromG1G2LinearMap g ε K c.1 c.2).domRestrict _ := by
  rw [vectorStructureFunctionsEquiv, LinearEquiv.trans_apply, coe_spinStructuresEquiv_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.smulOfNeZero_apply, LinearEquiv.smulOfNeZero_apply,
    smul_eq_mul, smul_eq_mul, fromG1G2LinearMap_def]

include hε hSymm hQ2 hpq hM hTT hP

/-- **Completeness of the vector-polarized tensor structures.** A family of tensors linear in the
spin vector of a target that is covariant, conserved and alternating is given by unique structure
functions `g₁`, `g₂`, the same for all spin vectors. This holds for a massive target in
nondegenerate four-dimensional kinematics, as listed in the module docstring. -/
theorem existsUnique_eq_domRestrict_fromG1G2LinearMap
    {Φ : LinearMap.ker (g K.p) →ₗ[ℝ] Bilin V} (hΦ : Φ ∈ vectorPolarizedFamilies g K) :
    ∃! c : ℝ × ℝ, Φ = (fromG1G2LinearMap g ε K c.1 c.2).domRestrict _ := by
  simpa only [Subtype.ext_iff, coe_vectorStructureFunctionsEquiv_apply, eq_comm] using
    (vectorStructureFunctionsEquiv hε hSymm hQ2 hpq hM hTT hP).bijective.existsUnique ⟨Φ, hΦ⟩

/-- The vector-polarized family determines its structure functions `g₁` and `g₂`, for a massive
target in nondegenerate four-dimensional kinematics. -/
theorem domRestrict_fromG1G2LinearMap_inj {g₁ g₂ g₁' g₂' : ℝ} :
    (fromG1G2LinearMap g ε K g₁ g₂).domRestrict (LinearMap.ker (g K.p)) =
      (fromG1G2LinearMap g ε K g₁' g₂').domRestrict _ ↔ g₁ = g₁' ∧ g₂ = g₂' := by
  rw [← Prod.mk_inj,
    ← (vectorStructureFunctionsEquiv hε hSymm hQ2 hpq hM hTT hP).injective.eq_iff,
    Subtype.ext_iff, coe_vectorStructureFunctionsEquiv_apply,
    coe_vectorStructureFunctionsEquiv_apply]

end

end EpsilonEridani.QFT.Scattering.DIS.Polarized
