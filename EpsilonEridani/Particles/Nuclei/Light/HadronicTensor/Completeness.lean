/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Nuclei.Light.HadronicTensor.Basic
public import EpsilonEridani.QFT.Scattering.DIS.Tensors.ParityOdd

/-!
# A spin-one target has exactly four tensor structure functions

The part of the hadronic tensor of a spin-one target that is linear in the tensor polarization `A`
is a family `A ↦ W(A)` that is covariant under the isometries fixing the target momentum `p` and
the probe momentum `q`, conserved, and symmetric. This file shows that every such family is
`fromB1B2B3B4 g K b₁ b₂ b₃ b₄` for exactly one choice of the four Hoodbhoy-Jaffe-Manohar structure
functions, so that the space of these families has dimension four.

The counting behind the result is that of helicity. The tensor polarizations of a target of
momentum `p` form the five-dimensional space of symmetric traceless tensors on the space
orthogonal to `p`. Under rotations about the direction of `q` it contains the helicities `0`,
`±1` and `±2` once each, while a symmetric conserved tensor contains the helicity `0` twice and
the helicities `±1` and `±2` once each. A covariant and parity-conserving family is therefore
fixed by `2 + 1 + 1` numbers. In the proof these numbers are the components of `W(A)` on the
transverse target momentum `p_T` and two spectator directions `e₁`, `e₂`, and the only stabilizer
elements needed are the reflections in `e₁`, `e₂`, `e₁ - e₂` and `2 e₁ - e₂`.

## Main results

* `domRestrict_fromB1B2B3B4_inj`: the family determines the four structure functions.
* `existsUnique_eq_domRestrict_fromB1B2B3B4`: every covariant, conserved, symmetric family has
  unique structure functions `b₁`, `b₂`, `b₃`, `b₄`.
* `finrank_tensorPolarizedFamilies`: these families form a space of dimension four.
* `Witness.finrank_tensorPolarizedFamilies_kFour`: the hypotheses hold on explicit kinematics in
  four-dimensional Minkowski space.

The hypotheses are `q² ≠ 0`, `p·q ≠ 0`, `p² ≠ 0`, `p_T² ≠ 0` and a `SpectatorPlane` whose two
directions have norms of the same sign. The last one is where four dimensions enter.

## References

* P. Hoodbhoy, R. L. Jaffe and A. Manohar, *Novel effects in deep inelastic scattering from
  spin-one hadrons*, Nucl. Phys. B312 (1989) 571.
-/

noncomputable section

namespace EpsilonEridani.Particles.Nuclei.SpinOne

open QFT.Scattering.DIS
open Kinematics (Bilin DisKinematics)
open Tensors.Hadronic
open Module (End)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V} {K : DisKinematics V}

/-! ### Symmetric traceless products -/

/-- The symmetric traceless product `(a ⊗ b + b ⊗ a) / 2 - (a·b / 3) (1 - p ⊗ p / p²)` of two
vectors, as an endomorphism of a four-dimensional space. For `a`, `b` orthogonal to `p` it is a
tensor polarization of a target of momentum `p`. -/
private def tracelessProduct (g : Bilin V) (p a b : V) : End ℝ V :=
  (1 / 2 : ℝ) • ((g a).smulRight b + (g b).smulRight a)
    - (g a b / 3) • (1 - (g p p)⁻¹ • (g p).smulRight p)

private lemma tracelessProduct_apply (p a b v : V) : tracelessProduct g p a b v =
    (1 / 2 : ℝ) • (g a v • b + g b v • a) - (g a b / 3) • (v - ((g p p)⁻¹ * g p v) • p) := by
  simp [tracelessProduct, smul_smul]

private lemma apply_tracelessProduct_apply (p a b v w : V) : g (tracelessProduct g p a b v) w =
    (g a v * g b w + g b v * g a w) / 2 - g a b / 3 * (g v w - g p v * g p w / g p p) := by
  simp only [tracelessProduct_apply, map_sub, map_add, map_smul, LinearMap.sub_apply,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

private lemma tracelessProduct_comm (hs : g.IsSymm) (p a b : V) :
    tracelessProduct g p a b = tracelessProduct g p b a := by
  rw [tracelessProduct, tracelessProduct, hs.eq a b, add_comm ((g a).smulRight b)]

private lemma tracelessProduct_smul_smul (p a b : V) (c d : ℝ) :
    tracelessProduct g p (c • a) (d • b) = (c * d) • tracelessProduct g p a b := by
  ext v
  simp only [tracelessProduct_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  module

private lemma tracelessProduct_self_smul_add_smul (hs : g.IsSymm) (p a b : V) (c d : ℝ) :
    tracelessProduct g p (c • a + d • b) (c • a + d • b) = c ^ 2 • tracelessProduct g p a a
      + (2 * c * d) • tracelessProduct g p a b + d ^ 2 • tracelessProduct g p b b := by
  ext v
  simp only [tracelessProduct_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hs.eq b a]
  module

/-- An isometry fixing `p` intertwines the symmetric traceless product of two vectors with that of
their images. -/
private lemma comp_tracelessProduct {p : V} {f : V →ₗ[ℝ] V} (hf : g.IsOrthogonal f) (hp : f p = p)
    (a b : V) : f ∘ₗ tracelessProduct g p a b = tracelessProduct g p (f a) (f b) ∘ₗ f := by
  ext v
  have h : g p (f v) = g p v := by rw [← hf p v, hp]
  simp only [LinearMap.comp_apply, tracelessProduct_apply, map_sub, map_add, map_smul, hf _ _, hp,
    h]

/-! ### Frames adapted to the target and probe momenta -/

/-- An orthogonal frame `p, z, e₁, e₂` in which `e₁`, `e₂` are spectators of equal norm, together
with a further vector `t`, such that the kinematic stabilizer fixes `z` and `t`. -/
private structure AdaptedFrame (g : Bilin V) (K : DisKinematics V) (z t e₁ e₂ : V) : Prop where
  symm : g.IsSymm
  pz : g K.p z = 0
  p₁ : g K.p e₁ = 0
  p₂ : g K.p e₂ = 0
  z₁ : g z e₁ = 0
  z₂ : g z e₂ = 0
  q₁ : g K.q e₁ = 0
  q₂ : g K.q e₂ = 0
  e₁₂ : g e₁ e₂ = 0
  pp : g K.p K.p ≠ 0
  zz : g z z ≠ 0
  ee : g e₁ e₁ ≠ 0
  norm : g e₂ e₂ = g e₁ e₁
  span : ∀ v, ∃ a b c d : ℝ, v = a • K.p + b • z + c • e₁ + d • e₂
  fix_z : ∀ f, IsKinematicStabilizer g K f → f z = z
  fix_t : ∀ f, IsKinematicStabilizer g K f → f t = t

namespace AdaptedFrame

variable {z t e₁ e₂ : V} (F : AdaptedFrame g K z t e₁ e₂)
include F

private lemma e₂₁ : g e₂ e₁ = 0 := by rw [F.symm.eq, F.e₁₂]

/-- The two spectators of an adapted frame play the same role. -/
private lemma swap : AdaptedFrame g K z t e₂ e₁ where
  symm := F.symm
  pz := F.pz
  p₁ := F.p₂
  p₂ := F.p₁
  z₁ := F.z₂
  z₂ := F.z₁
  q₁ := F.q₂
  q₂ := F.q₁
  e₁₂ := F.e₂₁
  pp := F.pp
  zz := F.zz
  ee := by rw [F.norm]; exact F.ee
  norm := F.norm.symm
  span v := by
    obtain ⟨a, b, c, d, rfl⟩ := F.span v
    exact ⟨a, b, d, c, by abel⟩
  fix_z := F.fix_z
  fix_t := F.fix_t

private lemma expand (v : V) : v = (g K.p v / g K.p K.p) • K.p + (g z v / g z z) • z
    + (g e₁ v / g e₁ e₁) • e₁ + (g e₂ v / g e₁ e₁) • e₂ := by
  have := F.pp
  have := F.zz
  have := F.ee
  obtain ⟨a, b, c, d, rfl⟩ := F.span v
  simp [F.pz, F.p₁, F.p₂, F.z₁, F.z₂, F.e₁₂, F.e₂₁, F.norm, F.symm.eq z K.p, F.symm.eq e₁ K.p,
    F.symm.eq e₂ K.p, F.symm.eq e₁ z, F.symm.eq e₂ z, *]

private lemma ext_of_apply {A A' : End ℝ V} (h₀ : A K.p = A' K.p) (hz : A z = A' z)
    (h₁ : A e₁ = A' e₁) (h₂ : A e₂ = A' e₂) : A = A' := by
  ext v
  obtain ⟨a, b, c, d, rfl⟩ := F.span v
  simp [h₀, hz, h₁, h₂]

private lemma finiteDimensional : FiniteDimensional ℝ V := by
  refine Module.Finite.of_surjective (M := Fin 4 → ℝ)
    (Fintype.linearCombination ℝ ![K.p, z, e₁, e₂]) fun v => ?_
  obtain ⟨a, b, c, d, rfl⟩ := F.span v
  exact ⟨![a, b, c, d], by simp [Fintype.linearCombination_apply, Fin.sum_univ_four]⟩

private lemma trace_eq (A : End ℝ V) : LinearMap.trace ℝ V A = g K.p (A K.p) / g K.p K.p
    + g z (A z) / g z z + (g e₁ (A e₁) + g e₂ (A e₂)) / g e₁ e₁ := by
  have := F.finiteDimensional
  have h : A = (g K.p K.p)⁻¹ • (g K.p ∘ₗ A).smulRight K.p + (g z z)⁻¹ • (g z ∘ₗ A).smulRight z
      + (g e₁ e₁)⁻¹ • ((g e₁ ∘ₗ A).smulRight e₁ + (g e₂ ∘ₗ A).smulRight e₂) := by
    ext v
    conv_lhs => rw [F.expand (A v)]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      LinearMap.comp_apply]
    module
  conv_lhs => rw [h]
  simp only [map_add, map_smul, LinearMap.trace_smulRight, LinearMap.comp_apply, smul_eq_mul]
  ring

/-- The symmetric traceless product of two vectors orthogonal to the target momentum is a tensor
polarization. -/
private lemma tracelessProduct_mem {a b : V} (ha : g K.p a = 0) (hb : g K.p b = 0) :
    tracelessProduct g K.p a b ∈ g.tracelessSelfAdjointSubmodule K.p := by
  have hpp := F.pp
  have := F.finiteDimensional
  have h1 : LinearMap.trace ℝ V (1 : End ℝ V) = 4 := by
    have := F.zz
    have := F.ee
    rw [F.trace_eq]
    simp only [one_apply_eq_self, F.norm]
    field_simp
    norm_num
  refine LinearMap.BilinForm.mem_tracelessSelfAdjointSubmodule_iff.mpr ⟨fun v w => ?_, ?_, ?_⟩
  · rw [← F.symm.eq (tracelessProduct g K.p a b w), apply_tracelessProduct_apply,
      apply_tracelessProduct_apply, F.symm.eq v w]
    ring
  · simp only [tracelessProduct, map_sub, map_add, map_smul, LinearMap.trace_smulRight, h1,
      smul_eq_mul, F.symm.eq b a]
    field_simp
    ring
  · simp [tracelessProduct_apply, F.symm.eq _ K.p, ha, hb, hpp]

variable {A : End ℝ V} (hA : A ∈ g.tracelessSelfAdjointSubmodule K.p)
include hA

private lemma trace_relation :
    g (A z) z / g z z + (g (A e₁) e₁ + g (A e₂) e₂) / g e₁ e₁ = 0 := by
  obtain ⟨-, htr, h0⟩ := LinearMap.BilinForm.mem_tracelessSelfAdjointSubmodule_iff.mp hA
  rw [F.trace_eq, h0] at htr
  simpa [F.symm.eq] using htr

/-- A tensor polarization in terms of its components in an adapted frame. -/
private lemma eq_sum : A = (g (A z) z / g z z ^ 2) • tracelessProduct g K.p z z
      + (g (A e₁) e₁ / g e₁ e₁ ^ 2) • tracelessProduct g K.p e₁ e₁
      + (g (A e₂) e₂ / g e₁ e₁ ^ 2) • tracelessProduct g K.p e₂ e₂
      + (2 * g (A z) e₁ / (g z z * g e₁ e₁)) • tracelessProduct g K.p z e₁
      + (2 * g (A z) e₂ / (g z z * g e₁ e₁)) • tracelessProduct g K.p z e₂
      + (2 * g (A e₁) e₂ / g e₁ e₁ ^ 2) • tracelessProduct g K.p e₁ e₂ := by
  have hpp := F.pp
  have hzz := F.zz
  have hee := F.ee
  have htr := F.trace_relation hA
  obtain ⟨hsa, -, h0⟩ := LinearMap.BilinForm.mem_tracelessSelfAdjointSubmodule_iff.mp hA
  have hp (v : V) : g K.p (A v) = 0 := by rw [← hsa, h0]; simp
  have h1z : g (A e₁) z = g (A z) e₁ := by rw [hsa, F.symm.eq]
  have h2z : g (A e₂) z = g (A z) e₂ := by rw [hsa, F.symm.eq]
  have h21 : g (A e₂) e₁ = g (A e₁) e₂ := by rw [hsa, F.symm.eq]
  have hx (v : V) : A v = (g (A v) z / g z z) • z + (g (A v) e₁ / g e₁ e₁) • e₁
      + (g (A v) e₂ / g e₁ e₁) • e₂ := by
    simpa [hp, F.symm.eq z, F.symm.eq e₁, F.symm.eq e₂] using F.expand (A v)
  refine F.ext_of_apply ?_ ?_ ?_ ?_
  · simp [tracelessProduct_apply, h0, hpp, F.symm.eq _ K.p, F.pz, F.p₁, F.p₂]
  all_goals
    conv_lhs => rw [hx]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, tracelessProduct_apply, F.pz, F.p₁, F.p₂,
      F.z₁, F.z₂, F.e₁₂, F.e₂₁, F.norm, F.symm.eq e₁ z, F.symm.eq e₂ z, h1z, h2z, h21]
    match_scalars <;> field_simp at htr ⊢ <;>
      first | linear_combination (2 * g e₁ e₁) * htr | ring1

end AdaptedFrame

/-! ### Components of a covariant family -/

section Covariance

variable {z t e₁ e₂ : V} (F : AdaptedFrame g K z t e₁ e₂) {Φ : End ℝ V →ₗ[ℝ] Bilin V}
  (hcov : ∀ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K f →
    ∀ a b, g K.p a = 0 → g K.p b = 0 → ∀ v w,
      Φ (tracelessProduct g K.p (f a) (f b)) (f v) (f w) = Φ (tracelessProduct g K.p a b) v w)

section

include hcov

/-- A component that a stabilizer element reverses vanishes. -/
private lemma apply_eq_zero_of_sign {f : V →ₗ[ℝ] V} (hf : IsKinematicStabilizer g K f)
    {a b v w : V} {ca cb cv cw : ℝ} (hfa : f a = ca • a) (hfb : f b = cb • b)
    (hfv : f v = cv • v) (hfw : f w = cw • w) (ha : g K.p a = 0) (hb : g K.p b = 0)
    (hc : ca * cb * (cv * cw) = -1) : Φ (tracelessProduct g K.p a b) v w = 0 := by
  have h := hcov f hf a b ha hb v w
  rw [hfa, hfb, hfv, hfw, tracelessProduct_smul_smul] at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  linear_combination (Φ (tracelessProduct g K.p a b) v w / 2) * hc - h / 2

end

include F

/-- The reflection in the first spectator, as signs on the vectors of the frame. -/
private lemma exists_sign : ∃ f, IsKinematicStabilizer g K f ∧ f z = (1 : ℝ) • z ∧
    f t = (1 : ℝ) • t ∧ f e₁ = (-1 : ℝ) • e₁ ∧ f e₂ = (1 : ℝ) • e₂ := by
  have hf : IsKinematicStabilizer g K (g.reflection e₁) := g.isPairStabilizer_reflection F.symm e₁
    (by rw [F.symm.eq, F.p₁]) (by rw [F.symm.eq, F.q₁])
  refine ⟨_, hf, ?_, ?_, ?_, ?_⟩
  · rw [F.fix_z _ hf, one_smul]
  · rw [F.fix_t _ hf, one_smul]
  · rw [g.reflection_apply_self _ F.ee, neg_one_smul]
  · rw [g.reflection_apply_of_orthogonal _ _ F.e₁₂, one_smul]

/-- The reflection exchanging the two spectators. -/
private lemma exists_swap : ∃ f, IsKinematicStabilizer g K f ∧ f z = z ∧ f t = t ∧
    f e₁ = e₂ ∧ f e₂ = e₁ := by
  have hd : g (e₁ - e₂) (e₁ - e₂) ≠ 0 := by
    have h : g (e₁ - e₂) (e₁ - e₂) = 2 * g e₁ e₁ := by
      simp only [map_sub, LinearMap.sub_apply, F.e₁₂, F.e₂₁, F.norm]
      ring
    rw [h]
    exact mul_ne_zero two_ne_zero F.ee
  have hf : IsKinematicStabilizer g K (g.reflection (e₁ - e₂)) :=
    g.isPairStabilizer_reflection F.symm _ (by rw [F.symm.eq, map_sub, F.p₁, F.p₂, sub_zero])
      (by rw [F.symm.eq, map_sub, F.q₁, F.q₂, sub_zero])
  exact ⟨_, hf, F.fix_z _ hf, F.fix_t _ hf, g.reflection_sub_apply_left F.symm F.norm.symm hd,
    g.reflection_sub_apply_right F.symm F.norm.symm hd⟩

/-- The reflection in `2 e₁ - e₂`, which mixes the two spectators. -/
private lemma exists_mix : ∃ f, IsKinematicStabilizer g K f ∧
    f e₁ = (-(3 / 5) : ℝ) • e₁ + (4 / 5 : ℝ) • e₂ := by
  have hee := F.ee
  refine ⟨g.reflection ((2 : ℝ) • e₁ - e₂), g.isPairStabilizer_reflection F.symm _
    (by rw [F.symm.eq]; simp [F.p₁, F.p₂]) (by rw [F.symm.eq]; simp [F.q₁, F.q₂]), ?_⟩
  have hN : g ((2 : ℝ) • e₁ - e₂) ((2 : ℝ) • e₁ - e₂) = 5 * g e₁ e₁ := by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, F.e₁₂,
      F.e₂₁, F.norm]
    ring
  have h₁ : g ((2 : ℝ) • e₁ - e₂) e₁ = 2 * g e₁ e₁ := by simp [F.e₂₁]
  have h : 2 * (5 * g e₁ e₁)⁻¹ * (2 * g e₁ e₁) = 4 / 5 := by
    field_simp
    norm_num
  rw [g.reflection_apply, hN, h₁, h]
  module

include hcov

variable {A : End ℝ V}

private lemma apply_t_t (hA : A ∈ g.tracelessSelfAdjointSubmodule K.p) :
    Φ A t t = (Φ (tracelessProduct g K.p z z) t t / g z z ^ 2
      - Φ (tracelessProduct g K.p e₁ e₁) t t / (g z z * g e₁ e₁)) * g (A z) z := by
  have hzz := F.zz
  have hee := F.ee
  obtain ⟨f, hf, fz, ft, f₁, f₂⟩ := exists_sign F
  obtain ⟨f', hf', fz', ft', f₂', f₁'⟩ := exists_sign F.swap
  obtain ⟨s, hs, -, st, s₁, -⟩ := exists_swap F
  have hw := hcov s hs e₁ e₁ F.p₁ F.p₁ t t
  rw [s₁, st] at hw
  have htr := F.trace_relation hA
  field_simp at htr
  conv_lhs => rw [F.eq_sum hA]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hw,
    apply_eq_zero_of_sign hcov hf fz f₁ ft ft F.pz F.p₁ (by norm_num),
    apply_eq_zero_of_sign hcov hf' fz' f₂' ft' ft' F.pz F.p₂ (by norm_num),
    apply_eq_zero_of_sign hcov hf f₁ f₂ ft ft F.p₁ F.p₂ (by norm_num)]
  field_simp
  linear_combination g z z * Φ (tracelessProduct g K.p e₁ e₁) t t * htr

private lemma apply_t_e₁ (hA : A ∈ g.tracelessSelfAdjointSubmodule K.p) :
    Φ A t e₁ = 2 * Φ (tracelessProduct g K.p z e₁) t e₁ / (g z z * g e₁ e₁) * g (A z) e₁ := by
  obtain ⟨f, hf, fz, ft, f₁, f₂⟩ := exists_sign F
  obtain ⟨f', hf', fz', ft', f₂', f₁'⟩ := exists_sign F.swap
  conv_lhs => rw [F.eq_sum hA]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    apply_eq_zero_of_sign hcov hf fz fz ft f₁ F.pz F.pz (by norm_num),
    apply_eq_zero_of_sign hcov hf f₁ f₁ ft f₁ F.p₁ F.p₁ (by norm_num),
    apply_eq_zero_of_sign hcov hf f₂ f₂ ft f₁ F.p₂ F.p₂ (by norm_num),
    apply_eq_zero_of_sign hcov hf fz f₂ ft f₁ F.pz F.p₂ (by norm_num),
    apply_eq_zero_of_sign hcov hf' f₁' f₂' ft' f₁' F.p₁ F.p₂ (by norm_num)]
  ring

/-- The reflection mixing the two spectators relates the diagonal components on the spectators to
the mixed one, as rotations by an arbitrary angle would. -/
private lemma apply_sub_apply_eq :
    Φ (tracelessProduct g K.p e₁ e₁) e₁ e₁ - Φ (tracelessProduct g K.p e₂ e₂) e₁ e₁
      = 2 * Φ (tracelessProduct g K.p e₁ e₂) e₁ e₂ := by
  obtain ⟨f, hf, -, -, f₁, f₂⟩ := exists_sign F
  obtain ⟨s, hs, -, -, s₁, s₂⟩ := exists_swap F
  obtain ⟨r, hr, r₁⟩ := exists_mix F
  have w₁₁ := hcov s hs e₁ e₁ F.p₁ F.p₁ e₁ e₁
  have w₂₂ := hcov s hs e₂ e₂ F.p₂ F.p₂ e₁ e₁
  have w₁₂ := hcov s hs e₁ e₂ F.p₁ F.p₂ e₁ e₂
  have hmix := hcov r hr e₁ e₁ F.p₁ F.p₁ e₁ e₁
  simp only [s₁, s₂] at w₁₁ w₂₂ w₁₂
  rw [tracelessProduct_comm F.symm _ e₂ e₁] at w₁₂
  rw [r₁, tracelessProduct_self_smul_add_smul F.symm] at hmix
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, w₁₁, w₂₂,
    w₁₂, apply_eq_zero_of_sign hcov hf f₁ f₂ f₁ f₁ F.p₁ F.p₂ (by norm_num),
    apply_eq_zero_of_sign hcov hf f₁ f₂ f₂ f₂ F.p₁ F.p₂ (by norm_num),
    apply_eq_zero_of_sign hcov hf f₁ f₁ f₁ f₂ F.p₁ F.p₁ (by norm_num),
    apply_eq_zero_of_sign hcov hf f₂ f₂ f₁ f₂ F.p₂ F.p₂ (by norm_num),
    apply_eq_zero_of_sign hcov hf f₁ f₁ f₂ f₁ F.p₁ F.p₁ (by norm_num),
    apply_eq_zero_of_sign hcov hf f₂ f₂ f₂ f₁ F.p₂ F.p₂ (by norm_num)] at hmix
  linear_combination -(625 / 288) * hmix

private lemma apply_e₁_e₁ (hA : A ∈ g.tracelessSelfAdjointSubmodule K.p) :
    Φ A e₁ e₁ = (Φ (tracelessProduct g K.p z z) e₁ e₁ / g z z ^ 2
        - Φ (tracelessProduct g K.p e₂ e₂) e₁ e₁ / (g z z * g e₁ e₁)) * g (A z) z
      + 2 * Φ (tracelessProduct g K.p e₁ e₂) e₁ e₂ / g e₁ e₁ ^ 2 * g (A e₁) e₁ := by
  have hzz := F.zz
  have hee := F.ee
  obtain ⟨f, hf, fz, ft, f₁, f₂⟩ := exists_sign F
  obtain ⟨f', hf', fz', ft', f₂', f₁'⟩ := exists_sign F.swap
  have htr := F.trace_relation hA
  have hmix := apply_sub_apply_eq F hcov
  field_simp at htr
  conv_lhs => rw [F.eq_sum hA]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ← hmix,
    apply_eq_zero_of_sign hcov hf fz f₁ f₁ f₁ F.pz F.p₁ (by norm_num),
    apply_eq_zero_of_sign hcov hf' fz' f₂' f₁' f₁' F.pz F.p₂ (by norm_num),
    apply_eq_zero_of_sign hcov hf f₁ f₂ f₁ f₁ F.p₁ F.p₂ (by norm_num)]
  field_simp
  linear_combination g z z * Φ (tracelessProduct g K.p e₂ e₂) e₁ e₁ * htr

private lemma apply_e₁_e₂ (hA : A ∈ g.tracelessSelfAdjointSubmodule K.p) :
    Φ A e₁ e₂ = 2 * Φ (tracelessProduct g K.p e₁ e₂) e₁ e₂ / g e₁ e₁ ^ 2 * g (A e₁) e₂ := by
  obtain ⟨f, hf, fz, ft, f₁, f₂⟩ := exists_sign F
  obtain ⟨f', hf', fz', ft', f₂', f₁'⟩ := exists_sign F.swap
  conv_lhs => rw [F.eq_sum hA]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    apply_eq_zero_of_sign hcov hf fz fz f₁ f₂ F.pz F.pz (by norm_num),
    apply_eq_zero_of_sign hcov hf f₁ f₁ f₁ f₂ F.p₁ F.p₁ (by norm_num),
    apply_eq_zero_of_sign hcov hf f₂ f₂ f₁ f₂ F.p₂ F.p₂ (by norm_num),
    apply_eq_zero_of_sign hcov hf' fz' f₁' f₁' f₂' F.pz F.p₁ (by norm_num),
    apply_eq_zero_of_sign hcov hf fz f₂ f₁ f₂ F.pz F.p₂ (by norm_num)]
  ring

/-- Covariance leaves four constants: the components of the family on `t` and the two spectators
are multiples of the corresponding components of the polarization. -/
private lemma exists_components : ∃ α β γ δ : ℝ, ∀ A ∈ g.tracelessSelfAdjointSubmodule K.p,
    Φ A t t = α * g (A z) z ∧ Φ A t e₁ = β * g (A z) e₁ ∧ Φ A t e₂ = β * g (A z) e₂ ∧
    Φ A e₁ e₁ = γ * g (A z) z + δ * g (A e₁) e₁ ∧
    Φ A e₂ e₂ = γ * g (A z) z + δ * g (A e₂) e₂ ∧ Φ A e₁ e₂ = δ * g (A e₁) e₂ := by
  obtain ⟨s, hs, sz, st, s₁, s₂⟩ := exists_swap F
  have wt := hcov s hs z e₁ F.pz F.p₁ t e₁
  have wz := hcov s hs z z F.pz F.pz e₁ e₁
  have w₂₂ := hcov s hs e₂ e₂ F.p₂ F.p₂ e₁ e₁
  have w₁₂ := hcov s hs e₁ e₂ F.p₁ F.p₂ e₁ e₂
  simp only [sz, st, s₁, s₂] at wt wz w₂₂ w₁₂
  refine ⟨_, _, _, _, fun A hA => ⟨apply_t_t F hcov hA, apply_t_e₁ F hcov hA, ?_,
    apply_e₁_e₁ F hcov hA, ?_, apply_e₁_e₂ F hcov hA⟩⟩
  · rw [apply_t_e₁ F.swap hcov hA, wt, F.norm]
  · rw [apply_e₁_e₁ F.swap hcov hA, wz, w₂₂, w₁₂, F.norm]

end Covariance

/-! ### The components of the four structures -/

/-- Two symmetric conserved tensors that agree on the transverse target momentum and the two
spectators are equal. -/
private lemma eq_of_apply_eq {W W' : Bilin V} (hP : SpectatorPlane g K) (hW : W.IsSymm)
    (hW' : W'.IsSymm) (hq : ∀ v, W K.q v = 0) (hq' : ∀ v, W' K.q v = 0)
    (htt : W (pTransverse g K) (pTransverse g K) = W' (pTransverse g K) (pTransverse g K))
    (ht₁ : W (pTransverse g K) hP.e₁ = W' (pTransverse g K) hP.e₁)
    (ht₂ : W (pTransverse g K) hP.e₂ = W' (pTransverse g K) hP.e₂)
    (h₁₁ : W hP.e₁ hP.e₁ = W' hP.e₁ hP.e₁) (h₂₂ : W hP.e₂ hP.e₂ = W' hP.e₂ hP.e₂)
    (h₁₂ : W hP.e₁ hP.e₂ = W' hP.e₁ hP.e₂) : W = W' := by
  refine LinearMap.ext₂ fun v w => ?_
  obtain ⟨a, b, c₁, c₂, rfl⟩ := hP.span v
  obtain ⟨a', b', d₁, d₂, rfl⟩ := hP.span w
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hq, hq',
    hW.eq _ K.q, hW'.eq _ K.q, hW.eq _ (pTransverse g K), hW'.eq _ (pTransverse g K),
    hW.eq hP.e₂ hP.e₁, hW'.eq hP.e₂ hP.e₁, htt, ht₁, ht₂, h₁₁, h₂₂, h₁₂]

/-- A spectator plane with directions of equal norm gives an adapted frame, whose third vector is
the part of `q` orthogonal to `p`. -/
private lemma adaptedFrame (hP : SpectatorPlane g K) (hnorm : g hP.e₂ hP.e₂ = g hP.e₁ hP.e₁)
    (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0) (hM : g K.p K.p ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) :
    AdaptedFrame g K (g.orthogonalProjectionCompl K.p K.q) (pTransverse g K) hP.e₁ hP.e₂ := by
  have hp₁ : g K.p hP.e₁ = 0 := by
    rw [hSymm.eq, apply_p_eq_zero_of_spectator g K hSymm hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁]
  have hp₂ : g K.p hP.e₂ = 0 := by
    rw [hSymm.eq, apply_p_eq_zero_of_spectator g K hSymm hP.q_orthogonal_e₂ hP.pT_orthogonal_e₂]
  refine
    { symm := hSymm, p₁ := hp₁, p₂ := hp₂, q₁ := hP.q_orthogonal_e₁, q₂ := hP.q_orthogonal_e₂
      e₁₂ := hP.e₁_orthogonal_e₂, pp := hM, ee := hP.e₁_self_ne_zero, norm := hnorm
      pz := ?_, z₁ := ?_, z₂ := ?_, zz := ?_, span := fun v => ?_, fix_z := fun f hf => ?_
      fix_t := fun f hf => stabilizer_fixes_pTransverse g K hf }
  · rw [hSymm.eq, g.apply_orthogonalProjectionCompl_eq_zero hM]
  · simp [LinearMap.BilinForm.orthogonalProjectionCompl_apply, hP.q_orthogonal_e₁, hp₁]
  · simp [LinearMap.BilinForm.orthogonalProjectionCompl_apply, hP.q_orthogonal_e₂, hp₂]
  · have h := q_sq_mul_pTransverse_self g K hSymm hQ2
    rw [g.orthogonalProjectionCompl_pairing, hSymm.eq K.q K.p]
    intro h0
    field_simp at h0
    exact mul_ne_zero hQ2 hTT (by linear_combination h + h0)
  · obtain ⟨a, b, c₁, c₂, rfl⟩ := hP.span v
    refine ⟨a + (b - a * (g K.p K.q / g K.q K.q)) * (g K.q K.p / g K.p K.p),
      b - a * (g K.p K.q / g K.q K.q), c₁, c₂, ?_⟩
    rw [pTransverse_eq_sub_smul, g.orthogonalProjectionCompl_apply]
    module
  · simp only [g.orthogonalProjectionCompl_apply, map_sub, map_smul, hf.fixes_left, hf.fixes_right]

variable (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0) (hpq : g K.p K.q ≠ 0)

section components

variable {A : End ℝ V} (b₁ b₂ b₃ b₄ : ℝ)
include hSymm hQ2

omit hSymm hQ2 in
private lemma apply_pTransverse_eq (hA : A ∈ g.tracelessSelfAdjointSubmodule K.p) (v : V) :
    g (A (pTransverse g K)) v = -(g K.p K.q / g K.q K.q) * g (A K.q) v := by
  obtain ⟨-, -, h0⟩ := LinearMap.BilinForm.mem_tracelessSelfAdjointSubmodule_iff.mp hA
  simp [pTransverse_eq_sub_smul, h0]

omit hQ2 in
private lemma apply_q_pTransverse_eq (hA : A ∈ g.tracelessSelfAdjointSubmodule K.p) :
    g (A K.q) (pTransverse g K) = -(g K.p K.q / g K.q K.q) * g (A K.q) K.q := by
  obtain ⟨hsa, -, -⟩ := LinearMap.BilinForm.mem_tracelessSelfAdjointSubmodule_iff.mp hA
  rw [hsa, hSymm.eq, apply_pTransverse_eq hA]

include hpq

private lemma fromB1B2B3B4_apply_pTransverse_self
    (hA : A ∈ g.tracelessSelfAdjointSubmodule K.p) :
    fromB1B2B3B4 g K b₁ b₂ b₃ b₄ A (pTransverse g K) (pTransverse g K) =
      (-b₁ * g (pTransverse g K) (pTransverse g K) / g K.p K.q ^ 2
        + (b₂ / 6 + b₃ / 2 + b₄ / 2) * (2 * g (pTransverse g K) (pTransverse g K) ^ 2
          / g K.p K.q ^ 3)
        - (b₂ / 6 - b₄ / 2) * (2 * g (pTransverse g K) (pTransverse g K)
          / (g K.p K.q * g K.q K.q))
        + (b₂ / 6 - b₃ / 2) * (2 * g K.p K.q / g K.q K.q ^ 2)) * g (A K.q) K.q := by
  have hP : g.orthogonalProjectionCompl K.q (pTransverse g K) = pTransverse g K :=
    (g.orthogonalProjectionCompl_eq_self_iff hQ2).mpr (pTransverse_orthogonal_q g K hQ2)
  simp only [fromB1B2B3B4_apply, tensorStructureR_apply, tensorStructureS_apply,
    tensorStructureT_apply, tensorStructureU_apply, hP,
    transverseMetric_pTransverse_self g K hSymm hQ2, apply_q_pTransverse_eq hSymm hA,
    apply_pTransverse_eq hA (pTransverse g K)]
  field_simp
  ring

private lemma fromB1B2B3B4_apply_pTransverse_of_spectator
    (hA : A ∈ g.tracelessSelfAdjointSubmodule K.p) {e : V} (hqe : g K.q e = 0)
    (hTe : g (pTransverse g K) e = 0) :
    fromB1B2B3B4 g K b₁ b₂ b₃ b₄ A (pTransverse g K) e =
      ((b₂ / 6 - b₄ / 2) * (g (pTransverse g K) (pTransverse g K) / g K.p K.q ^ 2)
        - (b₂ / 6 - b₃ / 2) * (2 / g K.q K.q)) * g (A K.q) e := by
  have hP : g.orthogonalProjectionCompl K.q (pTransverse g K) = pTransverse g K :=
    (g.orthogonalProjectionCompl_eq_self_iff hQ2).mpr (pTransverse_orthogonal_q g K hQ2)
  have hPe : g.orthogonalProjectionCompl K.q e = e :=
    (g.orthogonalProjectionCompl_eq_self_iff hQ2).mpr (by rw [hSymm.eq, hqe])
  simp only [fromB1B2B3B4_apply, tensorStructureR_apply, tensorStructureS_apply,
    tensorStructureT_apply, tensorStructureU_apply, hP, hPe, hTe, transverseMetric_apply, hqe,
    apply_pTransverse_eq hA e]
  field_simp
  ring

end components

/-- On a tensor polarization the component of `q` along `p` does not contribute. -/
private lemma apply_orthogonalProjectionCompl_eq {A : End ℝ V}
    (hA : A ∈ g.tracelessSelfAdjointSubmodule K.p) :
    A (g.orthogonalProjectionCompl K.p K.q) = A K.q ∧
      g (A K.q) (g.orthogonalProjectionCompl K.p K.q) = g (A K.q) K.q := by
  obtain ⟨hsa, -, h0⟩ := LinearMap.BilinForm.mem_tracelessSelfAdjointSubmodule_iff.mp hA
  have hp : g (A K.q) K.p = 0 := by rw [hsa, h0, map_zero]
  simp [g.orthogonalProjectionCompl_apply, h0, hp]

/-! ### Existence and uniqueness of the structure functions -/

section main

variable (hM : g K.p K.p ≠ 0) (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0)
  (hP : SpectatorPlane g K) (hnorm : g hP.e₂ hP.e₂ = g hP.e₁ hP.e₁)
include hSymm hQ2 hpq hM hTT hnorm

/-- Every covariant, conserved and symmetric family has structure functions, for spectators of equal
norm. -/
private lemma exists_eq_fromB1B2B3B4 {Φ : g.tracelessSelfAdjointSubmodule K.p →ₗ[ℝ] Bilin V}
    (hΦ : Φ ∈ tensorPolarizedFamilies g K) :
    ∃ b₁ b₂ b₃ b₄ : ℝ, Φ = (fromB1B2B3B4 g K b₁ b₂ b₃ b₄).domRestrict _ := by
  obtain ⟨hcov, hcons, hsymm⟩ := mem_tensorPolarizedFamilies_iff.mp hΦ
  have F := adaptedFrame hP hnorm hSymm hQ2 hM hTT
  have hee := F.ee
  -- Extend the family to all endomorphisms.
  obtain ⟨π, hπ⟩ := (g.tracelessSelfAdjointSubmodule K.p).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  have hπ' {A : End ℝ V} (hA : A ∈ g.tracelessSelfAdjointSubmodule K.p) :
      (Φ ∘ₗ π) A = Φ ⟨A, hA⟩ := congrArg Φ (LinearMap.congr_fun hπ ⟨A, hA⟩)
  obtain ⟨α, β, γ, δ, h⟩ := exists_components F (Φ := Φ ∘ₗ π) fun f hf a b ha hb v w => by
    have hf' {c : V} (hc : g K.p c = 0) : g K.p (f c) = 0 := by
      rw [pairing_invariant_of_fixed g K hf hf.fixes_left, hc]
    rw [hπ' (F.tracelessProduct_mem (hf' ha) (hf' hb)), hπ' (F.tracelessProduct_mem ha hb)]
    exact hcov f hf ⟨_, _⟩ ⟨_, _⟩ (comp_tracelessProduct hf.isOrthogonal hf.fixes_left a b) v w
  -- Solve for the coefficients of the four structures.
  let τ := g (pTransverse g K) (pTransverse g K)
  let ν := g K.p K.q
  let cU := δ * ν / 2
  let cT := (β + 2 * cU / g K.q K.q) * (ν ^ 2 / τ)
  let cR := γ * ν ^ 2 / g hP.e₁ hP.e₁
  let cS := (α - cR * τ / ν ^ 2 + cT * (2 * τ / (ν * g K.q K.q))
    - cU * (2 * ν / g K.q K.q ^ 2)) * (ν ^ 3 / (2 * τ ^ 2))
  let b₂ := 2 * (cS + cT + cU)
  refine ⟨-cR, b₂, b₂ / 3 - 2 * cU, b₂ / 3 - 2 * cT, LinearMap.ext fun ⟨A, hA⟩ => ?_⟩
  obtain ⟨-, hcons', hsymm'⟩ := mem_tensorPolarizedFamilies_iff.mp
    (domRestrict_fromB1B2B3B4_mem hSymm hQ2 (-cR) b₂ (b₂ / 3 - 2 * cU) (b₂ / 3 - 2 * cT))
  obtain ⟨htt, ht₁, ht₂, h₁₁, h₂₂, h₁₂⟩ := h A hA
  rw [hπ' hA] at htt ht₁ ht₂ h₁₁ h₂₂ h₁₂
  simp only [(apply_orthogonalProjectionCompl_eq hA).1,
    (apply_orthogonalProjectionCompl_eq hA).2] at htt ht₁ ht₂ h₁₁ h₂₂
  have hS : b₂ / 6 + (b₂ / 3 - 2 * cU) / 2 + (b₂ / 3 - 2 * cT) / 2 = cS := by ring
  have hT : b₂ / 6 - (b₂ / 3 - 2 * cT) / 2 = cT := by ring
  have hU : b₂ / 6 - (b₂ / 3 - 2 * cU) / 2 = cU := by ring
  -- Compare the six components that determine a symmetric conserved tensor.
  refine eq_of_apply_eq hP (hsymm _) (hsymm' _) (hcons _) (hcons' _) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [htt, LinearMap.domRestrict_apply, fromB1B2B3B4_apply_pTransverse_self hSymm hQ2 hpq _ _ _ _
      hA, hS, hT, hU]
    simp only [cS, τ, ν]
    field_simp
    ring
  · rw [ht₁, LinearMap.domRestrict_apply, fromB1B2B3B4_apply_pTransverse_of_spectator hSymm hQ2 hpq
      _ _ _ _ hA hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁, hT, hU]
    simp only [cT, τ, ν]
    field_simp
    ring
  · rw [ht₂, LinearMap.domRestrict_apply, fromB1B2B3B4_apply_pTransverse_of_spectator hSymm hQ2 hpq
      _ _ _ _ hA hP.q_orthogonal_e₂ hP.pT_orthogonal_e₂, hT, hU]
    simp only [cT, τ, ν]
    field_simp
    ring
  · rw [h₁₁, LinearMap.domRestrict_apply, fromB1B2B3B4_apply_of_spectator _ _ _ _ _ hSymm hQ2
      hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁ hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁, hU]
    simp only [cR, cU, ν]
    field_simp
  · rw [h₂₂, LinearMap.domRestrict_apply, fromB1B2B3B4_apply_of_spectator _ _ _ _ _ hSymm hQ2
      hP.q_orthogonal_e₂ hP.pT_orthogonal_e₂ hP.q_orthogonal_e₂ hP.pT_orthogonal_e₂, hU, hnorm]
    simp only [cR, cU, ν]
    field_simp
  · rw [h₁₂, LinearMap.domRestrict_apply, fromB1B2B3B4_apply_of_spectator _ _ _ _ _ hSymm hQ2
      hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁ hP.q_orthogonal_e₂ hP.pT_orthogonal_e₂, hU,
      hP.e₁_orthogonal_e₂]
    simp only [cU, ν]
    field_simp
    ring

/-- The structure functions are determined by the family, for spectators of equal norm. -/
private lemma eq_of_fromB1B2B3B4_eq {b₁ b₂ b₃ b₄ b₁' b₂' b₃' b₄' : ℝ}
    (h : (fromB1B2B3B4 g K b₁ b₂ b₃ b₄).domRestrict (g.tracelessSelfAdjointSubmodule K.p) =
      (fromB1B2B3B4 g K b₁' b₂' b₃' b₄').domRestrict _) :
    b₁ = b₁' ∧ b₂ = b₂' ∧ b₃ = b₃' ∧ b₄ = b₄' := by
  have F := adaptedFrame hP hnorm hSymm hQ2 hM hTT
  have hee := F.ee
  have hzz := F.zz
  have hq (a b : V) (ha : g K.p a = 0) (hb : g K.p b = 0) (v w : V) :
      fromB1B2B3B4 g K b₁ b₂ b₃ b₄ (tracelessProduct g K.p a b) v w =
        fromB1B2B3B4 g K b₁' b₂' b₃' b₄' (tracelessProduct g K.p a b) v w :=
    LinearMap.congr_fun₂ (LinearMap.congr_fun h ⟨_, F.tracelessProduct_mem ha hb⟩) v w
  set z := g.orthogonalProjectionCompl K.p K.q with hz
  have hqz : g z K.q = g z z := by
    have h' := congrArg (g z) (g.orthogonalProjectionCompl_apply K.p K.q)
    simpa [← hz, F.symm.eq z K.p, F.pz] using h'.symm
  have hqq : g K.q K.q - g K.p K.q * g K.p K.q / g K.p K.p = g z z := by
    rw [hz, g.orthogonalProjectionCompl_pairing, hSymm.eq K.q K.p]
  have hq₁ : g hP.e₁ K.q = 0 := by rw [hSymm.eq, F.q₁]
  have hq₂ : g hP.e₂ K.q = 0 := by rw [hSymm.eq, F.q₂]
  -- Compare the two families on the products of `z`, `e₁` and `e₂`, one component per structure.
  have h₁₂ := hq _ _ F.p₁ F.p₂ hP.e₁ hP.e₂
  have hz₁ := hq _ _ F.pz F.p₁ (pTransverse g K) hP.e₁
  have hzz₁ := hq _ _ F.pz F.pz hP.e₁ hP.e₁
  have hzzt := hq _ _ F.pz F.pz (pTransverse g K) (pTransverse g K)
  rw [fromB1B2B3B4_apply_of_spectator _ _ _ _ _ hSymm hQ2 F.q₁ hP.pT_orthogonal_e₁ F.q₂
      hP.pT_orthogonal_e₂, fromB1B2B3B4_apply_of_spectator _ _ _ _ _ hSymm hQ2 F.q₁
      hP.pT_orthogonal_e₁ F.q₂ hP.pT_orthogonal_e₂] at h₁₂
  rw [fromB1B2B3B4_apply_of_spectator _ _ _ _ _ hSymm hQ2 F.q₁ hP.pT_orthogonal_e₁ F.q₁
      hP.pT_orthogonal_e₁, fromB1B2B3B4_apply_of_spectator _ _ _ _ _ hSymm hQ2 F.q₁
      hP.pT_orthogonal_e₁ F.q₁ hP.pT_orthogonal_e₁] at hzz₁
  rw [fromB1B2B3B4_apply_pTransverse_of_spectator hSymm hQ2 hpq _ _ _ _
      (F.tracelessProduct_mem F.pz F.p₁) F.q₁ hP.pT_orthogonal_e₁,
    fromB1B2B3B4_apply_pTransverse_of_spectator hSymm hQ2 hpq _ _ _ _
      (F.tracelessProduct_mem F.pz F.p₁) F.q₁ hP.pT_orthogonal_e₁] at hz₁
  rw [fromB1B2B3B4_apply_pTransverse_self hSymm hQ2 hpq _ _ _ _ (F.tracelessProduct_mem F.pz F.pz),
    fromB1B2B3B4_apply_pTransverse_self hSymm hQ2 hpq _ _ _ _
      (F.tracelessProduct_mem F.pz F.pz)] at hzzt
  simp only [apply_tracelessProduct_apply, hqz, hqq, hq₁, hq₂, F.e₁₂, F.z₁, F.norm, F.p₁, F.q₁]
    at h₁₂ hz₁ hzz₁ hzzt
  -- Read off the coefficients of `u`, `t`, `r` and `s` in turn.
  have hU : b₂ / 6 - b₃ / 2 = b₂' / 6 - b₃' / 2 := by
    refine mul_left_cancel₀ (div_ne_zero (pow_ne_zero 2 hee) hpq) ?_
    linear_combination h₁₂
  have hT : b₂ / 6 - b₄ / 2 = b₂' / 6 - b₄' / 2 := by
    refine mul_left_cancel₀ (mul_ne_zero (div_ne_zero hTT (pow_ne_zero 2 hpq))
      (mul_ne_zero hzz hee)) ?_
    linear_combination 2 * hz₁ + 2 / g K.q K.q * (g z z * g hP.e₁ hP.e₁) * hU
  have hR : b₁ = b₁' := by
    refine mul_left_cancel₀ (mul_ne_zero (div_ne_zero (pow_ne_zero 2 hzz) (pow_ne_zero 2 hpq))
      hee) ?_
    linear_combination -(3 / 2) * hzz₁ - g z z * g hP.e₁ hP.e₁ / g K.p K.q * hU
  have hS : b₂ / 6 + b₃ / 2 + b₄ / 2 = b₂' / 6 + b₃' / 2 + b₄' / 2 := by
    refine mul_left_cancel₀ (mul_ne_zero (div_ne_zero (pow_ne_zero 2 hTT) (pow_ne_zero 3 hpq))
      (pow_ne_zero 2 hzz)) ?_
    linear_combination (3 / 4) * hzzt + g z z ^ 2 / 2
      * (g (pTransverse g K) (pTransverse g K) / g K.p K.q ^ 2 * hR
        + 2 * g (pTransverse g K) (pTransverse g K) / (g K.p K.q * g K.q K.q) * hT
        - 2 * g K.p K.q / g K.q K.q ^ 2 * hU)
  refine ⟨hR, ?_, ?_, ?_⟩
  · linear_combination 2 * (hS + hT + hU)
  · linear_combination 2 / 3 * (hS + hT + hU) - 2 * hU
  · linear_combination 2 / 3 * (hS + hT + hU) - 2 * hT

end main

public section

variable (hM : g K.p K.p ≠ 0) (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0)
  (hP : SpectatorPlane g K) (hsign : 0 < g hP.e₁ hP.e₁ * g hP.e₂ hP.e₂)
include hSymm hQ2 hpq hM hTT hsign

/-- **Uniqueness of the tensor structure functions.** Two choices of `b₁`, `b₂`, `b₃`, `b₄` give the
same hadronic tensor for every tensor polarization only if they agree. -/
theorem domRestrict_fromB1B2B3B4_inj {b₁ b₂ b₃ b₄ b₁' b₂' b₃' b₄' : ℝ} :
    (fromB1B2B3B4 g K b₁ b₂ b₃ b₄).domRestrict (g.tracelessSelfAdjointSubmodule K.p) =
        (fromB1B2B3B4 g K b₁' b₂' b₃' b₄').domRestrict _ ↔
      b₁ = b₁' ∧ b₂ = b₂' ∧ b₃ = b₃' ∧ b₄ = b₄' :=
  ⟨eq_of_fromB1B2B3B4_eq hSymm hQ2 hpq hM hTT (hP.equalizeNorms hsign)
    (by simpa using (hP.toSpectatorPair.equalizeNorms_self_eq hsign).symm),
    by rintro ⟨rfl, rfl, rfl, rfl⟩; rfl⟩

/-- **Completeness of the four tensor structures.** A family of tensors linear in the tensor
polarization of a spin-one target that is covariant, conserved and symmetric is given by unique
structure functions `b₁`, `b₂`, `b₃`, `b₄`. -/
theorem existsUnique_eq_domRestrict_fromB1B2B3B4
    {Φ : g.tracelessSelfAdjointSubmodule K.p →ₗ[ℝ] Bilin V}
    (hΦ : Φ ∈ tensorPolarizedFamilies g K) :
    ∃! b : ℝ × ℝ × ℝ × ℝ, Φ = (fromB1B2B3B4 g K b.1 b.2.1 b.2.2.1 b.2.2.2).domRestrict _ := by
  obtain ⟨b₁, b₂, b₃, b₄, h⟩ := exists_eq_fromB1B2B3B4 hSymm hQ2 hpq hM hTT
    (hP.equalizeNorms hsign)
    (by simpa using (hP.toSpectatorPair.equalizeNorms_self_eq hsign).symm) hΦ
  refine ⟨(b₁, b₂, b₃, b₄), h, fun b hb => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (domRestrict_fromB1B2B3B4_inj hSymm hQ2 hpq hM hTT hP hsign).mp
    (hb.symm.trans h)
  exact Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃ h₄))

/-- **A spin-one target has four tensor structure functions**: the covariant, conserved and
symmetric tensors linear in the tensor polarization form a space of dimension four. -/
theorem finrank_tensorPolarizedFamilies :
    Module.finrank ℝ (tensorPolarizedFamilies g K) = 4 := by
  let L : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] tensorPolarizedFamilies g K :=
    { toFun b := ⟨_, domRestrict_fromB1B2B3B4_mem hSymm hQ2 b.1 b.2.1 b.2.2.1 b.2.2.2⟩
      map_add' b b' := by
        ext A v w
        simp [fromB1B2B3B4_apply]
        ring
      map_smul' c b := by
        ext A v w
        simp [fromB1B2B3B4_apply]
        ring }
  have hL : Function.Bijective L := (Function.bijective_iff_existsUnique L).mpr fun Φ => by
    obtain ⟨b, hb, huniq⟩ :=
      existsUnique_eq_domRestrict_fromB1B2B3B4 hSymm hQ2 hpq hM hTT hP hsign Φ.property
    exact ⟨b, Subtype.ext hb.symm, fun b' hb' => huniq b' (congrArg Subtype.val hb').symm⟩
  rw [← (LinearEquiv.ofBijective L hL).finrank_eq]
  simp

end

/-! ### Witness -/

public section

namespace Witness

open Kinematics.Witness (gFour gFour_isSymm)
open Tensors.Hadronic.Witness (kFour spectatorPlaneFour)

/-- On the four-dimensional witness kinematics there are four tensor structure functions. -/
theorem finrank_tensorPolarizedFamilies_kFour :
    Module.finrank ℝ (tensorPolarizedFamilies gFour kFour) = 4 :=
  finrank_tensorPolarizedFamilies gFour_isSymm (by simp) (by norm_num) (by norm_num) (by simp)
    spectatorPlaneFour (by simp)

/-- A triad of polarization vectors for the witness target momentum `p = (1, 0, 0, -4/5)`, of mass
`M = 3/5`, whose third vector lies in the plane of `p` and `q`. -/
def polarizationTriadFour : PolarizationTriad gFour kFour.p where
  e := ![![0, 3 / 5, 0, 0], ![0, 0, 3 / 5, 0], ![4 / 5, 0, 0, -1]]
  p_orthogonal i := by fin_cases i <;> norm_num
  pairing i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The third vector of `polarizationTriadFour` is a quantization axis along the probe. -/
lemma q_mem_span_polarizationTriadFour :
    kFour.q ∈ Submodule.span ℝ {kFour.p, polarizationTriadFour.e 2} :=
  Submodule.mem_span_pair.mpr ⟨20 / 9, -(25 / 9), by
    ext i
    fin_cases i <;> norm_num [polarizationTriadFour]⟩

-- The combination of spin projections that measures `b₁`, at `M² = 9/25`, `Q² = 1`, `p·q = 4/5`.
example (b₁ b₂ b₃ b₄ : ℝ) :
    let W (k : Fin 3) := fromB1B2B3B4 gFour kFour b₁ b₂ b₃ b₄
      (polarizationTriadFour.tensorPolarization (Matrix.single k k 1))
    let e := polarizationTriadFour.e 0
    (W 2 e e - (W 0 e e + W 1 e e) / 2) / kFour.M2 gFour =
      25 / 16 * b₁ - 9 / 20 * (b₂ / 6 - b₃ / 2) := by
  intro W e
  rw [fromB1B2B3B4_zero_projection_sub_average polarizationTriadFour gFour_isSymm (by norm_num)
    (by norm_num) (by simp) q_mem_span_polarizationTriadFour _ _ _ _ (by decide)]
  norm_num [Kinematics.DisKinematics.M2_def, Kinematics.DisKinematics.Q2_def]

end Witness

end

end EpsilonEridani.Particles.Nuclei.SpinOne
