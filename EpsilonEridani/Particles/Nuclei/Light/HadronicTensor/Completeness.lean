/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Nuclei.Light.HadronicTensor.Basic
public import EpsilonEridani.QFT.Scattering.DIS.Tensors.Spectators
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Orthogonal.Expansion
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.TracelessProduct

/-!
# A spin-one target has exactly four tensor structure functions

The part of the hadronic tensor of a spin-one target that is linear in the tensor polarization `A`
is a family `A ↦ W(A)` that is covariant under the isometries fixing the target momentum `p` and
the probe momentum `q`, conserved, and symmetric. This file shows that every such family is
`fromB1B2B3B4 g K b₁ b₂ b₃ b₄` for exactly one choice of the four Hoodbhoy-Jaffe-Manohar structure
functions, so that the space of these families has dimension four.

Let `T(v, w) = g (A v) w` be the polarization as a tensor, `p_T` the transverse target momentum,
`z` the part of `q` orthogonal to `p`, and `e₁`, `e₂` the two spectator directions. A covariant,
conserved and symmetric family is given by four constants `α`, `β`, `γ`, `δ`:

  `W(p_T, p_T) = α T(z, z)`,  `W(p_T, eᵢ) = β T(z, eᵢ)`,
  `W(eᵢ, eⱼ) = γ g(eᵢ, eⱼ) T(z, z) + δ T(eᵢ, eⱼ)`,

and the structure functions are linear combinations of these constants, with coefficients that
depend on the invariants of `p` and `q`.

For a physical target and probe the two spectator norms have the same sign, and the number four
can be read off from the helicities under rotations of the spectator plane. The tensor
polarizations contain the helicities `0`, `±1` and `±2` once each, while the symmetric conserved
tensors contain the helicity `0` twice and the helicities `±1` and `±2` once each. A covariant and
parity-conserving family is therefore fixed by `2 + 1 + 1` numbers. When the spectator norms have
opposite signs, boosts take the place of these rotations and there is no helicity, but the
description by `α`, `β`, `γ`, `δ` still holds.

## Main results

* `tensorNumeratorsEquiv`: the coefficients of the four numerators, the structures without their
  powers of `p·q`, numerical factors and signs, are linear coordinates on these families.
* `finrank_tensorPolarizedFamilies`: these families form a space of dimension four.
* `tensorStructureFunctionsEquiv`: the structure functions `b₁`, `b₂`, `b₃`, `b₄` are linear
  coordinates on these families.
* `existsUnique_eq_domRestrict_fromB1B2B3B4`: every covariant, conserved, symmetric family has
  unique structure functions `b₁`, `b₂`, `b₃`, `b₄`.
* `domRestrict_fromB1B2B3B4_inj`: the family determines the four structure functions.
* `Witness.finrank_tensorPolarizedFamilies_kFour`: the hypotheses of the dimension count hold on
  explicit kinematics in four-dimensional Minkowski space.

The hypotheses are that `V` has dimension four, that `g` is symmetric and nondegenerate, and
`q² ≠ 0`, `p² ≠ 0`, `p_T² ≠ 0`. The norms of the two spectator directions may have either sign, so
the result does not depend on the signature of the metric. The structure functions are normalized
with powers of `p·q`, so statements about them need `p·q ≠ 0` in addition; the dimension count does
not.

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

/-! ### Frames adapted to the target and probe momenta -/

/-- An orthogonal basis `p, z, e₁, e₂` of non-null vectors, with `p` the target momentum. -/
private structure AdaptedFrame (g : Bilin V) (K : DisKinematics V) (z e₁ e₂ : V) : Prop where
  symm : g.IsSymm
  pz : g K.p z = 0
  p₁ : g K.p e₁ = 0
  p₂ : g K.p e₂ = 0
  z₁ : g z e₁ = 0
  z₂ : g z e₂ = 0
  e₁₂ : g e₁ e₂ = 0
  pp : g K.p K.p ≠ 0
  zz : g z z ≠ 0
  n₁ : g e₁ e₁ ≠ 0
  n₂ : g e₂ e₂ ≠ 0
  finrank : Module.finrank ℝ V = 4

/-- An adapted frame in which `e₁`, `e₂` are spectators, together with a further vector `t`, such
that the kinematic stabilizer fixes `z` and `t`. -/
private structure CovariantFrame (g : Bilin V) (K : DisKinematics V) (z t e₁ e₂ : V) : Prop
    extends AdaptedFrame g K z e₁ e₂ where
  q₁ : g K.q e₁ = 0
  q₂ : g K.q e₂ = 0
  fix_z : ∀ f, IsKinematicStabilizer g K f → f z = z
  fix_t : ∀ f, IsKinematicStabilizer g K f → f t = t

namespace AdaptedFrame

variable {z e₁ e₂ : V} (F : AdaptedFrame g K z e₁ e₂)
include F

private lemma e₂₁ : g e₂ e₁ = 0 := by rw [F.symm.eq, F.e₁₂]

/-- The two spectators of an adapted frame play the same role. -/
private lemma swap : AdaptedFrame g K z e₂ e₁ where
  symm := F.symm
  pz := F.pz
  p₁ := F.p₂
  p₂ := F.p₁
  z₁ := F.z₂
  z₂ := F.z₁
  e₁₂ := F.e₂₁
  pp := F.pp
  zz := F.zz
  n₁ := F.n₂
  n₂ := F.n₁
  finrank := F.finrank

private lemma iIsOrtho : g.iIsOrtho ![K.p, z, e₁, e₂] := by
  refine LinearMap.BilinForm.iIsOrtho_def.mpr fun i j hij => ?_
  fin_cases i <;> fin_cases j <;>
    simp [F.pz, F.p₁, F.p₂, F.z₁, F.z₂, F.e₁₂, F.e₂₁, F.symm.eq _ K.p, F.symm.eq _ z] at hij ⊢

private lemma apply_self_ne_zero (i : Fin 4) :
    g (![K.p, z, e₁, e₂] i) (![K.p, z, e₁, e₂] i) ≠ 0 := by
  fin_cases i
  exacts [F.pp, F.zz, F.n₁, F.n₂]

private lemma exists_basis : ∃ b : Module.Basis (Fin 4) ℝ V, ⇑b = ![K.p, z, e₁, e₂] :=
  F.iIsOrtho.exists_basis_coe_eq F.apply_self_ne_zero (by rw [F.finrank, Fintype.card_fin])

private lemma trace_eq (A : End ℝ V) : LinearMap.trace ℝ V A = g K.p (A K.p) / g K.p K.p
    + g z (A z) / g z z + g e₁ (A e₁) / g e₁ e₁ + g e₂ (A e₂) / g e₂ e₂ := by
  obtain ⟨b, hb⟩ := F.exists_basis
  have h := LinearMap.BilinForm.iIsOrtho.trace_eq_sum_div (b := b) (hb ▸ F.iIsOrtho)
    (hb ▸ F.apply_self_ne_zero) A
  simpa [hb, Fin.sum_univ_four] using h

/-- The symmetric traceless product of two vectors orthogonal to the target momentum is a tensor
polarization. -/
private lemma tracelessProduct_mem_tracelessSelfAdjointSubmodule {a b : V} (ha : g K.p a = 0)
    (hb : g K.p b = 0) : g.tracelessProduct K.p a b ∈ g.tracelessSelfAdjointSubmodule K.p := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by rw [F.finrank]; norm_num)
  exact LinearMap.BilinForm.tracelessProduct_mem_tracelessSelfAdjointSubmodule F.symm F.pp
    (by rw [F.finrank]; norm_num) ha hb

end AdaptedFrame

namespace CovariantFrame

variable {z t e₁ e₂ : V} (F : CovariantFrame g K z t e₁ e₂)
include F

private lemma swap : CovariantFrame g K z t e₂ e₁ where
  toAdaptedFrame := F.toAdaptedFrame.swap
  q₁ := F.q₂
  q₂ := F.q₁
  fix_z := F.fix_z
  fix_t := F.fix_t

variable {A : End ℝ V} (hA : A ∈ g.tracelessSelfAdjointSubmodule K.p)
include hA

private lemma trace_relation :
    g (A z) z / g z z + g (A e₁) e₁ / g e₁ e₁ + g (A e₂) e₂ / g e₂ e₂ = 0 := by
  obtain ⟨-, htr, h0⟩ := LinearMap.BilinForm.mem_tracelessSelfAdjointSubmodule_iff.mp hA
  rw [F.trace_eq, h0] at htr
  simpa [F.symm.eq] using htr

/-- A tensor polarization in terms of its components in an adapted frame. -/
private lemma eq_sum : A = (g (A z) z / g z z ^ 2) • g.tracelessProduct K.p z z
      + (g (A e₁) e₁ / g e₁ e₁ ^ 2) • g.tracelessProduct K.p e₁ e₁
      + (g (A e₂) e₂ / g e₂ e₂ ^ 2) • g.tracelessProduct K.p e₂ e₂
      + (2 * g (A z) e₁ / (g z z * g e₁ e₁)) • g.tracelessProduct K.p z e₁
      + (2 * g (A z) e₂ / (g z z * g e₂ e₂)) • g.tracelessProduct K.p z e₂
      + (2 * g (A e₁) e₂ / (g e₁ e₁ * g e₂ e₂)) • g.tracelessProduct K.p e₁ e₂ := by
  obtain ⟨hsa, -, -⟩ := LinearMap.BilinForm.mem_tracelessSelfAdjointSubmodule_iff.mp hA
  have h1z : g (A e₁) z = g (A z) e₁ := by rw [hsa, F.symm.eq]
  have h2z : g (A e₂) z = g (A z) e₂ := by rw [hsa, F.symm.eq]
  have h21 : g (A e₂) e₁ = g (A e₁) e₂ := by rw [hsa, F.symm.eq]
  obtain ⟨b, hb⟩ := F.exists_basis
  have h := LinearMap.BilinForm.iIsOrtho.eq_sum_erase_smul_tracelessProduct (b := b) (i₀ := 0)
    (hb ▸ F.iIsOrtho) (hb ▸ F.apply_self_ne_zero) (by simpa [hb] using hA)
  -- The erased index set of `Fin 4` at `0` is the three-element set `{1, 2, 3}`.
  have hset : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  rw [hset] at h
  simp only [hb, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, Matrix.cons_val, h1z, h2z, h21,
    LinearMap.BilinForm.tracelessProduct_comm F.symm _ e₁ z,
    LinearMap.BilinForm.tracelessProduct_comm F.symm _ e₂ z,
    LinearMap.BilinForm.tracelessProduct_comm F.symm _ e₂ e₁] at h
  linear_combination (norm := (match_scalars <;> ring)) h

end CovariantFrame

/-! ### Components of a covariant family -/

/- The only stabilizer elements needed below are the reflections in the spectators `e₁`, `e₂`
(`exists_sign`) and in two directions `e₁ + c e₂` that mix them (`exists_mix`). -/

section Covariance

variable {z t e₁ e₂ : V} (F : CovariantFrame g K z t e₁ e₂) {Φ : End ℝ V →ₗ[ℝ] Bilin V}
  (hcov : ∀ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K f →
    ∀ a b, g K.p a = 0 → g K.p b = 0 → ∀ v w,
      Φ (g.tracelessProduct K.p (f a) (f b)) (f v) (f w) = Φ (g.tracelessProduct K.p a b) v w)

section

include hcov

/-- A component that a stabilizer element reverses vanishes. -/
private lemma apply_eq_zero_of_sign {f : V →ₗ[ℝ] V} (hf : IsKinematicStabilizer g K f)
    {a b v w : V} {ca cb cv cw : ℝ} (hfa : f a = ca • a) (hfb : f b = cb • b)
    (hfv : f v = cv • v) (hfw : f w = cw • w) (ha : g K.p a = 0) (hb : g K.p b = 0)
    (hc : ca * cb * (cv * cw) = -1) : Φ (g.tracelessProduct K.p a b) v w = 0 := by
  have h := hcov f hf a b ha hb v w
  rw [hfa, hfb, hfv, hfw] at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  linear_combination (Φ (g.tracelessProduct K.p a b) v w / 2) * hc - h / 2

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
  · rw [g.reflection_apply_self _ F.n₁, neg_one_smul]
  · rw [g.reflection_apply_of_orthogonal _ _ F.e₁₂, one_smul]

/-- The reflection in `e₁ + c e₂`, which mixes the two spectators. -/
private lemma exists_mix {c m : ℝ} (hc : c ^ 2 * g e₂ e₂ = m * g e₁ e₁) (hm : 1 + m ≠ 0) :
    ∃ f, IsKinematicStabilizer g K f ∧
      f e₁ = ((m - 1) / (1 + m)) • e₁ + (-(2 * c) / (1 + m)) • e₂ := by
  have h₁ := F.n₁
  refine ⟨g.reflection (e₁ + c • e₂), g.isPairStabilizer_reflection F.symm _
    (by rw [F.symm.eq]; simp [F.p₁, F.p₂]) (by rw [F.symm.eq]; simp [F.q₁, F.q₂]), ?_⟩
  have hN : g (e₁ + c • e₂) (e₁ + c • e₂) = (1 + m) * g e₁ e₁ := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, F.e₁₂,
      F.e₂₁]
    linear_combination hc
  have h : g (e₁ + c • e₂) e₁ = g e₁ e₁ := by simp [F.e₂₁]
  rw [g.reflection_apply, hN, h]
  match_scalars <;> field_simp
  ring

/-- Two stabilizer elements that mix the spectators by different amounts: the reflections in
`e₁ + 2 c e₂` and `e₁ + 3 c e₂`, with `c` chosen so that `c e₂` has the norm of `e₁` up to sign. -/
private lemma exists_mix_pair : ∃ f f' : V →ₗ[ℝ] V, ∃ a b a' b' : ℝ,
    (IsKinematicStabilizer g K f ∧ f e₁ = a • e₁ + b • e₂) ∧
    (IsKinematicStabilizer g K f' ∧ f' e₁ = a' • e₁ + b' • e₂) ∧
    a ^ 2 ≠ 1 ∧ a' ^ 2 ≠ 1 ∧ a ^ 2 ≠ a' ^ 2 := by
  have h₂ := F.n₂
  have hs : √|g e₁ e₁ / g e₂ e₂| ^ 2 * g e₂ e₂ = g e₁ e₁ ∨
      √|g e₁ e₁ / g e₂ e₂| ^ 2 * g e₂ e₂ = -g e₁ e₁ := by
    rw [Real.sq_sqrt (abs_nonneg _)]
    rcases abs_choice (g e₁ e₁ / g e₂ e₂) with h | h <;> rw [h]
    · exact .inl (div_mul_cancel₀ _ h₂)
    · exact .inr (by rw [neg_mul, div_mul_cancel₀ _ h₂])
  set c := √|g e₁ e₁ / g e₂ e₂|
  rcases hs with hs | hs
  · obtain ⟨f, hf, h⟩ := exists_mix F (c := 2 * c) (m := 4) (by linear_combination 4 * hs)
      (by norm_num)
    obtain ⟨f', hf', h'⟩ := exists_mix F (c := 3 * c) (m := 9) (by linear_combination 9 * hs)
      (by norm_num)
    exact ⟨f, f', _, _, _, _, ⟨hf, h⟩, ⟨hf', h'⟩, by norm_num, by norm_num, by norm_num⟩
  · obtain ⟨f, hf, h⟩ := exists_mix F (c := 2 * c) (m := -4) (by linear_combination 4 * hs)
      (by norm_num)
    obtain ⟨f', hf', h'⟩ := exists_mix F (c := 3 * c) (m := -9) (by linear_combination 9 * hs)
      (by norm_num)
    exact ⟨f, f', _, _, _, _, ⟨hf, h⟩, ⟨hf', h'⟩, by norm_num, by norm_num, by norm_num⟩

/-- An isometry preserves the norm of `e₁`, which constrains its components in the plane. -/
private lemma sq_mul_add_sq_mul {f : V →ₗ[ℝ] V} (hf : IsKinematicStabilizer g K f) {a b : ℝ}
    (h : f e₁ = a • e₁ + b • e₂) : a ^ 2 * g e₁ e₁ + b ^ 2 * g e₂ e₂ = g e₁ e₁ := by
  have h' := hf.isOrthogonal e₁ e₁
  rw [h] at h'
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, F.e₁₂,
    F.e₂₁] at h'
  linear_combination h'

/-- A quadratic invariant of the spectator plane is a multiple of the metric. -/
private lemma mul_eq_mul_of_invariant {x y : ℝ}
    (h : ∀ f, IsKinematicStabilizer g K f → ∀ a b : ℝ, f e₁ = a • e₁ + b • e₂ →
      a ^ 2 * x + b ^ 2 * y = x) : y * g e₁ e₁ = x * g e₂ e₂ := by
  obtain ⟨f, -, a, b, -, -, ⟨hf, hfe⟩, -, ha, -⟩ := exists_mix_pair F
  have hN := sq_mul_add_sq_mul F hf hfe
  have hb : b ^ 2 ≠ 0 := fun hb => ha <| mul_right_cancel₀ F.n₁ (by
    linear_combination hN - g e₂ e₂ * hb)
  refine mul_left_cancel₀ hb ?_
  linear_combination g e₁ e₁ * h f hf a b hfe - x * hN

/-- A quartic invariant of the spectator plane, with components `x`, `s`, `y`, is a multiple of the
square of the metric. -/
private lemma mul_sq_eq_and_mul_eq_of_invariant {x s y : ℝ}
    (h : ∀ f, IsKinematicStabilizer g K f → ∀ a b : ℝ, f e₁ = a • e₁ + b • e₂ →
      a ^ 4 * x + a ^ 2 * b ^ 2 * s + b ^ 4 * y = x) :
    y * g e₁ e₁ ^ 2 = x * g e₂ e₂ ^ 2 ∧ s * g e₁ e₁ = 2 * x * g e₂ e₂ := by
  obtain ⟨f, f', a, b, a', b', ⟨hf, hfe⟩, ⟨hf', hfe'⟩, ha, ha', haa'⟩ := exists_mix_pair F
  have key {f : V →ₗ[ℝ] V} (hf : IsKinematicStabilizer g K f) {a b : ℝ}
      (hfe : f e₁ = a • e₁ + b • e₂) (ha : a ^ 2 ≠ 1) :
      a ^ 2 * (s * g e₁ e₁ * g e₂ e₂) + (1 - a ^ 2) * (y * g e₁ e₁ ^ 2)
        = (1 + a ^ 2) * (x * g e₂ e₂ ^ 2) := by
    have hN := sq_mul_add_sq_mul F hf hfe
    refine mul_left_cancel₀ (sub_ne_zero.mpr ha.symm) ?_
    linear_combination g e₂ e₂ ^ 2 * h f hf a b hfe - (a ^ 2 * s * g e₂ e₂
      + y * (b ^ 2 * g e₂ e₂ + (1 - a ^ 2) * g e₁ e₁)) * hN
  have h₁ := key hf hfe ha
  have h₂ := key hf' hfe' ha'
  have hy : y * g e₁ e₁ ^ 2 = x * g e₂ e₂ ^ 2 := by
    refine mul_left_cancel₀ (sub_ne_zero.mpr haa') ?_
    linear_combination a ^ 2 * h₂ - a' ^ 2 * h₁
  refine ⟨hy, mul_right_cancel₀ F.n₂ ?_⟩
  refine mul_left_cancel₀ (sub_ne_zero.mpr haa') ?_
  linear_combination h₁ - h₂ + (a ^ 2 - a' ^ 2) * hy

include hcov

variable {A : End ℝ V}

private lemma apply_t_t (hA : A ∈ g.tracelessSelfAdjointSubmodule K.p) :
    Φ A t t = (Φ (g.tracelessProduct K.p z z) t t / g z z ^ 2
      - Φ (g.tracelessProduct K.p e₁ e₁) t t / (g z z * g e₁ e₁)) * g (A z) z := by
  have hzz := F.zz
  have h₁ := F.n₁
  have h₂ := F.n₂
  obtain ⟨f, hf, fz, ft, f₁, f₂⟩ := exists_sign F
  obtain ⟨f', hf', fz', ft', f₂', f₁'⟩ := exists_sign F.swap
  have h₁₂ := apply_eq_zero_of_sign hcov hf f₁ f₂ ft ft F.p₁ F.p₂ (by norm_num)
  have hinv := mul_eq_mul_of_invariant F (x := Φ (g.tracelessProduct K.p e₁ e₁) t t)
      (y := Φ (g.tracelessProduct K.p e₂ e₂) t t) fun r hr a b h => by
    have := hcov r hr e₁ e₁ F.p₁ F.p₁ t t
    rw [h, F.fix_t r hr] at this
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.BilinForm.tracelessProduct_comm F.symm _ e₂ e₁, h₁₂] at this
    linear_combination this
  have htr := F.trace_relation hA
  conv_lhs => rw [F.eq_sum hA]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h₁₂,
    apply_eq_zero_of_sign hcov hf fz f₁ ft ft F.pz F.p₁ (by norm_num),
    apply_eq_zero_of_sign hcov hf' fz' f₂' ft' ft' F.pz F.p₂ (by norm_num)]
  rw [eq_div_of_mul_eq h₁ hinv]
  linear_combination (norm := (field_simp; ring))
    Φ (g.tracelessProduct K.p e₁ e₁) t t / g e₁ e₁ * htr

private lemma apply_t_e₁ (hA : A ∈ g.tracelessSelfAdjointSubmodule K.p) :
    Φ A t e₁ = 2 * Φ (g.tracelessProduct K.p z e₁) t e₁ / (g z z * g e₁ e₁) * g (A z) e₁ := by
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

/-- The components on `(t, e₁)` and `(t, e₂)` are related as the norms of `e₁` and `e₂`. -/
private lemma apply_t_e₂_mul_eq : Φ (g.tracelessProduct K.p z e₂) t e₂ * g e₁ e₁ =
    Φ (g.tracelessProduct K.p z e₁) t e₁ * g e₂ e₂ := by
  obtain ⟨f, hf, fz, ft, f₁, f₂⟩ := exists_sign F
  refine mul_eq_mul_of_invariant F fun r hr a b h => ?_
  have := hcov r hr z e₁ F.pz F.p₁ t e₁
  rw [h, F.fix_t r hr, F.fix_z r hr] at this
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    apply_eq_zero_of_sign hcov hf fz f₁ ft f₂ F.pz F.p₁ (by norm_num),
    apply_eq_zero_of_sign hcov hf fz f₂ ft f₁ F.pz F.p₂ (by norm_num)] at this
  linear_combination this

/-- The components on the spectators of the polarization along `z` are related as the norms. -/
private lemma apply_e₂_e₂_mul_eq : Φ (g.tracelessProduct K.p z z) e₂ e₂ * g e₁ e₁ =
    Φ (g.tracelessProduct K.p z z) e₁ e₁ * g e₂ e₂ := by
  obtain ⟨f, hf, fz, ft, f₁, f₂⟩ := exists_sign F
  refine mul_eq_mul_of_invariant F fun r hr a b h => ?_
  have := hcov r hr z z F.pz F.pz e₁ e₁
  rw [h, F.fix_z r hr] at this
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    apply_eq_zero_of_sign hcov hf fz fz f₁ f₂ F.pz F.pz (by norm_num),
    apply_eq_zero_of_sign hcov hf fz fz f₂ f₁ F.pz F.pz (by norm_num)] at this
  linear_combination this

private lemma apply_e₁_e₁ (hA : A ∈ g.tracelessSelfAdjointSubmodule K.p) :
    Φ A e₁ e₁ = (Φ (g.tracelessProduct K.p z z) e₁ e₁ / g z z ^ 2
        - Φ (g.tracelessProduct K.p e₂ e₂) e₁ e₁ / (g z z * g e₂ e₂)) * g (A z) z
      + (Φ (g.tracelessProduct K.p e₁ e₁) e₁ e₁ / g e₁ e₁ ^ 2
        - Φ (g.tracelessProduct K.p e₂ e₂) e₁ e₁ / (g e₁ e₁ * g e₂ e₂)) * g (A e₁) e₁ := by
  have hzz := F.zz
  have h₁ := F.n₁
  have h₂ := F.n₂
  obtain ⟨f, hf, fz, ft, f₁, f₂⟩ := exists_sign F
  obtain ⟨f', hf', fz', ft', f₂', f₁'⟩ := exists_sign F.swap
  have htr := F.trace_relation hA
  conv_lhs => rw [F.eq_sum hA]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    apply_eq_zero_of_sign hcov hf fz f₁ f₁ f₁ F.pz F.p₁ (by norm_num),
    apply_eq_zero_of_sign hcov hf' fz' f₂' f₁' f₁' F.pz F.p₂ (by norm_num),
    apply_eq_zero_of_sign hcov hf f₁ f₂ f₁ f₁ F.p₁ F.p₂ (by norm_num)]
  linear_combination (norm := (field_simp; ring))
    Φ (g.tracelessProduct K.p e₂ e₂) e₁ e₁ / g e₂ e₂ * htr

private lemma apply_e₁_e₂ (hA : A ∈ g.tracelessSelfAdjointSubmodule K.p) :
    Φ A e₁ e₂ =
      2 * Φ (g.tracelessProduct K.p e₁ e₂) e₁ e₂ / (g e₁ e₁ * g e₂ e₂) * g (A e₁) e₂ := by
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

/-- The components with all four indices on the spectators, for a symmetric family: the two
exchanged components agree, and the normalized difference between each diagonal component and the
exchanged one is fixed by the mixed component. -/
private lemma spectator_components_eq (hΦ : ∀ A, (Φ A).IsSymm) :
    Φ (g.tracelessProduct K.p e₂ e₂) e₁ e₁ = Φ (g.tracelessProduct K.p e₁ e₁) e₂ e₂ ∧
    Φ (g.tracelessProduct K.p e₁ e₁) e₁ e₁ / g e₁ e₁ ^ 2
        - Φ (g.tracelessProduct K.p e₂ e₂) e₁ e₁ / (g e₁ e₁ * g e₂ e₂)
      = 2 * Φ (g.tracelessProduct K.p e₁ e₂) e₁ e₂ / (g e₁ e₁ * g e₂ e₂) ∧
    Φ (g.tracelessProduct K.p e₂ e₂) e₂ e₂ / g e₂ e₂ ^ 2
        - Φ (g.tracelessProduct K.p e₁ e₁) e₂ e₂ / (g e₂ e₂ * g e₁ e₁)
      = 2 * Φ (g.tracelessProduct K.p e₁ e₂) e₁ e₂ / (g e₁ e₁ * g e₂ e₂) := by
  have hzz := F.zz
  have h₁ := F.n₁
  have h₂ := F.n₂
  obtain ⟨f, hf, -, -, f₁, f₂⟩ := exists_sign F
  obtain ⟨hy, hs⟩ := mul_sq_eq_and_mul_eq_of_invariant F
      (x := Φ (g.tracelessProduct K.p e₁ e₁) e₁ e₁)
      (s := Φ (g.tracelessProduct K.p e₁ e₁) e₂ e₂ + Φ (g.tracelessProduct K.p e₂ e₂) e₁ e₁
        + 4 * Φ (g.tracelessProduct K.p e₁ e₂) e₁ e₂)
      (y := Φ (g.tracelessProduct K.p e₂ e₂) e₂ e₂) fun r hr a b h => by
    have := hcov r hr e₁ e₁ F.p₁ F.p₁ e₁ e₁
    rw [h] at this
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.BilinForm.tracelessProduct_comm F.symm _ e₂ e₁, (hΦ _).eq e₂ e₁,
      apply_eq_zero_of_sign hcov hf f₁ f₂ f₁ f₁ F.p₁ F.p₂ (by norm_num),
      apply_eq_zero_of_sign hcov hf f₁ f₂ f₂ f₂ F.p₁ F.p₂ (by norm_num),
      apply_eq_zero_of_sign hcov hf f₁ f₁ f₁ f₂ F.p₁ F.p₁ (by norm_num),
      apply_eq_zero_of_sign hcov hf f₂ f₂ f₁ f₂ F.p₂ F.p₂ (by norm_num)] at this
    linear_combination this
  -- Weighted by the inverse norms, the traceless squares of `z`, `e₁`, `e₂` add up to zero, which
  -- relates the exchanged components.
  have hsq : (g z z)⁻¹ • g.tracelessProduct K.p z z + (g e₁ e₁)⁻¹ • g.tracelessProduct K.p e₁ e₁
      + (g e₂ e₂)⁻¹ • g.tracelessProduct K.p e₂ e₂ = 0 := by
    obtain ⟨b, hb⟩ := F.exists_basis
    have h := LinearMap.BilinForm.iIsOrtho.sum_erase_inv_smul_tracelessProduct_self (b := b)
      (hb ▸ F.iIsOrtho) (hb ▸ F.apply_self_ne_zero) (by rw [F.finrank]; norm_num) 0
    simpa [hb, Finset.sum_erase_eq_sub, Fin.sum_univ_four, add_assoc] using h
  have hsum (v : V) := LinearMap.congr_fun₂ (congrArg Φ hsq) v v
  simp only [map_add, map_smul, map_zero, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.zero_apply] at hsum
  have hz := apply_e₂_e₂_mul_eq F hcov
  have hs₁ := hsum e₁
  have hs₂ := hsum e₂
  have hex : Φ (g.tracelessProduct K.p e₂ e₂) e₁ e₁ = Φ (g.tracelessProduct K.p e₁ e₁) e₂ e₂ := by
    linear_combination (norm := (field_simp; ring)) g e₂ e₂ * hs₁ - g e₁ e₁ * hs₂
      + (g z z)⁻¹ * hz + (g e₁ e₁ * g e₂ e₂)⁻¹ * hy
  refine ⟨hex, ?_, ?_⟩
  · linear_combination (norm := (field_simp; ring))
      -(2 * g e₁ e₁ ^ 2 * g e₂ e₂)⁻¹ * hs - (2 * g e₁ e₁ * g e₂ e₂)⁻¹ * hex
  · linear_combination (norm := (field_simp; ring)) (g e₁ e₁ ^ 2 * g e₂ e₂ ^ 2)⁻¹ * hy
      - (2 * g e₁ e₁ ^ 2 * g e₂ e₂)⁻¹ * hs + (2 * g e₁ e₁ * g e₂ e₂)⁻¹ * hex

/-- Covariance leaves four constants: the components of the family on `t` and the two spectators
are multiples of the corresponding components of the polarization and the metric. -/
private lemma exists_components (hΦ : ∀ A, (Φ A).IsSymm) :
    ∃ α β γ δ : ℝ, ∀ A ∈ g.tracelessSelfAdjointSubmodule K.p,
    Φ A t t = α * g (A z) z ∧ Φ A t e₁ = β * g (A z) e₁ ∧ Φ A t e₂ = β * g (A z) e₂ ∧
    Φ A e₁ e₁ = γ * g e₁ e₁ * g (A z) z + δ * g (A e₁) e₁ ∧
    Φ A e₂ e₂ = γ * g e₂ e₂ * g (A z) z + δ * g (A e₂) e₂ ∧ Φ A e₁ e₂ = δ * g (A e₁) e₂ := by
  have hzz := F.zz
  have h₁ := F.n₁
  have h₂ := F.n₂
  obtain ⟨hex, hδ₁, hδ₂⟩ := spectator_components_eq F hcov hΦ
  refine ⟨_, _, (Φ (g.tracelessProduct K.p z z) e₁ e₁ / g z z ^ 2
      - Φ (g.tracelessProduct K.p e₂ e₂) e₁ e₁ / (g z z * g e₂ e₂)) / g e₁ e₁, _, fun A hA =>
    ⟨apply_t_t F hcov hA, apply_t_e₁ F hcov hA, ?_, ?_, ?_, apply_e₁_e₂ F hcov hA⟩⟩
  · rw [apply_t_e₁ F.swap hcov hA, eq_div_of_mul_eq h₁ (apply_t_e₂_mul_eq F hcov)]
    field_simp
  · rw [apply_e₁_e₁ F hcov hA, hδ₁, div_mul_cancel₀ _ h₁]
  · rw [apply_e₁_e₁ F.swap hcov hA, hδ₂, eq_div_of_mul_eq h₁ (apply_e₂_e₂_mul_eq F hcov), hex]
    field_simp

omit hcov in
/-- The components of a covariant family of tensors on `t` and the two spectators are multiples of
the corresponding components of the polarization. -/
private lemma exists_components_of_mem {Φ : g.tracelessSelfAdjointSubmodule K.p →ₗ[ℝ] Bilin V}
    (hΦ : Φ ∈ tensorPolarizedFamilies g K) :
    ∃ α β γ δ : ℝ, ∀ (A : End ℝ V) (hA : A ∈ g.tracelessSelfAdjointSubmodule K.p),
      Φ ⟨A, hA⟩ t t = α * g (A z) z ∧
      Φ ⟨A, hA⟩ t e₁ = β * g (A z) e₁ ∧ Φ ⟨A, hA⟩ t e₂ = β * g (A z) e₂ ∧
      Φ ⟨A, hA⟩ e₁ e₁ = γ * g e₁ e₁ * g (A z) z + δ * g (A e₁) e₁ ∧
      Φ ⟨A, hA⟩ e₂ e₂ = γ * g e₂ e₂ * g (A z) z + δ * g (A e₂) e₂ ∧
      Φ ⟨A, hA⟩ e₁ e₂ = δ * g (A e₁) e₂ := by
  -- Extend the family to all endomorphisms.
  obtain ⟨π, hπ⟩ := (g.tracelessSelfAdjointSubmodule K.p).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  have hπ' (A : End ℝ V) (hA : A ∈ g.tracelessSelfAdjointSubmodule K.p) :
      (Φ ∘ₗ π) A = Φ ⟨A, hA⟩ := by
    have h : π A = ⟨A, hA⟩ := by
      simpa only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] using
        LinearMap.congr_fun hπ ⟨A, hA⟩
    rw [LinearMap.comp_apply, h]
  have hcov' : ∀ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K f →
      ∀ a b, g K.p a = 0 → g K.p b = 0 → ∀ v w,
        (Φ ∘ₗ π) (g.tracelessProduct K.p (f a) (f b)) (f v) (f w) =
          (Φ ∘ₗ π) (g.tracelessProduct K.p a b) v w := fun f hf a b ha hb v w => by
    have hf' {c : V} (hc : g K.p c = 0) : g K.p (f c) = 0 := by
      rw [pairing_invariant_of_fixed g K hf hf.fixes_left, hc]
    have hcomp := hf.isOrthogonal.comp_tracelessProduct K.p a b
    rw [hf.fixes_left] at hcomp
    rw [hπ' _ (F.tracelessProduct_mem_tracelessSelfAdjointSubmodule (hf' ha) (hf' hb)),
      hπ' _ (F.tracelessProduct_mem_tracelessSelfAdjointSubmodule ha hb)]
    exact (mem_tensorPolarizedFamilies_iff.mp hΦ).1 f hf ⟨_, _⟩ ⟨_, _⟩ hcomp v w
  obtain ⟨α, β, γ, δ, h⟩ := exists_components F hcov' fun A =>
    (mem_tensorPolarizedFamilies_iff.mp hΦ).2.2 (π A)
  exact ⟨α, β, γ, δ, fun A hA => by simpa only [hπ' A hA] using h A hA⟩

end Covariance

/-! ### Frames from spectator planes -/

/-- A spectator plane gives an adapted frame, whose second vector is the part of `q` orthogonal to
`p`. -/
private lemma adaptedFrame (hP : SpectatorPlane g K) (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0)
    (hM : g K.p K.p ≠ 0) (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) :
    AdaptedFrame g K (g.orthogonalProjectionCompl K.p K.q) hP.e₁ hP.e₂ := by
  refine
    { symm := hSymm, p₁ := hP.p_orthogonal_e₁, p₂ := hP.p_orthogonal_e₂
      z₁ := hP.orthogonalProjectionCompl_orthogonal_e₁
      z₂ := hP.orthogonalProjectionCompl_orthogonal_e₂
      e₁₂ := hP.e₁_orthogonal_e₂, pp := hM
      n₁ := hP.e₁_self_ne_zero, n₂ := hP.e₂_self_ne_zero
      finrank := hP.finrank_eq_four hQ2 hTT, pz := ?_, zz := ?_ }
  · rw [hSymm.eq, g.apply_orthogonalProjectionCompl_eq_zero hM]
  · have h := q_sq_mul_pTransverse_self g K hSymm hQ2
    rw [g.orthogonalProjectionCompl_pairing, hSymm.eq K.q K.p]
    intro h0
    field_simp at h0
    exact mul_ne_zero hQ2 hTT (by linear_combination h + h0)

/-- A spectator plane gives a frame for the covariance argument. -/
private lemma covariantFrame (hP : SpectatorPlane g K) (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0)
    (hM : g K.p K.p ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) :
    CovariantFrame g K (g.orthogonalProjectionCompl K.p K.q) (pTransverse g K) hP.e₁ hP.e₂ where
  toAdaptedFrame := adaptedFrame hP hSymm hQ2 hM hTT
  q₁ := hP.q_orthogonal_e₁
  q₂ := hP.q_orthogonal_e₂
  fix_z f hf := by
    rw [hf.isOrthogonal.map_orthogonalProjectionCompl, hf.fixes_left, hf.fixes_right]
  fix_t _ hf := stabilizer_fixes_pTransverse g K hf

/-- The component on `(q, e₁)` of the tensor polarization built from `z` and `e₁`. -/
private lemma AdaptedFrame.apply_tracelessProduct_spectator {e₁ e₂ : V}
    (F : AdaptedFrame g K (g.orthogonalProjectionCompl K.p K.q) e₁ e₂) :
    g (g.tracelessProduct K.p (g.orthogonalProjectionCompl K.p K.q) e₁ K.q) e₁ =
      g (g.orthogonalProjectionCompl K.p K.q) (g.orthogonalProjectionCompl K.p K.q) * g e₁ e₁
        / 2 := by
  have hA := F.tracelessProduct_mem_tracelessSelfAdjointSubmodule F.pz F.p₁
  obtain ⟨-, -, h0⟩ := LinearMap.BilinForm.mem_tracelessSelfAdjointSubmodule_iff.mp hA
  rw [← g.map_orthogonalProjectionCompl_of_map_eq_zero h0 K.q,
    LinearMap.BilinForm.apply_tracelessProduct_apply_apply, F.symm.eq e₁, F.z₁]
  ring

/-- The component on `(q, q)` of the tensor polarization built from `z` twice. -/
private lemma AdaptedFrame.apply_tracelessProduct_self {e₁ e₂ : V}
    (F : AdaptedFrame g K (g.orthogonalProjectionCompl K.p K.q) e₁ e₂) :
    g (g.tracelessProduct K.p (g.orthogonalProjectionCompl K.p K.q)
        (g.orthogonalProjectionCompl K.p K.q) K.q) K.q = 2 / 3 *
      g (g.orthogonalProjectionCompl K.p K.q) (g.orthogonalProjectionCompl K.p K.q) ^ 2 := by
  have hA := F.tracelessProduct_mem_tracelessSelfAdjointSubmodule F.pz F.pz
  obtain ⟨hsa, -, h0⟩ := LinearMap.BilinForm.mem_tracelessSelfAdjointSubmodule_iff.mp hA
  rw [← g.apply_apply_orthogonalProjectionCompl_of_isSelfAdjoint hsa h0 K.q K.q,
    LinearMap.BilinForm.apply_tracelessProduct_apply_apply, F.finrank, F.pz]
  norm_num
  ring

/-! ### The coefficients of the four structures -/

/-- The coefficients in the components of `fromTensorNumerators`, with `τ = p_T²` and
`ρ = p·q / q²`, take any four values. -/
private lemma exists_components_eq (α β γ δ ρ : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    ∃ x₁ x₂ x₃ x₄ : ℝ, -x₁ * τ + x₂ * τ ^ 2 - 2 * x₃ * τ * ρ + x₄ * ρ ^ 2 = α ∧
      x₃ * τ - x₄ * ρ = β ∧ -x₁ = γ ∧ x₄ = δ := by
  refine ⟨-γ, (α - γ * τ + 2 * (β + δ * ρ) * ρ - δ * ρ ^ 2) / τ ^ 2, (β + δ * ρ) / τ, δ,
    ?_, ?_, neg_neg γ, rfl⟩ <;>
  · field_simp
    ring

/-- The normalization of Hoodbhoy, Jaffe and Manohar as a change of coordinates, with `ν = p·q`: the
coefficients of the four numerators in terms of `b₁`, `b₂`, `b₃`, `b₄`. -/
private def coefficientsEquiv {ν : ℝ} (hν : ν ≠ 0) :
    (ℝ × ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ × ℝ where
  toFun b := (b.1 / ν ^ 2, (b.2.1 / 6 + b.2.2.1 / 2 + b.2.2.2 / 2) * (2 / ν ^ 3),
    (b.2.1 / 6 - b.2.2.2 / 2) / ν ^ 2, (b.2.1 / 6 - b.2.2.1 / 2) * (2 / ν))
  invFun x := (x.1 * ν ^ 2, x.2.1 * ν ^ 3 + 2 * x.2.2.1 * ν ^ 2 + x.2.2.2 * ν,
    (x.2.1 * ν ^ 3 + 2 * x.2.2.1 * ν ^ 2 - 2 * x.2.2.2 * ν) / 3,
    (x.2.1 * ν ^ 3 - 4 * x.2.2.1 * ν ^ 2 + x.2.2.2 * ν) / 3)
  map_add' b b' := by
    ext <;> simp <;> ring
  map_smul' c b := by
    ext <;> simp <;> ring
  left_inv b := by
    ext <;> simp <;> field_simp <;> ring
  right_inv x := by
    ext <;> simp <;> field_simp <;> ring

private lemma coefficientsEquiv_apply {ν : ℝ} (hν : ν ≠ 0) (b : ℝ × ℝ × ℝ × ℝ) :
    coefficientsEquiv hν b =
      (b.1 / ν ^ 2, (b.2.1 / 6 + b.2.2.1 / 2 + b.2.2.2 / 2) * (2 / ν ^ 3),
        (b.2.1 / 6 - b.2.2.2 / 2) / ν ^ 2, (b.2.1 / 6 - b.2.2.1 / 2) * (2 / ν)) := (rfl)

/-! ### Existence and uniqueness of the coefficients -/

section main

variable (hSymm : g.IsSymm) (hQ2 : g K.q K.q ≠ 0) (hM : g K.p K.p ≠ 0)
  (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) (hP : SpectatorPlane g K)
include hSymm hQ2 hM hTT hP

/-- Every covariant, conserved and symmetric family is a combination of the four numerators. -/
private lemma exists_eq_fromTensorNumerators
    {Φ : g.tracelessSelfAdjointSubmodule K.p →ₗ[ℝ] Bilin V}
    (hΦ : Φ ∈ tensorPolarizedFamilies g K) :
    ∃ x₁ x₂ x₃ x₄ : ℝ, (fromTensorNumerators g K x₁ x₂ x₃ x₄).domRestrict _ = Φ := by
  obtain ⟨α, β, γ, δ, h⟩ :=
    exists_components_of_mem (covariantFrame hP hSymm hQ2 hM hTT) hΦ
  obtain ⟨x₁, x₂, x₃, x₄, hα, hβ, hγ, hδ⟩ :=
    exists_components_eq α β γ δ (g K.p K.q / g K.q K.q) hTT
  refine ⟨x₁, x₂, x₃, x₄, LinearMap.ext fun ⟨A, hA⟩ => ?_⟩
  obtain ⟨-, hcons, hsymm⟩ := mem_tensorPolarizedFamilies_iff.mp hΦ
  obtain ⟨-, hcons', hsymm'⟩ := mem_tensorPolarizedFamilies_iff.mp
    (domRestrict_fromTensorNumerators_mem_tensorPolarizedFamilies hSymm hQ2 x₁ x₂ x₃ x₄)
  obtain ⟨hsa, -, h0⟩ := LinearMap.BilinForm.mem_tracelessSelfAdjointSubmodule_iff.mp hA
  obtain ⟨htt, ht₁, ht₂, h₁₁, h₂₂, h₁₂⟩ := h A hA
  rw [g.apply_apply_orthogonalProjectionCompl_of_isSelfAdjoint hsa h0] at htt h₁₁ h₂₂
  rw [g.map_orthogonalProjectionCompl_of_map_eq_zero h0] at ht₁ ht₂
  -- Compare the six components that determine a symmetric conserved tensor.
  refine hP.eq_of_isSymm_of_apply_eq (hsymm' _) (hsymm _) (hcons' _) (hcons _) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [htt, LinearMap.domRestrict_apply, fromTensorNumerators_apply_pTransverse_self _ _ _ _ hsa h0
      hSymm, hα]
  · rw [ht₁, LinearMap.domRestrict_apply, fromTensorNumerators_apply_pTransverse_of_spectator _ _ _
      _ h0 hSymm hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁, hβ]
  · rw [ht₂, LinearMap.domRestrict_apply, fromTensorNumerators_apply_pTransverse_of_spectator _ _ _
      _ h0 hSymm hP.q_orthogonal_e₂ hP.pT_orthogonal_e₂, hβ]
  · rw [h₁₁, LinearMap.domRestrict_apply, fromTensorNumerators_apply_of_spectator _ _ _ _ _ hSymm
      hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁ hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁, hδ, hγ]
    ring
  · rw [h₂₂, LinearMap.domRestrict_apply, fromTensorNumerators_apply_of_spectator _ _ _ _ _ hSymm
      hP.q_orthogonal_e₂ hP.pT_orthogonal_e₂ hP.q_orthogonal_e₂ hP.pT_orthogonal_e₂, hδ, hγ]
    ring
  · rw [h₁₂, LinearMap.domRestrict_apply, fromTensorNumerators_apply_of_spectator _ _ _ _ _ hSymm
      hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁ hP.q_orthogonal_e₂ hP.pT_orthogonal_e₂, hδ,
      hP.e₁_orthogonal_e₂, mul_zero, zero_add]

/-- The four numerators are linearly independent on the tensor polarizations. -/
private lemma eq_zero_of_fromTensorNumerators_eq_zero {x₁ x₂ x₃ x₄ : ℝ}
    (h : ∀ A ∈ g.tracelessSelfAdjointSubmodule K.p, fromTensorNumerators g K x₁ x₂ x₃ x₄ A = 0) :
    x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 := by
  have F := adaptedFrame hP hSymm hQ2 hM hTT
  have h₁ := F.n₁
  have h₂ := F.n₂
  -- The component on `(e₁, e₂)` determines `x₄`.
  have hx₄ : x₄ = 0 := by
    have h₁₂ := LinearMap.congr_fun₂
      (h _ (F.tracelessProduct_mem_tracelessSelfAdjointSubmodule F.p₁ F.p₂)) hP.e₁ hP.e₂
    simp only [fromTensorNumerators_apply_of_spectator _ _ _ _ _ hSymm hP.q_orthogonal_e₁
      hP.pT_orthogonal_e₁ hP.q_orthogonal_e₂ hP.pT_orthogonal_e₂, F.e₁₂, mul_zero, zero_add,
      LinearMap.BilinForm.apply_tracelessProduct_apply_apply, LinearMap.zero_apply] at h₁₂
    refine (mul_eq_zero.mp ?_).resolve_right (mul_ne_zero h₁ h₂)
    linear_combination 2 * h₁₂
  -- The component on `(p_T, e₁)` then determines `x₃`.
  have hx₃ : x₃ = 0 := by
    have hA := F.tracelessProduct_mem_tracelessSelfAdjointSubmodule F.pz F.p₁
    have h0 := (LinearMap.BilinForm.mem_tracelessSelfAdjointSubmodule_iff.mp hA).2.2
    have hT₁ := LinearMap.congr_fun₂ (h _ hA) (pTransverse g K) hP.e₁
    rw [fromTensorNumerators_apply_pTransverse_of_spectator _ _ _ _ h0 hSymm hP.q_orthogonal_e₁
      hP.pT_orthogonal_e₁, F.apply_tracelessProduct_spectator, hx₄] at hT₁
    simpa [hTT, F.zz, h₁] using hT₁
  -- The polarization along `z` determines `x₁` and `x₂`.
  have hA := F.tracelessProduct_mem_tracelessSelfAdjointSubmodule F.pz F.pz
  obtain ⟨hsa, -, h0⟩ := LinearMap.BilinForm.mem_tracelessSelfAdjointSubmodule_iff.mp hA
  have hx₁ : x₁ = 0 := by
    have h₁₁ := LinearMap.congr_fun₂ (h _ hA) hP.e₁ hP.e₁
    rw [fromTensorNumerators_apply_of_spectator _ _ _ _ _ hSymm hP.q_orthogonal_e₁
      hP.pT_orthogonal_e₁ hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁, F.apply_tracelessProduct_self,
      hx₄] at h₁₁
    simpa [F.zz, h₁] using h₁₁
  have hx₂ : x₂ = 0 := by
    have hTT' := LinearMap.congr_fun₂ (h _ hA) (pTransverse g K) (pTransverse g K)
    rw [fromTensorNumerators_apply_pTransverse_self _ _ _ _ hsa h0 hSymm,
      F.apply_tracelessProduct_self, hx₁, hx₃, hx₄] at hTT'
    simpa [F.zz, hTT] using hTT'
  exact ⟨hx₁, hx₂, hx₃, hx₄⟩

end main

/-! ### The structure functions as coordinates -/

public section

section Numerators

variable (hdim : Module.finrank ℝ V = 4) (hnd : g.Nondegenerate) (hSymm : g.IsSymm)
  (hQ2 : g K.q K.q ≠ 0) (hM : g K.p K.p ≠ 0) (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0)

/-- **The coefficients of the four numerators as coordinates.** Sending `(x₁, x₂, x₃, x₄)` to
`fromTensorNumerators` is a linear equivalence onto the covariant, conserved and symmetric tensors
linear in the tensor polarization. There is no condition on `p·q`. -/
def tensorNumeratorsEquiv : (ℝ × ℝ × ℝ × ℝ) ≃ₗ[ℝ] tensorPolarizedFamilies g K :=
  LinearEquiv.ofBijective
    { toFun x := ⟨_, domRestrict_fromTensorNumerators_mem_tensorPolarizedFamilies hSymm hQ2
        x.1 x.2.1 x.2.2.1 x.2.2.2⟩
      map_add' x x' := Subtype.ext <| LinearMap.ext fun A => by
        simp only [Prod.fst_add, Prod.snd_add, fromTensorNumerators_add, Submodule.coe_add,
          LinearMap.domRestrict_apply, LinearMap.add_apply]
      map_smul' c x := Subtype.ext <| LinearMap.ext fun A => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, fromTensorNumerators_smul,
          Submodule.coe_smul, RingHom.id_apply, LinearMap.domRestrict_apply,
          LinearMap.smul_apply] } <| by
    obtain ⟨hP⟩ := nonempty_spectatorPlane hdim hnd hSymm hQ2 hTT
    refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_, fun Φ => ?_⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := eq_zero_of_fromTensorNumerators_eq_zero hSymm hQ2 hM hTT hP
        fun A hA => by
          simpa only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.domRestrict_apply,
            ZeroMemClass.coe_zero, LinearMap.zero_apply] using
              LinearMap.congr_fun (congrArg Subtype.val hx) ⟨A, hA⟩
      exact Prod.ext h₁ (Prod.ext h₂ (Prod.ext h₃ h₄))
    · obtain ⟨x₁, x₂, x₃, x₄, h⟩ := exists_eq_fromTensorNumerators hSymm hQ2 hM hTT hP Φ.property
      exact ⟨(x₁, x₂, x₃, x₄), Subtype.ext h⟩

/-- The family with given coefficients of the four numerators. -/
@[simp]
lemma coe_tensorNumeratorsEquiv_apply (x : ℝ × ℝ × ℝ × ℝ) :
    (tensorNumeratorsEquiv hdim hnd hSymm hQ2 hM hTT x :
      g.tracelessSelfAdjointSubmodule K.p →ₗ[ℝ] Bilin V) =
        (fromTensorNumerators g K x.1 x.2.1 x.2.2.1 x.2.2.2).domRestrict _ := (rfl)

include hdim hnd hSymm hQ2 hM hTT

/-- **The tensor-polarized families form a space of dimension four**, whatever the value of `p·q`.
For `p·q ≠ 0` the structure functions `b₁`, `b₂`, `b₃`, `b₄` are coordinates on this space
(`tensorStructureFunctionsEquiv`). -/
theorem finrank_tensorPolarizedFamilies :
    Module.finrank ℝ (tensorPolarizedFamilies g K) = 4 := by
  rw [← (tensorNumeratorsEquiv hdim hnd hSymm hQ2 hM hTT).finrank_eq]
  simp

end Numerators

variable (hdim : Module.finrank ℝ V = 4) (hnd : g.Nondegenerate) (hSymm : g.IsSymm)
  (hQ2 : g K.q K.q ≠ 0) (hpq : g K.p K.q ≠ 0) (hM : g K.p K.p ≠ 0)
  (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0)

/-- **The structure functions as coordinates.** Sending `(b₁, b₂, b₃, b₄)` to `fromB1B2B3B4` is a
linear equivalence onto the covariant, conserved and symmetric tensors linear in the tensor
polarization. -/
def tensorStructureFunctionsEquiv : (ℝ × ℝ × ℝ × ℝ) ≃ₗ[ℝ] tensorPolarizedFamilies g K :=
  (coefficientsEquiv hpq).trans (tensorNumeratorsEquiv hdim hnd hSymm hQ2 hM hTT)

/-- The family with given structure functions. -/
@[simp]
lemma coe_tensorStructureFunctionsEquiv_apply (b : ℝ × ℝ × ℝ × ℝ) :
    (tensorStructureFunctionsEquiv hdim hnd hSymm hQ2 hpq hM hTT b :
      g.tracelessSelfAdjointSubmodule K.p →ₗ[ℝ] Bilin V) =
        (fromB1B2B3B4 g K b.1 b.2.1 b.2.2.1 b.2.2.2).domRestrict _ := by
  rw [tensorStructureFunctionsEquiv, LinearEquiv.trans_apply, coe_tensorNumeratorsEquiv_apply,
    coefficientsEquiv_apply, fromB1B2B3B4_eq_fromTensorNumerators]

include hdim hnd hSymm hQ2 hpq hM hTT

/-- **Completeness of the four tensor structures.** A family of tensors linear in the tensor
polarization of a spin-one target that is covariant, conserved and symmetric is given by unique
structure functions `b₁`, `b₂`, `b₃`, `b₄`. -/
theorem existsUnique_eq_domRestrict_fromB1B2B3B4
    {Φ : g.tracelessSelfAdjointSubmodule K.p →ₗ[ℝ] Bilin V}
    (hΦ : Φ ∈ tensorPolarizedFamilies g K) :
    ∃! b : ℝ × ℝ × ℝ × ℝ, Φ = (fromB1B2B3B4 g K b.1 b.2.1 b.2.2.1 b.2.2.2).domRestrict _ := by
  simpa only [Subtype.ext_iff, coe_tensorStructureFunctionsEquiv_apply, eq_comm] using
    (tensorStructureFunctionsEquiv hdim hnd hSymm hQ2 hpq hM hTT).bijective.existsUnique ⟨Φ, hΦ⟩

/-- **Uniqueness of the tensor structure functions.** Two choices of `b₁`, `b₂`, `b₃`, `b₄` give the
same hadronic tensor for every tensor polarization only if they agree. -/
theorem domRestrict_fromB1B2B3B4_inj {b₁ b₂ b₃ b₄ b₁' b₂' b₃' b₄' : ℝ} :
    (fromB1B2B3B4 g K b₁ b₂ b₃ b₄).domRestrict (g.tracelessSelfAdjointSubmodule K.p) =
        (fromB1B2B3B4 g K b₁' b₂' b₃' b₄').domRestrict _ ↔
      b₁ = b₁' ∧ b₂ = b₂' ∧ b₃ = b₃' ∧ b₄ = b₄' := by
  have h := (tensorStructureFunctionsEquiv hdim hnd hSymm hQ2 hpq hM hTT).injective.eq_iff
    (a := (b₁, b₂, b₃, b₄)) (b := (b₁', b₂', b₃', b₄'))
  simpa only [Subtype.ext_iff, coe_tensorStructureFunctionsEquiv_apply, Prod.mk.injEq] using h

end

/-! ### Witness -/

public section

namespace Witness

open Kinematics.Witness (gFour gFour_isSymm)
open Tensors.Hadronic.Witness (kFour spectatorPlaneFour)

/-- On the four-dimensional witness kinematics the tensor-polarized families form a space of
dimension four. -/
theorem finrank_tensorPolarizedFamilies_kFour :
    Module.finrank ℝ (tensorPolarizedFamilies gFour kFour) = 4 :=
  finrank_tensorPolarizedFamilies (by simp) (spectatorPlaneFour.nondegenerate (by simp) (by simp))
    gFour_isSymm (by simp) (by norm_num) (by simp)

end Witness

end

end EpsilonEridani.Particles.Nuclei.SpinOne
