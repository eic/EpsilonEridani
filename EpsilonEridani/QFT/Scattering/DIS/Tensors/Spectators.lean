/-
Copyright (c) 2026 Joseph Tooby-Smith, Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Tensors.Basic
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Rescaling
import EpsilonEridani.Mathematics.LinearAlgebra.SesquilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent

/-!
# Spectator frames and turns of the spectator plane

Kinematic inputs of the parity-odd sector (`Tensors.ParityOdd`) and of the three-coefficient
decomposition (`Tensors.Decomposition`). The spectator frames supply determinant-one
stabilizer elements that constrain conserved, properly covariant tensors. A single
spectator reflection also constrains a spin-linear family satisfying axial covariance.

## Main definitions

- `SpectatorPair`: two non-null, mutually orthogonal spectator directions `e₁`, `e₂`.
- `SpectatorPlane`: a `SpectatorPair` completing `p_T`, `q` to a frame of `V`.
- `SpectatorPair.equalizeNorms`, `SpectatorPlane.equalizeNorms`: `e₂` rescaled to the norm of `e₁`,
  when the two norms have the same sign.

## Main results

- `reflection_comp_reflection_isKinematicStabilizer`: the composite of the reflections in two
  spectators is a stabilizer element, for non-null spectators of determinant one by
  `LinearMap.BilinForm.det_reflection_comp_reflection`.
- `exists_half_turn`: two orthogonal spectators are both reversed by such an element.
- `exists_quarter_turn`: two orthogonal spectators of equal norm are turned into each other,
  `u ↦ u' ↦ -u`, by such an element.
- `apply_eq_zero_of_neg_apply_reflection_eq`: a bilinear form odd under a reflection vanishes on
  vectors that the reflection fixes.
- `apply_p_spin_eq_zero_of_axialCovariance_of_orthogonal`: reflection in a non-null
  spectator direction orthogonal to the spin forces the axially covariant spin-linear
  tensor's component on `(p, s)` to vanish.
- `IsProperLorentzCovariant.apply_eq_of_spectatorPair`: the half-turn removes the mixed
  `p_T`-spectator components of a conserved, properly covariant tensor, leaving `W(p_T, p_T)`
  and its four spectator components.
- `IsProperLorentzCovariant.apply_eq_of_spectatorPair_of_norm_eq`: for spectators of equal norm
  the quarter-turn relates the spectator components, leaving the three components `W(p_T, p_T)`,
  `W(e₁, e₁)` and `W(e₁, e₂)`.
- `IsProperLorentzCovariant.eq_of_apply_eq`: on a `SpectatorPlane` whose two norms have the same
  sign, a conserved, properly covariant tensor is determined by those three components.
- `SpectatorPair.exists_add_smul_self_ne_zero`: some `e₁ + c e₂` with `c ≠ 0` is not null, so that
  the reflection in it mixes the two spectators.
- `SpectatorPlane.exists_basis_coe_eq`: the frame `p_T`, `q`, `e₁`, `e₂` is a basis, for `p_T` and
  `q` non-null.
- `SpectatorPlane.finrank_eq_four`: a space with a `SpectatorPlane` has dimension four, for `p_T`
  and `q` non-null.
- `SpectatorPlane.eq_of_isSymm_of_apply_eq`: a conserved symmetric tensor is determined by its six
  components on `p_T` and the two spectators.
- `SpectatorPlane.eq_of_isAlt_of_apply_eq`: a conserved alternating tensor is determined by its
  three components on `p_T` and the two spectators.
- `SpectatorPlane.nondegenerate`: the form of a space with a `SpectatorPlane` is nondegenerate, for
  `p_T` and `q` non-null.
- `SpectatorPlane.exists_eq_of_apply_p_eq_zero`: the part of `q` orthogonal to `p` and the two
  spectators span the vectors orthogonal to `p`, for `p` non-null.
- `IsLorentzCovariant.apply_e₂_e₂_mul_eq_of_spectatorPair`: the diagonal spectator components of a
  covariant tensor are proportional to the spectator norms.
- `Assumptions.eq_fromF1F2_projected_of_spectatorPlane`: on a `SpectatorPlane` a conserved,
  covariant and symmetric tensor is `fromF1F2`, for `p_T` and `q` non-null and whatever the signs of
  the two spectator norms.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Tensors

variable {V : Type} [AddCommGroup V] [Module ℝ V]

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)

namespace Hadronic

open Kinematics

/-!
## Turns of the spectator plane
-/

/-- The composite of the reflections in two spectators `u` and `u'` is a kinematic stabilizer
element; for non-null `u`, `u'` its determinant is one by
`LinearMap.BilinForm.det_reflection_comp_reflection`. -/
lemma reflection_comp_reflection_isKinematicStabilizer {g : Bilin V} {K : DisKinematics V}
    (hSymm : g.IsSymm) {u u' : V} (huq : g K.q u = 0) (huT : g (pTransverse g K) u = 0)
    (hu'q : g K.q u' = 0) (hu'T : g (pTransverse g K) u' = 0) :
    IsKinematicStabilizer g K (g.reflection u ∘ₗ g.reflection u') := by
  have h₁ : IsKinematicStabilizer g K (g.reflection u) :=
    g.isPairStabilizer_reflection hSymm u (apply_p_eq_zero_of_spectator g K hSymm huq huT)
      (by rw [hSymm.eq, huq])
  have h₂ : IsKinematicStabilizer g K (g.reflection u') :=
    g.isPairStabilizer_reflection hSymm u' (apply_p_eq_zero_of_spectator g K hSymm hu'q hu'T)
      (by rw [hSymm.eq, hu'q])
  exact h₁.comp h₂

/-- Two orthogonal non-null spectators `u` and `u'` give a kinematic stabilizer element of
determinant one reversing both: the composite of the reflections in `u` and in `u'`. -/
lemma exists_half_turn {g : Bilin V} {K : DisKinematics V} (hSymm : g.IsSymm)
    {u u' : V} (huq : g K.q u = 0) (huT : g (pTransverse g K) u = 0) (hu : g u u ≠ 0)
    (hu'q : g K.q u' = 0) (hu'T : g (pTransverse g K) u' = 0) (hu' : g u' u' ≠ 0)
    (huu' : g u u' = 0) :
    ∃ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K f ∧ LinearMap.det f = 1 ∧
      f u = -u ∧ f u' = -u' := by
  have hu'u : g u' u = 0 := by rw [hSymm.eq, huu']
  refine ⟨_, reflection_comp_reflection_isKinematicStabilizer hSymm huq huT hu'q hu'T,
    g.det_reflection_comp_reflection hu hu', ?_, ?_⟩
  · rw [LinearMap.comp_apply, g.reflection_apply_of_orthogonal _ _ hu'u,
      g.reflection_apply_self _ hu]
  · rw [LinearMap.comp_apply, g.reflection_apply_self _ hu', map_neg,
      g.reflection_apply_of_orthogonal _ _ huu']

/-- Two orthogonal spectators `u` and `u'` of equal non-zero norm give a kinematic stabilizer
element of determinant one with `u ↦ u' ↦ -u`: the reflection in `u - u'` exchanges `u` and
`u'`, and the reflection in `u` then reverses `u`. -/
lemma exists_quarter_turn {g : Bilin V} {K : DisKinematics V} (hSymm : g.IsSymm) {u u' : V}
    (huq : g K.q u = 0) (huT : g (pTransverse g K) u = 0) (hu : g u u ≠ 0)
    (hu'q : g K.q u' = 0) (hu'T : g (pTransverse g K) u' = 0) (huu' : g u u' = 0)
    (hnorm : g u u = g u' u') :
    ∃ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K f ∧ LinearMap.det f = 1 ∧
      f u = u' ∧ f u' = -u := by
  have hdd : g (u - u') (u - u') = 2 * g u u := by
    rw [Bilin.apply_sub_self g hSymm, huu', ← hnorm]
    ring
  have hdd0 : g (u - u') (u - u') ≠ 0 := by
    rw [hdd]
    exact mul_ne_zero two_ne_zero hu
  have hdq : g K.q (u - u') = 0 := by rw [map_sub, huq, hu'q, sub_zero]
  have hdT : g (pTransverse g K) (u - u') = 0 := by rw [map_sub, huT, hu'T, sub_zero]
  refine ⟨_, reflection_comp_reflection_isKinematicStabilizer hSymm huq huT hdq hdT,
    g.det_reflection_comp_reflection hu hdd0, ?_, ?_⟩
  · rw [LinearMap.comp_apply, g.reflection_sub_apply_left hSymm hnorm hdd0,
      g.reflection_apply_of_orthogonal _ _ huu']
  · rw [LinearMap.comp_apply, g.reflection_sub_apply_right hSymm hnorm hdd0,
      g.reflection_apply_self _ hu]

/-- A bilinear form that is odd under the reflection in `u` at `(v, w)`, with `v` and `w` orthogonal
to `u`, vanishes there. -/
lemma apply_eq_zero_of_neg_apply_reflection_eq {g W : Bilin V} {u v w : V}
    (h : -W (g.reflection u v) (g.reflection u w) = W v w) (hv : g u v = 0) (hw : g u w = 0) :
    W v w = 0 := by
  rw [g.reflection_apply_of_orthogonal _ _ hv, g.reflection_apply_of_orthogonal _ _ hw] at h
  exact self_eq_neg.mp h.symm

/-- At spin `s`, axial covariance forces the `(p,s)` entry to vanish if there is a
non-null vector orthogonal to the target momentum, probe momentum and spin. -/
theorem apply_p_spin_eq_zero_of_axialCovariance_of_orthogonal {g : Bilin V}
    [FiniteDimensional ℝ V] (K : DisKinematics V) (s u : V) (hSymm : g.IsSymm)
    (hp : g K.p u = 0) (hq : g K.q u = 0) (hs : g s u = 0) (hnu : g u u ≠ 0)
    (A : V →ₗ[ℝ] Bilin V)
    (hcov : ∀ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K f →
      ∀ v w, A (LinearMap.det f • f s) (f v) (f w) = A s v w) :
    A s K.p s = 0 := by
  have hf : IsKinematicStabilizer g K (g.reflection u) :=
    g.isPairStabilizer_reflection hSymm u (by rwa [hSymm.eq]) (by rwa [hSymm.eq])
  have hfs : g.reflection u s = s :=
    g.reflection_apply_of_orthogonal u s (by rwa [hSymm.eq])
  have h := hcov (g.reflection u) hf K.p s
  rw [g.det_reflection hnu, hfs, neg_one_smul, map_neg, LinearMap.neg_apply,
    LinearMap.neg_apply] at h
  nth_rewrite 2 [← hfs] at h
  exact apply_eq_zero_of_neg_apply_reflection_eq h (by rwa [hSymm.eq]) (by rwa [hSymm.eq])

/-!
## Spectator pairs and planes
-/

/-- Two spectator directions `e₁`, `e₂` for the kinematics, non-null and `g`-orthogonal to each
other and to `p_T` and `q`. They supply the half-turn of `exists_half_turn`, at equal norms the
quarter-turn of `exists_quarter_turn`, and, through `e₁`, the probe pairs
`uniquenessAssumptionsOfSpectator` of the `F1`/`F2` uniqueness theorem. `SpectatorPlane` adds
that they complete `p_T`, `q` to a frame of `V`. -/
@[ext]
structure SpectatorPair (g : Bilin V) (K : DisKinematics V) : Type where
  /-- The first spectator direction. -/
  e₁ : V
  /-- The second spectator direction. -/
  e₂ : V
  /-- The momentum transfer is `g`-orthogonal to `e₁`. -/
  q_orthogonal_e₁ : g K.q e₁ = 0
  /-- The momentum transfer is `g`-orthogonal to `e₂`. -/
  q_orthogonal_e₂ : g K.q e₂ = 0
  /-- The transverse hadron momentum is `g`-orthogonal to `e₁`. -/
  pT_orthogonal_e₁ : g (pTransverse g K) e₁ = 0
  /-- The transverse hadron momentum is `g`-orthogonal to `e₂`. -/
  pT_orthogonal_e₂ : g (pTransverse g K) e₂ = 0
  /-- The two spectator directions are orthogonal. -/
  e₁_orthogonal_e₂ : g e₁ e₂ = 0
  /-- `e₁` is not null. -/
  e₁_self_ne_zero : g e₁ e₁ ≠ 0
  /-- `e₂` is not null. -/
  e₂_self_ne_zero : g e₂ e₂ ≠ 0

/-- The momentum transfer is `g`-orthogonal to a combination of the spectator directions. -/
lemma SpectatorPair.q_orthogonal_smul_add_smul {g : Bilin V} {K : DisKinematics V}
    (hP : SpectatorPair g K) (c₁ c₂ : ℝ) : g K.q (c₁ • hP.e₁ + c₂ • hP.e₂) = 0 := by
  simp only [map_add, map_smul, hP.q_orthogonal_e₁, hP.q_orthogonal_e₂, smul_zero, add_zero]

/-- The transverse hadron momentum is `g`-orthogonal to a combination of the spectator
directions. -/
lemma SpectatorPair.pT_orthogonal_smul_add_smul {g : Bilin V} {K : DisKinematics V}
    (hP : SpectatorPair g K) (c₁ c₂ : ℝ) :
    g (pTransverse g K) (c₁ • hP.e₁ + c₂ • hP.e₂) = 0 := by
  simp only [map_add, map_smul, hP.pT_orthogonal_e₁, hP.pT_orthogonal_e₂, smul_zero, add_zero]

/-- The target momentum is `g`-orthogonal to the first spectator direction. -/
lemma SpectatorPair.p_orthogonal_e₁ {g : Bilin V} {K : DisKinematics V} (hP : SpectatorPair g K)
    (hSymm : g.IsSymm) : g K.p hP.e₁ = 0 := by
  rw [hSymm.eq, apply_p_eq_zero_of_spectator g K hSymm hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁]

/-- The target momentum is `g`-orthogonal to the second spectator direction. -/
lemma SpectatorPair.p_orthogonal_e₂ {g : Bilin V} {K : DisKinematics V} (hP : SpectatorPair g K)
    (hSymm : g.IsSymm) : g K.p hP.e₂ = 0 := by
  rw [hSymm.eq, apply_p_eq_zero_of_spectator g K hSymm hP.q_orthogonal_e₂ hP.pT_orthogonal_e₂]

/-- The part of the momentum transfer orthogonal to the target momentum is `g`-orthogonal to the
first spectator direction. -/
lemma SpectatorPair.orthogonalProjectionCompl_orthogonal_e₁ {g : Bilin V} {K : DisKinematics V}
    (hP : SpectatorPair g K) (hSymm : g.IsSymm) :
    g (g.orthogonalProjectionCompl K.p K.q) hP.e₁ = 0 := by
  simp [LinearMap.BilinForm.orthogonalProjectionCompl_apply, hP.q_orthogonal_e₁,
    hP.p_orthogonal_e₁ hSymm]

/-- The part of the momentum transfer orthogonal to the target momentum is `g`-orthogonal to the
second spectator direction. -/
lemma SpectatorPair.orthogonalProjectionCompl_orthogonal_e₂ {g : Bilin V} {K : DisKinematics V}
    (hP : SpectatorPair g K) (hSymm : g.IsSymm) :
    g (g.orthogonalProjectionCompl K.p K.q) hP.e₂ = 0 := by
  simp [LinearMap.BilinForm.orthogonalProjectionCompl_apply, hP.q_orthogonal_e₂,
    hP.p_orthogonal_e₂ hSymm]

/-- Some combination `e₁ + c e₂` with `c ≠ 0` of the spectator directions is not null, whatever the
signs of their norms. -/
lemma SpectatorPair.exists_add_smul_self_ne_zero {g : Bilin V} {K : DisKinematics V}
    (hP : SpectatorPair g K) (hSymm : g.IsSymm) :
    ∃ c : ℝ, c ≠ 0 ∧ g (hP.e₁ + c • hP.e₂) (hP.e₁ + c • hP.e₂) ≠ 0 := by
  have hN (c : ℝ) : g (hP.e₁ + c • hP.e₂) (hP.e₁ + c • hP.e₂) =
      g hP.e₁ hP.e₁ + c ^ 2 * g hP.e₂ hP.e₂ := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hP.e₁_orthogonal_e₂, hSymm.eq hP.e₂ hP.e₁]
    ring
  by_cases h : g hP.e₁ hP.e₁ + g hP.e₂ hP.e₂ = 0
  · exact ⟨2, two_ne_zero, fun h' => hP.e₂_self_ne_zero (by
      rw [hN] at h'
      linear_combination (h' - h) / 3)⟩
  · exact ⟨1, one_ne_zero, by rwa [hN, one_pow, one_mul]⟩

/-- The half-turn of a `SpectatorPair`: a kinematic stabilizer element of determinant one
reversing both spectator directions (`exists_half_turn` applied to `e₁`, `e₂`). -/
lemma SpectatorPair.exists_half_turn {g : Bilin V} {K : DisKinematics V}
    (hP : SpectatorPair g K) (hSymm : g.IsSymm) :
    ∃ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K f ∧ LinearMap.det f = 1 ∧
      f hP.e₁ = -hP.e₁ ∧ f hP.e₂ = -hP.e₂ :=
  Hadronic.exists_half_turn hSymm hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁ hP.e₁_self_ne_zero
    hP.q_orthogonal_e₂ hP.pT_orthogonal_e₂ hP.e₂_self_ne_zero hP.e₁_orthogonal_e₂

/-- **The half-turn removes the mixed `p_T`-spectator components.** On the span of `p_T`, `q`
and a `SpectatorPair` `e₁`, `e₂`, a conserved, properly covariant tensor is determined by
`W(p_T, p_T)` and its four spectator components. -/
lemma IsProperLorentzCovariant.apply_eq_of_spectatorPair {g : Bilin V} {K : DisKinematics V}
    {W : Bilin V} (hSymm : g.IsSymm) (hP : SpectatorPair g K) (hW : IsProperLorentzCovariant g K W)
    (hleft : ∀ v : V, W K.q v = 0) (hright : ∀ v : V, W v K.q = 0)
    (a b c₁ c₂ a' b' d₁ d₂ : ℝ) :
    W (a • pTransverse g K + b • K.q + c₁ • hP.e₁ + c₂ • hP.e₂)
        (a' • pTransverse g K + b' • K.q + d₁ • hP.e₁ + d₂ • hP.e₂) =
      a * a' * W (pTransverse g K) (pTransverse g K) + c₁ * d₁ * W hP.e₁ hP.e₁
        + c₁ * d₂ * W hP.e₁ hP.e₂ + c₂ * d₁ * W hP.e₂ hP.e₁ + c₂ * d₂ * W hP.e₂ hP.e₂ := by
  obtain ⟨f, hf, hdet, hf₁, hf₂⟩ := hP.exists_half_turn hSymm
  have hT₁ := hW.apply_pTransverse_eq_zero_of_apply_eq_neg hf hdet hf₁
  have hT₂ := hW.apply_pTransverse_eq_zero_of_apply_eq_neg hf hdet hf₂
  have h₁T := hW.apply_pTransverse_right_eq_zero_of_apply_eq_neg hf hdet hf₁
  have h₂T := hW.apply_pTransverse_right_eq_zero_of_apply_eq_neg hf hdet hf₂
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hleft,
    hright, hT₁, hT₂, h₁T, h₂T]
  ring

/-- The Gram determinant of `p_T`, `q` and the two directions of a `SpectatorPair` does not vanish,
for `p_T` and `q` non-null. The form `g` need not be symmetric. -/
lemma SpectatorPair.det_gram_ne_zero {g : Bilin V} {K : DisKinematics V} (hP : SpectatorPair g K)
    (hQ2 : g K.q K.q ≠ 0) (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) :
    (Matrix.of fun i j => g (![pTransverse g K, K.q, hP.e₁, hP.e₂] i)
      (![pTransverse g K, K.q, hP.e₁, hP.e₂] j)).det ≠ 0 := by
  -- Each frame vector is orthogonal to the later ones, so the Gram matrix is lower triangular.
  rw [Matrix.det_of_isLowerTriangular]
  · simp [Fin.prod_univ_four, hTT, hQ2, hP.e₁_self_ne_zero, hP.e₂_self_ne_zero]
  · intro i j hij
    rw [OrderDual.toDual_lt_toDual] at hij
    fin_cases i <;> fin_cases j <;>
      simp [pTransverse_orthogonal_q g K hQ2, hP.q_orthogonal_e₁, hP.q_orthogonal_e₂,
        hP.pT_orthogonal_e₁, hP.pT_orthogonal_e₂, hP.e₁_orthogonal_e₂] at hij ⊢

/-- An adapted frame for the kinematics: a `SpectatorPair` `e₁`, `e₂` such that `p_T`, `q`,
`e₁`, `e₂` span `V`.

For `V` Minkowski space with `p` timelike and `q` spacelike the spectator subspace
`{p, q}^⊥` is a spacelike plane, and any orthogonal basis of it is such a frame. The frame
is the only place where four-dimensionality enters the hypotheses on the hadronic tensor
`W` of `Tensors.ParityOdd` and `Tensors.Decomposition`; constructing the canonical
parity-odd structure `A` there needs an alternating four-form, and its proper covariance a
basis of four vectors, separately. -/
@[ext]
structure SpectatorPlane (g : Bilin V) (K : DisKinematics V) : Type extends SpectatorPair g K where
  /-- The frame spans `V`. -/
  span : ∀ v : V, ∃ a b c₁ c₂ : ℝ, v = a • pTransverse g K + b • K.q + c₁ • e₁ + c₂ • e₂

/-- The adapted frame of a `SpectatorPlane` splits every vector: the spectator part of
`a • p_T + b • q + c₁ • e₁ + c₂ • e₂` is `c₁ • e₁ + c₂ • e₂`. -/
lemma SpectatorPlane.isSpanningWithOrthogonalCompl {g : Bilin V} {K : DisKinematics V}
    (hP : SpectatorPlane g K) : g.IsSpanningWithOrthogonalCompl (pTransverse g K) K.q where
  span v := by
    obtain ⟨a, b, c₁, c₂, rfl⟩ := hP.span v
    exact ⟨a, b, c₁ • hP.e₁ + c₂ • hP.e₂, hP.pT_orthogonal_smul_add_smul c₁ c₂,
      hP.q_orthogonal_smul_add_smul c₁ c₂, add_assoc _ _ _⟩

/-- The frame `p_T`, `q`, `e₁`, `e₂` of a `SpectatorPlane` is a basis, for `p_T` and `q` non-null.
The form `g` need not be symmetric. -/
theorem SpectatorPlane.exists_basis_coe_eq {g : Bilin V} {K : DisKinematics V}
    (hP : SpectatorPlane g K) (hQ2 : g K.q K.q ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) :
    ∃ b : Module.Basis (Fin 4) ℝ V, ⇑b = ![pTransverse g K, K.q, hP.e₁, hP.e₂] := by
  have hli : LinearIndependent ℝ ![pTransverse g K, K.q, hP.e₁, hP.e₂] :=
    g.linearIndependent_of_det_ne_zero (hP.det_gram_ne_zero hQ2 hTT)
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range ![pTransverse g K, K.q, hP.e₁, hP.e₂]) := by
    intro v _
    obtain ⟨a, b, c₁, c₂, rfl⟩ := hP.span v
    exact Submodule.mem_span_range_iff_exists_fun ℝ |>.mpr
      ⟨![a, b, c₁, c₂], by simp [Fin.sum_univ_four]⟩
  exact ⟨Module.Basis.mk hli hspan, Module.Basis.coe_mk hli hspan⟩

/-- A space with a `SpectatorPlane` has dimension four: for `p_T` and `q` non-null, the frame `p_T`,
`q`, `e₁`, `e₂` is a basis. The form `g` need not be symmetric. -/
theorem SpectatorPlane.finrank_eq_four {g : Bilin V} {K : DisKinematics V}
    (hP : SpectatorPlane g K) (hQ2 : g K.q K.q ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) : Module.finrank ℝ V = 4 := by
  obtain ⟨b, -⟩ := hP.exists_basis_coe_eq hQ2 hTT
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- The form of a space with a `SpectatorPlane` is nondegenerate, for `p_T` and `q` non-null.
The form `g` need not be symmetric. -/
theorem SpectatorPlane.nondegenerate {g : Bilin V} {K : DisKinematics V} (hP : SpectatorPlane g K)
    (hQ2 : g K.q K.q ≠ 0) (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) : g.Nondegenerate := by
  obtain ⟨b, hb⟩ := hP.exists_basis_coe_eq hQ2 hTT
  refine (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mpr ?_
  convert hP.det_gram_ne_zero hQ2 hTT using 2
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, hb, Matrix.of_apply]

/-- A vector orthogonal to the target momentum `p` is a combination of the part of `q` orthogonal to
`p` and the two spectator directions, for `p` non-null. -/
lemma SpectatorPlane.exists_eq_of_apply_p_eq_zero {g : Bilin V} {K : DisKinematics V}
    (hP : SpectatorPlane g K) (hSymm : g.IsSymm) (hM : g K.p K.p ≠ 0) {s : V}
    (hs : g K.p s = 0) :
    ∃ b c₁ c₂ : ℝ, s = b • g.orthogonalProjectionCompl K.p K.q + c₁ • hP.e₁ + c₂ • hP.e₂ := by
  obtain ⟨a, b, c₁, c₂, h⟩ := hP.span s
  refine ⟨b - a * (g K.p K.q / g K.q K.q), c₁, c₂, ?_⟩
  -- The projection along `p` fixes `s` and the spectators, and removes `p` from `p_T`.
  have h' := congrArg (g.orthogonalProjectionCompl K.p) h
  simp only [pTransverse_eq_sub_smul, map_add, map_sub, map_smul,
    g.orthogonalProjectionCompl_apply_self hM,
    g.orthogonalProjectionCompl_apply_of_orthogonal ((hSymm.eq _ _).trans hs),
    g.orthogonalProjectionCompl_apply_of_orthogonal
      ((hSymm.eq _ _).trans (hP.p_orthogonal_e₁ hSymm)),
    g.orthogonalProjectionCompl_apply_of_orthogonal
      ((hSymm.eq _ _).trans (hP.p_orthogonal_e₂ hSymm))] at h'
  rw [h']
  module

/-- The quarter-turn of a `SpectatorPair` whose directions have equal norm: a kinematic
stabilizer element of determinant one with `e₁ ↦ e₂ ↦ -e₁` (`exists_quarter_turn` applied to
`e₁`, `e₂`). -/
lemma SpectatorPair.exists_quarter_turn {g : Bilin V} {K : DisKinematics V}
    (hP : SpectatorPair g K) (hSymm : g.IsSymm) (hnorm : g hP.e₁ hP.e₁ = g hP.e₂ hP.e₂) :
    ∃ f : V →ₗ[ℝ] V, IsKinematicStabilizer g K f ∧ LinearMap.det f = 1 ∧
      f hP.e₁ = hP.e₂ ∧ f hP.e₂ = -hP.e₁ :=
  Hadronic.exists_quarter_turn hSymm hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁ hP.e₁_self_ne_zero
    hP.q_orthogonal_e₂ hP.pT_orthogonal_e₂ hP.e₁_orthogonal_e₂ hnorm

section equalizeNorms

variable {g : Bilin V} {K : DisKinematics V}

/-- The ratio of the two norms of a `SpectatorPair` is positive when they have the same sign;
`SpectatorPair.equalizeNorms` rescales `e₂` by its square root. -/
lemma SpectatorPair.equalizeNorms_div_pos (hP : SpectatorPair g K)
    (hsign : 0 < g hP.e₁ hP.e₁ * g hP.e₂ hP.e₂) :
    0 < g hP.e₁ hP.e₁ / g hP.e₂ hP.e₂ :=
  div_pos_iff.mpr (mul_pos_iff.mp hsign)

/-- A `SpectatorPair` whose two directions have norms of the same sign, with `e₂` rescaled by
`√(e₁·e₁ / e₂·e₂)` so that both directions have the norm of `e₁`
(`SpectatorPair.equalizeNorms_self_eq`). -/
noncomputable def SpectatorPair.equalizeNorms (hP : SpectatorPair g K)
    (hsign : 0 < g hP.e₁ hP.e₁ * g hP.e₂ hP.e₂) : SpectatorPair g K where
  e₁ := hP.e₁
  e₂ := √(g hP.e₁ hP.e₁ / g hP.e₂ hP.e₂) • hP.e₂
  q_orthogonal_e₁ := hP.q_orthogonal_e₁
  q_orthogonal_e₂ := by rw [map_smul, hP.q_orthogonal_e₂, smul_zero]
  pT_orthogonal_e₁ := hP.pT_orthogonal_e₁
  pT_orthogonal_e₂ := by rw [map_smul, hP.pT_orthogonal_e₂, smul_zero]
  e₁_orthogonal_e₂ := by rw [map_smul, hP.e₁_orthogonal_e₂, smul_zero]
  e₁_self_ne_zero := hP.e₁_self_ne_zero
  e₂_self_ne_zero := by
    have ht := Real.sqrt_ne_zero'.mpr (hP.equalizeNorms_div_pos hsign)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_ne_zero ht (mul_ne_zero ht hP.e₂_self_ne_zero)

@[simp] lemma SpectatorPair.equalizeNorms_e₁ (hP : SpectatorPair g K)
    (hsign : 0 < g hP.e₁ hP.e₁ * g hP.e₂ hP.e₂) : (hP.equalizeNorms hsign).e₁ = hP.e₁ := (rfl)

@[simp] lemma SpectatorPair.equalizeNorms_e₂ (hP : SpectatorPair g K)
    (hsign : 0 < g hP.e₁ hP.e₁ * g hP.e₂ hP.e₂) :
    (hP.equalizeNorms hsign).e₂ = √(g hP.e₁ hP.e₁ / g hP.e₂ hP.e₂) • hP.e₂ := (rfl)

/-- The two directions of `SpectatorPair.equalizeNorms` have equal norms. -/
lemma SpectatorPair.equalizeNorms_self_eq (hP : SpectatorPair g K)
    (hsign : 0 < g hP.e₁ hP.e₁ * g hP.e₂ hP.e₂) :
    g (hP.equalizeNorms hsign).e₁ (hP.equalizeNorms hsign).e₁ =
      g (hP.equalizeNorms hsign).e₂ (hP.equalizeNorms hsign).e₂ := by
  rw [equalizeNorms_e₁, equalizeNorms_e₂,
    g.apply_smul_sqrt_div_self hP.e₂_self_ne_zero (hP.equalizeNorms_div_pos hsign).le]

/-- A `SpectatorPlane` whose two directions have norms of the same sign, with `e₂` rescaled as in
`SpectatorPair.equalizeNorms`; it is still a frame. -/
noncomputable def SpectatorPlane.equalizeNorms (hP : SpectatorPlane g K)
    (hsign : 0 < g hP.e₁ hP.e₁ * g hP.e₂ hP.e₂) : SpectatorPlane g K where
  toSpectatorPair := hP.toSpectatorPair.equalizeNorms hsign
  span v := by
    obtain ⟨a, b, c₁, c₂, rfl⟩ := hP.span v
    refine ⟨a, b, c₁, c₂ / √(g hP.e₁ hP.e₁ / g hP.e₂ hP.e₂), ?_⟩
    rw [SpectatorPair.equalizeNorms_e₁, SpectatorPair.equalizeNorms_e₂, smul_smul,
      div_mul_cancel₀ _
        (Real.sqrt_ne_zero'.mpr (hP.toSpectatorPair.equalizeNorms_div_pos hsign))]

@[simp] lemma SpectatorPlane.equalizeNorms_toSpectatorPair (hP : SpectatorPlane g K)
    (hsign : 0 < g hP.e₁ hP.e₁ * g hP.e₂ hP.e₂) :
    (hP.equalizeNorms hsign).toSpectatorPair = hP.toSpectatorPair.equalizeNorms hsign := (rfl)

end equalizeNorms

/-!
## Properly covariant tensors on a spectator plane
-/

section threeComponents

variable {g : Bilin V} {K : DisKinematics V}

/-- **A conserved, properly covariant tensor has three components.** On the span of `p_T`, `q`
and a `SpectatorPair` `e₁`, `e₂` of equal norm, such a tensor is determined by `W(p_T, p_T)`,
`W(e₁, e₁)` and `W(e₁, e₂)`: it has no mixed `p_T`-spectator components, and its spectator
block is `W(e₁, e₁)` times the identity plus `W(e₁, e₂)` times the `2 × 2` determinant. -/
lemma IsProperLorentzCovariant.apply_eq_of_spectatorPair_of_norm_eq {W : Bilin V}
    (hSymm : g.IsSymm)
    (hP : SpectatorPair g K) (hnorm : g hP.e₁ hP.e₁ = g hP.e₂ hP.e₂)
    (hW : IsProperLorentzCovariant g K W) (hleft : ∀ v : V, W K.q v = 0)
    (hright : ∀ v : V, W v K.q = 0) (a b c₁ c₂ a' b' d₁ d₂ : ℝ) :
    W (a • pTransverse g K + b • K.q + c₁ • hP.e₁ + c₂ • hP.e₂)
        (a' • pTransverse g K + b' • K.q + d₁ • hP.e₁ + d₂ • hP.e₂) =
      a * a' * W (pTransverse g K) (pTransverse g K) + (c₁ * d₁ + c₂ * d₂) * W hP.e₁ hP.e₁
        + (c₁ * d₂ - c₂ * d₁) * W hP.e₁ hP.e₂ := by
  -- The quarter-turn relates the four spectator components.
  obtain ⟨r, hr, hrdet, hr₁, hr₂⟩ := hP.exists_quarter_turn hSymm hnorm
  have h₂₂ : W hP.e₂ hP.e₂ = W hP.e₁ hP.e₁ := by
    rw [← hr₁, hW r hr hrdet]
  have h₂₁ : W hP.e₂ hP.e₁ = -W hP.e₁ hP.e₂ := by
    have h := hW r hr hrdet hP.e₁ hP.e₂
    rw [hr₁, hr₂, map_neg] at h
    linarith
  rw [hW.apply_eq_of_spectatorPair hSymm hP hleft hright, h₂₂, h₂₁]
  ring

/-- Two conserved, properly covariant tensors that agree on `(p_T, p_T)`, `(e₁, e₁)` and
`(e₁, e₂)`, for a `SpectatorPlane` whose two norms have the same sign, are equal. -/
lemma IsProperLorentzCovariant.eq_of_apply_eq {W W' : Bilin V} (hSymm : g.IsSymm)
    (hP : SpectatorPlane g K) (hsign : 0 < g hP.e₁ hP.e₁ * g hP.e₂ hP.e₂)
    (hW : IsProperLorentzCovariant g K W) (hleft : ∀ v : V, W K.q v = 0)
    (hright : ∀ v : V, W v K.q = 0) (hW' : IsProperLorentzCovariant g K W')
    (hleft' : ∀ v : V, W' K.q v = 0) (hright' : ∀ v : V, W' v K.q = 0)
    (hTT : W (pTransverse g K) (pTransverse g K) = W' (pTransverse g K) (pTransverse g K))
    (h₁₁ : W hP.e₁ hP.e₁ = W' hP.e₁ hP.e₁) (h₁₂ : W hP.e₁ hP.e₂ = W' hP.e₁ hP.e₂) :
    W = W' := by
  -- Work in the plane with `e₂` rescaled to the norm of `e₁`.
  have hN := hP.toSpectatorPair.equalizeNorms_self_eq hsign
  have h₁₂' :
      W (hP.toSpectatorPair.equalizeNorms hsign).e₁
          (hP.toSpectatorPair.equalizeNorms hsign).e₂ =
        W' (hP.toSpectatorPair.equalizeNorms hsign).e₁
          (hP.toSpectatorPair.equalizeNorms hsign).e₂ := by
    simp only [SpectatorPair.equalizeNorms_e₁, SpectatorPair.equalizeNorms_e₂, map_smul, h₁₂]
  refine LinearMap.ext₂ fun v w => ?_
  obtain ⟨a, b, c₁, c₂, rfl⟩ := (hP.equalizeNorms hsign).span v
  obtain ⟨a', b', d₁, d₂, rfl⟩ := (hP.equalizeNorms hsign).span w
  simp only [SpectatorPlane.equalizeNorms_toSpectatorPair]
  rw [hW.apply_eq_of_spectatorPair_of_norm_eq hSymm _ hN hleft hright,
    hW'.apply_eq_of_spectatorPair_of_norm_eq hSymm _ hN hleft' hright', hTT, h₁₂',
    SpectatorPair.equalizeNorms_e₁, h₁₁]

end threeComponents

/-!
## Symmetric conserved tensors on a spectator plane
-/

/-- Two symmetric conserved tensors that agree on the six components of `p_T` and the two spectator
directions of a `SpectatorPlane` are equal. No covariance is assumed. -/
lemma SpectatorPlane.eq_of_isSymm_of_apply_eq {g : Bilin V} {K : DisKinematics V}
    (hP : SpectatorPlane g K) {W W' : Bilin V} (hW : W.IsSymm) (hW' : W'.IsSymm)
    (hq : ∀ v, W K.q v = 0) (hq' : ∀ v, W' K.q v = 0)
    (hTT : W (pTransverse g K) (pTransverse g K) = W' (pTransverse g K) (pTransverse g K))
    (hT₁ : W (pTransverse g K) hP.e₁ = W' (pTransverse g K) hP.e₁)
    (hT₂ : W (pTransverse g K) hP.e₂ = W' (pTransverse g K) hP.e₂)
    (h₁₁ : W hP.e₁ hP.e₁ = W' hP.e₁ hP.e₁) (h₂₂ : W hP.e₂ hP.e₂ = W' hP.e₂ hP.e₂)
    (h₁₂ : W hP.e₁ hP.e₂ = W' hP.e₁ hP.e₂) : W = W' := by
  refine LinearMap.ext₂ fun v w => ?_
  obtain ⟨a, b, c₁, c₂, rfl⟩ := hP.span v
  obtain ⟨a', b', d₁, d₂, rfl⟩ := hP.span w
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hq, hq',
    hW.eq _ K.q, hW'.eq _ K.q, hW.eq _ (pTransverse g K), hW'.eq _ (pTransverse g K),
    hW.eq hP.e₂ hP.e₁, hW'.eq hP.e₂ hP.e₁, hTT, hT₁, hT₂, h₁₁, h₂₂, h₁₂]

/-!
## Alternating conserved tensors on a spectator plane
-/

/-- Two alternating conserved tensors that agree on the three pairs formed by `p_T` and the two
spectator directions of a `SpectatorPlane` are equal. No covariance is assumed. -/
lemma SpectatorPlane.eq_of_isAlt_of_apply_eq {g : Bilin V} {K : DisKinematics V}
    (hP : SpectatorPlane g K) {W W' : Bilin V} (hW : W.IsAlt) (hW' : W'.IsAlt)
    (hq : ∀ v, W K.q v = 0) (hq' : ∀ v, W' K.q v = 0)
    (hT₁ : W (pTransverse g K) hP.e₁ = W' (pTransverse g K) hP.e₁)
    (hT₂ : W (pTransverse g K) hP.e₂ = W' (pTransverse g K) hP.e₂)
    (h₁₂ : W hP.e₁ hP.e₂ = W' hP.e₁ hP.e₂) : W = W' := by
  refine LinearMap.ext₂ fun v w => ?_
  obtain ⟨a, b, c₁, c₂, rfl⟩ := hP.span v
  obtain ⟨a', b', d₁, d₂, rfl⟩ := hP.span w
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hq, hq',
    ← hW.neg_eq K.q, ← hW'.neg_eq K.q, ← hW.neg_eq (pTransverse g K) hP.e₁,
    ← hW'.neg_eq (pTransverse g K) hP.e₁, ← hW.neg_eq (pTransverse g K) hP.e₂,
    ← hW'.neg_eq (pTransverse g K) hP.e₂, ← hW.neg_eq hP.e₁ hP.e₂, ← hW'.neg_eq hP.e₁ hP.e₂,
    hW.self_eq_zero, hW'.self_eq_zero, hT₁, hT₂, h₁₂]

/-!
## The unpolarized hadronic tensor on a spectator plane
-/

/-- The two diagonal spectator components of a covariant tensor are proportional to the
norms of the spectator directions. The norms may have either sign. -/
lemma IsLorentzCovariant.apply_e₂_e₂_mul_eq_of_spectatorPair {g : Bilin V} {K : DisKinematics V}
    {W : Bilin V} (hW : IsLorentzCovariant g K W) (hSymm : g.IsSymm) (hP : SpectatorPair g K) :
    W hP.e₂ hP.e₂ * g hP.e₁ hP.e₁ = W hP.e₁ hP.e₁ * g hP.e₂ hP.e₂ := by
  have h₂₁ : g hP.e₂ hP.e₁ = 0 := by rw [hSymm.eq, hP.e₁_orthogonal_e₂]
  have h₁₂ : W hP.e₁ hP.e₂ = 0 :=
    covariant_spectator_offDiagonal_zero g K W hSymm hW (fun _ => hP.e₁_self_ne_zero)
      hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁ hP.e₁_orthogonal_e₂
  have h₂₁' : W hP.e₂ hP.e₁ = 0 :=
    covariant_spectator_offDiagonal_zero g K W hSymm hW (fun _ => hP.e₂_self_ne_zero)
      hP.q_orthogonal_e₂ hP.pT_orthogonal_e₂ h₂₁
  -- `W` has no component between `e₁ + c e₂` and the spectator orthogonal to it.
  obtain ⟨c, hc, hN⟩ := hP.exists_add_smul_self_ne_zero hSymm
  have h := covariant_spectator_offDiagonal_zero g K W hSymm hW (fun _ => hN)
    (v := (c * g hP.e₂ hP.e₂) • hP.e₁ - g hP.e₁ hP.e₁ • hP.e₂)
    (by simpa using hP.q_orthogonal_smul_add_smul 1 c)
    (by simpa using hP.pT_orthogonal_smul_add_smul 1 c)
    (by
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hP.e₁_orthogonal_e₂, h₂₁]
      ring)
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, h₁₂, h₂₁'] at h
  exact mul_left_cancel₀ hc (by linear_combination -h)

/-- **Exhaustion of the transverse basis on a spectator plane.** A hadronic tensor satisfying
`Assumptions` is `fromF1F2` with the coefficients projected on the first spectator direction, for
`p_T` and `q` non-null. Compared with `exists_isF1F2Decomposition`, this requires in addition a
`SpectatorPlane` and `p_T² ≠ 0`, but it does not assume that the spectator directions are spacelike,
or that their norms have the same sign. -/
theorem Assumptions.eq_fromF1F2_projected_of_spectatorPlane {g : Bilin V} {K : DisKinematics V}
    {W : Bilin V} (hA : Assumptions g K W) (hP : SpectatorPlane g K) (hSymm : g.IsSymm)
    (hQ2 : g K.q K.q ≠ 0) (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) :
    W = fromF1F2 g K (projectedF1 g hP.e₁ W) (projectedF2Coeff g K hP.e₁ W) := by
  have h₁ := hP.e₁_self_ne_zero
  have h₂ := hP.e₂_self_ne_zero
  have h₂₁ : g hP.e₂ hP.e₁ = 0 := by rw [hSymm.eq, hP.e₁_orthogonal_e₂]
  have hdec := fromF1F2_isDecomposition g K (projectedF1 g hP.e₁ W) (projectedF2Coeff g K hP.e₁ W)
  -- A covariant tensor has no component between orthogonal vectors, one a non-null spectator.
  have hoff {u v : V} (hu : g u u ≠ 0) (huq : g K.q u = 0) (huT : g (pTransverse g K) u = 0)
      (huv : g u v = 0) : W u v = 0 :=
    covariant_spectator_offDiagonal_zero g K W hSymm hA.covariant (fun _ => hu) huq huT huv
  have h₁₂ := hoff h₁ hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁ hP.e₁_orthogonal_e₂
  have hdiag := hA.covariant.apply_e₂_e₂_mul_eq_of_spectatorPair hSymm hP.toSpectatorPair
  refine hP.eq_of_isSymm_of_apply_eq hA.symm (fromF1F2_isSymm g K hSymm _ _) hA.conserved_left
    (fromF1F2_conserved_left g K hQ2 _ _) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [apply_pTransverse_self g K _ hSymm hQ2 _ _ hdec, projectedF2Coeff_apply]
    field_simp
    ring
  · rw [hA.symm.eq, hoff h₁ hP.q_orthogonal_e₁ hP.pT_orthogonal_e₁
      (by rw [hSymm.eq, hP.pT_orthogonal_e₁]), hdec, transverseMetric_apply,
      hP.q_orthogonal_e₁, hP.pT_orthogonal_e₁]
    ring
  · rw [hA.symm.eq, hoff h₂ hP.q_orthogonal_e₂ hP.pT_orthogonal_e₂
      (by rw [hSymm.eq, hP.pT_orthogonal_e₂]), hdec, transverseMetric_apply,
      hP.q_orthogonal_e₂, hP.pT_orthogonal_e₂]
    ring
  · rw [apply_self_of_isF1F2Decomposition_of_spectator g K hdec hP.q_orthogonal_e₁
      hP.pT_orthogonal_e₁, projectedF1_apply]
    field_simp
  · rw [apply_self_of_isF1F2Decomposition_of_spectator g K hdec hP.q_orthogonal_e₂
      hP.pT_orthogonal_e₂, projectedF1_apply]
    field_simp
    linear_combination hdiag
  · rw [h₁₂, hdec, transverseMetric_apply, hP.e₁_orthogonal_e₂, hP.q_orthogonal_e₁,
      hP.pT_orthogonal_e₁]
    ring

end Hadronic

end Tensors
end DIS
end Scattering
end QFT
end EpsilonEridani
