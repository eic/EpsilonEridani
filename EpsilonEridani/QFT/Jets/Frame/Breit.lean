/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Jets.Frame.Basic
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.TargetMass
public import EpsilonEridani.QFT.Scattering.DIS.Tensors.Basic

/-!
# The Breit frame of a deep-inelastic configuration

Event shapes and hemisphere observables in deep-inelastic scattering are defined in the Breit
frame. In that frame the momentum transfer `q` has no energy and points along `-z`,
`q = (0, 0, 0, -Q)`, and the target momentum `p` has no momentum transverse to `q`. Over the
abstract momentum space `(V, g)` of `DisKinematics` this becomes a condition on a `Frame` `F`
(`Frame.IsBreit`):

* `q` has zero energy, `g q n = 0`;
* the frame vector lies in the plane of `p` and `q`, so that `p` has no momentum transverse to
  `q`;
* the target has positive energy, `0 < g p n`.

These conditions do not fix the sign of `p·q`. The target travels along `+z` exactly in the
physical region `p·q > 0` (`breitLongitudinal_p_pos`); for `p·q < 0` it would move along `-z`,
the same way as `q`.

Within the plane of `p` and `q`, the directions orthogonal to `q` are the multiples of the
transverse hadron momentum `p_T = p - (p·q / q²) q`
(`Scattering.DIS.Tensors.Hadronic.pTransverse`). So a frame is a Breit frame exactly when its
vector is a positive multiple of `p_T` (`Frame.isBreit_iff`), and for `Q² > 0` a Breit frame
exists exactly when `p_T` is timelike, that is when `Q² M² + (p·q)² > 0`
(`Frame.exists_isBreit_iff`); this says that `g` has signature `(1,1)` on the span of `p` and
`q`. Positive rescaling of the frame vector changes neither energies, spatial parts nor angles,
so all Breit frames of a configuration agree on all of them (`Frame.IsBreit.energy_eq` and its
companions). A `Frame` carries no transverse axes, so the remaining freedom of the Breit frame,
a rotation of those axes about `q`, is not visible to any quantity defined here.

The `+z` axis is the unit spacelike vector `e_z = -q / √Q²` (`breitAxis`), and the longitudinal
momentum is `k_z = -g k e_z = g k q / √Q²` (`breitLongitudinal`). Its sign decides the current
hemisphere (`k_z < 0`) and the target hemisphere. Every momentum in the plane of `p` and `q`
moves along the axis: its spatial part is `k_z e_z`.

The parton-model kinematics in this frame are as follows. The incoming parton `x p`, with
`x = Q² / (2 p·q)` the Bjorken variable, has

  `E(x p) = (√Q² / 2) √(1 + γ²)`,  `(x p)_z = √Q² / 2`,

with `γ² = 4 M² x² / Q²` the target-mass factor (`DisKinematics.gammaSq`). So `E(x p) = √Q²/2`
exactly for a massless target, and up to the factor `√(1 + γ²)`, which tends to `1` in the
Bjorken limit. The struck quark `x p + q` has the same energy and recoils with
`(x p + q)_z = -√Q² / 2`, exactly along `-z`, into the current hemisphere. This is why `Q/2` is
the natural hard scale of current-hemisphere observables.

## Main definitions

* `Frame.IsBreit K F`: `F` is a Breit frame of the deep-inelastic configuration `K`.
* `Frame.breit`: the Breit frame with frame vector `p_T`.
* `breitAxis g K`, `breitLongitudinal g K`: the `+z` axis `-q / √Q²` and the longitudinal
  momentum along it.

## Main statements

* `Frame.isBreit_iff`: the Breit frames are the frames whose vector is a positive multiple of
  `p_T`.
* `Frame.exists_isBreit_iff`: for `Q² > 0` a Breit frame exists if and only if
  `0 < Q² M² + (p·q)²`.
* `Frame.IsBreit.energy_eq`, `.spatialPart_eq`, `.spatialNorm_eq`, `.cosAngle_eq`, `.angle_eq`:
  any two Breit frames give the same energies, spatial parts, spatial norms, cosines of opening
  angles and opening angles.
* `Frame.IsBreit.spatialPart_eq_breitLongitudinal_smul_breitAxis`: momenta in the plane of `p`
  and `q` move along the Breit axis.
* `Frame.IsBreit.energy_p_eq_mul_sqrt_one_add_gammaSq`: the target has energy
  `(p·q / √Q²) √(1 + γ²)`.
* `Frame.IsBreit.energy_xBj_smul_p`, `Frame.IsBreit.energy_xBj_smul_p_add_q`: the incoming
  parton and the struck quark both have energy `(√Q² / 2) √(1 + γ²)`.
* `Frame.IsBreit.spatialPart_xBj_smul_p`, `Frame.IsBreit.spatialPart_xBj_smul_p_add_q`: the
  incoming parton moves along `+z` and the struck quark along `-z`, each with longitudinal
  momentum of size `√Q² / 2`.

## References

* K. H. Streng, T. F. Walsh and P. M. Zerwas, *Quark and gluon jets in the Breit frame of
  lepton-nucleon scattering*, Z. Phys. C **2** (1979) 237.
* M. Dasgupta and G. P. Salam, *Event shapes in e⁺e⁻ annihilation and deep inelastic
  scattering*, J. Phys. G **30** (2004) R143; arXiv:hep-ph/0312283.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Jets

open Scattering.DIS.Kinematics (Bilin DisKinematics)
open Scattering.DIS.Tensors.Hadronic (pTransverse pTransverse_eq_sub_smul
  pTransverse_orthogonal_q apply_p_eq_apply_pTransverse pTransverse_mem_span_pair
  q_sq_eq_neg_Q2 q_sq_ne_zero_iff exists_eq_smul_pTransverse_of_mem_span_pair
  pTransverse_self_eq pTransverse_self_pos_iff)
open Scattering.DIS.Kinematics.DisKinematics (M2_def Q2_def gammaSq_def)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V} (K : DisKinematics V)

/-! ### The Breit axis and the longitudinal momentum -/

/-- The `+z` axis of the Breit frame, `e_z = -q / √Q²`. The momentum transfer points along `-z`
(`q_eq_neg_sqrt_Q2_smul_breitAxis`), and `e_z` is a unit spacelike vector
(`apply_breitAxis_self`). -/
def breitAxis (g : Bilin V) (K : DisKinematics V) : V :=
  -(Real.sqrt (K.Q2 g))⁻¹ • K.q

theorem breitAxis_def : breitAxis g K = -(Real.sqrt (K.Q2 g))⁻¹ • K.q :=
  (rfl)

/-- The momentum transfer is `q = -√Q² e_z`: it points along `-z` with spatial length `√Q²`. -/
theorem q_eq_neg_sqrt_Q2_smul_breitAxis (hQ : 0 < K.Q2 g) :
    K.q = -Real.sqrt (K.Q2 g) • breitAxis g K := by
  rw [breitAxis_def, smul_smul, neg_mul_neg, mul_inv_cancel₀ (Real.sqrt_pos.mpr hQ).ne', one_smul]

/-- The Breit axis is a unit spacelike vector, `g e_z e_z = -1`. -/
theorem apply_breitAxis_self (hQ : 0 < K.Q2 g) : g (breitAxis g K) (breitAxis g K) = -1 := by
  simp only [breitAxis_def, map_smul, LinearMap.smul_apply, smul_eq_mul, q_sq_eq_neg_Q2]
  have hs := Real.mul_self_sqrt hQ.le
  have hs0 := (Real.sqrt_pos.mpr hQ).ne'
  field_simp
  linear_combination hs

/-- The longitudinal momentum of `k` along the Breit axis, `k_z = g k q / √Q²`, as a linear
functional. It equals `-g k e_z` (`breitLongitudinal_eq_neg_apply_breitAxis`). In a Breit frame it
depends only on the spatial part of `k` (`Frame.IsBreit.breitLongitudinal_spatialPart`), so there
it is the spatial momentum of `k` along the Breit axis `e_z`. -/
def breitLongitudinal (g : Bilin V) (K : DisKinematics V) : V →ₗ[ℝ] ℝ :=
  (Real.sqrt (K.Q2 g))⁻¹ • g.flip K.q

theorem breitLongitudinal_apply (k : V) :
    breitLongitudinal g K k = g k K.q / Real.sqrt (K.Q2 g) := by
  simp [breitLongitudinal, div_eq_inv_mul]

/-- The longitudinal momentum is the component along the Breit axis, `k_z = -g k e_z`. -/
theorem breitLongitudinal_eq_neg_apply_breitAxis (k : V) :
    breitLongitudinal g K k = -g k (breitAxis g K) := by
  simp [breitLongitudinal_apply, breitAxis_def, div_eq_inv_mul]

/-- The Breit axis has unit longitudinal momentum. -/
@[simp]
theorem breitLongitudinal_breitAxis (hQ : 0 < K.Q2 g) :
    breitLongitudinal g K (breitAxis g K) = 1 := by
  rw [breitLongitudinal_eq_neg_apply_breitAxis, apply_breitAxis_self K hQ, neg_neg]

/-- The momentum transfer has longitudinal momentum `-√Q²`. -/
@[simp]
theorem breitLongitudinal_q : breitLongitudinal g K K.q = -Real.sqrt (K.Q2 g) := by
  rw [breitLongitudinal_apply, q_sq_eq_neg_Q2, neg_div, Real.div_sqrt]

/-- For `p·q > 0` the target moves along `+z`, in the target hemisphere. -/
theorem breitLongitudinal_p_pos (hQ : 0 < K.Q2 g) (hpq : 0 < g K.p K.q) :
    0 < breitLongitudinal g K K.p := by
  rw [breitLongitudinal_apply]
  exact div_pos hpq (Real.sqrt_pos.mpr hQ)

/-- For `Q² > 0` the momentum transfer points along `-z`, in the current hemisphere. -/
theorem breitLongitudinal_q_neg (hQ : 0 < K.Q2 g) : breitLongitudinal g K K.q < 0 := by
  rw [breitLongitudinal_q]
  exact neg_neg_of_pos (Real.sqrt_pos.mpr hQ)

/-- For `Q² > 0` every positive multiple of the momentum transfer points along `-z`. -/
theorem breitLongitudinal_smul_q_neg (hQ : 0 < K.Q2 g) {t : ℝ} (ht : 0 < t) :
    breitLongitudinal g K (t • K.q) < 0 := by
  rw [map_smul, smul_eq_mul]
  exact mul_neg_of_pos_of_neg ht (breitLongitudinal_q_neg K hQ)

/-- The incoming parton `x p` has longitudinal momentum `√Q² / 2`, whatever the target mass. -/
theorem breitLongitudinal_xBj_smul_p (hpq : g K.p K.q ≠ 0) :
    breitLongitudinal g K (K.xBj g • K.p) = Real.sqrt (K.Q2 g) / 2 := by
  rw [map_smul, breitLongitudinal_apply, smul_eq_mul]
  calc _ = 2 * K.xBj g * g K.p K.q / Real.sqrt (K.Q2 g) / 2 := by ring
    _ = _ := by rw [K.two_xBj_mul_pq g hpq, Real.div_sqrt]

/-- The struck quark `x p + q` has longitudinal momentum `-√Q² / 2`: it recoils into the current
hemisphere. -/
theorem breitLongitudinal_xBj_smul_p_add_q (hpq : g K.p K.q ≠ 0) :
    breitLongitudinal g K (K.xBj g • K.p + K.q) = -(Real.sqrt (K.Q2 g) / 2) := by
  rw [map_add, breitLongitudinal_xBj_smul_p K hpq, breitLongitudinal_q K]
  ring

namespace Frame

/-! ### Breit frames -/

/-- A frame `F` is a **Breit frame** of the deep-inelastic configuration `K` when the momentum
transfer carries no energy, the target has no momentum transverse to `q`, and the target has
positive energy. In such a frame `q = -√Q² e_z` with `e_z = breitAxis g K`, and the target moves
along `+z` when `p·q > 0`. -/
structure IsBreit (F : Frame g) : Prop where
  /-- The momentum transfer carries no energy, `g q n = 0`. -/
  apply_q_n_eq_zero : g K.q F.n = 0
  /-- The frame vector lies in the plane of `p` and `q`, so the target has no momentum transverse
  to `q`. -/
  n_mem_span_pair : F.n ∈ Submodule.span ℝ {K.p, K.q}
  /-- The target has positive energy. -/
  apply_p_n_pos : 0 < g K.p F.n

variable {K} {F F' : Frame g}

/-- **The Breit frames are the positive multiples of `p_T`.** A frame is a Breit frame of `K`
exactly when its vector is `c • p_T` for some `c > 0`, with `p_T = p - (p·q / q²) q` the
transverse hadron momentum. -/
theorem isBreit_iff (hg : g.IsSymm) (hq : g K.q K.q ≠ 0) :
    F.IsBreit K ↔ ∃ c : ℝ, 0 < c ∧ F.n = c • pTransverse g K := by
  have hpT : g K.p (pTransverse g K) = g (pTransverse g K) (pTransverse g K) :=
    apply_p_eq_apply_pTransverse (W := g) (by rw [hg.eq]; exact pTransverse_orthogonal_q g K hq)
  constructor
  · rintro ⟨h0, hspan, hpos⟩
    obtain ⟨a, hn⟩ :=
      exists_eq_smul_pTransverse_of_mem_span_pair hq (by rw [hg.eq]; exact h0) hspan
    rw [hn, map_smul, smul_eq_mul, hpT] at hpos
    exact ⟨a, pos_of_mul_pos_left hpos (F.timelike_of_n_eq_smul hn).le, hn⟩
  · rintro ⟨c, hc, hn⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hn, map_smul, hg.eq, pTransverse_orthogonal_q g K hq, smul_zero]
    · rw [hn]
      exact Submodule.smul_mem _ c (pTransverse_mem_span_pair g K)
    · rw [hn, map_smul, smul_eq_mul, hpT]
      exact mul_pos hc (F.timelike_of_n_eq_smul hn)

/-- The transverse hadron momentum `p_T` of a configuration with a Breit frame is timelike. -/
theorem IsBreit.pTransverse_self_pos (hF : F.IsBreit K) (hg : g.IsSymm)
    (hq : g K.q K.q ≠ 0) : 0 < g (pTransverse g K) (pTransverse g K) := by
  obtain ⟨c, -, hn⟩ := (isBreit_iff hg hq).mp hF
  exact F.timelike_of_n_eq_smul hn

variable (K) in
/-- **The Breit frame** of a configuration whose transverse hadron momentum
`p_T = p - (p·q / q²) q` is timelike: its vector is `p_T`. For `Q² > 0` this is the case exactly
when `0 < Q² M² + (p·q)²` (`Frame.exists_isBreit_iff`), and it holds whenever the configuration
has some Breit frame (`Frame.IsBreit.pTransverse_self_pos`). Every other Breit frame is a positive
rescaling of it (`Frame.isBreit_iff`). -/
def breit (h : 0 < g (pTransverse g K) (pTransverse g K)) : Frame g where
  n := pTransverse g K
  timelike := h

/-- The vector of the Breit frame is the transverse hadron momentum `p_T`. -/
@[simp]
theorem breit_n (h : 0 < g (pTransverse g K) (pTransverse g K)) :
    (breit K h).n = pTransverse g K :=
  (rfl)

/-- The Breit frame is a Breit frame. -/
theorem isBreit_breit (hg : g.IsSymm) (hq : g K.q K.q ≠ 0)
    (h : 0 < g (pTransverse g K) (pTransverse g K)) : (breit K h).IsBreit K :=
  (isBreit_iff hg hq).mpr ⟨1, one_pos, by rw [breit_n, one_smul]⟩

variable (K) in
/-- **Existence of the Breit frame.** For `Q² > 0` a configuration has a Breit frame exactly when
`0 < Q² M² + (p·q)²`, which says that `g` has signature `(1,1)` on the span of `p` and `q`. -/
theorem exists_isBreit_iff (hg : g.IsSymm) (hQ : 0 < K.Q2 g) :
    (∃ F : Frame g, F.IsBreit K) ↔ 0 < K.Q2 g * K.M2 g + g K.p K.q ^ 2 := by
  have hq : g K.q K.q ≠ 0 := (q_sq_ne_zero_iff g K).mpr hQ.ne'
  rw [M2_def, ← pTransverse_self_pos_iff g K hg hQ]
  exact ⟨fun ⟨_, hF⟩ ↦ hF.pTransverse_self_pos hg hq, fun h ↦ ⟨breit K h, isBreit_breit hg hq h⟩⟩

/-! ### Uniqueness -/

/-- Two Breit frames of the same configuration differ by a positive rescaling. -/
theorem IsBreit.exists_pos_n_eq_smul_n (hF : F.IsBreit K) (hF' : F'.IsBreit K) (hg : g.IsSymm)
    (hq : g K.q K.q ≠ 0) : ∃ c : ℝ, 0 < c ∧ F'.n = c • F.n := by
  obtain ⟨a, ha, hn⟩ := (isBreit_iff hg hq).mp hF
  obtain ⟨b, hb, hn'⟩ := (isBreit_iff hg hq).mp hF'
  exact ⟨b / a, div_pos hb ha, by rw [hn, hn', smul_smul, div_mul_cancel₀ _ ha.ne']⟩

/-- Any two Breit frames of a configuration assign the same energies. -/
theorem IsBreit.energy_eq (hF : F.IsBreit K) (hF' : F'.IsBreit K) (hg : g.IsSymm)
    (hq : g K.q K.q ≠ 0) : F'.energy = F.energy := by
  obtain ⟨c, hc, hn⟩ := hF.exists_pos_n_eq_smul_n hF' hg hq
  exact F.energy_eq_of_n_eq_smul_of_pos F' hc hn

/-- Any two Breit frames of a configuration assign the same spatial parts. -/
theorem IsBreit.spatialPart_eq (hF : F.IsBreit K) (hF' : F'.IsBreit K) (hg : g.IsSymm)
    (hq : g K.q K.q ≠ 0) : F'.spatialPart = F.spatialPart := by
  obtain ⟨c, -, hn⟩ := hF.exists_pos_n_eq_smul_n hF' hg hq
  exact F.spatialPart_eq_of_n_eq_smul F' hn

/-- Any two Breit frames of a configuration assign the same spatial norms. -/
theorem IsBreit.spatialNorm_eq (hF : F.IsBreit K) (hF' : F'.IsBreit K) (hg : g.IsSymm)
    (hq : g K.q K.q ≠ 0) : F'.spatialNorm = F.spatialNorm := by
  obtain ⟨c, -, hn⟩ := hF.exists_pos_n_eq_smul_n hF' hg hq
  exact F.spatialNorm_eq_of_n_eq_smul F' hn

/-- Any two Breit frames of a configuration assign the same cosines of opening angles. -/
theorem IsBreit.cosAngle_eq (hF : F.IsBreit K) (hF' : F'.IsBreit K) (hg : g.IsSymm)
    (hq : g K.q K.q ≠ 0) : F'.cosAngle = F.cosAngle := by
  obtain ⟨c, -, hn⟩ := hF.exists_pos_n_eq_smul_n hF' hg hq
  exact F.cosAngle_eq_of_n_eq_smul F' hn

/-- Any two Breit frames of a configuration assign the same opening angles. -/
theorem IsBreit.angle_eq (hF : F.IsBreit K) (hF' : F'.IsBreit K) (hg : g.IsSymm)
    (hq : g K.q K.q ≠ 0) : F'.angle = F.angle := by
  obtain ⟨c, -, hn⟩ := hF.exists_pos_n_eq_smul_n hF' hg hq
  exact F.angle_eq_of_n_eq_smul F' hn

/-! ### The Breit axis in a Breit frame -/

/-- The momentum transfer carries no energy in a Breit frame. -/
@[simp]
theorem IsBreit.energy_q (hF : F.IsBreit K) : F.energy K.q = 0 :=
  F.energy_eq_zero_iff.mpr hF.apply_q_n_eq_zero

/-- Adding the momentum transfer does not change the energy in a Breit frame. -/
theorem IsBreit.energy_add_q (hF : F.IsBreit K) (k : V) : F.energy (k + K.q) = F.energy k := by
  rw [map_add, hF.energy_q, add_zero]

/-- The momentum transfer is purely spatial in a Breit frame. -/
@[simp]
theorem IsBreit.spatialPart_q (hF : F.IsBreit K) : F.spatialPart K.q = K.q :=
  F.spatialPart_eq_self_iff.mpr hF.apply_q_n_eq_zero

/-- The momentum transfer has spatial norm `√Q²` in a Breit frame. -/
theorem IsBreit.spatialNorm_q (hF : F.IsBreit K) : F.spatialNorm K.q = Real.sqrt (K.Q2 g) := by
  rw [spatialNorm_def, hF.spatialPart_q, Q2_def]

/-- The Breit axis carries no energy in a Breit frame. -/
@[simp]
theorem IsBreit.energy_breitAxis (hF : F.IsBreit K) : F.energy (breitAxis g K) = 0 := by
  rw [breitAxis_def, map_smul, hF.energy_q, smul_zero]

/-- The Breit axis is purely spatial in a Breit frame. -/
@[simp]
theorem IsBreit.spatialPart_breitAxis (hF : F.IsBreit K) :
    F.spatialPart (breitAxis g K) = breitAxis g K := by
  rw [breitAxis_def, map_smul, hF.spatialPart_q]

/-- In a Breit frame the longitudinal momentum of `k` depends only on the spatial part of `k`: it
is the spatial momentum along the Breit axis `e_z`. -/
@[simp]
theorem IsBreit.breitLongitudinal_spatialPart (hF : F.IsBreit K) (hg : g.IsSymm) (k : V) :
    breitLongitudinal g K (F.spatialPart k) = breitLongitudinal g K k := by
  simp [breitLongitudinal_apply, spatialPart_apply, hg.eq F.n K.q, hF.apply_q_n_eq_zero]

/-- The frame vector of a Breit frame has no longitudinal momentum: it lies in the plane `k_z = 0`
transverse to the Breit axis. -/
@[simp]
theorem IsBreit.breitLongitudinal_n (hF : F.IsBreit K) (hg : g.IsSymm) :
    breitLongitudinal g K F.n = 0 := by
  rw [breitLongitudinal_apply, hg.eq F.n K.q, hF.apply_q_n_eq_zero, zero_div]

/-- The target moves along the Breit axis: its spatial part is `p - p_T = (p·q / q²) q`. -/
theorem IsBreit.spatialPart_p (hF : F.IsBreit K) (hg : g.IsSymm) (hq : g K.q K.q ≠ 0) :
    F.spatialPart K.p = (g K.p K.q / g K.q K.q) • K.q := by
  obtain ⟨c, hc, hn⟩ := (isBreit_iff hg hq).mp hF
  have hT : F.spatialPart (pTransverse g K) = 0 := by
    rw [← inv_smul_smul₀ hc.ne' (pTransverse g K), ← hn, map_smul, spatialPart_n, smul_zero]
  rw [pTransverse_eq_sub_smul, map_sub, map_smul, hF.spatialPart_q, sub_eq_zero] at hT
  exact hT

/-- **Momenta in the plane of `p` and `q` move along the Breit axis.** In a Breit frame, the
spatial part of any `k` in the span of `p` and `q` is `k_z e_z`, so it has no transverse
momentum. -/
theorem IsBreit.spatialPart_eq_breitLongitudinal_smul_breitAxis (hF : F.IsBreit K)
    (hg : g.IsSymm) (hQ : 0 < K.Q2 g) {k : V} (hk : k ∈ Submodule.span ℝ {K.p, K.q}) :
    F.spatialPart k = breitLongitudinal g K k • breitAxis g K := by
  have hq : g K.q K.q ≠ 0 := (q_sq_ne_zero_iff g K).mpr hQ.ne'
  have hs := Real.mul_self_sqrt hQ.le
  have hs0 := (Real.sqrt_pos.mpr hQ).ne'
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hk
  simp only [map_add, map_smul, hF.spatialPart_p hg hq, hF.spatialPart_q, breitLongitudinal_apply,
    breitLongitudinal_q K, breitAxis_def, smul_eq_mul, smul_smul, ← add_smul, q_sq_eq_neg_Q2]
  congr 1
  field_simp
  linear_combination (-(a * g K.p K.q)) * hs

/-! ### Parton-model kinematics -/

/-- The target energy in a Breit frame is `√(p_T · p_T)`, which for `Q² ≠ 0` equals
`√(M² + (p·q)² / Q²)` (`Scattering.DIS.Tensors.Hadronic.Q2_mul_pTransverse_self`). -/
theorem IsBreit.energy_p (hF : F.IsBreit K) (hg : g.IsSymm) (hq : g K.q K.q ≠ 0) :
    F.energy K.p = Real.sqrt (g (pTransverse g K) (pTransverse g K)) := by
  obtain ⟨c, hc, hn⟩ := (isBreit_iff hg hq).mp hF
  have hT : F.energy (pTransverse g K) = F.energy K.p := by
    rw [pTransverse_eq_sub_smul, map_sub, map_smul, hF.energy_q, smul_zero, sub_zero]
  have h := hF.pTransverse_self_pos hg hq
  rw [← hT, (breit K h).energy_eq_of_n_eq_smul_of_pos F hc (by rw [breit_n]; exact hn)]
  exact (breit K h).energy_n

/-- **The target in the Breit frame** has energy `(p·q / √Q²) √(1 + γ²)`, where
`γ² = 4 M² x² / Q²` is the target-mass factor. -/
theorem IsBreit.energy_p_eq_mul_sqrt_one_add_gammaSq (hF : F.IsBreit K) (hg : g.IsSymm)
    (hQ : 0 < K.Q2 g) (hpq : 0 < g K.p K.q) :
    F.energy K.p = g K.p K.q / Real.sqrt (K.Q2 g) * Real.sqrt (1 + K.gammaSq g) := by
  have hq : g K.q K.q ≠ 0 := (q_sq_ne_zero_iff g K).mpr hQ.ne'
  rw [hF.energy_p hg hq, pTransverse_self_eq g K hg hq hpq.ne', ← M2_def, ← gammaSq_def,
    Real.sqrt_mul (by positivity), Real.sqrt_div' _ hQ.le, Real.sqrt_sq hpq.le]

/-- **The incoming parton in the Breit frame.** The parton `x p`, with `x` the Bjorken variable,
has energy `(√Q² / 2) √(1 + γ²)`, where `γ² = 4 M² x² / Q²` is the target-mass factor. -/
theorem IsBreit.energy_xBj_smul_p (hF : F.IsBreit K) (hg : g.IsSymm) (hQ : 0 < K.Q2 g)
    (hpq : 0 < g K.p K.q) :
    F.energy (K.xBj g • K.p) = Real.sqrt (K.Q2 g) / 2 * Real.sqrt (1 + K.gammaSq g) := by
  have hs0 := (Real.sqrt_pos.mpr hQ).ne'
  rw [map_smul, hF.energy_p_eq_mul_sqrt_one_add_gammaSq hg hQ hpq, smul_eq_mul]
  field_simp
  linear_combination Real.sqrt (1 + K.gammaSq g) * K.two_xBj_mul_pq g hpq.ne' -
    Real.sqrt (1 + K.gammaSq g) * Real.mul_self_sqrt hQ.le

/-- For a massless target the incoming parton has energy exactly `√Q² / 2` in the Breit frame. -/
theorem IsBreit.energy_xBj_smul_p_of_massless (hF : F.IsBreit K) (hg : g.IsSymm)
    (hQ : 0 < K.Q2 g) (hpq : 0 < g K.p K.q) (hM : K.M2 g = 0) :
    F.energy (K.xBj g • K.p) = Real.sqrt (K.Q2 g) / 2 := by
  rw [hF.energy_xBj_smul_p hg hQ hpq, gammaSq_def, hM]
  simp

/-- **The struck quark in the Breit frame** has the energy of the incoming parton,
`(√Q² / 2) √(1 + γ²)`. -/
theorem IsBreit.energy_xBj_smul_p_add_q (hF : F.IsBreit K) (hg : g.IsSymm) (hQ : 0 < K.Q2 g)
    (hpq : 0 < g K.p K.q) :
    F.energy (K.xBj g • K.p + K.q) = Real.sqrt (K.Q2 g) / 2 * Real.sqrt (1 + K.gammaSq g) := by
  rw [hF.energy_add_q, hF.energy_xBj_smul_p hg hQ hpq]

/-- The incoming parton moves along `+z` in the Breit frame, with spatial part `(√Q² / 2) e_z`. -/
theorem IsBreit.spatialPart_xBj_smul_p (hF : F.IsBreit K) (hg : g.IsSymm) (hQ : 0 < K.Q2 g)
    (hpq : g K.p K.q ≠ 0) :
    F.spatialPart (K.xBj g • K.p) = (Real.sqrt (K.Q2 g) / 2) • breitAxis g K := by
  rw [hF.spatialPart_eq_breitLongitudinal_smul_breitAxis hg hQ
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))),
    breitLongitudinal_xBj_smul_p K hpq]

/-- **The struck quark recoils along `-z`** in the Breit frame, with spatial part
`-(√Q² / 2) e_z`, into the current hemisphere. -/
theorem IsBreit.spatialPart_xBj_smul_p_add_q (hF : F.IsBreit K) (hg : g.IsSymm)
    (hQ : 0 < K.Q2 g) (hpq : g K.p K.q ≠ 0) :
    F.spatialPart (K.xBj g • K.p + K.q) = -(Real.sqrt (K.Q2 g) / 2) • breitAxis g K := by
  rw [hF.spatialPart_eq_breitLongitudinal_smul_breitAxis hg hQ
    (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.subset_span (by simp))),
    breitLongitudinal_xBj_smul_p_add_q K hpq]

end Frame

end Jets
end QFT
end EpsilonEridani
