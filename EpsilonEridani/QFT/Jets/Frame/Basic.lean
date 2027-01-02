/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Orthogonal.Projection
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Rescaling
import EpsilonEridani.Mathematics.LinearAlgebra.FiniteDimensional.LemmasExtensions
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Reference frames: energy, spatial part and opening angle

Jet distances, hemisphere assignments and event shapes are not Lorentz invariant: each is defined
relative to a frame, and the frame is always an explicit argument. Over the abstract momentum space
`V` with bilinear form `g : Bilin V` used by `DisKinematics`, a frame is a vector `n` with
`0 < g n n` (timelike in the signature `(+,-,-,-)`), and

* the **energy** of `p` is `E(p) = g p n / √(g n n)`, a linear functional;
* the **spatial part** of `p` is `p_s = p - (g p n / g n n) • n`, the projection
  `LinearMap.BilinForm.orthogonalProjectionCompl g n` along `ℝ ∙ n` onto the `g`-orthogonal
  complement of `n`;
* the **spatial norm** of `p` is `|p_s| = √(-g p_s p_s)`, and the **cosine of the opening angle** of
  `a` and `b` is `cos θ_ab = -g a_s b_s / (|a_s| |b_s|)`.

For a symmetric `g` the spatial parts satisfy `g a_s b_s = g a b - E(a) E(b)`, so that
`cos θ_ab = (E(a) E(b) - g a b) / (|a_s| |b_s|)` for all momenta, and for `a = b` the spatial norm
is `|p_s| = √(E(p)² - g p p)`. When `g p_s p_s ≤ 0`, as for a Minkowski form, this is the
mass-shell relation `E² = m² + |p_s|²` with `m² = g p p`. Consequently a massless momentum
(`g p p = 0`) has `|p_s| = |E(p)|`, and for two massless momenta whose energies have the same sign

  `1 - cos θ_ab = g a b / (E(a) E(b))`,

the relation `2 a·b = 2 E_a E_b (1 - cos θ_ab)` on which the Durham and generalised-`k_T` distance
measures rest. A massive pseudojet, such as the `E`-scheme sum of two massless momenta, does not
satisfy it, which is why the massless hypotheses are stated; for it the general formula for
`cos θ_ab` above applies.

No signature hypothesis on `g` is imposed in the definitions. The names "magnitude" and "opening
angle" are justified when `g` is negative definite on the `g`-orthogonal complement of `n`, as for
a Minkowski form; mere nonpositivity would not do, since a form that vanishes on the spatial
parts makes `spatialNorm` `0` and `angle` `π/2` for every pair, collinear pairs included. The
Cauchy–Schwarz inequality `|g a_s b_s| ≤ |a_s| |b_s|` and its consequences, the bound
`|cos θ_ab| ≤ 1` and the fact that the **opening angle** `θ_ab = arccos (cos θ_ab)` has cosine
`cos θ_ab`, need only `g` symmetric and nonpositive on the complement, the hypotheses `hg` and
`hs` of `Frame.abs_apply_spatialPart_le`, `Frame.abs_cosAngle_le_one` and `Frame.cos_angle`.
Without any such hypothesis `spatialNorm`, `cosAngle` and `angle` are just the stated formulas.

## Main definitions

* `EpsilonEridani.QFT.Jets.Frame g`: a reference vector `n` with `0 < g n n` (timelike in the
  signature `(+,-,-,-)`) for the bilinear form `g`.
* `Frame.energy`, `Frame.spatialPart`: the energy functional and the spatial projection of a frame.
* `Frame.spatialNorm`, `Frame.cosAngle`, `Frame.angle`: the magnitude of the spatial part, and the
  cosine of the opening angle and the opening angle between two momenta.

The frame vector is data only up to positive rescaling: `Frame.energy_eq_of_n_eq_smul_of_pos`,
`Frame.spatialPart_eq_of_n_eq_smul`, `Frame.spatialNorm_eq_of_n_eq_smul`,
`Frame.cosAngle_eq_of_n_eq_smul` and `Frame.angle_eq_of_n_eq_smul` show that all five are
unchanged when `n` is replaced by `c • n` with `0 < c`; the last four hold for any `c` such that
`c • n` is again a frame.

## Main statements

* `Frame.spatialPart_orthogonal_n`, `Frame.energy_spatialPart`: the spatial part is orthogonal to
  the frame vector and carries no energy.
* `Frame.ker_spatialPart`, `Frame.range_spatialPart`: the spatial projection has kernel `ℝ ∙ n`
  and range the momenta `p` with `g p n = 0`, which by `Frame.ker_energy` are the momenta of zero
  energy.
* `Frame.finrank_range_spatialPart_add_one`: on a finite-dimensional momentum space the spatial
  parts form a space of one dimension fewer.
* `Frame.eq_of_energy_eq_of_spatialPart_eq`: a momentum is determined by its energy and its spatial
  part, and by `Frame.exists_energy_eq_spatialPart_eq` every energy and spatial part occur together.
* `Frame.exists_energy_eq_zero_apply_self_neg`: a spatial momentum of negative square exists in at
  least one spatial dimension, for `g` negative definite on spatial parts.
* `Frame.exists_orthonormal_pair`: two orthonormal spatial directions exist in at least two spatial
  dimensions, for `g` negative definite on spatial parts.
* `Frame.spatialPart_pairing_spatialPart`: `g a_s b_s = g a b - E(a) E(b)`.
* `Frame.spatialNorm_eq_sqrt_energy_sq_sub`: `|p_s| = √(E(p)² - g p p)`, and
  `Frame.spatialNorm_eq_abs_energy_of_massless`: a massless momentum has `|p_s| = |E(p)|`, and
  `Frame.spatialNorm_eq_energy_of_massless`: `|p_s| = E(p)` when moreover `0 ≤ E(p)`.
* `Frame.continuous_spatialNorm`: on a finite-dimensional `V` with its canonical topology the
  spatial norm is continuous.
* `Frame.cosAngle_eq_energy_mul_sub_div`: `cos θ_ab = (E(a) E(b) - g a b) / (|a_s| |b_s|)`.
* `Frame.one_sub_cosAngle_of_massless`: `1 - cos θ_ab = g a b / (E(a) E(b))` for massless `a`, `b`
  with `0 < E(a) E(b)`.
* `Frame.isPosSemidef_neg_restrict_range_spatialPart`: for a `g` symmetric and nonpositive on
  spatial momenta, `-g` is positive semidefinite on them.
* `Frame.abs_apply_spatialPart_le`, `Frame.abs_cosAngle_le_one`, `Frame.cos_angle`: for a `g`
  symmetric and nonpositive on spatial momenta, the Cauchy–Schwarz inequality for spatial parts, the
  bound `|cos θ_ab| ≤ 1`, and `cos θ_ab` as the cosine of the opening angle. For momenta whose
  spatial parts lie in a subspace, `Frame.abs_apply_spatialPart_le_of_mem` and
  `Frame.abs_cosAngle_le_one_of_mem` need the hypotheses only on that subspace.
* `Frame.span_image_spatialPart_le_range`, `Frame.isSymm_restrict_span_image_spatialPart`,
  `Frame.apply_self_nonpos_of_mem_span_image_spatialPart`: the spatial parts of a set of momenta
  span a space of spatial momenta, to which symmetry and nonpositivity of `g` on spatial momenta
  pass.
* `Frame.exists_smul_spatialPart_eq_of_abs_cosAngle_eq_one`: for a `g` symmetric and negative
  definite on a space containing the spatial parts of `a` and `b`, these are proportional when
  `|cos θ_ab| = 1`.
* `Frame.spatialNorm_mul_spatialNorm_of_finrank_eq_one`: in one spatial dimension the
  Cauchy–Schwarz inequality is an equality, `|a_s| |b_s| = |g a_s b_s|`, if `g` is nonpositive on
  the spatial part of `a`.
* `Frame.continuousAt_cosAngle`, `Frame.continuousAt_angle`: on a finite-dimensional momentum space
  the opening angle is continuous in the pair wherever both spatial norms are nonzero.
* `Frame.exists_forall_angle_eq_arccos_cos_sub`: two orthogonal spatial directions span a circle of
  directions, with momenta at every angle from each other.
* `Frame.tendsto_angle_add_smul_add_smul`: the opening angle between two momenta of nonzero spatial
  norm is continuous under small additions along fixed directions, on any momentum space.
* `Frame.angle_eq_zero_iff_cosAngle_eq_one`: for a `g` symmetric and nonpositive on spatial momenta,
  the opening angle vanishes exactly when `cos θ_ab = 1`.
* `Frame.angle_eq_zero_or_eq_pi_of_finrank_eq_one`: in one spatial dimension the opening angle of
  two momenta of nonzero spatial norm is `0` or `π`;
  `Frame.angle_eq_zero_of_finrank_eq_one_of_apply_spatialPart_neg`: it is `0` for two momenta in
  the same direction, if `g` is nonpositive on the spatial part of the first.
* `Frame.angle_zero_left`, `Frame.angle_zero_right`: the zero momentum makes angle `π / 2` with
  every momentum.
* `Frame.spatialNorm_ne_zero_left_of_angle_eq_zero`,
  `Frame.spatialNorm_ne_zero_right_of_angle_eq_zero`: two momenta at angle zero both have nonzero
  spatial norm.
* `Frame.tendsto_energy_smul_nhdsGT_zero`: a momentum of nonzero energy softened along its own
  direction has energy tending to zero through nonzero values.

A concrete frame, the rest frame of the `+--` Minkowski form, is in
`EpsilonEridani.QFT.Jets.Frame.Witness`.

## References

* S. Catani, Yu. L. Dokshitzer, M. Olsson, G. Turnock and B. R. Webber, *New clustering algorithm
  for multijet cross sections in e⁺e⁻ annihilation*, Phys. Lett. B 269 (1991) 432.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Jets

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- A frame for the bilinear form `g`: a reference vector `n` that is timelike, `0 < g n n`, in the
signature `(+,-,-,-)`. Energies, spatial parts and angles are taken relative to it. -/
@[ext]
structure Frame (g : Bilin V) where
  /-- The timelike reference vector (the four-velocity of the observer, up to normalisation). -/
  n : V
  /-- The reference vector is timelike. -/
  timelike : 0 < g n n

namespace Frame

variable {g : Bilin V} (F : Frame g)

/-! ### The energy -/

/-- The energy of a momentum relative to the frame, `E(p) = g p n / √(g n n)`, as a linear
functional. -/
def energy : V →ₗ[ℝ] ℝ :=
  (Real.sqrt (g F.n F.n))⁻¹ • g.flip F.n

theorem energy_apply (p : V) : F.energy p = g p F.n / Real.sqrt (g F.n F.n) := by
  simp [energy, div_eq_inv_mul]

/-- The frame vector has energy `√(g n n)`; for a unit-normalised frame vector this is `1`. -/
@[simp]
theorem energy_n : F.energy F.n = Real.sqrt (g F.n F.n) := by
  rw [energy_apply, Real.div_sqrt]

theorem energy_n_pos : 0 < F.energy F.n := by
  rw [energy_n]
  exact Real.sqrt_pos.mpr F.timelike

/-- A momentum carries no energy exactly when it is `g`-orthogonal to the frame vector. -/
theorem energy_eq_zero_iff {p : V} : F.energy p = 0 ↔ g p F.n = 0 := by
  rw [energy_apply, div_eq_zero_iff, or_iff_left (Real.sqrt_pos.mpr F.timelike).ne']

open Filter Topology in
/-- A momentum of nonzero energy softened along its own direction, `c • a` with `c → 0⁺`, has
energy tending to zero through nonzero values. -/
theorem tendsto_energy_smul_nhdsGT_zero {a : V} (ha : F.energy a ≠ 0) :
    Tendsto (fun c : ℝ => F.energy (c • a)) (𝓝[>] 0) (𝓝[≠] 0) := by
  simp_rw [map_smul, smul_eq_mul]
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using (tendsto_id.mul_const (F.energy a)).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
    exact mul_ne_zero hc.ne' ha

/-- The frame vector is nonzero. -/
theorem n_ne_zero : F.n ≠ 0 :=
  LinearMap.BilinForm.ne_zero_of_not_isOrtho_self F.n F.timelike.ne'

/-! ### The spatial part -/

/-- The spatial part of a momentum relative to the frame, `p - (g p n / g n n) • n`: the projection
`LinearMap.BilinForm.orthogonalProjectionCompl g n` along `ℝ ∙ n` onto the `g`-orthogonal
complement of `n`. -/
def spatialPart : V →ₗ[ℝ] V :=
  g.orthogonalProjectionCompl F.n

theorem spatialPart_def : F.spatialPart = g.orthogonalProjectionCompl F.n :=
  (rfl)

theorem spatialPart_apply (p : V) : F.spatialPart p = p - (g p F.n / g F.n F.n) • F.n :=
  g.orthogonalProjectionCompl_apply F.n p

/-- A momentum is the sum of its time part, along the frame vector, and its spatial part. -/
theorem energy_div_smul_add_spatialPart_eq (p : V) :
    (F.energy p / Real.sqrt (g F.n F.n)) • F.n + F.spatialPart p = p := by
  simp [energy_apply, spatialPart_apply, div_div, Real.mul_self_sqrt F.timelike.le]

/-- A momentum is determined by its energy and its spatial part. -/
theorem eq_of_energy_eq_of_spatialPart_eq {p q : V} (hE : F.energy p = F.energy q)
    (hs : F.spatialPart p = F.spatialPart q) : p = q := by
  rw [← F.energy_div_smul_add_spatialPart_eq p, ← F.energy_div_smul_add_spatialPart_eq q, hE, hs]

/-- The spatial part is `g`-orthogonal to the frame vector. -/
@[simp]
theorem spatialPart_orthogonal_n (p : V) : g (F.spatialPart p) F.n = 0 :=
  g.apply_orthogonalProjectionCompl_eq_zero F.timelike.ne' p

/-- The spatial part carries no energy. -/
@[simp]
theorem energy_spatialPart (p : V) : F.energy (F.spatialPart p) = 0 := by
  rw [energy_apply, spatialPart_orthogonal_n, zero_div]

@[simp]
theorem spatialPart_n : F.spatialPart F.n = 0 :=
  g.orthogonalProjectionCompl_apply_self F.timelike.ne'

theorem spatialPart_eq_self_iff {p : V} : F.spatialPart p = p ↔ g p F.n = 0 :=
  g.orthogonalProjectionCompl_eq_self_iff F.timelike.ne'

/-- A momentum of zero energy is its own spatial part. -/
theorem spatialPart_eq_self_of_energy_eq_zero {p : V} (h : F.energy p = 0) :
    F.spatialPart p = p :=
  F.spatialPart_eq_self_iff.2 (F.energy_eq_zero_iff.1 h)

/-- The pairing with a spatial momentum `v` of nonzero square does not vanish on all spatial
momenta. -/
theorem domRestrict_ker_energy_ne_zero {v : V} (hv : F.energy v = 0) (hvv : g v v ≠ 0) :
    (g v).domRestrict (LinearMap.ker F.energy) ≠ 0 := fun h => by
  have := LinearMap.congr_fun h ⟨v, hv⟩
  simp [hvv] at this

/-- The component of a momentum along a direction `v` of zero energy is that of its spatial part. -/
theorem apply_spatialPart_of_energy_eq_zero {v : V} (hv : F.energy v = 0) (p : V) :
    g v (F.spatialPart p) = g v p :=
  g.map_orthogonalProjectionCompl_of_map_eq_zero (F.energy_eq_zero_iff.1 hv) p

/-- The spatial projection is idempotent. -/
@[simp]
theorem spatialPart_spatialPart (p : V) : F.spatialPart (F.spatialPart p) = F.spatialPart p :=
  g.orthogonalProjectionCompl_orthogonalProjectionCompl F.n p

/-- Any energy and the spatial part of any momentum are carried together by some momentum:
`p = (E / √(g n n)) • n + v_s` has `E(p) = E` and `p_s = v_s`. -/
theorem exists_energy_eq_spatialPart_eq (E : ℝ) (v : V) :
    ∃ p, F.energy p = E ∧ F.spatialPart p = F.spatialPart v :=
  ⟨(E / Real.sqrt (g F.n F.n)) • F.n + F.spatialPart v,
    by simp [div_mul_cancel₀ _ (Real.sqrt_pos.mpr F.timelike).ne'], by simp⟩

/-- The momenta with vanishing spatial part are the multiples of the frame vector. -/
theorem ker_spatialPart : LinearMap.ker F.spatialPart = ℝ ∙ F.n :=
  g.ker_orthogonalProjectionCompl F.timelike.ne'

/-- The spatial parts are exactly the momenta `p` with `g p n = 0`, that is, the orthogonal
complement of `ℝ ∙ n` for `g.flip` in the sense of `LinearMap.BilinForm.orthogonal`. For a
symmetric form this is `g.orthogonal (ℝ ∙ n)`. -/
theorem range_spatialPart : LinearMap.range F.spatialPart = g.flip.orthogonal (ℝ ∙ F.n) :=
  g.range_orthogonalProjectionCompl F.timelike.ne'

/-- On a finite-dimensional momentum space, the space of spatial parts has one dimension fewer than
the momentum space. -/
theorem finrank_range_spatialPart_add_one [Module.Finite ℝ V] :
    Module.finrank ℝ (LinearMap.range F.spatialPart) + 1 = Module.finrank ℝ V := by
  rw [F.range_spatialPart]
  exact g.flip.finrank_orthogonal_span_singleton_add_one (by simpa using F.timelike.ne')

/-- The momenta of zero energy are the spatial momenta: the kernel of the energy is the range
`g.flip.orthogonal (ℝ ∙ n)` of the spatial projection. -/
theorem ker_energy : LinearMap.ker F.energy = g.flip.orthogonal (ℝ ∙ F.n) := by
  rw [← F.range_spatialPart]
  ext p
  rw [LinearMap.mem_ker, F.energy_eq_zero_iff, ← F.spatialPart_eq_self_iff]
  exact ⟨fun h ↦ ⟨p, h⟩, by rintro ⟨w, rfl⟩; exact F.spatialPart_spatialPart w⟩

/-- The spatial part is a projection onto `g.flip.orthogonal (ℝ ∙ n)` in the sense of
`LinearMap.IsProj`, splitting `V` as `ℝ ∙ n ⊕` (spatial momenta). -/
theorem isProj_spatialPart : LinearMap.IsProj (g.flip.orthogonal (ℝ ∙ F.n)) F.spatialPart :=
  g.isProj_orthogonalProjectionCompl F.timelike.ne'

/-- The `g`-product of two spatial parts, `g a_s b_s = g a b - E(a) E(b)`. For `a = b` this is the
mass-shell relation `g p_s p_s = m² - E(p)²`. -/
theorem spatialPart_pairing_spatialPart (hg : g.IsSymm) (a b : V) :
    g (F.spatialPart a) (F.spatialPart b) = g a b - F.energy a * F.energy b := by
  rw [spatialPart_def, g.orthogonalProjectionCompl_pairing F.n a b, energy_apply, energy_apply,
    hg.eq F.n b, div_mul_div_comm _ (Real.sqrt _), Real.mul_self_sqrt F.timelike.le]

/-- For a `g` symmetric on spatial momenta, the pairing of two spatial parts is symmetric. -/
theorem apply_spatialPart_comm (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (a b : V) : g (F.spatialPart a) (F.spatialPart b) = g (F.spatialPart b) (F.spatialPart a) := by
  simpa [LinearMap.BilinForm.restrict_apply] using
    hg.eq (F.spatialPart.rangeRestrict a) (F.spatialPart.rangeRestrict b)

/-- A form is symmetric on spatial momenta exactly when the pairing of any two spatial parts is
symmetric. -/
theorem isSymm_restrict_range_spatialPart_iff :
    (g.restrict (LinearMap.range F.spatialPart)).IsSymm ↔
      ∀ a b, g (F.spatialPart a) (F.spatialPart b) = g (F.spatialPart b) (F.spatialPart a) := by
  refine ⟨F.apply_spatialPart_comm, fun h => ⟨fun x y => ?_⟩⟩
  obtain ⟨a, ha⟩ := LinearMap.mem_range.mp x.property
  obtain ⟨b, hb⟩ := LinearMap.mem_range.mp y.property
  simpa [LinearMap.BilinForm.restrict_apply, ← ha, ← hb] using h a b

/-- For a `g` symmetric and nonpositive on spatial momenta, as a Minkowski form is, `-g` is positive
semidefinite on spatial momenta. -/
theorem isPosSemidef_neg_restrict_range_spatialPart
    (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) :
    (-g.restrict (LinearMap.range F.spatialPart)).IsPosSemidef := by
  refine LinearMap.BilinForm.isPosSemidef_def.2 ⟨hg.neg, ⟨fun x => ?_⟩⟩
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp x.property
  simpa [LinearMap.BilinForm.restrict_apply, ← hv] using hs v

/-- The spatial parts of a set of momenta span a subspace of the space of spatial momenta. -/
theorem span_image_spatialPart_le_range (t : Set V) :
    Submodule.span ℝ (F.spatialPart '' t) ≤ LinearMap.range F.spatialPart :=
  Submodule.span_le.2 (Set.image_subset_range _ _)

/-- A form symmetric on spatial momenta is symmetric on the span of the spatial parts of any set of
momenta. -/
theorem isSymm_restrict_span_image_spatialPart
    (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm) (t : Set V) :
    (g.restrict (Submodule.span ℝ (F.spatialPart '' t))).IsSymm := by
  refine ⟨fun x y => ?_⟩
  simpa [LinearMap.BilinForm.restrict_apply] using
    hg.eq ⟨x, F.span_image_spatialPart_le_range t x.property⟩
      ⟨y, F.span_image_spatialPart_le_range t y.property⟩

/-- A form nonpositive on spatial momenta is nonpositive on the span of the spatial parts of any set
of momenta. -/
theorem apply_self_nonpos_of_mem_span_image_spatialPart
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) {t : Set V} {v : V}
    (hv : v ∈ Submodule.span ℝ (F.spatialPart '' t)) : g v v ≤ 0 := by
  obtain ⟨w, rfl⟩ := LinearMap.mem_range.1 (F.span_image_spatialPart_le_range t hv)
  exact hs w

/-! ### The spatial norm and the opening angle -/

/-- The magnitude `|p_s| = √(-g p_s p_s)` of the spatial part of a momentum. -/
def spatialNorm (p : V) : ℝ :=
  Real.sqrt (-g (F.spatialPart p) (F.spatialPart p))

theorem spatialNorm_def (p : V) :
    F.spatialNorm p = Real.sqrt (-g (F.spatialPart p) (F.spatialPart p)) :=
  (rfl)

/-- The square of the spatial norm is the negated self-pairing when that pairing is nonpositive. -/
theorem spatialNorm_sq {p : V} (hp : g (F.spatialPart p) (F.spatialPart p) ≤ 0) :
    F.spatialNorm p ^ 2 = -g (F.spatialPart p) (F.spatialPart p) := by
  rw [spatialNorm_def, Real.sq_sqrt (neg_nonneg.2 hp)]

/-- A form that is negative definite on the spatial parts is nonpositive on them. -/
theorem apply_spatialPart_self_nonpos
    (hneg : ∀ v, F.spatialPart v ≠ 0 → g (F.spatialPart v) (F.spatialPart v) < 0) (v : V) :
    g (F.spatialPart v) (F.spatialPart v) ≤ 0 := by
  by_cases h : F.spatialPart v = 0
  · simp [h]
  · exact (hneg v h).le

/-- A spatial momentum of negative square exists when there is a nonzero spatial momentum and `g` is
negative definite on the spatial parts. -/
theorem exists_energy_eq_zero_apply_self_neg
    (hneg : ∀ v, F.spatialPart v ≠ 0 → g (F.spatialPart v) (F.spatialPart v) < 0)
    (hdim : 0 < Module.finrank ℝ (LinearMap.ker F.energy)) :
    ∃ w, F.energy w = 0 ∧ g w w < 0 := by
  have := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨w, hw⟩ := exists_ne (0 : LinearMap.ker F.energy)
  have hws : F.spatialPart w = w := F.spatialPart_eq_self_of_energy_eq_zero w.property
  exact ⟨w, w.property, by simpa [hws, hw] using hneg w⟩

/-- Two orthonormal spatial directions exist when the space of spatial momenta has dimension at
least two and `g` is negative definite on it. -/
theorem exists_orthonormal_pair
    (hneg : ∀ v, F.spatialPart v ≠ 0 → g (F.spatialPart v) (F.spatialPart v) < 0)
    (hdim : 2 ≤ Module.finrank ℝ (LinearMap.ker F.energy)) :
    ∃ e₁ e₂, F.energy e₁ = 0 ∧ F.energy e₂ = 0 ∧ g e₁ e₁ = -1 ∧ g e₂ e₂ = -1 ∧ g e₁ e₂ = 0 := by
  have := Module.finite_of_finrank_pos (zero_lt_two.trans_le hdim)
  have hunit {x : V} (hx : F.energy x = 0) (hx0 : x ≠ 0) : ∃ c : ℝ, g (c • x) (c • x) = -1 := by
    have hxs : F.spatialPart x = x := F.spatialPart_eq_self_of_energy_eq_zero hx
    have hlt := hneg x (by rwa [hxs])
    rw [hxs] at hlt
    exact ⟨_, g.apply_inv_sqrt_neg_smul_self hlt⟩
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (zero_lt_two.trans_le hdim)
  obtain ⟨c, hc⟩ := hunit x.property (by simpa using hx)
  obtain ⟨y, hy0, hy⟩ := LinearMap.exists_ne_zero_forall_apply_eq_zero
    (fun _ : Unit => (g (c • (x : V))).domRestrict (LinearMap.ker F.energy))
    (by rw [Fintype.card_unit]; omega)
  obtain ⟨d, hd⟩ := hunit y.property (by simpa using hy0)
  have hxy : g (c • (x : V)) y = 0 := by
    simpa only [LinearMap.domRestrict_apply] using hy ()
  exact ⟨_, _, by simp [LinearMap.mem_ker.1 x.property], by simp [LinearMap.mem_ker.1 y.property],
    hc, hd, by rw [map_smul, hxy, smul_zero]⟩

@[simp]
theorem spatialNorm_nonneg (p : V) : 0 ≤ F.spatialNorm p := by
  rw [spatialNorm_def]
  exact Real.sqrt_nonneg _

@[simp]
theorem spatialNorm_pos_iff (p : V) :
    0 < F.spatialNorm p ↔ g (F.spatialPart p) (F.spatialPart p) < 0 := by
  rw [spatialNorm_def, Real.sqrt_pos, neg_pos]

/-- The frame vector has no spatial extent. -/
@[simp]
theorem spatialNorm_n : F.spatialNorm F.n = 0 := by
  simp [spatialNorm_def]

/-- The spatial norm only sees the spatial part. -/
@[simp]
theorem spatialNorm_spatialPart (p : V) : F.spatialNorm (F.spatialPart p) = F.spatialNorm p := by
  simp [spatialNorm_def]

@[simp]
theorem spatialNorm_zero : F.spatialNorm 0 = 0 := by
  simp [spatialNorm_def]

@[simp]
theorem spatialNorm_smul (c : ℝ) (p : V) : F.spatialNorm (c • p) = |c| * F.spatialNorm p := by
  simp only [spatialNorm_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_neg, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]

/-- Reversing a momentum does not change its spatial norm. -/
@[simp]
theorem spatialNorm_neg (p : V) : F.spatialNorm (-p) = F.spatialNorm p := by
  simp only [spatialNorm_def, map_neg, LinearMap.neg_apply, neg_neg]

/-- The spatial norm in terms of the energy and the invariant mass, `|p_s| = √(E(p)² - g p p)`. -/
theorem spatialNorm_eq_sqrt_energy_sq_sub (hg : g.IsSymm) (p : V) :
    F.spatialNorm p = Real.sqrt (F.energy p ^ 2 - g p p) := by
  rw [spatialNorm_def, F.spatialPart_pairing_spatialPart hg]
  congr 1
  ring

/-- With the canonical topology on the momentum space, the energy is continuous. -/
@[fun_prop]
theorem continuous_energy [TopologicalSpace V] [IsModuleTopology ℝ V] : Continuous F.energy :=
  IsModuleTopology.continuous_of_linearMap F.energy

/-- With the canonical topology on the momentum space, the spatial projection is continuous. -/
@[fun_prop]
theorem continuous_spatialPart [TopologicalSpace V] [IsModuleTopology ℝ V] :
    Continuous F.spatialPart :=
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  IsModuleTopology.continuous_of_linearMap F.spatialPart

/-- On a finite-dimensional momentum space with its canonical topology, the pairing
`g (a_s, b_s)` of spatial parts is continuous in the pair `(a, b)`. -/
theorem continuous_apply_spatialPart [TopologicalSpace V] [IsModuleTopology ℝ V]
    [Module.Finite ℝ V] : Continuous fun x : V × V => g (F.spatialPart x.1) (F.spatialPart x.2) :=
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  (IsModuleTopology.continuous_bilinear_of_finite_left g).comp
    ((F.continuous_spatialPart.comp continuous_fst).prodMk
      (F.continuous_spatialPart.comp continuous_snd))

/-- On a finite-dimensional momentum space with its canonical topology, the spatial norm is
continuous. -/
@[fun_prop]
theorem continuous_spatialNorm [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V] :
    Continuous F.spatialNorm := by
  rw [funext F.spatialNorm_def]
  exact Real.continuous_sqrt.comp
    (F.continuous_apply_spatialPart.comp (continuous_id.prodMk continuous_id)).neg

/-- A massless momentum has spatial norm equal to the absolute value of its energy. -/
theorem spatialNorm_eq_abs_energy_of_massless (hg : g.IsSymm) {p : V} (hp : g p p = 0) :
    F.spatialNorm p = |F.energy p| := by
  rw [F.spatialNorm_eq_sqrt_energy_sq_sub hg, hp, sub_zero, Real.sqrt_sq_eq_abs]

/-- A momentum with no spatial part has spatial norm zero. -/
theorem spatialNorm_eq_zero_of_spatialPart_eq_zero {p : V} (h : F.spatialPart p = 0) :
    F.spatialNorm p = 0 := by
  rw [← spatialNorm_spatialPart, h, spatialNorm_zero]

/-- Every momentum of a final state of zero total spatial norm has spatial norm zero. -/
theorem spatialNorm_eq_zero_of_mem_of_sum_map_spatialNorm_eq_zero {s : Multiset V}
    (h : (s.map F.spatialNorm).sum = 0) {a : V} (ha : a ∈ s) : F.spatialNorm a = 0 :=
  Multiset.all_zero_of_le_zero_le_of_sum_eq_zero
    (Multiset.forall_mem_map_iff.2 fun c _ => F.spatialNorm_nonneg c) h _
    (Multiset.mem_map_of_mem _ ha)

/-- A massless momentum of nonnegative energy has spatial norm equal to its energy. -/
theorem spatialNorm_eq_energy_of_massless (hg : g.IsSymm) {p : V} (hp : g p p = 0)
    (hE : 0 ≤ F.energy p) : F.spatialNorm p = F.energy p := by
  rw [F.spatialNorm_eq_abs_energy_of_massless hg hp, abs_of_nonneg hE]

/-- The cosine of the opening angle between two momenta in the frame,
`cos θ_ab = -g a_s b_s / (|a_s| |b_s|)`. -/
def cosAngle (a b : V) : ℝ :=
  -g (F.spatialPart a) (F.spatialPart b) / (F.spatialNorm a * F.spatialNorm b)

theorem cosAngle_def (a b : V) :
    F.cosAngle a b = -g (F.spatialPart a) (F.spatialPart b) / (F.spatialNorm a * F.spatialNorm b) :=
  (rfl)

/-- The cosine of the opening angle only sees the spatial part of its first argument. -/
@[simp]
theorem cosAngle_spatialPart_left (a b : V) : F.cosAngle (F.spatialPart a) b = F.cosAngle a b := by
  simp [cosAngle_def]

/-- The cosine of the opening angle only sees the spatial part of its second argument. -/
@[simp]
theorem cosAngle_spatialPart_right (a b : V) :
    F.cosAngle a (F.spatialPart b) = F.cosAngle a b := by
  simp [cosAngle_def]

theorem cosAngle_comm (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (a b : V) : F.cosAngle a b = F.cosAngle b a := by
  rw [cosAngle_def, cosAngle_def, F.apply_spatialPart_comm hg, mul_comm]

/-- For a momentum of nonzero spatial norm, the cosine of its opening angle with itself is `1`. -/
theorem cosAngle_self {p : V} (hp : F.spatialNorm p ≠ 0) : F.cosAngle p p = 1 := by
  have hpos : 0 < -g (F.spatialPart p) (F.spatialPart p) :=
    neg_pos.mpr ((F.spatialNorm_pos_iff p).mp ((F.spatialNorm_nonneg p).lt_of_ne' hp))
  rw [cosAngle_def, spatialNorm_def, Real.mul_self_sqrt hpos.le, div_self hpos.ne']

/-- Rescaling a momentum by a positive factor does not change its direction. -/
theorem cosAngle_smul_left_of_pos {c : ℝ} (hc : 0 < c) (a b : V) :
    F.cosAngle (c • a) b = F.cosAngle a b := by
  simp only [cosAngle_def, spatialNorm_smul, abs_of_pos hc, map_smul, LinearMap.smul_apply,
    smul_eq_mul, mul_assoc, ← mul_neg, mul_div_mul_left _ _ hc.ne']

/-- Rescaling a momentum by a positive factor does not change its direction. -/
theorem cosAngle_smul_right_of_pos {c : ℝ} (hc : 0 < c) (a b : V) :
    F.cosAngle a (c • b) = F.cosAngle a b := by
  simp only [cosAngle_def, spatialNorm_smul, abs_of_pos hc, map_smul, smul_eq_mul]
  rw [mul_left_comm, ← mul_neg, mul_div_mul_left _ _ hc.ne']

/-- Reversing the first momentum reverses the direction: `cos θ` changes sign. -/
@[simp]
theorem cosAngle_neg_left (a b : V) : F.cosAngle (-a) b = -F.cosAngle a b := by
  simp only [cosAngle_def, spatialNorm_neg, map_neg, LinearMap.neg_apply, neg_div]

/-- Reversing the second momentum reverses the direction: `cos θ` changes sign. -/
@[simp]
theorem cosAngle_neg_right (a b : V) : F.cosAngle a (-b) = -F.cosAngle a b := by
  simp only [cosAngle_def, spatialNorm_neg, map_neg, neg_div]

/-- The cosine of the opening angle in terms of energies and the invariant `g a b`,
`cos θ_ab = (E(a) E(b) - g a b) / (|a_s| |b_s|)`, for arbitrary (massive or massless) momenta. -/
theorem cosAngle_eq_energy_mul_sub_div (hg : g.IsSymm) (a b : V) :
    F.cosAngle a b = (F.energy a * F.energy b - g a b) / (F.spatialNorm a * F.spatialNorm b) := by
  rw [cosAngle_def, F.spatialPart_pairing_spatialPart hg, neg_sub]

/-- For two massless momenta whose energies have the same sign,
`1 - cos θ_ab = g a b / (E(a) E(b))`; that is, `2 a·b = 2 E_a E_b (1 - cos θ_ab)`. -/
theorem one_sub_cosAngle_of_massless (hg : g.IsSymm) {a b : V} (ha : g a a = 0)
    (hb : g b b = 0) (hE : 0 < F.energy a * F.energy b) :
    1 - F.cosAngle a b = g a b / (F.energy a * F.energy b) := by
  rw [F.cosAngle_eq_energy_mul_sub_div hg, F.spatialNorm_eq_abs_energy_of_massless hg ha,
    F.spatialNorm_eq_abs_energy_of_massless hg hb, ← abs_mul, abs_of_pos hE, sub_div,
    div_self hE.ne', sub_sub_cancel]

/-- The **Cauchy–Schwarz inequality** for spatial parts, `|g a_s b_s| ≤ |a_s| |b_s|`, for two
momenta whose spatial parts lie in a subspace `S` on which the form is symmetric and
nonpositive. -/
theorem abs_apply_spatialPart_le_of_mem {S : Submodule ℝ V} (hg : (g.restrict S).IsSymm)
    (hs : ∀ v ∈ S, g v v ≤ 0) {a b : V} (ha : F.spatialPart a ∈ S) (hb : F.spatialPart b ∈ S) :
    |g (F.spatialPart a) (F.spatialPart b)| ≤ F.spatialNorm a * F.spatialNorm b := by
  have h := (-g.restrict S).apply_sq_le_of_symm (fun v => by simpa using hs v v.property)
    (LinearMap.BilinForm.isSymm_iff.1 hg.neg) ⟨_, ha⟩ ⟨_, hb⟩
  rw [spatialNorm_def, spatialNorm_def, ← Real.sqrt_mul (neg_nonneg.2 (hs _ ha))]
  exact Real.abs_le_sqrt (by simpa [LinearMap.BilinForm.restrict_apply] using h)

/-- The **Cauchy–Schwarz inequality** for spatial parts, `|g a_s b_s| ≤ |a_s| |b_s|`, for a `g`
that is symmetric and nonpositive on spatial momenta, as a Minkowski form is. -/
theorem abs_apply_spatialPart_le (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (a b : V) :
    |g (F.spatialPart a) (F.spatialPart b)| ≤ F.spatialNorm a * F.spatialNorm b :=
  F.abs_apply_spatialPart_le_of_mem hg (by rintro _ ⟨v, rfl⟩; exact hs v)
    (LinearMap.mem_range_self _ a) (LinearMap.mem_range_self _ b)

/-- For a `g` symmetric and nonpositive on spatial momenta, multiplying the opening-angle cosine
by the product of the spatial norms recovers the negated spatial pairing, including at zero norm. -/
theorem cosAngle_mul_spatialNorm_mul_spatialNorm
    (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (hs : ∀ p, g (F.spatialPart p) (F.spatialPart p) ≤ 0) (a b : V) :
    F.cosAngle a b * (F.spatialNorm a * F.spatialNorm b) =
      -g (F.spatialPart a) (F.spatialPart b) := by
  by_cases h : F.spatialNorm a * F.spatialNorm b = 0
  · have hab := F.abs_apply_spatialPart_le hg hs a b
    rw [h, abs_nonpos_iff] at hab
    simp [h, hab]
  rw [cosAngle_def, div_mul_cancel₀ _ h]

/-- The spatial momentum magnitude satisfies the triangle inequality for a symmetric form
that is nonpositive on spatial momenta. -/
theorem spatialNorm_add_le (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (a b : V) :
    F.spatialNorm (a + b) ≤ F.spatialNorm a + F.spatialNorm b := by
  have ha := F.spatialNorm_sq (hs a)
  have hb := F.spatialNorm_sq (hs b)
  have hab := (abs_le.1 (F.abs_apply_spatialPart_le (hg.restrict _) hs a b)).1
  rw [spatialNorm_def, Real.sqrt_le_left (add_nonneg (F.spatialNorm_nonneg a)
    (F.spatialNorm_nonneg b))]
  simp only [map_add, LinearMap.add_apply, hg.eq (F.spatialPart b) (F.spatialPart a)]
  nlinarith

/-- For a symmetric `g` nonpositive on spatial momenta, the spatial norm of a multiset sum
is at most the sum of the spatial norms. -/
theorem spatialNorm_sum_le (hg : g.IsSymm)
    (hs : ∀ p, g (F.spatialPart p) (F.spatialPart p) ≤ 0) (s : Multiset V) :
    F.spatialNorm s.sum ≤ (s.map F.spatialNorm).sum :=
  Multiset.le_sum_of_subadditive F.spatialNorm (by simp) (F.spatialNorm_add_le hg hs) s

/-- For a symmetric `g` nonpositive on spatial momenta, a sum with nonzero spatial norm
has a summand with nonzero spatial norm. -/
theorem exists_mem_spatialNorm_ne_zero_of_spatialNorm_sum_ne_zero (hg : g.IsSymm)
    (hs : ∀ p, g (F.spatialPart p) (F.spatialPart p) ≤ 0) {s : Multiset V}
    (h : F.spatialNorm s.sum ≠ 0) : ∃ p ∈ s, F.spatialNorm p ≠ 0 := by
  by_contra! hz
  have hsum : (s.map F.spatialNorm).sum = 0 :=
    Multiset.sum_eq_zero (Multiset.forall_mem_map_iff.2 hz)
  have hle := F.spatialNorm_sum_le hg hs s
  rw [hsum] at hle
  exact h (hle.antisymm (F.spatialNorm_nonneg _))

/-- For two momenta whose spatial parts lie in a subspace `S` on which the form is symmetric and
nonpositive, `cos θ_ab` lies in `[-1, 1]`. -/
theorem abs_cosAngle_le_one_of_mem {S : Submodule ℝ V} (hg : (g.restrict S).IsSymm)
    (hs : ∀ v ∈ S, g v v ≤ 0) {a b : V} (ha : F.spatialPart a ∈ S) (hb : F.spatialPart b ∈ S) :
    |F.cosAngle a b| ≤ 1 := by
  have hn := mul_nonneg (F.spatialNorm_nonneg a) (F.spatialNorm_nonneg b)
  rw [cosAngle_def, abs_div, abs_neg, abs_of_nonneg hn]
  exact div_le_one_of_le₀ (F.abs_apply_spatialPart_le_of_mem hg hs ha hb) hn

/-- For a `g` that is symmetric and nonpositive on spatial momenta, `cos θ_ab` lies in
`[-1, 1]`. -/
theorem abs_cosAngle_le_one (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (a b : V) : |F.cosAngle a b| ≤ 1 :=
  F.abs_cosAngle_le_one_of_mem hg (by rintro _ ⟨v, rfl⟩; exact hs v)
    (LinearMap.mem_range_self _ a) (LinearMap.mem_range_self _ b)

theorem cosAngle_le_one (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (a b : V) : F.cosAngle a b ≤ 1 :=
  (abs_le.1 (F.abs_cosAngle_le_one hg hs a b)).2

theorem neg_one_le_cosAngle (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (a b : V) : -1 ≤ F.cosAngle a b :=
  (abs_le.1 (F.abs_cosAngle_le_one hg hs a b)).1

/-- The equality case of the Cauchy–Schwarz inequality: two momenta with `|cos θ_ab| = 1`, whose
spatial parts lie in a subspace `S` on which the form is symmetric and negative definite, have
proportional spatial parts. -/
theorem exists_smul_spatialPart_eq_of_abs_cosAngle_eq_one {S : Submodule ℝ V}
    (hg : (g.restrict S).IsSymm) (hs : ∀ v ∈ S, v ≠ 0 → g v v < 0) {a b : V}
    (ha : F.spatialPart a ∈ S) (hb : F.spatialPart b ∈ S) (hab : |F.cosAngle a b| = 1) :
    ∃ c : ℝ, c • F.spatialPart a = F.spatialPart b := by
  have hn : F.spatialNorm a * F.spatialNorm b ≠ 0 := fun h => by simp [cosAngle_def, h] at hab
  have hna := (F.spatialNorm_pos_iff a).1
    ((F.spatialNorm_nonneg a).lt_of_ne' (left_ne_zero_of_mul hn))
  have hnb := (F.spatialNorm_pos_iff b).1
    ((F.spatialNorm_nonneg b).lt_of_ne' (right_ne_zero_of_mul hn))
  have ha0 : F.spatialPart a ≠ 0 := fun h => by simp [h] at hna
  have hsq : g (F.spatialPart a) (F.spatialPart b) ^ 2 =
      g (F.spatialPart a) (F.spatialPart a) * g (F.spatialPart b) (F.spatialPart b) := by
    rw [cosAngle_def, abs_div, abs_neg, div_eq_one_iff_eq (abs_ne_zero.2 hn)] at hab
    rw [← sq_abs, hab, sq_abs, mul_pow, F.spatialNorm_sq hna.le, F.spatialNorm_sq hnb.le,
      neg_mul_neg]
  have hdep : ¬ LinearIndependent ℝ ![(⟨_, ha⟩ : S), ⟨_, hb⟩] := by
    rw [← (-g.restrict S).apply_sq_lt_iff_linearIndependent_of_symm
      (fun v hv => by simpa using hs v v.property (by simpa using hv))
      (LinearMap.BilinForm.isSymm_iff.1 hg.neg), not_lt]
    simpa [LinearMap.BilinForm.restrict_apply] using hsq.ge
  rw [LinearIndependent.pair_iff' (by simpa using ha0)] at hdep
  push Not at hdep
  obtain ⟨c, hc⟩ := hdep
  exact ⟨c, congrArg Subtype.val hc⟩

/-- On a finite-dimensional momentum space with its canonical topology, `cos θ_ab` is continuous
in the pair `(a, b)` wherever both spatial norms are nonzero. -/
theorem continuousAt_cosAngle [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V]
    {a b : V} (ha : F.spatialNorm a ≠ 0) (hb : F.spatialNorm b ≠ 0) :
    ContinuousAt (fun x : V × V => F.cosAngle x.1 x.2) (a, b) := by
  have hden : Continuous fun x : V × V => F.spatialNorm x.1 * F.spatialNorm x.2 :=
    (F.continuous_spatialNorm.comp continuous_fst).mul
      (F.continuous_spatialNorm.comp continuous_snd)
  simp_rw [cosAngle_def]
  exact F.continuous_apply_spatialPart.neg.continuousAt.div hden.continuousAt (mul_ne_zero ha hb)

/-! ### The opening angle -/

/-- The opening angle `θ_ab = arccos (cos θ_ab)` between two momenta in the frame, in `[0, π]`.
When `cos θ_ab` lies in `[-1, 1]` (`Frame.abs_cosAngle_le_one`) its cosine is `cos θ_ab`
(`Frame.cos_angle`). -/
def angle (a b : V) : ℝ :=
  Real.arccos (F.cosAngle a b)

theorem angle_def (a b : V) : F.angle a b = Real.arccos (F.cosAngle a b) :=
  (rfl)

@[simp]
theorem angle_nonneg (a b : V) : 0 ≤ F.angle a b :=
  Real.arccos_nonneg _

theorem angle_le_pi (a b : V) : F.angle a b ≤ Real.pi :=
  Real.arccos_le_pi _

/-- For a `g` symmetric and nonpositive on spatial momenta, the cosine of the opening angle
`Frame.angle a b` is `Frame.cosAngle a b`. -/
theorem cos_angle (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (a b : V) :
    Real.cos (F.angle a b) = F.cosAngle a b :=
  Real.cos_arccos (F.neg_one_le_cosAngle hg hs a b) (F.cosAngle_le_one hg hs a b)

theorem angle_comm (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (a b : V) : F.angle a b = F.angle b a := by
  rw [angle_def, angle_def, F.cosAngle_comm hg]

@[simp]
theorem angle_spatialPart_left (a b : V) : F.angle (F.spatialPart a) b = F.angle a b := by
  rw [angle_def, angle_def, cosAngle_spatialPart_left]

@[simp]
theorem angle_spatialPart_right (a b : V) : F.angle a (F.spatialPart b) = F.angle a b := by
  rw [angle_def, angle_def, cosAngle_spatialPart_right]

/-- Reversing a momentum replaces the opening angle by its supplement. -/
@[simp]
theorem angle_neg_left (a b : V) : F.angle (-a) b = Real.pi - F.angle a b := by
  rw [angle_def, angle_def, cosAngle_neg_left, Real.arccos_neg]

/-- Reversing a momentum replaces the opening angle by its supplement. -/
@[simp]
theorem angle_neg_right (a b : V) : F.angle a (-b) = Real.pi - F.angle a b := by
  rw [angle_def, angle_def, cosAngle_neg_right, Real.arccos_neg]

theorem angle_eq_zero_iff {a b : V} : F.angle a b = 0 ↔ 1 ≤ F.cosAngle a b := by
  rw [angle_def, Real.arccos_eq_zero]

/-- For a `g` symmetric and nonpositive on spatial momenta, the opening angle vanishes exactly when
`cos θ_ab = 1`. -/
theorem angle_eq_zero_iff_cosAngle_eq_one
    (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) {a b : V} :
    F.angle a b = 0 ↔ F.cosAngle a b = 1 := by
  rw [angle_eq_zero_iff, le_antisymm_iff, and_iff_right (F.cosAngle_le_one hg hs a b)]

/-- A momentum of nonzero spatial norm makes angle zero with itself. -/
theorem angle_self {p : V} (hp : F.spatialNorm p ≠ 0) : F.angle p p = 0 := by
  rw [angle_def, F.cosAngle_self hp, Real.arccos_one]

/-- The zero momentum makes angle `π / 2` with every momentum: `cos θ_0b` is `0 / 0 = 0`. -/
@[simp]
theorem angle_zero_left (b : V) : F.angle 0 b = Real.pi / 2 := by
  simp [angle_def, cosAngle_def]

/-- Every momentum makes angle `π / 2` with the zero momentum: `cos θ_a0` is `0 / 0 = 0`. -/
@[simp]
theorem angle_zero_right (a : V) : F.angle a 0 = Real.pi / 2 := by
  simp [angle_def, cosAngle_def]

/-- A momentum at angle zero to another has nonzero spatial norm: `cos θ_ab` is `0` when
`|a_s| = 0`. -/
theorem spatialNorm_ne_zero_left_of_angle_eq_zero {a b : V} (h : F.angle a b = 0) :
    F.spatialNorm a ≠ 0 := by
  intro ha
  norm_num [angle_eq_zero_iff, cosAngle_def, ha] at h

/-- A momentum to which another is at angle zero has nonzero spatial norm: `cos θ_ab` is `0`
when `|b_s| = 0`. -/
theorem spatialNorm_ne_zero_right_of_angle_eq_zero {a b : V} (h : F.angle a b = 0) :
    F.spatialNorm b ≠ 0 := by
  intro hb
  norm_num [angle_eq_zero_iff, cosAngle_def, hb] at h

/-- Rescaling a momentum by a positive factor does not change the opening angle. -/
theorem angle_smul_left_of_pos {c : ℝ} (hc : 0 < c) (a b : V) :
    F.angle (c • a) b = F.angle a b := by
  rw [angle_def, angle_def, F.cosAngle_smul_left_of_pos hc]

/-- Rescaling a momentum by a positive factor does not change the opening angle. -/
theorem angle_smul_right_of_pos {c : ℝ} (hc : 0 < c) (a b : V) :
    F.angle a (c • b) = F.angle a b := by
  rw [angle_def, angle_def, F.cosAngle_smul_right_of_pos hc]

/-- On a finite-dimensional momentum space with its canonical topology, the opening angle is
continuous in the pair `(a, b)` wherever both spatial norms are nonzero. -/
theorem continuousAt_angle [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V]
    {a b : V} (ha : F.spatialNorm a ≠ 0) (hb : F.spatialNorm b ≠ 0) :
    ContinuousAt (fun x : V × V => F.angle x.1 x.2) (a, b) :=
  Real.continuous_arccos.continuousAt.comp (F.continuousAt_cosAngle ha hb)

/-- The momenta of a circle of directions: two orthogonal spatial directions span momenta `x φ` of
energy and spatial norm `1` such that `x φ` and `x ψ` are at the angle `φ - ψ`, folded into
`[0, π]`. -/
theorem exists_forall_angle_eq_arccos_cos_sub (hg : g.IsSymm) {e₁ e₂ : V}
    (h₁ : F.spatialNorm e₁ ≠ 0) (h₂ : F.spatialNorm e₂ ≠ 0)
    (h₁₂ : g (F.spatialPart e₁) (F.spatialPart e₂) = 0) :
    ∃ x : ℝ → V, (∀ φ, F.energy (x φ) = 1) ∧ (∀ φ, F.spatialNorm (x φ) = 1) ∧
      ∀ φ ψ, F.angle (x φ) (x ψ) = Real.arccos (Real.cos (φ - ψ)) := by
  have hsq {e : V} (he : F.spatialNorm e ≠ 0) :
      g (F.spatialPart e) (F.spatialPart e) = -F.spatialNorm e ^ 2 := by
    rw [F.spatialNorm_sq ((F.spatialNorm_pos_iff e).1 ((F.spatialNorm_nonneg e).lt_of_ne' he)).le,
      neg_neg]
  have h₂₁ : g (F.spatialPart e₂) (F.spatialPart e₁) = 0 := by rw [hg.eq, h₁₂]
  choose x hxE hx using fun φ : ℝ => F.exists_energy_eq_spatialPart_eq 1
    ((Real.cos φ / F.spatialNorm e₁) • e₁ + (Real.sin φ / F.spatialNorm e₂) • e₂)
  have hpair (φ ψ : ℝ) : -g (F.spatialPart (x φ)) (F.spatialPart (x ψ)) = Real.cos (φ - ψ) := by
    simp only [hx, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hsq h₁, hsq h₂, h₁₂, h₂₁, Real.cos_sub]
    field_simp
    ring
  have hnorm (φ : ℝ) : F.spatialNorm (x φ) = 1 := by
    rw [spatialNorm_def, hpair, sub_self, Real.cos_zero, Real.sqrt_one]
  exact ⟨x, hxE, hnorm, fun φ ψ => by
    rw [angle_def, cosAngle_def, hpair, hnorm, hnorm, one_mul, div_one]⟩

/-- In one spatial dimension, if `g` is nonpositive on the spatial part of `a`, the Cauchy–Schwarz
inequality for spatial parts (`Frame.abs_apply_spatialPart_le`) is an equality. -/
theorem spatialNorm_mul_spatialNorm_of_finrank_eq_one {a b : V}
    (ha : g (F.spatialPart a) (F.spatialPart a) ≤ 0)
    (hdim : Module.finrank ℝ (LinearMap.ker F.energy) = 1) :
    F.spatialNorm a * F.spatialNorm b = |g (F.spatialPart a) (F.spatialPart b)| := by
  obtain ⟨w, -, hw⟩ := finrank_eq_one_iff'.1 hdim
  obtain ⟨c, hc⟩ := hw ⟨F.spatialPart a, F.energy_spatialPart a⟩
  obtain ⟨d, hd⟩ := hw ⟨F.spatialPart b, F.energy_spatialPart b⟩
  replace hc : c • (w : V) = F.spatialPart a := congrArg Subtype.val hc
  replace hd : d • (w : V) = F.spatialPart b := congrArg Subtype.val hd
  rw [spatialNorm_def, spatialNorm_def, ← Real.sqrt_mul (neg_nonneg.2 ha),
    ← Real.sqrt_sq_eq_abs, ← hc, ← hd]
  congr 1
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- In one spatial dimension, if `g` is nonpositive on the spatial part of `a`, two momenta in the
same direction, `g a_s b_s < 0`, are at angle zero. -/
theorem angle_eq_zero_of_finrank_eq_one_of_apply_spatialPart_neg {a b : V}
    (ha : g (F.spatialPart a) (F.spatialPart a) ≤ 0)
    (hdim : Module.finrank ℝ (LinearMap.ker F.energy) = 1)
    (hab : g (F.spatialPart a) (F.spatialPart b) < 0) : F.angle a b = 0 := by
  rw [angle_eq_zero_iff, cosAngle_def, F.spatialNorm_mul_spatialNorm_of_finrank_eq_one ha hdim,
    abs_of_neg hab, div_self (neg_pos.2 hab).ne']

/-- In one spatial dimension, the opening angle between two momenta of nonzero spatial norm is `0`
or `π`. -/
theorem angle_eq_zero_or_eq_pi_of_finrank_eq_one
    (hdim : Module.finrank ℝ (LinearMap.ker F.energy) = 1) {a b : V}
    (ha : F.spatialNorm a ≠ 0) (hb : F.spatialNorm b ≠ 0) :
    F.angle a b = 0 ∨ F.angle a b = Real.pi := by
  have ha' : g (F.spatialPart a) (F.spatialPart a) ≤ 0 :=
    ((F.spatialNorm_pos_iff a).1 ((F.spatialNorm_nonneg a).lt_of_ne' ha)).le
  have h := F.spatialNorm_mul_spatialNorm_of_finrank_eq_one (b := b) ha' hdim
  have h0 : g (F.spatialPart a) (F.spatialPart b) ≠ 0 := abs_ne_zero.1 (h ▸ mul_ne_zero ha hb)
  rcases h0.lt_or_gt with hab | hab
  · exact .inl (F.angle_eq_zero_of_finrank_eq_one_of_apply_spatialPart_neg ha' hdim hab)
  · right
    rw [angle_def, cosAngle_def, h, abs_of_pos hab, neg_div, div_self h0, Real.arccos_neg_one]

open Filter Topology in
/-- The opening angle between `a + s • u` and `b + t • v` tends to that between `a` and `b` as `s`
and `t` tend to zero, for `a` and `b` of nonzero spatial norm. No topology on the momentum space is
needed. -/
theorem tendsto_angle_add_smul_add_smul {a b : V} (ha : F.spatialNorm a ≠ 0)
    (hb : F.spatialNorm b ≠ 0) (u v : V) :
    Tendsto (fun x : ℝ × ℝ => F.angle (a + x.1 • u) (b + x.2 • v)) (𝓝 0) (𝓝 (F.angle a b)) := by
  simp only [angle_def]
  refine (Real.continuous_arccos.tendsto _).comp ?_
  simp only [cosAngle_def]
  refine Tendsto.div ?_ (Tendsto.mul ?_ ?_) (mul_ne_zero ha hb) <;>
  · simp only [spatialNorm_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul]
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)

/-! ### Rescaling the frame vector -/

/-- A vector of which the frame vector is a multiple is itself timelike: if `n = c • v` then
`0 < g v v`. -/
theorem timelike_of_n_eq_smul {c : ℝ} {v : V} (h : F.n = c • v) : 0 < g v v := by
  have htl := F.timelike
  rw [h, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, ← mul_assoc] at htl
  exact pos_of_mul_pos_right htl (mul_self_nonneg c)

/-- The energy is unchanged when the frame vector is rescaled by a positive factor. -/
theorem energy_eq_of_n_eq_smul_of_pos (F' : Frame g) {c : ℝ} (hc : 0 < c) (h : F'.n = c • F.n) :
    F'.energy = F.energy := by
  ext p
  simp only [energy_apply, h, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc.le,
    mul_div_mul_left _ _ hc.ne']

/-- For a right-separating form, two frames have equal energy functionals exactly when their
reference vectors differ by a positive scale factor. -/
theorem energy_eq_iff_exists_pos_smul (F' : Frame g) (hg : g.SeparatingRight) :
    F'.energy = F.energy ↔ ∃ c : ℝ, 0 < c ∧ F'.n = c • F.n := by
  constructor
  · intro hE
    have hpos := Real.sqrt_pos.mpr F.timelike
    have hpos' := Real.sqrt_pos.mpr F'.timelike
    refine ⟨_, div_pos hpos' hpos, ?_⟩
    apply LinearMap.ker_eq_bot.mp (LinearMap.separatingRight_iff_flip_ker_eq_bot.mp hg)
    ext p
    have hp := LinearMap.congr_fun hE p
    simp only [energy_apply, div_eq_iff hpos'.ne'] at hp
    simp only [LinearMap.flip_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hp]
    ring
  · rintro ⟨c, hc, hn⟩
    exact F.energy_eq_of_n_eq_smul_of_pos F' hc hn

/-- For a right-separating form, two frames with the same squared reference-vector norm
have equal energy functionals exactly when their reference vectors agree. -/
theorem energy_eq_iff_n_eq (F' : Frame g) (hg : g.SeparatingRight)
    (hnorm : g F'.n F'.n = g F.n F.n) : F'.energy = F.energy ↔ F'.n = F.n := by
  constructor
  · intro hE
    obtain ⟨c, _, hn⟩ := (F.energy_eq_iff_exists_pos_smul F' hg).mp hE
    have hc : c * F.energy F.n = 1 * F.energy F.n := calc
      c * F.energy F.n = F.energy F'.n := by rw [← smul_eq_mul, ← map_smul, ← hn]
      _ = F'.energy F'.n := LinearMap.congr_fun hE.symm _
      _ = 1 * F.energy F.n := by rw [one_mul, energy_n, energy_n, hnorm]
    simpa only [mul_right_cancel₀ F.energy_n_pos.ne' hc, one_smul] using hn
  · intro hn
    rw [Frame.ext hn]

/-- The spatial part is unchanged when the frame vector is rescaled by any factor; the factor is
nonzero because `F'.n` is timelike. -/
theorem spatialPart_eq_of_n_eq_smul (F' : Frame g) {c : ℝ} (h : F'.n = c • F.n) :
    F'.spatialPart = F.spatialPart := by
  have hc : c ≠ 0 := by
    rintro rfl
    simpa [h] using F'.timelike
  rw [spatialPart_def, spatialPart_def, h, g.orthogonalProjectionCompl_smul_eq hc]

/-- The spatial norm is unchanged when the frame vector is rescaled. -/
theorem spatialNorm_eq_of_n_eq_smul (F' : Frame g) {c : ℝ} (h : F'.n = c • F.n) :
    F'.spatialNorm = F.spatialNorm := by
  ext p
  rw [spatialNorm_def, spatialNorm_def, F.spatialPart_eq_of_n_eq_smul F' h]

/-- The cosine of the opening angle is unchanged when the frame vector is rescaled. -/
theorem cosAngle_eq_of_n_eq_smul (F' : Frame g) {c : ℝ} (h : F'.n = c • F.n) :
    F'.cosAngle = F.cosAngle := by
  ext a b
  rw [cosAngle_def, cosAngle_def, F.spatialPart_eq_of_n_eq_smul F' h,
    F.spatialNorm_eq_of_n_eq_smul F' h]

/-- The opening angle is unchanged when the frame vector is rescaled. -/
theorem angle_eq_of_n_eq_smul (F' : Frame g) {c : ℝ} (h : F'.n = c • F.n) :
    F'.angle = F.angle := by
  ext a b
  rw [angle_def, angle_def, F.cosAngle_eq_of_n_eq_smul F' h]

end Frame

end Jets
end QFT
end EpsilonEridani
