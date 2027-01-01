/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Jets.Frame.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Sym.Sym2
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Distance measures of sequential-recombination jet algorithms

A sequential-recombination algorithm decides at every step which two pseudojets to merge, or
which pseudojet to declare a completed jet, by comparing distances. This file defines the
distances and proves their behaviour in the soft and collinear limits, which is what the safety
of the resulting jets rests on.

* `ClusteringMeasure V` packages a pair distance, symmetric and nonnegative, with a beam distance
  of a single pseudojet. The pair distance is a function of an ordered pair carrying its symmetry
  as a field rather than a function on `Sym2 V`, because the measures are written on ordered
  arguments.
* `Frame.genKtBeamDist` and `Frame.genKtDist` are the generalised-`k_T` beam and pair distances
  with exponent `p` and radius `R` relative to a frame,
  `d_aB = E(a)^(2p)` and `d_ab = min (E(a)^(2p), E(b)^(2p)) θ_ab² / R²`,
  with `θ_ab` the opening angle `Frame.angle`; `p = 1` is the `k_T` algorithm, `p = 0`
  Cambridge–Aachen and `p = -1` anti-`k_T`. `Frame.genKtMeasure` packages them.
* `Frame.durhamDist` is the Durham distance `y_ab = 2 min (E(a)², E(b)²) (1 - cos θ_ab) / Q²`,
  the formula the floating-point `EpsilonEridani.Generator.durhamY` evaluates in the rest
  frame. The two agree only for momenta of nonnegative energy and nonzero spatial norm and
  `Q² > 0`: `durhamY` returns `0` at a zero spatial norm or `Q² ≤ 0`, while `durhamDist` keeps its
  formula, with `cos θ_ab = 0` at a zero spatial norm; and `durhamY` squares the smaller energy,
  while `durhamDist` takes the smaller square, which differ when an energy is negative.
  `Frame.durhamMeasure` pairs `durhamDist` with a constant beam distance `b`. When `b` is at least
  the cut, `ClusterStep` implements exclusive Durham clustering with this measure.
* `ClusteringMeasure.absSub d` is a toy measure on `ℝ`, with pair distance `|a - b|` and the
  constant beam distance `d`.

The energy power is written `(E(a)²)^p` with the real power `Real.rpow`, which equals
`E(a)^(2p)` for a momentum of nonnegative energy (`Frame.genKtBeamDist_of_energy_nonneg`) and is
nonnegative for every momentum. Mathlib's convention `0 ^ p = 0` for `p ≠ 0` makes the beam
distance of a momentum of zero energy `0`, not `∞`, for `p < 0`
(`Frame.genKtBeamDist_eq_zero_of_energy_eq_zero`, with
`Frame.genKtDist_eq_zero_of_energy_eq_zero_left/right` for the pair distance); the soft limits
for `p < 0` are therefore stated along momenta of nonzero energy approaching zero, never at
zero energy.

## Main statements

* `Frame.tendsto_genKtDist_left_of_tendsto_energy`: for `p > 0`, along any filter on which the
  energy of a momentum tends to zero, its pair distance from any fixed momentum tends to zero, as
  does its beam distance (`Frame.tendsto_genKtBeamDist_of_tendsto_energy`); the limits as the
  momentum itself tends to zero are `Frame.tendsto_genKtDist_nhds_zero_left` and
  `Frame.tendsto_genKtBeamDist_nhds_zero`.
* `Frame.tendsto_genKtBeamDist_atTop_of_tendsto_energy`: for `p < 0`, along any filter on which
  the energy of a momentum tends to zero through nonzero values, its beam distance diverges,
  while its pair distance from a fixed momentum `b` is eventually the `b`-weighted value
  `(E(b)²)^p θ_ab² / R²` (`Frame.eventually_genKtDist_left_eq_of_tendsto_energy`): for `p < 0` a
  soft momentum of nonzero energy is far from the beam, and its pair distance is set by its harder
  partner.
  `Frame.tendsto_genKtBeamDist_smul_nhdsGT_zero` and `Frame.eventually_genKtDist_smul_left_eq`
  are the case of a momentum softened along a fixed direction.
* `Frame.genKtDist_le_min_of_angle_le_abs`: when the opening angle of a pair is at most `|R|` the
  pair distance is at most both beam distances, for every pair as soon as `π ≤ |R|`
  (`Frame.genKtDist_le_min_of_pi_le_abs`). When both energies are nonzero, the pair distance is
  below both beam distances for an opening angle below `|R|`
  (`Frame.genKtDist_lt_min_of_angle_lt_abs`), and above the smaller one for an opening angle above
  `|R| ≠ 0` (`Frame.min_genKtBeamDist_lt_genKtDist_of_abs_lt_angle`).
* `Frame.tendsto_genKtDist_of_tendsto_angle`: for every `p`, along any filter on which the
  opening angle from `a` tends to zero, the pair distance from `a` tends to zero;
  `Frame.tendsto_genKtDist_nhds_self` is the case of a partner tending to `a`, for `a` of nonzero
  spatial norm on a finite-dimensional momentum space.
* `Frame.genKtBeamDist_eq_zero_of_energy_eq_zero`,
  `Frame.genKtDist_eq_zero_of_energy_eq_zero_left/right`:
  for a nonzero exponent the beam distance of a momentum of zero energy, and the pair distance
  of a pair in which either momentum has zero energy, are `0`; `Frame.genKtBeamDist_zero_right`
  and `Frame.genKtDist_zero_left/right` are the case of the zero momentum.
* `Frame.genKtDist_eq_zero_of_angle_eq_zero`: the pair distance vanishes on a collinear pair, in
  particular on two positive multiples of one momentum of nonzero spatial norm
  (`Frame.genKtDist_smul_smul_self`).
* `Frame.durhamDist_eq_zero_of_energy_eq_zero_left`, `Frame.durhamDist_eq_zero_of_cosAngle_eq_one`:
  the Durham distance vanishes when either momentum carries no energy or the opening angle has
  cosine one. It vanishes on two nonnegative multiples of one momentum if a coefficient is zero,
  the momentum has zero energy, or it has nonzero spatial norm (`Frame.durhamDist_smul_smul_self`).
  In particular, it vanishes on the fragments of an exact collinear split under these conditions
  (`Frame.durhamDist_smul_one_sub_smul`).
* `Frame.durhamDist_le_four_mul_min_div` and `Frame.durhamDist_le_four_mul_max_div`: it is at most
  `4 min (E(a)², E(b)²) / Q²`, hence at most `4 max (E(a)², E(b)²) / Q²`, for a symmetric `g`
  nonpositive on spatial momenta and `0 ≤ Q²`.

## References

* S. Catani, Yu. L. Dokshitzer, M. Olsson, G. Turnock and B. R. Webber, *New clustering algorithm
  for multijet cross sections in e⁺e⁻ annihilation*, Phys. Lett. B 269 (1991) 432.
* M. Cacciari, G. P. Salam and G. Soyez, *The anti-k_t jet clustering algorithm*, JHEP 04 (2008)
  063.
* G. P. Salam, *Towards jetography*, Eur. Phys. J. C 67 (2010) 637, §2.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Jets

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open Filter Topology

/-- The distances a sequential-recombination jet algorithm compares: a pair distance between two
pseudojets, symmetric and nonnegative, and a beam distance of a single pseudojet. -/
@[ext]
structure ClusteringMeasure (V : Type*) where
  /-- The distance between two pseudojets. -/
  pairDist : V → V → ℝ
  /-- The distance of a pseudojet from the beam. -/
  beamDist : V → ℝ
  /-- The pair distance does not depend on the order of the pair. -/
  pairDist_comm : ∀ a b, pairDist a b = pairDist b a
  /-- The pair distance is nonnegative. -/
  pairDist_nonneg : ∀ a b, 0 ≤ pairDist a b

/-- Equal unordered pairs have the same pair distance. -/
theorem ClusteringMeasure.pairDist_eq_of_sym2_eq (m : ClusteringMeasure V) {a b c d : V}
    (h : s(a, b) = s(c, d)) : m.pairDist a b = m.pairDist c d := by
  simpa only [Sym2.lift_mk] using congrArg (Sym2.lift ⟨m.pairDist, m.pairDist_comm⟩) h

/-- The clustering measure on momenta in `ℝ` with pair distance `|a - b|` and the constant beam
distance `d`. -/
def ClusteringMeasure.absSub (d : ℝ) : ClusteringMeasure ℝ where
  pairDist a b := |a - b|
  beamDist _ := d
  pairDist_comm := abs_sub_comm
  pairDist_nonneg _ _ := abs_nonneg _

@[simp]
theorem ClusteringMeasure.absSub_pairDist (d a b : ℝ) :
    (ClusteringMeasure.absSub d).pairDist a b = |a - b| :=
  (rfl)

@[simp]
theorem ClusteringMeasure.absSub_beamDist (d a : ℝ) : (ClusteringMeasure.absSub d).beamDist a = d :=
  (rfl)

variable {V : Type} [AddCommGroup V] [Module ℝ V]

namespace Frame

variable {g : Bilin V} (F : Frame g)

/-! ### The generalised-`k_T` beam distance -/

/-- The generalised-`k_T` beam distance with exponent `p`, `d_aB = (E(a)²)^p`, which is `E(a)^(2p)`
for a momentum of nonnegative energy. -/
def genKtBeamDist (p : ℝ) (a : V) : ℝ :=
  (F.energy a ^ 2) ^ p

theorem genKtBeamDist_def (p : ℝ) (a : V) : F.genKtBeamDist p a = (F.energy a ^ 2) ^ p :=
  (rfl)

@[simp]
theorem genKtBeamDist_nonneg (p : ℝ) (a : V) : 0 ≤ F.genKtBeamDist p a :=
  Real.rpow_nonneg (sq_nonneg _) p

/-- The beam distance of a momentum of nonzero energy is positive. -/
theorem genKtBeamDist_pos_of_energy_ne_zero (p : ℝ) {a : V} (ha : F.energy a ≠ 0) :
    0 < F.genKtBeamDist p a :=
  Real.rpow_pos_of_pos (sq_pos_of_ne_zero ha) p

/-- For a momentum of nonnegative energy the beam distance is `E(a)^(2p)`. -/
theorem genKtBeamDist_of_energy_nonneg (p : ℝ) {a : V} (ha : 0 ≤ F.energy a) :
    F.genKtBeamDist p a = F.energy a ^ (2 * p) := by
  rw [genKtBeamDist_def, ← Real.rpow_natCast_mul ha]
  norm_num

/-- The beam distance of a momentum of zero energy is `0` for every nonzero exponent, by
Mathlib's convention `0 ^ p = 0` for `p ≠ 0`; it is `0`, not `∞`, for `p < 0`. -/
theorem genKtBeamDist_eq_zero_of_energy_eq_zero (p : ℝ) (hp : p ≠ 0) {a : V} (ha : F.energy a = 0) :
    F.genKtBeamDist p a = 0 := by
  rw [genKtBeamDist_def, ha, zero_pow two_ne_zero, Real.zero_rpow hp]

/-- The beam distance of the zero momentum is `0` for every nonzero exponent. -/
@[simp]
theorem genKtBeamDist_zero_right (p : ℝ) (hp : p ≠ 0) : F.genKtBeamDist p 0 = 0 :=
  F.genKtBeamDist_eq_zero_of_energy_eq_zero p hp (map_zero _)

/-- At exponent zero, the Cambridge–Aachen case, the beam distance is `1`. -/
@[simp]
theorem genKtBeamDist_zero (a : V) : F.genKtBeamDist 0 a = 1 :=
  Real.rpow_zero _

theorem genKtBeamDist_smul (p c : ℝ) (a : V) :
    F.genKtBeamDist p (c • a) = (c ^ 2) ^ p * F.genKtBeamDist p a := by
  rw [genKtBeamDist_def, genKtBeamDist_def, map_smul, smul_eq_mul, mul_pow,
    Real.mul_rpow (sq_nonneg c) (sq_nonneg _)]

/-- For `p > 0` the beam distance vanishes along any filter on which the energy tends to zero. -/
theorem tendsto_genKtBeamDist_of_tendsto_energy {p : ℝ} (hp : 0 < p) {l : Filter V}
    (h : Tendsto F.energy l (𝓝 0)) : Tendsto (F.genKtBeamDist p) l (𝓝 0) := by
  have h2 := h.pow 2
  rw [zero_pow two_ne_zero] at h2
  exact (h2.rpow_const_nhds_zero hp).congr fun a => (F.genKtBeamDist_def p a).symm

/-- For `p > 0` the beam distance of a soft momentum vanishes in the limit. -/
theorem tendsto_genKtBeamDist_nhds_zero [TopologicalSpace V] [IsModuleTopology ℝ V]
    {p : ℝ} (hp : 0 < p) : Tendsto (F.genKtBeamDist p) (𝓝 0) (𝓝 0) :=
  F.tendsto_genKtBeamDist_of_tendsto_energy hp
    (F.continuous_energy.tendsto' 0 0 (map_zero _))

/-- For `p < 0` the beam distance diverges along any filter on which the energy tends to zero
through nonzero values. -/
theorem tendsto_genKtBeamDist_atTop_of_tendsto_energy {p : ℝ} (hp : p < 0) {l : Filter V}
    (h : Tendsto F.energy l (𝓝[≠] 0)) : Tendsto (F.genKtBeamDist p) l atTop := by
  have hsq : Tendsto (fun a => F.energy a ^ 2) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (h.mono_right nhdsWithin_le_nhds).pow 2
    · filter_upwards [(tendsto_nhdsWithin_iff.1 h).2] with a (ha : F.energy a ≠ 0)
      exact pow_pos (abs_pos.2 ha) 2 |>.trans_eq (sq_abs _)
  exact ((tendsto_rpow_neg_nhdsGT_zero hp).comp hsq).congr fun a => (F.genKtBeamDist_def p a).symm

/-- For `p < 0` the beam distance of a momentum of nonzero energy, softened along its own
direction, diverges. -/
theorem tendsto_genKtBeamDist_smul_nhdsGT_zero {p : ℝ} (hp : p < 0) {a : V}
    (ha : F.energy a ≠ 0) :
    Tendsto (fun c : ℝ => F.genKtBeamDist p (c • a)) (𝓝[>] 0) atTop :=
  tendsto_map'_iff.1 (F.tendsto_genKtBeamDist_atTop_of_tendsto_energy hp
    (tendsto_map'_iff.2 (F.tendsto_energy_smul_nhdsGT_zero ha)))

/-! ### The generalised-`k_T` pair distance -/

/-- The generalised-`k_T` pair distance with exponent `p` and radius `R`,
`d_ab = min ((E(a)²)^p, (E(b)²)^p) θ_ab² / R²`, with `θ_ab` the opening angle in the frame. -/
def genKtDist (p R : ℝ) (a b : V) : ℝ :=
  min (F.genKtBeamDist p a) (F.genKtBeamDist p b) * F.angle a b ^ 2 / R ^ 2

theorem genKtDist_def (p R : ℝ) (a b : V) :
    F.genKtDist p R a b =
      min (F.genKtBeamDist p a) (F.genKtBeamDist p b) * F.angle a b ^ 2 / R ^ 2 :=
  (rfl)

theorem genKtDist_comm (hg : g.IsSymm) (p R : ℝ) (a b : V) :
    F.genKtDist p R a b = F.genKtDist p R b a := by
  rw [genKtDist_def, genKtDist_def, min_comm, F.angle_comm hg]

@[simp]
theorem genKtDist_nonneg (p R : ℝ) (a b : V) : 0 ≤ F.genKtDist p R a b := by
  rw [genKtDist_def]
  have := F.genKtBeamDist_nonneg p a
  have := F.genKtBeamDist_nonneg p b
  positivity

/-- At exponent zero, the Cambridge–Aachen case, the pair distance is purely angular. -/
@[simp]
theorem genKtDist_zero (R : ℝ) (a b : V) : F.genKtDist 0 R a b = F.angle a b ^ 2 / R ^ 2 := by
  rw [genKtDist_def, genKtBeamDist_zero, genKtBeamDist_zero, min_self, one_mul]

/-- The pair distance is at most the angular distance `θ_ab² / R²` weighted by the beam distance
of its first argument. -/
theorem genKtDist_le_left (p R : ℝ) (a b : V) :
    F.genKtDist p R a b ≤ F.genKtBeamDist p a * F.angle a b ^ 2 / R ^ 2 := by
  rw [genKtDist_def]
  gcongr
  exact min_le_left _ _

/-- When the opening angle of the pair is at most `|R|`, the pair distance is at most both beam
distances: neither beam distance of the pair is below its pair distance. Since the opening angle is
at most `π` (`Frame.angle_le_pi`), this holds for every pair as soon as `π ≤ |R|`
(`Frame.genKtDist_le_min_of_pi_le_abs`). -/
theorem genKtDist_le_min_of_angle_le_abs (p : ℝ) {R : ℝ} {a b : V} (h : F.angle a b ≤ |R|) :
    F.genKtDist p R a b ≤ min (F.genKtBeamDist p a) (F.genKtBeamDist p b) := by
  rw [genKtDist_def, mul_div_assoc, ← sq_abs R]
  refine mul_le_of_le_one_right (le_min (F.genKtBeamDist_nonneg p a) (F.genKtBeamDist_nonneg p b))
    (div_le_one_of_le₀ ?_ (sq_nonneg _))
  exact pow_le_pow_left₀ (F.angle_nonneg a b) h 2

/-- When the opening angle of a pair of nonzero energies is below the radius `|R|`, the pair
distance is below both beam distances. -/
theorem genKtDist_lt_min_of_angle_lt_abs (p : ℝ) {R : ℝ} {a b : V} (ha : F.energy a ≠ 0)
    (hb : F.energy b ≠ 0) (h : F.angle a b < |R|) :
    F.genKtDist p R a b < min (F.genKtBeamDist p a) (F.genKtBeamDist p b) := by
  have hR : R ≠ 0 := abs_pos.1 ((F.angle_nonneg a b).trans_lt h)
  rw [genKtDist_def, mul_div_assoc]
  exact mul_lt_of_lt_one_right (lt_min (F.genKtBeamDist_pos_of_energy_ne_zero p ha)
    (F.genKtBeamDist_pos_of_energy_ne_zero p hb)) ((div_lt_one (sq_pos_of_ne_zero hR)).2
    (sq_lt_sq.2 (by rwa [abs_of_nonneg (F.angle_nonneg a b)])))

/-- When the opening angle of a pair of nonzero energies exceeds the radius `|R| ≠ 0`, the smaller
of the two beam distances is below the pair distance, so the pair is not merged. -/
theorem min_genKtBeamDist_lt_genKtDist_of_abs_lt_angle (p : ℝ) {R : ℝ} (hR : R ≠ 0) {a b : V}
    (ha : F.energy a ≠ 0) (hb : F.energy b ≠ 0) (h : |R| < F.angle a b) :
    min (F.genKtBeamDist p a) (F.genKtBeamDist p b) < F.genKtDist p R a b := by
  have hmin : 0 < min (F.genKtBeamDist p a) (F.genKtBeamDist p b) :=
    lt_min (F.genKtBeamDist_pos_of_energy_ne_zero p ha) (F.genKtBeamDist_pos_of_energy_ne_zero p hb)
  rw [genKtDist_def, mul_div_assoc]
  exact lt_mul_of_one_lt_right hmin ((one_lt_div (sq_pos_of_ne_zero hR)).2
    (sq_lt_sq.2 (by rwa [abs_of_nonneg (F.angle_nonneg a b)])))

/-- As soon as `π ≤ |R|`, the pair distance of every pair is at most both beam distances. -/
theorem genKtDist_le_min_of_pi_le_abs (p : ℝ) {R : ℝ} (hR : Real.pi ≤ |R|) (a b : V) :
    F.genKtDist p R a b ≤ min (F.genKtBeamDist p a) (F.genKtBeamDist p b) :=
  F.genKtDist_le_min_of_angle_le_abs p ((F.angle_le_pi a b).trans hR)

/-- The pair distance vanishes when the first momentum carries no energy, for every nonzero
exponent. -/
theorem genKtDist_eq_zero_of_energy_eq_zero_left (p R : ℝ) (hp : p ≠ 0) {a : V}
    (ha : F.energy a = 0) (b : V) : F.genKtDist p R a b = 0 := by
  rw [genKtDist_def, F.genKtBeamDist_eq_zero_of_energy_eq_zero p hp ha,
    min_eq_left (F.genKtBeamDist_nonneg p b)]
  simp

/-- The pair distance vanishes when the second momentum carries no energy, for every nonzero
exponent. -/
theorem genKtDist_eq_zero_of_energy_eq_zero_right (p R : ℝ) (hp : p ≠ 0) (a : V) {b : V}
    (hb : F.energy b = 0) : F.genKtDist p R a b = 0 := by
  rw [genKtDist_def, F.genKtBeamDist_eq_zero_of_energy_eq_zero p hp hb,
    min_eq_right (F.genKtBeamDist_nonneg p a)]
  simp

/-- The pair distance from the zero momentum is `0` for every nonzero exponent. -/
@[simp]
theorem genKtDist_zero_left (p R : ℝ) (hp : p ≠ 0) (b : V) : F.genKtDist p R 0 b = 0 :=
  F.genKtDist_eq_zero_of_energy_eq_zero_left p R hp (map_zero _) b

/-- The pair distance to the zero momentum is `0` for every nonzero exponent. -/
@[simp]
theorem genKtDist_zero_right (p R : ℝ) (hp : p ≠ 0) (a : V) : F.genKtDist p R a 0 = 0 :=
  F.genKtDist_eq_zero_of_energy_eq_zero_right p R hp a (map_zero _)

/-- The pair distance vanishes on a collinear pair, one of opening angle zero. -/
theorem genKtDist_eq_zero_of_angle_eq_zero (p R : ℝ) {a b : V} (h : F.angle a b = 0) :
    F.genKtDist p R a b = 0 := by
  rw [genKtDist_def, h]
  simp

/-- The pair distance vanishes on two positive multiples of a momentum of nonzero spatial norm,
such as the two partners `z • a` and `(1 - z) • a` of a collinear splitting. -/
theorem genKtDist_smul_smul_self (p R : ℝ) {a : V} (ha : F.spatialNorm a ≠ 0) {c d : ℝ}
    (hc : 0 < c) (hd : 0 < d) : F.genKtDist p R (c • a) (d • a) = 0 :=
  F.genKtDist_eq_zero_of_angle_eq_zero p R <| by
    rw [F.angle_smul_left_of_pos hc, F.angle_smul_right_of_pos hd, F.angle_self ha]

/-- For `p > 0`, along any filter on which the energy of a momentum tends to zero, its pair
distance from any fixed momentum tends to zero. -/
theorem tendsto_genKtDist_left_of_tendsto_energy {p : ℝ} (hp : 0 < p) (R : ℝ) (b : V)
    {l : Filter V} (hl : Tendsto F.energy l (𝓝 0)) :
    Tendsto (fun a => F.genKtDist p R a b) l (𝓝 0) := by
  have h := (F.tendsto_genKtBeamDist_of_tendsto_energy hp hl).mul_const (Real.pi ^ 2 / R ^ 2)
  rw [zero_mul] at h
  refine squeeze_zero (fun a => F.genKtDist_nonneg p R a b) (fun a => ?_) h
  refine (F.genKtDist_le_left p R a b).trans ?_
  rw [mul_div_assoc]
  gcongr
  · exact F.genKtBeamDist_nonneg p a
  · exact F.angle_nonneg a b
  · exact F.angle_le_pi a b

/-- For `p > 0` the pair distance of a soft momentum from any fixed momentum vanishes in the
limit. -/
theorem tendsto_genKtDist_nhds_zero_left [TopologicalSpace V] [IsModuleTopology ℝ V]
    {p : ℝ} (hp : 0 < p) (R : ℝ) (b : V) :
    Tendsto (fun a => F.genKtDist p R a b) (𝓝 0) (𝓝 0) :=
  F.tendsto_genKtDist_left_of_tendsto_energy hp R b
    (F.continuous_energy.tendsto' 0 0 (map_zero _))

/-- For `p < 0`, along any filter on which the energy of a momentum tends to zero through nonzero
values, its pair distance from a fixed momentum `b` is eventually `(E(b)²)^p θ_ab² / R²`, the
angular distance weighted by the beam distance of the harder partner `b`. -/
theorem eventually_genKtDist_left_eq_of_tendsto_energy {p : ℝ} (hp : p < 0) (R : ℝ) (b : V)
    {l : Filter V} (hl : Tendsto F.energy l (𝓝[≠] 0)) :
    ∀ᶠ a in l, F.genKtDist p R a b = F.genKtBeamDist p b * F.angle a b ^ 2 / R ^ 2 := by
  filter_upwards [(F.tendsto_genKtBeamDist_atTop_of_tendsto_energy hp hl).eventually_ge_atTop
    (F.genKtBeamDist p b)] with a ha
  rw [genKtDist_def, min_eq_right ha]

/-- For `p < 0` the pair distance of a momentum `a` of nonzero energy, softened along its own
direction, from a fixed momentum `b` is eventually `(E(b)²)^p θ_ab² / R²`. -/
theorem eventually_genKtDist_smul_left_eq {p : ℝ} (hp : p < 0) (R : ℝ) {a : V}
    (ha : F.energy a ≠ 0) (b : V) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ),
      F.genKtDist p R (c • a) b = F.genKtBeamDist p b * F.angle a b ^ 2 / R ^ 2 := by
  filter_upwards [eventually_map.1 (F.eventually_genKtDist_left_eq_of_tendsto_energy hp R b
    (tendsto_map'_iff.2 (F.tendsto_energy_smul_nhdsGT_zero ha))), self_mem_nhdsWithin]
    with c hc (hc0 : 0 < c)
  rw [hc, F.angle_smul_left_of_pos hc0]

/-- For every exponent, along any filter on which the opening angle from `a` tends to zero, the
pair distance from `a` tends to zero. -/
theorem tendsto_genKtDist_of_tendsto_angle (p R : ℝ) {a : V} {l : Filter V}
    (hθ : Tendsto (F.angle a) l (𝓝 0)) : Tendsto (F.genKtDist p R a) l (𝓝 0) := by
  have h := ((hθ.pow 2).const_mul (F.genKtBeamDist p a)).div_const (R ^ 2)
  rw [zero_pow two_ne_zero, mul_zero, zero_div] at h
  exact squeeze_zero (fun b => F.genKtDist_nonneg p R a b) (fun b => F.genKtDist_le_left p R a b) h

/-- For every exponent, the pair distance from a momentum `a` of nonzero spatial norm tends to
zero as the partner tends to `a`. -/
theorem tendsto_genKtDist_nhds_self [TopologicalSpace V] [IsModuleTopology ℝ V]
    [Module.Finite ℝ V] (p R : ℝ) {a : V} (ha : F.spatialNorm a ≠ 0) :
    Tendsto (F.genKtDist p R a) (𝓝 a) (𝓝 0) := by
  refine F.tendsto_genKtDist_of_tendsto_angle p R ?_
  have h := (F.continuousAt_angle ha ha).tendsto.comp
    ((continuous_const.prodMk continuous_id).tendsto a)
  rwa [F.angle_self ha] at h

/-- The generalised-`k_T` clustering measure with exponent `p` and radius `R` relative to the
frame, for a symmetric `g`: the pair distance `Frame.genKtDist` and the beam distance
`Frame.genKtBeamDist`. -/
def genKtMeasure (hg : g.IsSymm) (p R : ℝ) : ClusteringMeasure V where
  pairDist := F.genKtDist p R
  beamDist := F.genKtBeamDist p
  pairDist_comm := F.genKtDist_comm hg p R
  pairDist_nonneg := F.genKtDist_nonneg p R

@[simp]
theorem genKtMeasure_pairDist (hg : g.IsSymm) (p R : ℝ) :
    (F.genKtMeasure hg p R).pairDist = F.genKtDist p R :=
  (rfl)

@[simp]
theorem genKtMeasure_beamDist (hg : g.IsSymm) (p R : ℝ) :
    (F.genKtMeasure hg p R).beamDist = F.genKtBeamDist p :=
  (rfl)

/-! ### The Durham distance -/

/-- The Durham distance `y_ab = 2 min (E(a)², E(b)²) (1 - cos θ_ab) / Q²`, normalised to a hard
scale `Q²`. -/
def durhamDist (Q2 : ℝ) (a b : V) : ℝ :=
  2 * min (F.energy a ^ 2) (F.energy b ^ 2) * (1 - F.cosAngle a b) / Q2

theorem durhamDist_def (Q2 : ℝ) (a b : V) :
    F.durhamDist Q2 a b = 2 * min (F.energy a ^ 2) (F.energy b ^ 2) * (1 - F.cosAngle a b) / Q2 :=
  (rfl)

theorem durhamDist_comm (hg : g.IsSymm) (Q2 : ℝ) (a b : V) :
    F.durhamDist Q2 a b = F.durhamDist Q2 b a := by
  rw [durhamDist_def, durhamDist_def, min_comm, F.cosAngle_comm hg]

theorem durhamDist_nonneg (hg : g.IsSymm) (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0)
    {Q2 : ℝ} (hQ2 : 0 ≤ Q2) (a b : V) : 0 ≤ F.durhamDist Q2 a b := by
  rw [durhamDist_def]
  have := sub_nonneg.2 (F.cosAngle_le_one hg hs a b)
  positivity

/-- The Durham pair distance with constant beam distance `b`. When the cut is at most `b`,
all merges below the cut take place before any jet is completed. -/
def durhamMeasure (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0)
    (Q2 : ℝ) (hQ2 : 0 ≤ Q2) (b : ℝ) : ClusteringMeasure V where
  pairDist := F.durhamDist Q2
  beamDist _ := b
  pairDist_comm := F.durhamDist_comm hg Q2
  pairDist_nonneg := F.durhamDist_nonneg hg hs hQ2

@[simp]
theorem durhamMeasure_pairDist (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0)
    (Q2 : ℝ) (hQ2 : 0 ≤ Q2) (b : ℝ) :
    (F.durhamMeasure hg hs Q2 hQ2 b).pairDist = F.durhamDist Q2 :=
  (rfl)

@[simp]
theorem durhamMeasure_beamDist (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0)
    (Q2 : ℝ) (hQ2 : 0 ≤ Q2) (b : ℝ) (a : V) :
    (F.durhamMeasure hg hs Q2 hQ2 b).beamDist a = b :=
  (rfl)

/-- The Durham distance is continuous in the pair wherever both spatial norms are nonzero. -/
theorem continuousAt_durhamDist [TopologicalSpace V] [IsModuleTopology ℝ V]
    (Q2 : ℝ) (hg : Continuous (fun p : V × V => g p.1 p.2))
    {a b : V} (ha : F.spatialNorm a ≠ 0) (hb : F.spatialNorm b ≠ 0) :
    ContinuousAt (fun p : V × V => F.durhamDist Q2 p.1 p.2) (a, b) := by
  simp only [durhamDist_def]
  have hleft := (F.continuous_energy.comp continuous_fst).continuousAt (x := (a, b))
  have hright := (F.continuous_energy.comp continuous_snd).continuousAt (x := (a, b))
  exact ((((hleft.pow 2).min (hright.pow 2)).const_mul 2).mul
    (continuousAt_const.sub (F.continuousAt_cosAngle_of_continuous_bilin hg ha hb))).div_const Q2

/-- In a finite-dimensional momentum space with the canonical topology, the Durham distance is
continuous wherever both spatial norms are nonzero. -/
theorem continuousAt_durhamDist_of_finiteDimensional [TopologicalSpace V] [IsModuleTopology ℝ V]
    [Module.Finite ℝ V] (Q2 : ℝ) {a b : V} (ha : F.spatialNorm a ≠ 0) (hb : F.spatialNorm b ≠ 0) :
    ContinuousAt (fun p : V × V => F.durhamDist Q2 p.1 p.2) (a, b) :=
  F.continuousAt_durhamDist Q2 (IsModuleTopology.continuous_bilinear_of_finite_left g) ha hb

/-- The Durham distance along two converging momenta tends to their limiting distance when
both limiting spatial norms are nonzero. -/
theorem tendsto_durhamDist [TopologicalSpace V] [IsModuleTopology ℝ V]
    (Q2 : ℝ) (hg : Continuous (fun p : V × V => g p.1 p.2))
    {X : Type*} {l : Filter X} {a b : X → V} {p q : V}
    (ha : Tendsto a l (𝓝 p)) (hb : Tendsto b l (𝓝 q))
    (hp : F.spatialNorm p ≠ 0) (hq : F.spatialNorm q ≠ 0) :
    Tendsto (fun x => F.durhamDist Q2 (a x) (b x)) l (𝓝 (F.durhamDist Q2 p q)) := by
  change Tendsto ((fun v : V × V => F.durhamDist Q2 v.1 v.2) ∘ fun x => (a x, b x)) l _
  apply Tendsto.comp (F.continuousAt_durhamDist Q2 hg hp hq).tendsto
  exact ha.prodMk_nhds hb

/-- The Durham distance vanishes when the first momentum carries no energy. -/
theorem durhamDist_eq_zero_of_energy_eq_zero_left (Q2 : ℝ) {a : V} (ha : F.energy a = 0) (b : V) :
    F.durhamDist Q2 a b = 0 := by
  rw [durhamDist_def, ha, zero_pow two_ne_zero, min_eq_left (sq_nonneg _)]
  simp

/-- The Durham distance vanishes when the second momentum carries no energy. -/
theorem durhamDist_eq_zero_of_energy_eq_zero_right (Q2 : ℝ) (a : V) {b : V} (hb : F.energy b = 0) :
    F.durhamDist Q2 a b = 0 := by
  rw [durhamDist_def, hb, zero_pow two_ne_zero, min_eq_right (sq_nonneg _)]
  simp

@[simp]
theorem durhamDist_zero_left (Q2 : ℝ) (b : V) : F.durhamDist Q2 0 b = 0 :=
  F.durhamDist_eq_zero_of_energy_eq_zero_left Q2 (map_zero _) b

@[simp]
theorem durhamDist_zero_right (Q2 : ℝ) (a : V) : F.durhamDist Q2 a 0 = 0 :=
  F.durhamDist_eq_zero_of_energy_eq_zero_right Q2 a (map_zero _)

/-- The Durham distance vanishes on a collinear pair, one with `cos θ_ab = 1`. -/
theorem durhamDist_eq_zero_of_cosAngle_eq_one (Q2 : ℝ) {a b : V} (h : F.cosAngle a b = 1) :
    F.durhamDist Q2 a b = 0 := by
  rw [durhamDist_def, h]
  simp

/-- The Durham distance vanishes on two nonnegative multiples of a momentum if either
coefficient is zero, the momentum has zero energy, or it has nonzero spatial norm. -/
theorem durhamDist_smul_smul_self (Q2 : ℝ) {a : V}
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha : 0 < c → 0 < d → F.energy a = 0 ∨ F.spatialNorm a ≠ 0) :
    F.durhamDist Q2 (c • a) (d • a) = 0 := by
  rcases hc.eq_or_lt with hc | hc
  · simp [← hc]
  rcases hd.eq_or_lt with hd | hd
  · simp [← hd]
  rcases ha hc hd with he | hsp
  · exact F.durhamDist_eq_zero_of_energy_eq_zero_left Q2 (by simp [he]) _
  · exact F.durhamDist_eq_zero_of_cosAngle_eq_one Q2 <| by
      rw [F.cosAngle_smul_left_of_pos hc, F.cosAngle_smul_right_of_pos hd, F.cosAngle_self hsp]

/-- An exact collinear split has zero Durham distance if the split fraction is an endpoint
or the parent has zero energy or nonzero spatial norm. -/
@[simp]
theorem durhamDist_smul_one_sub_smul (Q2 : ℝ) {p : V}
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hp : 0 < z ∧ z < 1 → F.energy p = 0 ∨ F.spatialNorm p ≠ 0) :
    F.durhamDist Q2 (z • p) ((1 - z) • p) = 0 :=
  F.durhamDist_smul_smul_self Q2 hz.1 (sub_nonneg.2 hz.2)
    (fun hz₀ hz₁ => hp ⟨hz₀, sub_pos.1 hz₁⟩)

/-- The Durham distance is at most `4 min (E(a)², E(b)²) / Q²`, since `1 - cos θ_ab ≤ 2`. -/
theorem durhamDist_le_four_mul_min_div (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) {Q2 : ℝ} (hQ2 : 0 ≤ Q2) (a b : V) :
    F.durhamDist Q2 a b ≤ 4 * min (F.energy a ^ 2) (F.energy b ^ 2) / Q2 := by
  rw [durhamDist_def]
  have hm : 0 ≤ min (F.energy a ^ 2) (F.energy b ^ 2) := le_min (sq_nonneg _) (sq_nonneg _)
  have hc := F.neg_one_le_cosAngle hg hs a b
  exact div_le_div_of_nonneg_right (by nlinarith) hQ2

/-- The Durham distance is bounded by the first momentum's energy squared times `4 / Q²`. -/
theorem durhamDist_le_four_mul_energy_sq_div (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) {Q2 : ℝ} (hQ2 : 0 ≤ Q2) (a b : V) :
    F.durhamDist Q2 a b ≤ 4 * F.energy a ^ 2 / Q2 :=
  (F.durhamDist_le_four_mul_min_div hg hs hQ2 a b).trans (by gcongr; exact min_le_left _ _)

/-- The Durham distance is at most `4 max (E(a)², E(b)²) / Q²`. -/
theorem durhamDist_le_four_mul_max_div (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) {Q2 : ℝ} (hQ2 : 0 ≤ Q2) (a b : V) :
    F.durhamDist Q2 a b ≤ 4 * max (F.energy a ^ 2) (F.energy b ^ 2) / Q2 :=
  (F.durhamDist_le_four_mul_min_div hg hs hQ2 a b).trans (by gcongr; exact min_le_max)

end Frame

end Jets
end QFT
end EpsilonEridani
