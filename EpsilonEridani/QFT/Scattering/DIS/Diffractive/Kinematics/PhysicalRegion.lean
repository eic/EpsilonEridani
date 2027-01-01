/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: wdconinc, witeg4
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Orthogonal.Projection
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.Basic
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.Boundary
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Witness
import Mathlib.Tactic.LinearCombination
/-!

# The physical region of diffractive DIS: `β ≤ 1`, the exclusive edge, `ξ` cuts and witnesses

In a diffractive event `e(k) + p(P) → e(k') + X + Y(P')` with photon virtuality `Q² > 0`, the
diffractive system `X` has non-negative invariant mass squared `M_X² ≥ 0` and, on the physical
region below, the momentum transfer `t = (P - P')²` is non-positive. Since `2 Δ·q = Q² + M_X² - t`
(`two_mul_apply_deltaLost_q_eq_Q2_add_MX2_sub_tMom`), the single condition `t ≤ M_X²`, which
these two imply, already bounds the momentum fractions of the event:

* `0 < Δ·q`, so that `0 < β` and, for `P·q > 0`, `0 < ξ`
  (`apply_deltaLost_q_pos`, `beta_pos`, `xi_pos`);
* `β ≤ 1` (`beta_le_one`), and hence `x = ξ β ≤ ξ` (`xBj_le_xi`);
* `β < 1` exactly when `t < M_X²` (`beta_lt_one_iff_tMom_lt_MX2`).

The value `β = 1` is attained exactly when `M_X² = t` (`beta_eq_one_iff_MX2_eq_tMom`), which is
also where `x = ξ` (`xBj_eq_xi_iff_MX2_eq_tMom`). With `M_X² ≥ 0` and `t ≤ 0` this forces
`M_X² = t = 0` (`beta_eq_one_iff_MX2_eq_zero_and_tMom_eq_zero`): `β = 1` is the exclusive edge,
where the diffractive system has zero invariant mass, `M_X² = 0`, at `t = 0`, and the open
condition `t < M_X²` (equivalently `β < 1`) removes it from the diffractive region proper.

The diffractive physical region `physicalRegion g M M_Y` is the set of events with `Q² > 0`,
`P·q > 0`, an on-shell target `P² = M²` and target-side system `P'² = M_Y²` with `M² ≤ M_Y²`,
`M_X² ≥ 0`, and target-side and diffractive systems in a common closed causal cone: there is a
light-cone basis, with the form negative semidefinite on its transverse vectors, in which `P'^±`
and `p_X^±` are non-negative, so that `P'` and `p_X` are future-directed relative to that basis
(`mem_physicalRegion_iff`). The sign `t ≤ 0` is not a condition of the region but a
theorem on it (`tMom_nonpos_of_mem_physicalRegion`): two future-directed causal vectors have a
non-negative scalar product (`LightConeBasis.bilinForm_nonneg_of_plus_nonneg_of_minus_nonneg`),
so a time-like `Δ` would give `M² > M_Y²` if future-directed and a time-like `q` if
past-directed. The region proper `physicalRegionProper g M M_Y` adds the open condition
`t < M_X²` (`mem_physicalRegionProper_iff`). On the region the bounds above hold without further
hypotheses (`beta_pos_of_mem_physicalRegion`, `beta_le_one_of_mem_physicalRegion`,
`xi_pos_of_mem_physicalRegion`, `xBj_le_xi_of_mem_physicalRegion`), `β = 1` is the exclusive edge
(`beta_eq_one_iff_MX2_eq_zero_and_tMom_eq_zero_of_mem_physicalRegion`), and the region proper is
the part of the region where `β < 1` (`mem_physicalRegionProper_iff_beta_lt_one`).

For `P·q > 0`, `ξ ≤ 1` is equivalent to `P'·q ≥ 0`, or to the invariant mass cut
`M_X² - t ≤ W² - P²` (`xi_le_one_iff_apply_pPrime_q_nonneg`, `xi_le_one_iff_MX2_sub_tMom_le`).
The strict bound corresponds to `P'·q > 0` or `M_X² - t < W² - P²`
(`xi_lt_one_iff_apply_pPrime_q_pos`, `xi_lt_one_iff_MX2_sub_tMom_lt`). For an event in the
physical region with a massive target, recoil orthogonal to or pointing against the photon
in the target rest frame ensures `ξ < 1`. The elastic witness
`exists_elastic_mem_physicalRegionProper_and_xi_eq` attains `ξ = 41/40` in the region proper.

The region is inhabited: `exists_mem_physicalRegion_and_Q2_eq_and_xi_eq_and_tMom_eq_and_MX2_eq`
exhibits, on `ℝ⁴` with the Minkowski form `Kinematics.Witness.gFour`, for every target mass `M`
and target-side mass `M_Y` with `M² ≤ M_Y²`, `Q² > 0`, `0 < ξ < 1`, `M_X² ≥ 0` and
`t ≤ tMin M M_Y ξ`, an event of `physicalRegion gFour M M_Y` with exactly these invariants,
massless leptons, and positive energies of `P`, `P'`, `k`, `k'` and `p_X`. In particular the
region proper is non-empty for every `Q² > 0` and every `0 < ξ < 1`
(`exists_mem_physicalRegionProper_and_Q2_eq_and_xi_eq`), and so is the diffractive region in
parameter space `parameterRegion g M M_Y`, the image of the physical region under
`(x, Q², ξ, t)` (`mem_parameterRegion_iff`, `exists_mem_parameterRegion`).

## Implementation notes

The inhabitant is written in light-cone components `v^± = v⁰ ± v³` in the frame in which the
virtual photon has no plus component, `q⁺ = 0`, and its transverse momentum is orthogonal to the
transverse momentum transfer. There the invariant `ξ = Δ·q / P·q` equals the light-cone fraction
`Δ⁺ / P⁺`, and `P·q`, `Δ·q` involve only the minus component of `q`, which is chosen to produce
the prescribed `M_X²`.

## References

* G. Wolf, *Review of high energy diffraction in real and virtual photon proton scattering at
  HERA*, Rept. Prog. Phys. **73** (2010) 116202, §2.
* V. Barone and E. Predazzi, *High-Energy Particle Diffraction*, Springer (2002), ch. 1–2.

-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Diffractive
namespace Kinematics

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin DisKinematics)
open EpsilonEridani.QFT.Scattering.DIS.Kinematics.Witness (gFour gFour_apply lightConeBasisFour
  gFour_self_nonpos_of_mem_transverse_lightConeBasisFour)
open LinearMap.BilinForm (LightConeBasis)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V}

/-! ### The momentum fractions in the physical region -/

/-- In the physical region the exchange carries positive momentum along the photon,
`0 < Δ·q`: by `2 Δ·q = Q² + M_X² - t`, this holds as soon as `Q² > 0` and `t ≤ M_X²`, in
particular when `M_X² ≥ 0` and `t ≤ 0`. -/
theorem apply_deltaLost_q_pos (hg : g.IsSymm) (K : DisKinematics V) (hQ2 : 0 < K.Q2 g)
    (h : tMom g K ≤ MX2 g K) : 0 < g (deltaLost K) K.q := by
  linarith [two_mul_apply_deltaLost_q_eq_Q2_add_MX2_sub_tMom g hg K]

/-- `0 < β` when `Q² > 0` and `t ≤ M_X²`. -/
theorem beta_pos (hg : g.IsSymm) (K : DisKinematics V) (hQ2 : 0 < K.Q2 g)
    (h : tMom g K ≤ MX2 g K) : 0 < beta g K := by
  rw [beta_def]
  exact div_pos hQ2 (mul_pos two_pos (apply_deltaLost_q_pos hg K hQ2 h))

/-- **`β ≤ 1`.** When `Q² > 0` and `t ≤ M_X²`, in particular in the physical region
`M_X² ≥ 0`, `t ≤ 0`, the struck parton carries at most the whole momentum of the exchange. -/
theorem beta_le_one (hg : g.IsSymm) (K : DisKinematics V) (hQ2 : 0 < K.Q2 g)
    (h : tMom g K ≤ MX2 g K) : beta g K ≤ 1 := by
  rw [beta_eq_Q2_div g hg K]
  exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- `β = 1` exactly when `M_X² = t`, for any non-zero `Q²`. -/
theorem beta_eq_one_iff_MX2_eq_tMom (hg : g.IsSymm) (K : DisKinematics V) (hQ2 : K.Q2 g ≠ 0) :
    beta g K = 1 ↔ MX2 g K = tMom g K := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [MX2_eq_Q2_mul_inv_beta_sub_one_add_tMom g hg K hQ2, h, inv_one, sub_self, mul_zero,
      zero_add]
  · rw [beta_eq_Q2_div g hg K, h, add_sub_cancel_right, div_self hQ2]

/-- **The exclusive edge.** In the physical region `M_X² ≥ 0`, `t ≤ 0`, with `Q² ≠ 0`, the value
`β = 1` is attained exactly when `M_X² = 0` and `t = 0`. -/
theorem beta_eq_one_iff_MX2_eq_zero_and_tMom_eq_zero (hg : g.IsSymm) (K : DisKinematics V)
    (hQ2 : K.Q2 g ≠ 0) (hMX2 : 0 ≤ MX2 g K) (ht : tMom g K ≤ 0) :
    beta g K = 1 ↔ MX2 g K = 0 ∧ tMom g K = 0 := by
  rw [beta_eq_one_iff_MX2_eq_tMom hg K hQ2]
  exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => by rw [h.1, h.2]⟩

/-- When `Q² > 0` and `t ≤ M_X²`, `β < 1` exactly when `t < M_X²`: the strict inequality is the
open condition that removes the exclusive edge `β = 1` from the diffractive region proper. -/
theorem beta_lt_one_iff_tMom_lt_MX2 (hg : g.IsSymm) (K : DisKinematics V) (hQ2 : 0 < K.Q2 g)
    (h : tMom g K ≤ MX2 g K) : beta g K < 1 ↔ tMom g K < MX2 g K := by
  rw [beta_eq_Q2_div g hg K, div_lt_one (by linarith)]
  constructor <;> intro <;> linarith

/-- `0 < ξ` when `P·q > 0`, `Q² > 0` and `t ≤ M_X²`. -/
theorem xi_pos (hg : g.IsSymm) (K : DisKinematics V) (hQ2 : 0 < K.Q2 g) (hpq : 0 < g K.p K.q)
    (h : tMom g K ≤ MX2 g K) : 0 < xi g K := by
  rw [xi_def]
  exact div_pos (apply_deltaLost_q_pos hg K hQ2 h) hpq

/-- When `P · q > 0`, the invariant fraction is at most one exactly when `P' · q ≥ 0`. -/
theorem xi_le_one_iff_apply_pPrime_q_nonneg {K : DisKinematics V} (hpq : 0 < g K.p K.q) :
    xi g K ≤ 1 ↔ 0 ≤ g K.pPrime K.q := by
  rw [xi_def, div_le_one hpq, apply_deltaLost_left]
  constructor <;> intro h <;> linarith

/-- When `P · q > 0`, the invariant fraction is less than one exactly when `P' · q > 0`. -/
theorem xi_lt_one_iff_apply_pPrime_q_pos {K : DisKinematics V} (hpq : 0 < g K.p K.q) :
    xi g K < 1 ↔ 0 < g K.pPrime K.q := by
  rw [xi_def, div_lt_one hpq, apply_deltaLost_left]
  constructor <;> intro h <;> linarith

/-- For a symmetric form and `P · q > 0`, the cut `ξ ≤ 1` is the invariant mass cut
`M_X² - t ≤ W² - P²`. -/
theorem xi_le_one_iff_MX2_sub_tMom_le {K : DisKinematics V} (hg : g.IsSymm)
    (hpq : 0 < g K.p K.q) : xi g K ≤ 1 ↔ MX2 g K - tMom g K ≤ K.W2 g - g K.p K.p := by
  have hden : 0 < K.Q2 g + K.W2 g - g K.p K.p := by
    rw [DisKinematics.Q2_add_W2_sub_apply_p_p_eq_two_mul g K hg]
    positivity
  rw [xi_eq_Q2_add_MX2_sub_tMom_div g hg K, div_le_one hden]
  constructor <;> intro h <;> linarith

/-- For a symmetric form and `P · q > 0`, the cut `ξ < 1` is the invariant mass cut
`M_X² - t < W² - P²`. -/
theorem xi_lt_one_iff_MX2_sub_tMom_lt {K : DisKinematics V} (hg : g.IsSymm)
    (hpq : 0 < g K.p K.q) : xi g K < 1 ↔ MX2 g K - tMom g K < K.W2 g - g K.p K.p := by
  have hden : 0 < K.Q2 g + K.W2 g - g K.p K.p := by
    rw [DisKinematics.Q2_add_W2_sub_apply_p_p_eq_two_mul g K hg]
    positivity
  rw [xi_eq_Q2_add_MX2_sub_tMom_div g hg K, div_lt_one hden]
  constructor <;> intro h <;> linarith

/-- For a symmetric form, if `P²`, `P · q` and `P' · P` are positive, then `ξ < 1` whenever
`P'` pairs nonnegatively with the projection of `q` orthogonal to `P`. -/
theorem xi_lt_one_of_apply_pPrime_orthogonalProjectionCompl_nonneg {K : DisKinematics V}
    (hg : g.IsSymm) (hpq : 0 < g K.p K.q) (hM : 0 < g K.p K.p) (hpp' : 0 < g K.pPrime K.p)
    (hproj : 0 ≤ g K.pPrime (g.orthogonalProjectionCompl K.p K.q)) : xi g K < 1 := by
  apply (xi_lt_one_iff_apply_pPrime_q_pos hpq).mpr
  simp only [g.orthogonalProjectionCompl_apply, hg.eq K.q K.p, map_sub, map_smul,
    smul_eq_mul] at hproj
  linarith [mul_pos (div_pos hpq hM) hpp']

/-- **`x ≤ ξ`.** When `P·q > 0`, `Q² > 0` and `t ≤ M_X²`, the Bjorken variable is at most the
momentum fraction lost by the target, since `x = ξ β` with `0 < ξ` and `β ≤ 1`. -/
theorem xBj_le_xi (hg : g.IsSymm) (K : DisKinematics V) (hQ2 : 0 < K.Q2 g)
    (hpq : 0 < g K.p K.q) (h : tMom g K ≤ MX2 g K) : K.xBj g ≤ xi g K := by
  rw [xBj_eq_xi_mul_beta g K (apply_deltaLost_q_pos hg K hQ2 h).ne']
  exact mul_le_of_le_one_right (xi_pos hg K hQ2 hpq h).le (beta_le_one hg K hQ2 h)

/-- When `P·q > 0`, `Q² > 0` and `t ≤ M_X²`, the Bjorken variable equals the momentum fraction
lost by the target, `x = ξ`, exactly when `M_X² = t`, which is where `β = 1`. -/
theorem xBj_eq_xi_iff_MX2_eq_tMom (hg : g.IsSymm) (K : DisKinematics V) (hQ2 : 0 < K.Q2 g)
    (hpq : 0 < g K.p K.q) (h : tMom g K ≤ MX2 g K) : K.xBj g = xi g K ↔ MX2 g K = tMom g K := by
  rw [xBj_eq_xi_mul_beta g K (apply_deltaLost_q_pos hg K hQ2 h).ne', mul_eq_left₀
    (xi_pos hg K hQ2 hpq h).ne', beta_eq_one_iff_MX2_eq_tMom hg K hQ2.ne']

/-! ### The diffractive region -/

/-- **The diffractive physical region** for a target of mass `M` and a target-side system of
mass `M_Y`, as a set of events: the photon is space-like, `Q² > 0`, with `P·q > 0`; the target
and the target-side system are on shell, `P² = M²` and `P'² = M_Y²`, with the target-side system
at least as heavy as the target, `M² ≤ M_Y²`; the diffractive system has non-negative invariant
mass squared `M_X² ≥ 0`; and the target-side and diffractive systems lie in a common closed
causal cone: there is a light-cone basis `(n₊, n₋)`, with the form negative semidefinite on its
transverse vectors, in which the light-cone components `P'^±` and `p_X^±` are non-negative, so
that `P'` and `p_X` are future-directed relative to that basis. No time orientation of `V` is
fixed, so the basis with `n₊`, `n₋` negated is also allowed, and negating every momentum of an
event of the region gives another event of the region. The sign `t ≤ 0` is not a condition: it is
a theorem on the region (`tMom_nonpos_of_mem_physicalRegion`). -/
def physicalRegion (g : Bilin V) (M MY : ℝ) : Set (DisKinematics V) :=
  {K | 0 < K.Q2 g ∧ 0 < g K.p K.q ∧ g K.p K.p = M ^ 2 ∧ MY2 g K = MY ^ 2 ∧ M ^ 2 ≤ MY ^ 2 ∧
    0 ≤ MX2 g K ∧ ∃ L : LightConeBasis g, (∀ w ∈ L.transverse, g w w ≤ 0) ∧
      0 ≤ L.plus K.pPrime ∧ 0 ≤ L.minus K.pPrime ∧ 0 ≤ L.plus (pX K) ∧ 0 ≤ L.minus (pX K)}

/-- Membership in the diffractive physical region, condition by condition. -/
@[simp]
theorem mem_physicalRegion_iff {M MY : ℝ} {K : DisKinematics V} :
    K ∈ physicalRegion g M MY ↔
      0 < K.Q2 g ∧ 0 < g K.p K.q ∧ g K.p K.p = M ^ 2 ∧ MY2 g K = MY ^ 2 ∧ M ^ 2 ≤ MY ^ 2 ∧
        0 ≤ MX2 g K ∧ ∃ L : LightConeBasis g, (∀ w ∈ L.transverse, g w w ≤ 0) ∧
          0 ≤ L.plus K.pPrime ∧ 0 ≤ L.minus K.pPrime ∧ 0 ≤ L.plus (pX K) ∧
            0 ≤ L.minus (pX K) :=
  (Iff.rfl)

/-- The physical region depends on the target-side mass `M_Y` only through `M_Y²`. -/
theorem physicalRegion_congr_sq {M MY MY' : ℝ} (h : MY ^ 2 = MY' ^ 2) :
    physicalRegion g M MY = physicalRegion g M MY' := by
  ext K
  rw [mem_physicalRegion_iff, mem_physicalRegion_iff, h]

/-- **The diffractive region proper**: the events of the physical region satisfying the open
condition `t < M_X²`, which removes the exclusive edge `β = 1`
(`mem_physicalRegionProper_iff_beta_lt_one`). -/
def physicalRegionProper (g : Bilin V) (M MY : ℝ) : Set (DisKinematics V) :=
  {K | K ∈ physicalRegion g M MY ∧ tMom g K < MX2 g K}

/-- Membership in the diffractive region proper. -/
@[simp]
theorem mem_physicalRegionProper_iff {M MY : ℝ} {K : DisKinematics V} :
    K ∈ physicalRegionProper g M MY ↔ K ∈ physicalRegion g M MY ∧ tMom g K < MX2 g K :=
  (Iff.rfl)

/-- The diffractive region proper lies in the physical region. -/
theorem physicalRegionProper_subset (g : Bilin V) (M MY : ℝ) :
    physicalRegionProper g M MY ⊆ physicalRegion g M MY :=
  fun _ hK => (mem_physicalRegionProper_iff.mp hK).1

/-- **The diffractive region in parameter space**: the values `(x, Q², ξ, t)` taken by the events
of the physical region, the image of `physicalRegion g M M_Y` under the invariants. -/
def parameterRegion (g : Bilin V) (M MY : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  (fun K : DisKinematics V => (K.xBj g, K.Q2 g, xi g K, tMom g K)) '' physicalRegion g M MY

/-- Membership in the diffractive region in parameter space: some event of the physical region
takes these values of `(x, Q², ξ, t)`. -/
@[simp]
theorem mem_parameterRegion_iff {M MY : ℝ} {v : ℝ × ℝ × ℝ × ℝ} :
    v ∈ parameterRegion g M MY ↔
      ∃ K ∈ physicalRegion g M MY, (K.xBj g, K.Q2 g, xi g K, tMom g K) = v :=
  (Iff.rfl)

section Region

variable {M MY : ℝ} {K : DisKinematics V}

/-- On the physical region the photon virtuality is positive, `Q² > 0`. -/
theorem Q2_pos_of_mem_physicalRegion (hK : K ∈ physicalRegion g M MY) : 0 < K.Q2 g :=
  (mem_physicalRegion_iff.mp hK).1

/-- On the physical region `P·q > 0`. -/
theorem apply_p_q_pos_of_mem_physicalRegion (hK : K ∈ physicalRegion g M MY) :
    0 < g K.p K.q :=
  (mem_physicalRegion_iff.mp hK).2.1

/-- On the physical region the target is on shell, `P² = M²`. -/
theorem apply_p_p_of_mem_physicalRegion (hK : K ∈ physicalRegion g M MY) :
    g K.p K.p = M ^ 2 :=
  (mem_physicalRegion_iff.mp hK).2.2.1

/-- On the physical region the target-side system is on shell, `P'² = M_Y²`. -/
theorem MY2_of_mem_physicalRegion (hK : K ∈ physicalRegion g M MY) : MY2 g K = MY ^ 2 :=
  (mem_physicalRegion_iff.mp hK).2.2.2.1

/-- On the physical region for a target-side mass `M_Y`, the target-side system has invariant
mass `|M_Y|`. -/
theorem targetSideMass_of_mem_physicalRegion (hK : K ∈ physicalRegion g M MY) :
    targetSideMass g K = |MY| := by
  rw [targetSideMass_def, MY2_of_mem_physicalRegion hK, Real.sqrt_sq_eq_abs]

/-- A non-empty physical region has a target-side system at least as heavy as the target,
`M² ≤ M_Y²`. -/
theorem sq_le_sq_of_mem_physicalRegion (hK : K ∈ physicalRegion g M MY) : M ^ 2 ≤ MY ^ 2 :=
  (mem_physicalRegion_iff.mp hK).2.2.2.2.1

/-- On the physical region the diffractive system has `M_X² ≥ 0`. -/
theorem MX2_nonneg_of_mem_physicalRegion (hK : K ∈ physicalRegion g M MY) : 0 ≤ MX2 g K :=
  (mem_physicalRegion_iff.mp hK).2.2.2.2.2.1

/-- On the physical region `P'` and `p_X` are future-directed relative to a light-cone basis
whose transverse vectors are space-like or null. -/
theorem exists_lightConeBasis_of_mem_physicalRegion (hK : K ∈ physicalRegion g M MY) :
    ∃ L : LightConeBasis g, (∀ w ∈ L.transverse, g w w ≤ 0) ∧
      0 ≤ L.plus K.pPrime ∧ 0 ≤ L.minus K.pPrime ∧ 0 ≤ L.plus (pX K) ∧ 0 ≤ L.minus (pX K) :=
  (mem_physicalRegion_iff.mp hK).2.2.2.2.2.2

/-- **`t ≤ 0` on the physical region**, for a symmetric form: the sign of the momentum transfer
is a theorem and not a stipulation. -/
theorem tMom_nonpos_of_mem_physicalRegion (hg : g.IsSymm) (hK : K ∈ physicalRegion g M MY) :
    tMom g K ≤ 0 := by
  obtain ⟨L, htr, hPp, hPm, hXp, hXm⟩ := exists_lightConeBasis_of_mem_physicalRegion hK
  have hQ2 := Q2_pos_of_mem_physicalRegion hK
  have hM := apply_p_p_of_mem_physicalRegion hK
  have hMY := MY2_of_mem_physicalRegion hK
  have hMMY := sq_le_sq_of_mem_physicalRegion hK
  have hMX2 := MX2_nonneg_of_mem_physicalRegion hK
  rw [DisKinematics.Q2_def] at hQ2
  rw [MY2_def] at hMY
  rw [MX2_def] at hMX2
  have hp : K.p = K.pPrime + deltaLost K := by rw [deltaLost_def]; abel
  have hq : K.q = pX K - deltaLost K := by rw [pX_def]; abel
  rw [hp] at hM
  rw [hq] at hQ2
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    hg.eq (deltaLost K) K.pPrime, hg.eq (deltaLost K) (pX K)] at hM hQ2
  rw [tMom_def]
  -- If `t = Δ² > 0`, then `0 < t ≤ 2 Δ⁺ Δ⁻`, so `Δ` is time-like and `Δ⁺`, `Δ⁻` have the same
  -- sign: `Δ` is future- or past-directed relative to `L`.
  by_contra! ht
  have hΔ := L.bilinForm_self_eq_two_mul_plus_mul_minus_add hg.isRefl (deltaLost K)
  have hΔT := htr _ (L.isProj_transverseProj.map_mem (deltaLost K))
  rcases lt_or_ge 0 (L.plus (deltaLost K)) with hΔp | hΔp
  · -- `Δ` future-directed: `P'·Δ ≥ 0`, so `M² = (P' + Δ)² = M_Y² + 2 P'·Δ + t > M_Y²`
    have hΔm : 0 ≤ L.minus (deltaLost K) := by nlinarith
    have := L.bilinForm_nonneg_of_plus_nonneg_of_minus_nonneg hg htr (u := K.pPrime)
      (by rw [hMY]; positivity) hPp hPm ht.le hΔp.le hΔm
    linarith
  · -- `Δ` past-directed: `p_X·Δ ≤ 0`, so `-Q² = (p_X - Δ)² = M_X² - 2 p_X·Δ + t > 0`
    have hΔm : L.minus (deltaLost K) ≤ 0 := by nlinarith
    have := L.bilinForm_nonneg_of_plus_nonneg_of_minus_nonneg hg htr (u := pX K)
      (v := -deltaLost K) hMX2 hXp hXm (by simpa using ht.le) (by simpa using hΔp)
      (by simpa using hΔm)
    simp only [map_neg] at this
    linarith

/-- On the physical region, `t ≤ 0 ≤ M_X²`, so the single condition `t ≤ M_X²` of the
momentum-fraction bounds holds. -/
theorem tMom_le_MX2_of_mem_physicalRegion (hg : g.IsSymm) (hK : K ∈ physicalRegion g M MY) :
    tMom g K ≤ MX2 g K :=
  (tMom_nonpos_of_mem_physicalRegion hg hK).trans (MX2_nonneg_of_mem_physicalRegion hK)

/-- `0 < β` on the physical region. -/
theorem beta_pos_of_mem_physicalRegion (hg : g.IsSymm) (hK : K ∈ physicalRegion g M MY) :
    0 < beta g K :=
  beta_pos hg K (Q2_pos_of_mem_physicalRegion hK) (tMom_le_MX2_of_mem_physicalRegion hg hK)

/-- `β ≤ 1` on the physical region. -/
theorem beta_le_one_of_mem_physicalRegion (hg : g.IsSymm) (hK : K ∈ physicalRegion g M MY) :
    beta g K ≤ 1 :=
  beta_le_one hg K (Q2_pos_of_mem_physicalRegion hK) (tMom_le_MX2_of_mem_physicalRegion hg hK)

/-- `0 < ξ` on the physical region. -/
theorem xi_pos_of_mem_physicalRegion (hg : g.IsSymm) (hK : K ∈ physicalRegion g M MY) :
    0 < xi g K :=
  xi_pos hg K (Q2_pos_of_mem_physicalRegion hK) (apply_p_q_pos_of_mem_physicalRegion hK)
    (tMom_le_MX2_of_mem_physicalRegion hg hK)

/-- For a symmetric form, a massive target-side system in the physical region gives `P' · P > 0`. -/
theorem apply_pPrime_p_pos_of_mem_physicalRegion (hg : g.IsSymm)
    (hK : K ∈ physicalRegion g M MY) (hMY : 0 < MY ^ 2) : 0 < g K.pPrime K.p := by
  rw [hg.eq K.pPrime K.p]
  have ht := tMom_nonpos_of_mem_physicalRegion hg hK
  rw [tMom_eq_p_sq_sub_two_mul_apply_p_pPrime_add_MY2 g hg K, apply_p_p_of_mem_physicalRegion hK,
    MY2_of_mem_physicalRegion hK] at ht
  linarith [sq_nonneg M]

/-- For an event in the physical region with a massive target, `ξ < 1` if the recoil momentum
is orthogonal to or points against the photon in the target rest frame. The projection
condition is the covariant form of this spatial condition. -/
theorem xi_lt_one_of_mem_physicalRegion_of_apply_pPrime_orthogonalProjectionCompl_nonneg
    (hg : g.IsSymm) (hK : K ∈ physicalRegion g M MY) (hM : 0 < M ^ 2)
    (hproj : 0 ≤ g K.pPrime (g.orthogonalProjectionCompl K.p K.q)) : xi g K < 1 := by
  have hMY := hM.trans_le (sq_le_sq_of_mem_physicalRegion hK)
  exact xi_lt_one_of_apply_pPrime_orthogonalProjectionCompl_nonneg hg
    (apply_p_q_pos_of_mem_physicalRegion hK) (by rwa [apply_p_p_of_mem_physicalRegion hK])
    (apply_pPrime_p_pos_of_mem_physicalRegion hg hK hMY) hproj

/-- `x ≤ ξ` on the physical region. -/
theorem xBj_le_xi_of_mem_physicalRegion (hg : g.IsSymm) (hK : K ∈ physicalRegion g M MY) :
    K.xBj g ≤ xi g K :=
  xBj_le_xi hg K (Q2_pos_of_mem_physicalRegion hK) (apply_p_q_pos_of_mem_physicalRegion hK)
    (tMom_le_MX2_of_mem_physicalRegion hg hK)

/-- **The exclusive edge** of the physical region: there `β = 1` exactly when `M_X² = 0` and
`t = 0`. -/
theorem beta_eq_one_iff_MX2_eq_zero_and_tMom_eq_zero_of_mem_physicalRegion (hg : g.IsSymm)
    (hK : K ∈ physicalRegion g M MY) : beta g K = 1 ↔ MX2 g K = 0 ∧ tMom g K = 0 :=
  beta_eq_one_iff_MX2_eq_zero_and_tMom_eq_zero hg K (Q2_pos_of_mem_physicalRegion hK).ne'
    (MX2_nonneg_of_mem_physicalRegion hK) (tMom_nonpos_of_mem_physicalRegion hg hK)

/-- The diffractive region proper is the part of the physical region where `β < 1`: the open
condition `t < M_X²` removes exactly the exclusive edge `β = 1`. -/
theorem mem_physicalRegionProper_iff_beta_lt_one (hg : g.IsSymm) :
    K ∈ physicalRegionProper g M MY ↔ K ∈ physicalRegion g M MY ∧ beta g K < 1 := by
  rw [mem_physicalRegionProper_iff]
  exact and_congr_right fun hK =>
    (beta_lt_one_iff_tMom_lt_MX2 hg K (Q2_pos_of_mem_physicalRegion hK)
      (tMom_le_MX2_of_mem_physicalRegion hg hK)).symm

end Region

/-! ### An inhabitant of the physical region -/

/-- A family of events on `ℝ⁴`, in light-cone components `v^± = v⁰ ± v³` and transverse
components `(v¹, v²)`, that lies in the physical region for the parameters chosen in
`exists_mem_physicalRegion_and_Q2_eq_and_xi_eq_and_tMom_eq_and_MX2_eq`: the target
`P = (1, M², 0)`, the target-side system `P' = (1 - ξ, P'⁻, -D e₂)`, the incoming lepton
`k = (c, b, s e₁)` and the outgoing lepton `k' = (c, 0, 0)`, so that `q = (0, b, s e₁)` and
`Δ = (ξ, M² - P'⁻, D e₂)`. The photon has no plus component, `q⁺ = 0`, and its transverse
momentum `s e₁` is orthogonal to the transverse momentum transfer `D e₂`. -/
private def lightConeEvent (M ξ Pm D s b c : ℝ) : DisKinematics (Fin 4 → ℝ) where
  p := ![(1 + M ^ 2) / 2, 0, 0, (1 - M ^ 2) / 2]
  pPrime := ![(1 - ξ + Pm) / 2, 0, -D, (1 - ξ - Pm) / 2]
  k := ![(c + b) / 2, s, 0, (c - b) / 2]
  kPrime := ![c / 2, 0, 0, c / 2]
  q := ![(c + b) / 2, s, 0, (c - b) / 2] - ![c / 2, 0, 0, c / 2]
  hq := rfl

section LightConeEvent

variable (M ξ Pm D s b c : ℝ)

/-- The target of `lightConeEvent` is on shell, `P² = M²`. -/
private theorem apply_p_p_lightConeEvent :
    gFour (lightConeEvent M ξ Pm D s b c).p (lightConeEvent M ξ Pm D s b c).p = M ^ 2 := by
  simp [lightConeEvent, gFour_apply]
  ring

/-- The incoming lepton of `lightConeEvent` has `k² = c b - s²`. -/
private theorem apply_k_k_lightConeEvent :
    gFour (lightConeEvent M ξ Pm D s b c).k (lightConeEvent M ξ Pm D s b c).k =
      c * b - s ^ 2 := by
  simp [lightConeEvent, gFour_apply]
  ring

/-- The outgoing lepton of `lightConeEvent` is massless, `k'² = 0`. -/
private theorem apply_kPrime_kPrime_lightConeEvent :
    gFour (lightConeEvent M ξ Pm D s b c).kPrime (lightConeEvent M ξ Pm D s b c).kPrime = 0 := by
  simp [lightConeEvent, gFour_apply]

/-- `P·q = q⁻ P⁺ / 2 = b / 2` for `lightConeEvent`. -/
private theorem apply_p_q_lightConeEvent :
    gFour (lightConeEvent M ξ Pm D s b c).p (lightConeEvent M ξ Pm D s b c).q = b / 2 := by
  simp [lightConeEvent, gFour_apply]
  ring

/-- `Δ·q = q⁻ Δ⁺ / 2 = ξ b / 2` for `lightConeEvent`. -/
private theorem apply_deltaLost_q_lightConeEvent :
    gFour (deltaLost (lightConeEvent M ξ Pm D s b c)) (lightConeEvent M ξ Pm D s b c).q =
      ξ * b / 2 := by
  simp [lightConeEvent, deltaLost_def, gFour_apply]
  ring

/-- The photon virtuality of `lightConeEvent` is `Q² = s²`. -/
private theorem Q2_lightConeEvent : (lightConeEvent M ξ Pm D s b c).Q2 gFour = s ^ 2 := by
  simp [lightConeEvent, DisKinematics.Q2_def, gFour_apply]
  ring

/-- For `b ≠ 0`, the invariant momentum fraction of `lightConeEvent` is the light-cone fraction
`ξ = Δ⁺ / P⁺`. -/
private theorem xi_lightConeEvent (hb : b ≠ 0) :
    xi gFour (lightConeEvent M ξ Pm D s b c) = ξ := by
  rw [xi_def, apply_p_q_lightConeEvent, apply_deltaLost_q_lightConeEvent]
  field_simp

/-- The momentum transfer of `lightConeEvent` is `t = Δ⁺ Δ⁻ + Δ_T² = ξ (M² - P'⁻) - D²`. -/
private theorem tMom_lightConeEvent :
    tMom gFour (lightConeEvent M ξ Pm D s b c) = ξ * (M ^ 2 - Pm) - D ^ 2 := by
  simp [lightConeEvent, tMom_def, deltaLost_def, gFour_apply]
  ring

/-- The diffractive mass of `lightConeEvent` is `M_X² = ξ p_X⁻ - s² - D²`, with
`p_X⁻ = b + M² - P'⁻`. -/
private theorem MX2_lightConeEvent :
    MX2 gFour (lightConeEvent M ξ Pm D s b c) = ξ * (b + M ^ 2 - Pm) - s ^ 2 - D ^ 2 := by
  simp [lightConeEvent, MX2_def, pX_def, deltaLost_def, gFour_apply]
  ring

/-- The target-side mass of `lightConeEvent` is `M_Y² = (1 - ξ) P'⁻ - D²`. -/
private theorem MY2_lightConeEvent :
    MY2 gFour (lightConeEvent M ξ Pm D s b c) = (1 - ξ) * Pm - D ^ 2 := by
  simp [lightConeEvent, MY2_def, gFour_apply]
  ring

/-- The energy of the target of `lightConeEvent`, `P⁰ = (1 + M²) / 2`. -/
private theorem p_lightConeEvent_zero :
    (lightConeEvent M ξ Pm D s b c).p 0 = (1 + M ^ 2) / 2 := by
  simp [lightConeEvent]

/-- The energy of the target-side system of `lightConeEvent`, `P'⁰ = (1 - ξ + P'⁻) / 2`. -/
private theorem pPrime_lightConeEvent_zero :
    (lightConeEvent M ξ Pm D s b c).pPrime 0 = (1 - ξ + Pm) / 2 := by
  simp [lightConeEvent]

/-- The energy of the incoming lepton of `lightConeEvent`, `k⁰ = (c + b) / 2`. -/
private theorem k_lightConeEvent_zero :
    (lightConeEvent M ξ Pm D s b c).k 0 = (c + b) / 2 := by
  simp [lightConeEvent]

/-- The energy of the outgoing lepton of `lightConeEvent`, `k'⁰ = c / 2`. -/
private theorem kPrime_lightConeEvent_zero :
    (lightConeEvent M ξ Pm D s b c).kPrime 0 = c / 2 := by
  simp [lightConeEvent]

/-- The energy of the diffractive system of `lightConeEvent`, `p_X⁰ = (ξ + p_X⁻) / 2`. -/
private theorem pX_lightConeEvent_zero :
    pX (lightConeEvent M ξ Pm D s b c) 0 = (ξ + (b + M ^ 2 - Pm)) / 2 := by
  simp [lightConeEvent, pX_def, deltaLost_def]
  ring

/-- The light-cone components of the target-side system of `lightConeEvent` in
`lightConeBasisFour`: `P'⁺ = 1 - ξ`. -/
private theorem plus_pPrime_lightConeEvent :
    lightConeBasisFour.plus (lightConeEvent M ξ Pm D s b c).pPrime = 1 - ξ := by
  simp [lightConeEvent]
  ring

/-- The minus component of the target-side system of `lightConeEvent` in `lightConeBasisFour`,
`P'⁻ / 2`. -/
private theorem minus_pPrime_lightConeEvent :
    lightConeBasisFour.minus (lightConeEvent M ξ Pm D s b c).pPrime = Pm / 2 := by
  simp [lightConeEvent]
  ring

/-- The plus component of the diffractive system of `lightConeEvent` in `lightConeBasisFour`,
`p_X⁺ = ξ`. -/
private theorem plus_pX_lightConeEvent :
    lightConeBasisFour.plus (pX (lightConeEvent M ξ Pm D s b c)) = ξ := by
  simp [lightConeEvent, pX_def, deltaLost_def]
  ring

/-- The minus component of the diffractive system of `lightConeEvent` in `lightConeBasisFour`,
`p_X⁻ / 2` with `p_X⁻ = b + M² - P'⁻`. -/
private theorem minus_pX_lightConeEvent :
    lightConeBasisFour.minus (pX (lightConeEvent M ξ Pm D s b c)) = (b + M ^ 2 - Pm) / 2 := by
  simp [lightConeEvent, pX_def, deltaLost_def]
  ring

end LightConeEvent

/-- **The diffractive physical region is inhabited.** On `ℝ⁴` with the Minkowski form `gFour`,
for every target mass `M` and target-side mass `M_Y` with `M² ≤ M_Y²`, photon virtuality
`Q² > 0`, momentum fraction `0 < ξ < 1`, diffractive mass `M_X² ≥ 0` and momentum transfer
`t ≤ tMin M M_Y ξ`, there is an event in `physicalRegion gFour M M_Y` with these values of `Q²`,
of the invariant `ξ = Δ·q / P·q`, of `t` and of `M_X²`, massless leptons `k² = k'² = 0`, and
positive energies of `P`, `P'`, `k`, `k'` and `p_X`. -/
theorem exists_mem_physicalRegion_and_Q2_eq_and_xi_eq_and_tMom_eq_and_MX2_eq {M MY Q2 ξ t mX2 : ℝ}
    (hMMY : M ^ 2 ≤ MY ^ 2) (hQ2 : 0 < Q2) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (hmX2 : 0 ≤ mX2)
    (ht : t ≤ tMin M MY ξ) :
    ∃ K ∈ physicalRegion gFour M MY,
      K.Q2 gFour = Q2 ∧ xi gFour K = ξ ∧ tMom gFour K = t ∧ MX2 gFour K = mX2 ∧
      gFour K.k K.k = 0 ∧ gFour K.kPrime K.kPrime = 0 ∧
      0 < K.p 0 ∧ 0 < K.pPrime 0 ∧ 0 < K.k 0 ∧ 0 < K.kPrime 0 ∧ 0 < pX K 0 := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ1
  have ht0 : t ≤ 0 := ht.trans (tMin_nonpos_of_sq_le_sq hξ0.le hξ1.le hMMY)
  -- The parameters of `lightConeEvent`: `D² = (1 - ξ) (tMin - t)`, `s² = Q²`,
  -- `ξ b = Q² + M_X² - t`, `c b = Q²` and `P'⁻ = M_Y² + ξ M² - t`.
  obtain ⟨D, hD2⟩ : ∃ D : ℝ, D ^ 2 = (1 - ξ) * (tMin M MY ξ - t) :=
    ⟨_, Real.sq_sqrt (mul_nonneg h1ξ.le (sub_nonneg.mpr ht))⟩
  obtain ⟨s, hs2⟩ : ∃ s : ℝ, s ^ 2 = Q2 := ⟨_, Real.sq_sqrt hQ2.le⟩
  obtain ⟨b, hb, hξb⟩ : ∃ b : ℝ, 0 < b ∧ ξ * b = Q2 + mX2 - t :=
    ⟨(Q2 + mX2 - t) / ξ, div_pos (by linarith) hξ0, by field_simp⟩
  obtain ⟨c, hc, hcb⟩ : ∃ c : ℝ, 0 < c ∧ c * b = Q2 :=
    ⟨Q2 / b, div_pos hQ2 hb, by field_simp⟩
  obtain ⟨Pm, hPm⟩ : ∃ Pm : ℝ, Pm = MY ^ 2 + ξ * M ^ 2 - t := ⟨_, rfl⟩
  have htMin := one_sub_mul_tMin M MY hξ1.ne
  -- `t = ξ (M² - P'⁻) - D²`
  have hΔt : ξ * (M ^ 2 - Pm) - D ^ 2 = t := by
    linear_combination (-ξ) * hPm - hD2 - htMin
  -- `M_Y² = (1 - ξ) P'⁻ - D²`, so `P'⁻ ≥ 0`
  have hMY : (1 - ξ) * Pm - D ^ 2 = MY ^ 2 := by
    linear_combination (1 - ξ) * hPm - hD2 - htMin
  have hPmnn : 0 ≤ Pm := by nlinarith [sq_nonneg MY, sq_nonneg D]
  -- `ξ p_X⁻ = Q² + M_X² + D²`, so `p_X⁻ > 0`
  have hXm : ξ * (b + M ^ 2 - Pm) = Q2 + mX2 + D ^ 2 := by
    linear_combination hξb + hΔt
  have hXm' : 0 < b + M ^ 2 - Pm :=
    pos_of_mul_pos_right (by rw [hXm]; positivity) hξ0.le
  have hQ2K : (lightConeEvent M ξ Pm D s b c).Q2 gFour = Q2 := by
    rw [Q2_lightConeEvent, hs2]
  have htK : tMom gFour (lightConeEvent M ξ Pm D s b c) = t := by
    rw [tMom_lightConeEvent, hΔt]
  have hMX2K : MX2 gFour (lightConeEvent M ξ Pm D s b c) = mX2 := by
    rw [MX2_lightConeEvent]
    linear_combination hXm - hs2
  have hmem : lightConeEvent M ξ Pm D s b c ∈ physicalRegion gFour M MY := by
    rw [mem_physicalRegion_iff, hQ2K, apply_p_q_lightConeEvent, MY2_lightConeEvent, hMX2K, hMY]
    refine ⟨hQ2, by positivity, apply_p_p_lightConeEvent .., rfl, hMMY, hmX2,
      lightConeBasisFour, fun _ => gFour_self_nonpos_of_mem_transverse_lightConeBasisFour, ?_, ?_,
      ?_, ?_⟩
    · rw [plus_pPrime_lightConeEvent]
      exact h1ξ.le
    · rw [minus_pPrime_lightConeEvent]
      positivity
    · rw [plus_pX_lightConeEvent]
      exact hξ0.le
    · rw [minus_pX_lightConeEvent]
      positivity
  refine ⟨_, hmem, hQ2K, xi_lightConeEvent M ξ Pm D s b c hb.ne', htK, hMX2K, ?_,
    apply_kPrime_kPrime_lightConeEvent .., ?_, ?_, ?_, ?_, ?_⟩
  · -- `k² = 0`
    rw [apply_k_k_lightConeEvent]
    linear_combination hcb - hs2
  · -- `P⁰ = (1 + M²) / 2 > 0`
    rw [p_lightConeEvent_zero]
    positivity
  · -- `P'⁰ = (1 - ξ + P'⁻) / 2 > 0`
    rw [pPrime_lightConeEvent_zero]
    linarith
  · -- `k⁰ = (c + b) / 2 > 0`
    rw [k_lightConeEvent_zero]
    linarith
  · -- `k'⁰ = c / 2 > 0`
    rw [kPrime_lightConeEvent_zero]
    linarith
  · -- `p_X⁰ = (ξ + p_X⁻) / 2 > 0`
    rw [pX_lightConeEvent_zero]
    positivity

/-- **The diffractive region proper is non-empty** for every `Q² > 0` and every `0 < ξ < 1`: on
`ℝ⁴` with the Minkowski form `gFour`, for every target mass `M` and target-side mass `M_Y` with
`M² ≤ M_Y²`, some event of `physicalRegionProper gFour M M_Y` has these values of `Q²` and `ξ`. -/
theorem exists_mem_physicalRegionProper_and_Q2_eq_and_xi_eq {M MY Q2 ξ : ℝ}
    (hMMY : M ^ 2 ≤ MY ^ 2) (hQ2 : 0 < Q2) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) :
    ∃ K ∈ physicalRegionProper gFour M MY, K.Q2 gFour = Q2 ∧ xi gFour K = ξ := by
  -- take `M_X² = 1` and `t = tMin M M_Y ξ ≤ 0 < M_X²`
  obtain ⟨K, hK, hQ2K, hξK, htK, hMX2K, -⟩ :=
    exists_mem_physicalRegion_and_Q2_eq_and_xi_eq_and_tMom_eq_and_MX2_eq hMMY hQ2 hξ0 hξ1
      zero_le_one le_rfl
  refine ⟨K, mem_physicalRegionProper_iff.mpr ⟨hK, ?_⟩, hQ2K, hξK⟩
  rw [htK, hMX2K]
  linarith [tMin_nonpos_of_sq_le_sq hξ0.le hξ1.le hMMY]

/-- The diffractive region proper (`physicalRegionProper`) admits a target-elastic event with
positive-energy massless leptons and `ξ = 41/40 > 1`. Here `P = (16, 0, 0, 0)`,
`P' = (20, 0, 0, 12)` and `q = (10, 0, 0, 17)`, giving `p_X = (6, 0, 0, 5)`. -/
theorem exists_elastic_mem_physicalRegionProper_and_xi_eq :
    ∃ K : DisKinematics (Fin 4 → ℝ), K ∈ physicalRegionProper gFour 16 16 ∧
      gFour K.k K.k = 0 ∧ gFour K.kPrime K.kPrime = 0 ∧ 0 < K.k 0 ∧ 0 < K.kPrime 0 ∧
      xi gFour K = 41 / 40 := by
  let K : DisKinematics (Fin 4 → ℝ) :=
    { p := ![16, 0, 0, 0]
      pPrime := ![20, 0, 0, 12]
      k := ![27 / 2, 0, 0, 27 / 2]
      kPrime := ![7 / 2, 0, 0, -7 / 2]
      q := ![10, 0, 0, 17]
      hq := by ext i; fin_cases i <;> norm_num }
  have hX : pX K = ![6, 0, 0, 5] := by
    ext i
    fin_cases i <;> norm_num [pX_def, deltaLost_def, K]
  have hMX2 : MX2 gFour K = 11 := by
    rw [MX2_def, hX]
    norm_num
  refine ⟨K, mem_physicalRegionProper_iff.mpr ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine mem_physicalRegion_iff.mpr ⟨?_, ?_, ?_, ?_, le_rfl, ?_, lightConeBasisFour,
      fun _ => gFour_self_nonpos_of_mem_transverse_lightConeBasisFour, ?_, ?_, ?_, ?_⟩
    · norm_num [DisKinematics.Q2_def, K]
    · norm_num [K]
    · norm_num [K]
    · norm_num [MY2_def, K]
    · norm_num [hMX2]
    · norm_num [K]
    · norm_num [K]
    · rw [hX]
      norm_num
    · rw [hX]
      norm_num
  · rw [tMom_def, hMX2]
    norm_num [deltaLost_def, K]
  all_goals norm_num [xi_def, apply_deltaLost_left, K]

/-- **The diffractive region in parameter space is non-empty** for every `Q² > 0` and every
`0 < ξ < 1`: on `ℝ⁴` with the Minkowski form `gFour`, for every target mass `M` and target-side
mass `M_Y` with `M² ≤ M_Y²`, it contains a point `(x, Q², ξ, t)` with these values of `Q²` and
`ξ`. -/
theorem exists_mem_parameterRegion {M MY Q2 ξ : ℝ} (hMMY : M ^ 2 ≤ MY ^ 2) (hQ2 : 0 < Q2)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) : ∃ x t : ℝ, (x, Q2, ξ, t) ∈ parameterRegion gFour M MY := by
  obtain ⟨K, hK, hQ2K, hξK⟩ := exists_mem_physicalRegionProper_and_Q2_eq_and_xi_eq hMMY hQ2 hξ0 hξ1
  refine ⟨K.xBj gFour, tMom gFour K, mem_parameterRegion_iff.mpr
    ⟨K, physicalRegionProper_subset _ _ _ hK, ?_⟩⟩
  rw [hQ2K, hξK]

end Kinematics
end Diffractive
end DIS
end Scattering
end QFT
end EpsilonEridani
