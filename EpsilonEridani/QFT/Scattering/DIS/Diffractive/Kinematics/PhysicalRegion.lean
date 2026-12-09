/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.Basic
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.MomentumTransferBound
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Witness
/-!

# The physical region of diffractive DIS: `β ≤ 1`, the exclusive edge and an inhabitant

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
`P·q > 0`, an on-shell target `P² = M²` and target-side system `P'² = M_Y²`, `M_X² ≥ 0`, and a
light-cone basis, with the form negative semidefinite on its transverse vectors, in which
`0 < P'⁺ ≤ P⁺` and the target-side system lies above the two-body threshold
`(1 - ξ_LC) M² ≤ M_Y²` (`mem_physicalRegion_iff`). The sign `t ≤ 0` is not a condition of the
region but a theorem on it (`tMom_nonpos_of_mem_physicalRegion`, from `tMom_nonpos_xiLC`). The
region proper `physicalRegionProper g M M_Y` adds the open condition `t < M_X²`
(`mem_physicalRegionProper_iff`). On the region the bounds above hold without further hypotheses
(`beta_pos_of_mem_physicalRegion`, `beta_le_one_of_mem_physicalRegion`,
`xi_pos_of_mem_physicalRegion`, `xBj_le_xi_of_mem_physicalRegion`), `β = 1` is the exclusive edge
(`beta_eq_one_iff_MX2_eq_zero_and_tMom_eq_zero_of_mem_physicalRegion`), and the region proper is
the part of the region where `β < 1` (`mem_physicalRegionProper_iff_beta_lt_one`).

The region is inhabited: `exists_Q2_eq_and_xi_eq_and_tMom_eq_and_MX2_eq` exhibits, on `ℝ⁴` with
the Minkowski form `Kinematics.Witness.gFour`, for every target mass `M`, target-side mass `M_Y`,
`Q² > 0`, `0 < ξ < 1` above the threshold `(1 - ξ) M² ≤ M_Y²`, `M_X² ≥ 0` and
`t ≤ tMin M M_Y ξ`, an event of `physicalRegion gFour M M_Y` with exactly these invariants,
massless leptons, and positive energies of `P`, `P'`, `k`, `k'` and `p_X`. In particular the
region proper is non-empty for every `Q² > 0` and every such `ξ`
(`exists_mem_physicalRegionProper_and_Q2_eq_and_xi_eq`).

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
open EpsilonEridani.QFT.Scattering.DIS.Kinematics.Witness (gFour gFour_apply)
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
  rw [beta_eq_Q2_div g hg K]
  refine ⟨fun h => ?_, fun h => by rw [h, add_sub_cancel_right, div_self hQ2]⟩
  have hden : K.Q2 g + MX2 g K - tMom g K ≠ 0 := by
    rintro h0
    rw [h0, div_zero] at h
    exact zero_ne_one h
  rw [div_eq_one_iff_eq hden] at h
  linarith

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
and the target-side system are on shell, `P² = M²` and `P'² = M_Y²`; the diffractive system has
non-negative invariant mass squared `M_X² ≥ 0`; and there is a light-cone basis `(n₊, n₋)`, with
the form negative semidefinite on its transverse vectors, in which the target-side system has
positive plus momentum and the target loses plus momentum, `0 < P'⁺ ≤ P⁺`, and the target-side
system lies above the two-body threshold `(1 - ξ_LC) M² ≤ M_Y²` at the light-cone fraction
`ξ_LC = Δ⁺ / P⁺` (`xiLC`). The sign `t ≤ 0` is not a condition: it is a theorem on the region
(`tMom_nonpos_of_mem_physicalRegion`). -/
def physicalRegion (g : Bilin V) (M MY : ℝ) : Set (DisKinematics V) :=
  {K | 0 < K.Q2 g ∧ 0 < g K.p K.q ∧ g K.p K.p = M ^ 2 ∧ MY2 g K = MY ^ 2 ∧ 0 ≤ MX2 g K ∧
    ∃ L : LightConeBasis g, (∀ w ∈ L.transverse, g w w ≤ 0) ∧ 0 < L.plus K.pPrime ∧
      L.plus K.pPrime ≤ L.plus K.p ∧ (1 - xiLC L K) * M ^ 2 ≤ MY ^ 2}

/-- Membership in the diffractive physical region, condition by condition. -/
@[simp]
theorem mem_physicalRegion_iff {M MY : ℝ} {K : DisKinematics V} :
    K ∈ physicalRegion g M MY ↔
      0 < K.Q2 g ∧ 0 < g K.p K.q ∧ g K.p K.p = M ^ 2 ∧ MY2 g K = MY ^ 2 ∧ 0 ≤ MX2 g K ∧
        ∃ L : LightConeBasis g, (∀ w ∈ L.transverse, g w w ≤ 0) ∧ 0 < L.plus K.pPrime ∧
          L.plus K.pPrime ≤ L.plus K.p ∧ (1 - xiLC L K) * M ^ 2 ≤ MY ^ 2 :=
  (Iff.rfl)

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

section Region

variable {M MY : ℝ} {K : DisKinematics V}

/-- **`t ≤ 0` on the physical region**, for a reflexive form: the sign of the momentum transfer
is a theorem and not a stipulation. In the light-cone basis of the region the light-cone fraction
satisfies `0 ≤ ξ_LC < 1` (`xiLC_nonneg`, `xiLC_lt_one`), the relative transverse momentum
transfer is space-like or null, and the target-side system lies above the threshold, so
`t ≤ tMin M M_Y ξ_LC ≤ 0` (`tMom_nonpos_xiLC`). -/
theorem tMom_nonpos_of_mem_physicalRegion (hg : g.IsRefl) (hK : K ∈ physicalRegion g M MY) :
    tMom g K ≤ 0 := by
  obtain ⟨-, -, hM, hMY, -, L, htr, hp', hp'p, hth⟩ := mem_physicalRegion_iff.mp hK
  have hp : 0 < L.plus K.p := hp'.trans_le hp'p
  exact tMom_nonpos_xiLC hg L K hp.ne' (xiLC_lt_one L K hp hp') hM hMY
    (htr _ (deltaLostRelativeTransverse_mem_transverse L K)) (xiLC_nonneg L K hp hp'p) hth

/-- On the physical region, `t ≤ 0 ≤ M_X²`, so the single condition `t ≤ M_X²` of the
momentum-fraction bounds holds. -/
theorem tMom_le_MX2_of_mem_physicalRegion (hg : g.IsRefl) (hK : K ∈ physicalRegion g M MY) :
    tMom g K ≤ MX2 g K :=
  (tMom_nonpos_of_mem_physicalRegion hg hK).trans (mem_physicalRegion_iff.mp hK).2.2.2.2.1

/-- `0 < β` on the physical region. -/
theorem beta_pos_of_mem_physicalRegion (hg : g.IsSymm) (hK : K ∈ physicalRegion g M MY) :
    0 < beta g K :=
  beta_pos hg K (mem_physicalRegion_iff.mp hK).1 (tMom_le_MX2_of_mem_physicalRegion hg.isRefl hK)

/-- `β ≤ 1` on the physical region. -/
theorem beta_le_one_of_mem_physicalRegion (hg : g.IsSymm) (hK : K ∈ physicalRegion g M MY) :
    beta g K ≤ 1 :=
  beta_le_one hg K (mem_physicalRegion_iff.mp hK).1
    (tMom_le_MX2_of_mem_physicalRegion hg.isRefl hK)

/-- `0 < ξ` on the physical region. -/
theorem xi_pos_of_mem_physicalRegion (hg : g.IsSymm) (hK : K ∈ physicalRegion g M MY) :
    0 < xi g K := by
  obtain ⟨hQ2, hpq, -⟩ := mem_physicalRegion_iff.mp hK
  exact xi_pos hg K hQ2 hpq (tMom_le_MX2_of_mem_physicalRegion hg.isRefl hK)

/-- `x ≤ ξ` on the physical region. -/
theorem xBj_le_xi_of_mem_physicalRegion (hg : g.IsSymm) (hK : K ∈ physicalRegion g M MY) :
    K.xBj g ≤ xi g K := by
  obtain ⟨hQ2, hpq, -⟩ := mem_physicalRegion_iff.mp hK
  exact xBj_le_xi hg K hQ2 hpq (tMom_le_MX2_of_mem_physicalRegion hg.isRefl hK)

/-- **The exclusive edge** of the physical region: there `β = 1` exactly when `M_X² = 0` and
`t = 0`. -/
theorem beta_eq_one_iff_MX2_eq_zero_and_tMom_eq_zero_of_mem_physicalRegion (hg : g.IsSymm)
    (hK : K ∈ physicalRegion g M MY) : beta g K = 1 ↔ MX2 g K = 0 ∧ tMom g K = 0 := by
  obtain ⟨hQ2, -, -, -, hMX2, -⟩ := mem_physicalRegion_iff.mp hK
  exact beta_eq_one_iff_MX2_eq_zero_and_tMom_eq_zero hg K hQ2.ne' hMX2
    (tMom_nonpos_of_mem_physicalRegion hg.isRefl hK)

/-- The diffractive region proper is the part of the physical region where `β < 1`: the open
condition `t < M_X²` removes exactly the exclusive edge `β = 1`. -/
theorem mem_physicalRegionProper_iff_beta_lt_one (hg : g.IsSymm) :
    K ∈ physicalRegionProper g M MY ↔ K ∈ physicalRegion g M MY ∧ beta g K < 1 := by
  rw [mem_physicalRegionProper_iff]
  exact and_congr_right fun hK =>
    (beta_lt_one_iff_tMom_lt_MX2 hg K (mem_physicalRegion_iff.mp hK).1
      (tMom_le_MX2_of_mem_physicalRegion hg.isRefl hK)).symm

end Region

/-! ### An inhabitant of the physical region -/

/-- The light-cone basis of `gFour` along the third axis, `n₊ = (1/2, 0, 0, 1/2)` and
`n₋ = (1, 0, 0, -1)`, in which `v⁺ = v⁰ + v³` (`plus_lcFour`). -/
private def lcFour : LightConeBasis gFour where
  nPlus := ![1 / 2, 0, 0, 1 / 2]
  nMinus := ![1, 0, 0, -1]
  nPlus_nPlus_eq_zero := by simp [gFour_apply]
  nMinus_nMinus_eq_zero := by simp [gFour_apply]
  nPlus_nMinus_eq_one := by norm_num [gFour_apply]
  nMinus_nPlus_eq_one := by norm_num [gFour_apply]

/-- The plus component in `lcFour` is `v⁺ = v⁰ + v³`. -/
private theorem plus_lcFour (v : Fin 4 → ℝ) : lcFour.plus v = v 0 + v 3 := by
  simp [LightConeBasis.plus_apply, lcFour, gFour_apply]

/-- `gFour` is negative semidefinite on the transverse vectors of `lcFour`. -/
private theorem apply_self_nonpos_of_mem_transverse_lcFour :
    ∀ w ∈ lcFour.transverse, gFour w w ≤ 0 := by
  intro w hw
  rw [LightConeBasis.mem_transverse_iff, plus_lcFour, LightConeBasis.minus_apply] at hw
  simp only [lcFour, gFour_apply] at hw
  obtain ⟨h1, h2⟩ := hw
  have h0 : w 0 = 0 := by norm_num at h2; linarith
  have h3 : w 3 = 0 := by linarith
  rw [gFour_apply, h0, h3]
  nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]

/-- A family of events on `ℝ⁴`, in light-cone components `v^± = v⁰ ± v³` and transverse
components `(v¹, v²)`, that lies in the physical region for the parameters chosen in
`exists_Q2_eq_and_xi_eq_and_tMom_eq_and_MX2_eq`: the target `P = (1, M², 0)`, the target-side
system `P' = (1 - ξ, P'⁻, -D e₂)`, the incoming lepton `k = (c, b, s e₁)` and the
outgoing lepton `k' = (c, 0, 0)`, so that `q = (0, b, s e₁)` and `Δ = (ξ, M² - P'⁻, D e₂)`. The
photon has no plus component, `q⁺ = 0`, and its transverse momentum `s e₁` is orthogonal to the
transverse momentum transfer `D e₂`. -/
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

/-- The plus momentum of the target of `lightConeEvent`, `P⁺ = 1`, in the basis `lcFour`. -/
private theorem plus_p_lightConeEvent :
    lcFour.plus (lightConeEvent M ξ Pm D s b c).p = 1 := by
  simp [plus_lcFour, lightConeEvent]
  ring

/-- The plus momentum of the target-side system of `lightConeEvent`, `P'⁺ = 1 - ξ`, in the basis
`lcFour`. -/
private theorem plus_pPrime_lightConeEvent :
    lcFour.plus (lightConeEvent M ξ Pm D s b c).pPrime = 1 - ξ := by
  simp [plus_lcFour, lightConeEvent]
  ring

/-- The light-cone fraction of `lightConeEvent` in the basis `lcFour` is `ξ`. -/
private theorem xiLC_lightConeEvent : xiLC lcFour (lightConeEvent M ξ Pm D s b c) = ξ := by
  rw [xiLC_eq_iff _ _ (by rw [plus_p_lightConeEvent]; exact one_ne_zero),
    plus_p_lightConeEvent, plus_pPrime_lightConeEvent, mul_one]

end LightConeEvent

/-- **The diffractive physical region is inhabited.** On `ℝ⁴` with the Minkowski form `gFour`,
for every target mass `M`, target-side mass `M_Y`, photon virtuality `Q² > 0`, momentum fraction
`0 < ξ < 1` above the threshold `(1 - ξ) M² ≤ M_Y²`, diffractive mass `M_X² ≥ 0` and momentum
transfer `t ≤ tMin M M_Y ξ`, there is an event in `physicalRegion gFour M M_Y` with these values
of `Q²`, of the invariant `ξ = Δ·q / P·q`, of `t` and of `M_X²`, massless leptons `k² = k'² = 0`,
and positive energies of `P`, `P'`, `k`, `k'` and `p_X`. The event is built in the frame where
`q⁺ = 0`, so that its `ξ` is also its light-cone fraction `Δ⁺ / P⁺`. -/
theorem exists_Q2_eq_and_xi_eq_and_tMom_eq_and_MX2_eq {M MY Q2 ξ t mX2 : ℝ} (hQ2 : 0 < Q2)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (hth : (1 - ξ) * M ^ 2 ≤ MY ^ 2) (hmX2 : 0 ≤ mX2)
    (ht : t ≤ tMin M MY ξ) :
    ∃ K ∈ physicalRegion gFour M MY,
      K.Q2 gFour = Q2 ∧ xi gFour K = ξ ∧ tMom gFour K = t ∧ MX2 gFour K = mX2 ∧
      gFour K.k K.k = 0 ∧ gFour K.kPrime K.kPrime = 0 ∧
      0 < K.p 0 ∧ 0 < K.pPrime 0 ∧ 0 < K.k 0 ∧ 0 < K.kPrime 0 ∧ 0 < pX K 0 := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ1
  have ht0 : t ≤ 0 := ht.trans (tMin_nonpos_of_one_sub_mul_sq_le_sq hξ0.le hξ1.le hth)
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
    refine ⟨hQ2, by positivity, apply_p_p_lightConeEvent .., rfl, hmX2, lcFour,
      apply_self_nonpos_of_mem_transverse_lcFour, ?_, ?_, ?_⟩
    · rw [plus_pPrime_lightConeEvent]
      exact h1ξ
    · rw [plus_pPrime_lightConeEvent, plus_p_lightConeEvent]
      linarith
    · rwa [xiLC_lightConeEvent]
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

/-- **The diffractive region proper is non-empty** for every `Q² > 0` and every `0 < ξ < 1` above
the threshold `(1 - ξ) M² ≤ M_Y²`, in particular for every `0 < ξ < 1` when `M² ≤ M_Y²`: on `ℝ⁴`
with the Minkowski form `gFour`, some event of `physicalRegionProper gFour M M_Y` has these values
of `Q²` and `ξ`. -/
theorem exists_mem_physicalRegionProper_and_Q2_eq_and_xi_eq {M MY Q2 ξ : ℝ} (hQ2 : 0 < Q2)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (hth : (1 - ξ) * M ^ 2 ≤ MY ^ 2) :
    ∃ K ∈ physicalRegionProper gFour M MY, K.Q2 gFour = Q2 ∧ xi gFour K = ξ := by
  -- take `M_X² = 1` and `t = tMin M M_Y ξ ≤ 0 < M_X²`
  obtain ⟨K, hK, hQ2K, hξK, htK, hMX2K, -⟩ :=
    exists_Q2_eq_and_xi_eq_and_tMom_eq_and_MX2_eq hQ2 hξ0 hξ1 hth zero_le_one le_rfl
  refine ⟨K, mem_physicalRegionProper_iff.mpr ⟨hK, ?_⟩, hQ2K, hξK⟩
  rw [htK, hMX2K]
  linarith [tMin_nonpos_of_one_sub_mul_sq_le_sq hξ0.le hξ1.le hth]

end Kinematics
end Diffractive
end DIS
end Scattering
end QFT
end EpsilonEridani
