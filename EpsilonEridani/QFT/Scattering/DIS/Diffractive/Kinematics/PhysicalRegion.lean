/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.Basic
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.Boundary
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Witness
/-!

# The physical region of diffractive DIS: `β ≤ 1`, the exclusive edge and an inhabitant

In a diffractive event `e(k) + p(P) → e(k') + X + Y(P')` with photon virtuality `Q² > 0`, the
diffractive system `X` has non-negative invariant mass squared `M_X² ≥ 0` and the momentum
transfer `t = (P - P')²` is non-positive. Since `2 Δ·q = Q² + M_X² - t`
(`two_mul_apply_deltaLost_q_eq_Q2_add_MX2_sub_tMom`), the single condition `t ≤ M_X²`, which
these two imply, already bounds the momentum fractions of the event:

* `0 < Δ·q`, so that `0 < β` and, for `P·q > 0`, `0 < ξ`
  (`apply_deltaLost_q_pos`, `beta_pos`, `xi_pos`);
* `β ≤ 1` (`beta_le_one`), and hence `x = ξ β ≤ ξ` (`xBj_le_xi`);
* `β < 1` exactly when `t < M_X²` (`beta_lt_one_iff_tMom_lt_MX2`).

The value `β = 1` is attained exactly when `M_X² = t` (`beta_eq_one_iff_MX2_eq_tMom`), which is
also where `x = ξ` (`xBj_eq_xi_iff_MX2_eq_tMom`). With `M_X² ≥ 0` and `t ≤ 0` this forces
`M_X² = t = 0` (`beta_eq_one_iff_MX2_eq_zero_and_tMom_eq_zero`): `β = 1` is the exclusive edge,
where the diffractive system is a single massless particle produced at `t = 0`, and the open
condition `t < M_X²` (equivalently `β < 1`) removes it from the diffractive region proper.

The region is inhabited: `exists_Q2_eq_and_xi_eq_and_tMom_eq_and_MX2_eq` exhibits, on `ℝ⁴` with
the Minkowski form `Kinematics.Witness.gFour`, for every target mass `M`, target-side mass `M_Y`,
`Q² > 0`, `0 < ξ < 1`, `M_X² ≥ 0` and `t ≤ 0` below the boundary `tMin M M_Y ξ`, an event with
exactly these invariants, an on-shell target `P² = M²`, an on-shell target-side system
`P'² = M_Y²`, massless leptons, and positive energies of `P`, `P'`, `k`, `k'` and `p_X`. In
particular the region is non-empty for every `Q² > 0` and every `0 < ξ < 1`.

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
  rw [(beta_le_one hg K hQ2 h).lt_iff_ne, h.lt_iff_ne, ne_comm (a := tMom g K), Ne, Ne,
    beta_eq_one_iff_MX2_eq_tMom hg K hQ2.ne']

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

/-! ### An inhabitant of the physical region -/

/-- **The diffractive physical region is inhabited.** On `ℝ⁴` with the Minkowski form `gFour`,
for every target mass `M`, target-side mass `M_Y`, photon virtuality `Q² > 0`, momentum fraction
`0 < ξ < 1`, diffractive mass `M_X² ≥ 0` and momentum transfer `t ≤ 0` below the boundary
`tMin M M_Y ξ`, there is a diffractive event with these values of `Q²`, `ξ`, `t` and `M_X²`, an
on-shell target `P² = M²`, an on-shell target-side system `P'² = M_Y²`, massless leptons
`k² = k'² = 0`, and positive energies of `P`, `P'`, `k`, `k'` and `p_X`. -/
theorem exists_Q2_eq_and_xi_eq_and_tMom_eq_and_MX2_eq {M MY Q2 ξ t mX2 : ℝ} (hQ2 : 0 < Q2)
    (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (hmX2 : 0 ≤ mX2) (ht0 : t ≤ 0) (ht : t ≤ tMin M MY ξ) :
    ∃ K : DisKinematics (Fin 4 → ℝ),
      K.Q2 gFour = Q2 ∧ xi gFour K = ξ ∧ tMom gFour K = t ∧ MX2 gFour K = mX2 ∧
      gFour K.p K.p = M ^ 2 ∧ MY2 gFour K = MY ^ 2 ∧
      gFour K.k K.k = 0 ∧ gFour K.kPrime K.kPrime = 0 ∧
      0 < K.p 0 ∧ 0 < K.pPrime 0 ∧ 0 < K.k 0 ∧ 0 < K.kPrime 0 ∧ 0 < pX K 0 := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ1
  -- Light-cone components `v^± = v⁰ ± v³` and transverse components `(v¹, v²)`:
  -- `P = (1, M², 0)`, `P' = (1 - ξ, P'⁻, -D e₂)` with `D² = (1 - ξ) (tMin - t)` and
  -- `P'⁻ = M_Y² + ξ M² - t`, `k = (c, b, s e₁)`, `k' = (c, 0, 0)` with `s² = Q²`, `c b = Q²` and
  -- `ξ b = Q² + M_X² - t`, so that `q = (0, b, s e₁)` and `Δ = (ξ, M² - P'⁻, D e₂)`.
  obtain ⟨D, hD2⟩ : ∃ D : ℝ, D ^ 2 = (1 - ξ) * (tMin M MY ξ - t) :=
    ⟨_, Real.sq_sqrt (mul_nonneg h1ξ.le (sub_nonneg.mpr ht))⟩
  obtain ⟨s, hs2⟩ : ∃ s : ℝ, s ^ 2 = Q2 := ⟨_, Real.sq_sqrt hQ2.le⟩
  obtain ⟨b, hb, hξb⟩ : ∃ b : ℝ, 0 < b ∧ ξ * b = Q2 + mX2 - t :=
    ⟨(Q2 + mX2 - t) / ξ, div_pos (by linarith) hξ0, by field_simp⟩
  obtain ⟨c, hc, hcb⟩ : ∃ c : ℝ, 0 < c ∧ c * b = Q2 :=
    ⟨Q2 / b, div_pos hQ2 hb, by field_simp⟩
  obtain ⟨Pm, hPm⟩ : ∃ Pm : ℝ, Pm = MY ^ 2 + ξ * M ^ 2 - t := ⟨_, rfl⟩
  have htMin : (1 - ξ) * tMin M MY ξ = -(ξ * (MY ^ 2 - (1 - ξ) * M ^ 2)) := by
    rw [tMin_def]
    field_simp
  -- `(1 - ξ) P'⁻ = M_Y² + D²`, so `P'⁻ ≥ 0`
  have hPm' : (1 - ξ) * Pm = MY ^ 2 + D ^ 2 := by
    linear_combination (1 - ξ) * hPm - hD2 - htMin
  have hPmnn : 0 ≤ Pm := by nlinarith [sq_nonneg MY, sq_nonneg D]
  let K : DisKinematics (Fin 4 → ℝ) :=
    { p := ![(1 + M ^ 2) / 2, 0, 0, (1 - M ^ 2) / 2]
      pPrime := ![(1 - ξ + Pm) / 2, 0, -D, (1 - ξ - Pm) / 2]
      k := ![(c + b) / 2, s, 0, (c - b) / 2]
      kPrime := ![c / 2, 0, 0, c / 2]
      q := ![(c + b) / 2, s, 0, (c - b) / 2] - ![c / 2, 0, 0, c / 2]
      hq := rfl }
  have hpq : gFour K.p K.q = b / 2 := by
    simp [K, gFour_apply]
    ring
  have hΔq : gFour (deltaLost K) K.q = ξ * b / 2 := by
    simp [K, deltaLost_def, gFour_apply]
    ring
  refine ⟨K, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [K, DisKinematics.Q2_def, gFour_apply]
    linear_combination hs2
  · rw [xi_def, hpq, hΔq]
    field_simp
  · simp [K, tMom_def, deltaLost_def, gFour_apply]
    linear_combination (-ξ) * hPm - hD2 - htMin
  · simp [K, MX2_def, pX_def, deltaLost_def, gFour_apply]
    linear_combination hξb - hs2 + (-ξ) * hPm - hD2 - htMin
  · simp [K, gFour_apply]
    ring
  · simp [K, MY2_def, gFour_apply]
    linear_combination hPm'
  · simp [K, gFour_apply]
    linear_combination hcb - hs2
  · simp [K, gFour_apply]
  · simp only [K, Matrix.cons_val_zero]
    positivity
  · simp only [K, Matrix.cons_val_zero]
    linarith
  · simp only [K, Matrix.cons_val_zero]
    linarith
  · simp only [K, Matrix.cons_val_zero]
    linarith
  · -- `ξ p_X⁻ = Q² + M_X² + D²`, so `p_X⁻ > 0`
    have hXm : ξ * (b + M ^ 2 - Pm) = Q2 + mX2 + D ^ 2 := by
      linear_combination hξb + (-ξ) * hPm - hD2 - htMin
    have hXm' : 0 < b + M ^ 2 - Pm :=
      pos_of_mul_pos_right (by rw [hXm]; positivity) hξ0.le
    simp [K, pX_def, deltaLost_def]
    linarith

end Kinematics
end Diffractive
end DIS
end Scattering
end QFT
end EpsilonEridani
