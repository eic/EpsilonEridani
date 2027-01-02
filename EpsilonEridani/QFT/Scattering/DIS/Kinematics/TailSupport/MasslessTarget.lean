/-
Copyright (c) 2027 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.BeamConfiguration
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.TailSupport.Basic

/-!
# The radiative tail of a massless target

`tailEvents g k p ω` bounds the radiated photon by `0 ≤ p·ℓ ≤ ω`. For a target of mass `M > 0`
this bounds the photon energy in the target rest frame by `ω / M`, and the tail supports of the
electron, mixed and Sigma methods shrink to the measured point as `ω → 0`
(`eventually_forall_mem_tailSupport_electronMethod_abs_sub_lt` and its analogues). For a massless
target, `p² = 0`, such as the hadron beam of a `BeamConfiguration`, it does not bound the photon
energy: a photon `ℓ = c p` along the target has `ℓ² = 0` and `p·ℓ = 0` for every `c`. This module
computes the true invariants of the events with such a photon and concludes that the electron-method
support does not shrink to the measured point.

Let `(x_e, Q²_e, y_e)` be the electron-method invariants of `k`, `p`, `k'`. The photon `ℓ = c p`
leaves `p·q = p·(k - k')` unchanged and raises the virtuality to `Q² = Q²_e + 2 c p·(k - k')`, so
that `x = x_e + c` and `y = y_e`, whichever line radiates. The hadronic invariant mass is
`p_X² = 2 (1 - x_e - c) p·(k - k')`, so the event is above the elastic threshold `p_X² ≥ p² = 0`
exactly for `c ≤ 1 - x_e`, and it is elastic at `c = 1 - x_e`. The physical photons are those with
`0 ≤ c`, which needs `x_e ≤ 1`. The statements do not assume `0 ≤ c`, because for `p² = 0` the
condition `0 ≤ p·ℓ` of `tailEvents` also admits `c < 0`, a photon of negative energy.

Only the symmetry of `g` is used; no hypothesis on its signature is needed.

## Main statements

* `mk_mem_tailSupport_of_massless_target`: the following statement for any method that returns the
  electron-method invariants of the events with `p·ℓ = 0`.
* `mk_mem_tailSupport_electronMethod_of_massless_target`: for `p² = 0` and every `0 ≤ ω`, the
  electron-method tail support at `(x_e, Q²_e, y_e)` contains
  `(x_e + c, Q²_e + 2 c p·(k - k'), y_e)` for every `c ≤ 1 - x_e`, in particular for the physical
  photons `0 ≤ c ≤ 1 - x_e`, whichever line radiates.
* `mk_mem_tailSupport_mixedMethod_of_massless_target`,
  `mk_mem_tailSupport_sigmaMethod_of_massless_target`: the mixed and Sigma methods reconstruct these
  events at the same point, so their supports there contain the same invariants.
* `exists_mem_tailSupport_electronMethod_mem_elasticLine_of_massless_target`: for `p² = 0` and
  every `0 ≤ ω`, that support meets the elastic line `x = 1`.
* `not_eventually_forall_mem_tailSupport_electronMethod_abs_sub_lt_of_massless_target`: for
  `p² = 0` and `x_e ≠ 1`, that support does not shrink to `(x_e, Q²_e, y_e)` as `ω → 0⁺`. The
  conclusion of `eventually_forall_mem_tailSupport_electronMethod_abs_sub_lt`, which assumes
  `0 < p²`, fails there.
* `exists_mem_tailSupport_electronMethod_zero_toReconstructedInvariants_ne_of_massless_target`: for
  `p² = 0` and `x_e ≠ 1`, that support at `ω = 0` contains a point other than `(x_e, Q²_e, y_e)`.
  The conclusion of `toReconstructedInvariants_eq_of_mem_tailSupport_electronMethod_zero`, which
  assumes `0 < p²`, fails there.
  In these two statements the photon of the other point is physical for `x_e < 1` and has negative
  energy for `x_e > 1`.
* `BeamConfiguration.mk_mem_tailSupport_electronMethod_leptonBeam_hadronBeam`: for the massless
  beams of a collider, of energies `E_e` and `E_p`, the support contains
  `(x_e + c, Q²_e + 4 c E_e E_p y_e, y_e)` for every `c ≤ 1 - x_e`.

## References

* L. W. Mo and Y. S. Tsai, *Radiative corrections to elastic and inelastic ep and μp scattering*,
  Rev. Mod. Phys. **41** (1969) 205, for the radiative tail of a target of positive mass.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Kinematics

variable {V : Type} [AddCommGroup V] [Module ℝ V]

open RadiativeEvent Filter Topology

section MasslessTarget

variable {g : Bilin V} {k p kPrime : V} {ω : ℝ}

/-- For a symmetric `g`, a massless target, `p² = 0`, and a method `m` that returns the
electron-method invariants of every event with `p·ℓ = 0` and `0 < p·k`, the tail support of `m` at
the electron-method invariants `(x_e, Q²_e, y_e)` of `k`, `p`, `k'` contains the true invariants
`x = x_e + c`, `Q² = Q²_e + 2 c p·(k - k')`, `y = y_e` for every `c ≤ 1 - x_e` and every bound
`0 ≤ ω` on `p·ℓ`, including `ω = 0`, whichever line radiates. They are the true invariants of the
event with the photon `ℓ = c p`, which has `p·ℓ = 0` however large its energy; the physical photons
have `0 ≤ c`. The scattered lepton is on the lepton mass shell with `0 < p·k'`, and
`0 < p·(k - k')`. -/
theorem mk_mem_tailSupport_of_massless_target
    {m : RadiativeEvent V → ReconstructedInvariants}
    (hm : ∀ e, g e.p e.photon = 0 → 0 < g e.p e.k → m e = electronMethod g e.k e.p e.kPrime)
    (hg : g.IsSymm) (l : EmissionLine)
    (hp : g p p = 0) (hk' : g kPrime kPrime = g k k) (hpk' : 0 < g p kPrime)
    (hpq : 0 < g p (k - kPrime)) (hω : 0 ≤ ω) {c : ℝ}
    (hc : c ≤ 1 - (electronMethod g k p kPrime).x) :
    (⟨(electronMethod g k p kPrime).x + c,
        (electronMethod g k p kPrime).Q2 + 2 * c * g p (k - kPrime),
        (electronMethod g k p kPrime).y⟩ : TrueInvariants) ∈
      tailSupport g l m k p ω
        (electronMethod g k p kPrime) := by
  -- The event with the photon `ℓ = c p` along the target.
  obtain ⟨e, rfl, rfl, rfl, hel⟩ : ∃ e : RadiativeEvent V, e.k = k ∧ e.p = p ∧
      e.kPrime = kPrime ∧ e.photon = c • p :=
    ⟨⟨k, p, kPrime, c • p, k + p - kPrime - c • p, by abel⟩, rfl, rfl, rfl, rfl⟩
  have hl : g e.photon e.photon = 0 := by simp [hel, hp]
  have hpl : g e.p e.photon = 0 := by simp [hel, hp]
  -- The photon changes the virtuality but not the energy transfer `p·q`.
  have hpX := apply_pX_sub_p_of_apply_photon_eq_zero g hpl
  have hpk : 0 < g e.p e.k := by
    rw [map_sub] at hpq
    linarith
  have hQ : (e.trueInvariants g l).Q2 =
      (electronMethod g e.k e.p e.kPrime).Q2 + 2 * c * g e.p (e.k - e.kPrime) := by
    rw [e.trueInvariants_Q2_eq_electronMethod_Q2_add hg l hl, hel, map_smul, smul_eq_mul,
      hg.eq (e.k - e.kPrime), mul_assoc]
  have hx := electronMethod_x_eq_Q2_div_two_mul_apply g e.k e.p e.kPrime
  refine mem_tailSupport_iff.2 ⟨e, ?_, hm e hpl hpk, ?_⟩
  · refine mem_tailEvents_iff.2 ⟨rfl, rfl, hk', hpk', hl, hpl.ge, hpl.trans_le hω, ?_, ?_⟩
    · rw [map_sub, hp, sub_zero] at hpX
      rwa [hpX]
    · -- `p_X² = 2 (1 - c) p·q_e - Q²_e`, which is non-negative for `c ≤ 1 - x_e`.
      rw [e.apply_pX_self g hg l, hQ, hpX]
      rw [hx, le_sub_comm, div_le_iff₀ (by positivity)] at hc
      linarith
  · ext
    · rw [trueInvariants_x_eq_Q2_div_two_mul_apply_pX_sub_p, hQ, hpX, hx]
      field_simp
    · exact hQ
    · rw [trueInvariants_y_eq_div_leptonIn, hpX, electronMethod_y]
      cases l <;> simp [hpl]

/-- For a symmetric `g` and a massless target, `p² = 0`, the electron-method tail support at the
reconstruction `(x_e, Q²_e, y_e)` of `k`, `p`, `k'` contains the true invariants `x = x_e + c`,
`Q² = Q²_e + 2 c p·(k - k')`, `y = y_e` for every `c ≤ 1 - x_e` and every bound `0 ≤ ω` on `p·ℓ`,
including `ω = 0`, whichever line radiates. They are those of the event with the photon `ℓ = c p`,
physical for `0 ≤ c`. -/
theorem mk_mem_tailSupport_electronMethod_of_massless_target (hg : g.IsSymm) (l : EmissionLine)
    (hp : g p p = 0) (hk' : g kPrime kPrime = g k k) (hpk' : 0 < g p kPrime)
    (hpq : 0 < g p (k - kPrime)) (hω : 0 ≤ ω) {c : ℝ}
    (hc : c ≤ 1 - (electronMethod g k p kPrime).x) :
    (⟨(electronMethod g k p kPrime).x + c,
        (electronMethod g k p kPrime).Q2 + 2 * c * g p (k - kPrime),
        (electronMethod g k p kPrime).y⟩ : TrueInvariants) ∈
      tailSupport g l (fun e => electronMethod g e.k e.p e.kPrime) k p ω
        (electronMethod g k p kPrime) :=
  mk_mem_tailSupport_of_massless_target (fun _ _ _ => rfl)
    hg l hp hk' hpk' hpq hω hc

/-- For a symmetric `g` and a massless target, `p² = 0`, the mixed-method tail support at the
electron-method invariants `(x_e, Q²_e, y_e)` of `k`, `p`, `k'` contains the same true invariants
`x = x_e + c`, `Q² = Q²_e + 2 c p·(k - k')`, `y = y_e`, for every `c ≤ 1 - x_e` and `0 ≤ ω`, as the
electron-method one: the mixed method reconstructs the events with `ℓ = c p` at the same point. -/
theorem mk_mem_tailSupport_mixedMethod_of_massless_target (hg : g.IsSymm) (l : EmissionLine)
    (hp : g p p = 0) (hk' : g kPrime kPrime = g k k) (hpk' : 0 < g p kPrime)
    (hpq : 0 < g p (k - kPrime)) (hω : 0 ≤ ω) {c : ℝ}
    (hc : c ≤ 1 - (electronMethod g k p kPrime).x) :
    (⟨(electronMethod g k p kPrime).x + c,
        (electronMethod g k p kPrime).Q2 + 2 * c * g p (k - kPrime),
        (electronMethod g k p kPrime).y⟩ : TrueInvariants) ∈
      tailSupport g l (fun e => mixedMethod g e.k e.p e.kPrime e.pX) k p ω
        (electronMethod g k p kPrime) :=
  mk_mem_tailSupport_of_massless_target
    (fun _ h _ => mixedMethod_eq_electronMethod_of_apply_photon_eq_zero g h)
    hg l hp hk' hpk' hpq hω hc

/-- For a symmetric `g` and a massless target, `p² = 0`, the Sigma-method tail support at the
electron-method invariants `(x_e, Q²_e, y_e)` of `k`, `p`, `k'` contains the same true invariants
`x = x_e + c`, `Q² = Q²_e + 2 c p·(k - k')`, `y = y_e`, for every `c ≤ 1 - x_e` and `0 ≤ ω`, as the
electron-method one: the Sigma method reconstructs the events with `ℓ = c p` at the same point. -/
theorem mk_mem_tailSupport_sigmaMethod_of_massless_target (hg : g.IsSymm) (l : EmissionLine)
    (hp : g p p = 0) (hk' : g kPrime kPrime = g k k) (hpk' : 0 < g p kPrime)
    (hpq : 0 < g p (k - kPrime)) (hω : 0 ≤ ω) {c : ℝ}
    (hc : c ≤ 1 - (electronMethod g k p kPrime).x) :
    (⟨(electronMethod g k p kPrime).x + c,
        (electronMethod g k p kPrime).Q2 + 2 * c * g p (k - kPrime),
        (electronMethod g k p kPrime).y⟩ : TrueInvariants) ∈
      tailSupport g l (fun e => sigmaMethod g e.k e.p e.kPrime e.pX) k p ω
        (electronMethod g k p kPrime) :=
  mk_mem_tailSupport_of_massless_target (fun _ h hpk =>
    sigmaMethod_eq_electronMethod_of_apply_photon_eq_zero g h hpk.ne')
    hg l hp hk' hpk' hpq hω hc

/-- For a symmetric `g` and a massless target, `p² = 0`, the electron-method tail support at the
reconstruction of `k`, `p`, `k'` meets the elastic line `x = 1`, `0 < Q² ≤ 2 p·k`, for every bound
`0 ≤ ω` on `p·ℓ`, including `ω = 0`, whichever line radiates. The point is that of the photon
`ℓ = (1 - x_e) p`, a physical photon for `x_e ≤ 1`, with `Q² = 2 p·(k - k')`. The photon collinear
with the beam lepton of `exists_mem_tailSupport_electronMethod_mem_elasticLine` instead needs a
positive `ω` when `x_e < 1`. -/
theorem exists_mem_tailSupport_electronMethod_mem_elasticLine_of_massless_target (hg : g.IsSymm)
    (l : EmissionLine) (hp : g p p = 0) (hk' : g kPrime kPrime = g k k) (hpk' : 0 < g p kPrime)
    (hpq : 0 < g p (k - kPrime)) (hω : 0 ≤ ω) :
    ∃ t ∈ tailSupport g l (fun e => electronMethod g e.k e.p e.kPrime) k p ω
        (electronMethod g k p kPrime),
      (t.x, t.Q2) ∈ elasticLine (2 * g p k) := by
  refine ⟨_, mk_mem_tailSupport_electronMethod_of_massless_target hg l hp hk' hpk' hpq hω
    le_rfl, ?_⟩
  have hQ : (electronMethod g k p kPrime).Q2 +
      2 * (1 - (electronMethod g k p kPrime).x) * g p (k - kPrime) = 2 * g p (k - kPrime) := by
    rw [electronMethod_x_eq_Q2_div_two_mul_apply]
    field_simp
    ring
  rw [mem_elasticLine, hQ]
  refine ⟨add_sub_cancel _ _, by positivity, ?_⟩
  rw [map_sub]
  linarith

/-- For a symmetric `g`, a massless target, `p² = 0`, and `x_e ≠ 1`, the electron-method tail
support at the reconstruction of `k`, `p`, `k'` for the bound `ω = 0` on `p·ℓ` contains a point with
other invariants, whichever line radiates. The conclusion of
`toReconstructedInvariants_eq_of_mem_tailSupport_electronMethod_zero`, which assumes `0 < p²`,
therefore fails for every such `k`, `p`, `k'`. The point is that of the photon `ℓ = (1 - x_e) p`. It
is physical for `x_e < 1`; for `x_e > 1` it has negative energy, and `tailEvents` admits it only
because for `p² = 0` the condition `0 ≤ p·ℓ` does not make the photon future-directed. -/
theorem exists_mem_tailSupport_electronMethod_zero_toReconstructedInvariants_ne_of_massless_target
    (hg : g.IsSymm) (l : EmissionLine) (hp : g p p = 0) (hk' : g kPrime kPrime = g k k)
    (hpk' : 0 < g p kPrime) (hpq : 0 < g p (k - kPrime))
    (hx : (electronMethod g k p kPrime).x ≠ 1) :
    ∃ t ∈ tailSupport g l (fun e => electronMethod g e.k e.p e.kPrime) k p 0
        (electronMethod g k p kPrime),
      t.toReconstructedInvariants ≠ electronMethod g k p kPrime := by
  obtain ⟨t, ht, htx⟩ := exists_mem_tailSupport_electronMethod_mem_elasticLine_of_massless_target
    hg l hp hk' hpk' hpq le_rfl
  refine ⟨t, ht, fun h => hx ?_⟩
  rw [← h, TrueInvariants.toReconstructedInvariants_x]
  exact (mem_elasticLine.1 htx).1

/-- **The electron-method tail support of a massless target does not shrink to the reconstruction
point.** For a symmetric `g`, a massless target, `p² = 0`, and any `ε ≤ |1 - x_e|`, it is not the
case that for all small enough `ω > 0` every point of the electron-method tail support at the
reconstruction of `k`, `p`, `k'` lies within `ε` of it in each of `x`, `Q²` and `y`, whichever line
radiates: for every `0 ≤ ω` the support contains a point with `x = 1`. For `x_e ≠ 1` such `ε` can be
positive; the photon of that point is physical for `x_e < 1` and has negative energy for `x_e > 1`.
Since `𝓝[>] 0 ≤ 𝓝 0`, the conclusion of
`eventually_forall_mem_tailSupport_electronMethod_abs_sub_lt`, which assumes `0 < p²` and is stated
along `𝓝 0`, then fails for every such `k`, `p`, `k'`. -/
theorem not_eventually_forall_mem_tailSupport_electronMethod_abs_sub_lt_of_massless_target
    (hg : g.IsSymm) (l : EmissionLine) (hp : g p p = 0) (hk' : g kPrime kPrime = g k k)
    (hpk' : 0 < g p kPrime) (hpq : 0 < g p (k - kPrime)) {ε : ℝ}
    (hεx : ε ≤ |1 - (electronMethod g k p kPrime).x|) :
    ¬ ∀ᶠ ω in 𝓝[>] 0, ∀ t ∈ tailSupport g l (fun e => electronMethod g e.k e.p e.kPrime) k p ω
        (electronMethod g k p kPrime),
      |t.x - (electronMethod g k p kPrime).x| < ε ∧
        |t.Q2 - (electronMethod g k p kPrime).Q2| < ε ∧
        |t.y - (electronMethod g k p kPrime).y| < ε := by
  intro h
  obtain ⟨ω, hS, hω⟩ := (h.and self_mem_nhdsWithin).exists
  obtain ⟨t, ht, htx⟩ := exists_mem_tailSupport_electronMethod_mem_elasticLine_of_massless_target
    hg l hp hk' hpk' hpq (Set.mem_Ioi.1 hω).le
  have htx' : t.x = 1 := (mem_elasticLine.1 htx).1
  have hlt := (hS t ht).1
  rw [htx'] at hlt
  exact hlt.not_ge hεx

end MasslessTarget

/-! ### The beams of a collider -/

namespace BeamConfiguration

variable {g : Bilin V} (b : BeamConfiguration g) {kPrime : V} {ω : ℝ}

/-- In the collider frame with massless beams of positive energies `E_e` and `E_p`, and a massless
scattered lepton with `0 < p·k'`, the electron-method tail support at the reconstruction
`(x_e, Q²_e, y_e)` with `0 < y_e` contains the true invariants `x = x_e + c`,
`Q² = Q²_e + 4 c E_e E_p y_e`, `y = y_e` for every `c ≤ 1 - x_e` and every bound `0 ≤ ω` on
`p·ℓ`, including `ω = 0`, whichever line radiates. They are those of the event with the photon
`ℓ = c p`, for `0 ≤ c` a photon of energy `c E_p` along the hadron beam. -/
theorem mk_mem_tailSupport_electronMethod_leptonBeam_hadronBeam (hg : g.IsSymm) (l : EmissionLine)
    (hEe : 0 < b.leptonEnergy) (hEp : 0 < b.hadronEnergy) (hk' : g kPrime kPrime = 0)
    (hpk' : 0 < g b.hadronBeam kPrime)
    (hy : 0 < (electronMethod g b.leptonBeam b.hadronBeam kPrime).y) (hω : 0 ≤ ω) {c : ℝ}
    (hc : c ≤ 1 - (electronMethod g b.leptonBeam b.hadronBeam kPrime).x) :
    (⟨(electronMethod g b.leptonBeam b.hadronBeam kPrime).x + c,
        (electronMethod g b.leptonBeam b.hadronBeam kPrime).Q2 +
          4 * c * b.leptonEnergy * b.hadronEnergy *
            (electronMethod g b.leptonBeam b.hadronBeam kPrime).y,
        (electronMethod g b.leptonBeam b.hadronBeam kPrime).y⟩ : TrueInvariants) ∈
      tailSupport g l (fun e => electronMethod g e.k e.p e.kPrime) b.leptonBeam b.hadronBeam ω
        (electronMethod g b.leptonBeam b.hadronBeam kPrime) := by
  have hpk : 0 < g b.hadronBeam b.leptonBeam := by
    rw [apply_hadronBeam_leptonBeam]
    positivity
  -- `p·(k - k') = y_e (p·k) = 2 E_e E_p y_e`.
  have hν := electronMethod_y_mul_apply g b.leptonBeam b.hadronBeam kPrime hpk.ne'
  convert mk_mem_tailSupport_electronMethod_of_massless_target hg l
    b.apply_hadronBeam_hadronBeam_eq_zero (by rw [hk', apply_leptonBeam_leptonBeam_eq_zero]) hpk'
    (hν ▸ mul_pos hy hpk) hω hc using 3
  rw [← hν, apply_hadronBeam_leptonBeam]
  ring

end BeamConfiguration

end Kinematics
end DIS
end Scattering
end QFT
end EpsilonEridani
