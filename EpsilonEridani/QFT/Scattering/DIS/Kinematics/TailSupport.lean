/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Domain
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Radiative

/-!
# The support of the radiative tail

An experiment that measures the invariants `r` by a reconstruction method collects every
radiative event whose reconstruction is `r`, and the hard scatterings of those events take place
at true invariants that in general differ from `r`. The observed cross section at `r` is therefore
an integral of the Born cross section over the set of those true invariants, the *tail support*
of the method at `r`. This module defines that set, shows that the hadronic method's support lies
at the measured `(x, Q²)`, and shows that the electron method's support contains the collinear
initial-state tail and reaches the elastic line.

The events admitted are those of `tailEvents g k p ω`: the beams are the fixed momenta `k` and
`p`, the scattered lepton is on the lepton mass shell with positive energy, the photon is real,
`ℓ² = 0`, with `0 ≤ p·ℓ ≤ ω`, and the hadronic final state has positive energy and an invariant
mass at least that of the target, `W² = p_X² ≥ p²`. In the target rest frame `p·ℓ = M E_γ` is the
target mass times the photon energy, so `ω / M` is a bound on the photon energy. With signature
`(+,-,-,-)`, a target of positive mass and a null `ℓ`, `0 ≤ p·ℓ` says that the photon is
future-directed, and `0 < p·k'`, `0 < p·p_X` say the same for the scattered lepton and the hadrons.

## Main definitions

* `tailEvents g k p ω`: the physical radiative events with beams `k`, `p` and the bound
  `p·ℓ ≤ ω`, which bounds the photon energy by `ω / M`.
* `tailSupport g l m k p ω r`: the true invariants, for emission from the line `l`, of the events
  of `tailEvents g k p ω` that the method `m` reconstructs as `r`.

## Main statements

* `tailSupport_hadronicMethod_subset`: the tail support of the hadronic method lies on a single
  point in `(x, Q²)`, since it reconstructs the true `x` and `Q²` of every event, so its tail
  never reaches the elastic line `x = 1` from a measured `x_h ≠ 1`.
* `exists_mem_tailSupport_electronMethod_toReconstructedInvariants_eq`: the electron-method
  reconstruction itself lies in the electron-method tail support, as the true invariants of the
  event without a photon.
* `mk_mem_tailSupport_electronMethod_initialState`: for massless leptons the electron-method tail
  support for initial-state emission contains the collinear tail, the true invariants
  `Q² = z Q²_e`, `x = z Q²_e / (2 p·(z k - k'))`, `y = p·(z k - k') / p·(z k)` after the beam
  lepton radiates the fraction `1 - z` of its momentum along itself, for every `z` above the
  elastic threshold within the photon energy bound.
* `exists_mem_tailSupport_electronMethod_mem_elasticLine`: for massless leptons the electron-method
  tail support at measured `(x_e, Q²_e, y_e)` with `0 < y_e < 1`, `x_e ≤ 1` and `Q²_e > 0` meets
  the elastic line whenever the bound `ω` on `p·ℓ` is at least `(1 - z) p·k` with
  `1 - z = y_e (1 - x_e) / (1 - x_e y_e)`, the fraction of the beam-lepton energy that an
  initial-state photon collinear with the beam lepton must carry to make the hard scattering
  elastic. Without a bound on the photon energy the elastic line is therefore reached at every
  such measured point: the electron-method tail there includes elastic scattering accompanied by
  a hard photon.

## References

* L. W. Mo and Y. S. Tsai, *Radiative corrections to elastic and inelastic ep and μp scattering*,
  Rev. Mod. Phys. **41** (1969) 205, for the radiative tail and its elastic part.
* A. Kwiatkowski, H. Spiesberger and H.-J. Möhring, *HERACLES: an event generator for ep
  interactions at HERA energies including radiative processes*, Comput. Phys. Commun. **69**
  (1992) 155, for the kinematics of the hard scattering after initial-state emission.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Kinematics

variable {V : Type} [AddCommGroup V] [Module ℝ V]

open RadiativeEvent

/-! ### The events of a radiative tail -/

/-- The physical radiative events with incoming lepton `k`, target `p` and the bound `ω` on
`p·ℓ`, the target mass times the photon energy in the target rest frame: the scattered lepton
is on the lepton mass shell, `k'² = k²`, with `0 < p·k'`; the photon is real, `ℓ² = 0`, with
`0 ≤ p·ℓ ≤ ω`; and the hadronic final state has `0 < p·p_X` and an invariant mass at least that
of the target, `p² ≤ p_X²`. -/
def tailEvents (g : Bilin V) (k p : V) (ω : ℝ) : Set (RadiativeEvent V) :=
  {e | e.k = k ∧ e.p = p ∧ g e.kPrime e.kPrime = g k k ∧ 0 < g p e.kPrime ∧
    g e.photon e.photon = 0 ∧ 0 ≤ g p e.photon ∧ g p e.photon ≤ ω ∧
    0 < g p e.pX ∧ g p p ≤ g e.pX e.pX}

@[simp] theorem mem_tailEvents_iff {g : Bilin V} {k p : V} {ω : ℝ} {e : RadiativeEvent V} :
    e ∈ tailEvents g k p ω ↔ e.k = k ∧ e.p = p ∧ g e.kPrime e.kPrime = g k k ∧
      0 < g p e.kPrime ∧ g e.photon e.photon = 0 ∧ 0 ≤ g p e.photon ∧ g p e.photon ≤ ω ∧
      0 < g p e.pX ∧ g p p ≤ g e.pX e.pX :=
  (Iff.rfl)

/-- Raising the photon energy bound admits more events. -/
theorem tailEvents_mono (g : Bilin V) (k p : V) : Monotone (tailEvents g k p) := by
  intro ω ω' hω e he
  rw [mem_tailEvents_iff] at he ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := he
  exact ⟨h1, h2, h3, h4, h5, h6, h7.trans hω, h8, h9⟩

/-! ### The tail support -/

/-- The tail support of a reconstruction method `m` at the reconstructed invariants `r`: the true
invariants, for a photon radiated by the line `l`, of the events of `tailEvents g k p ω` that `m`
reconstructs as `r`. These are the true invariants at which the Born cross section enters the
observed cross section at `r`. -/
def tailSupport (g : Bilin V) (l : EmissionLine) (m : RadiativeEvent V → ReconstructedInvariants)
    (k p : V) (ω : ℝ) (r : ReconstructedInvariants) : Set TrueInvariants :=
  (fun e => e.trueInvariants g l) '' {e | e ∈ tailEvents g k p ω ∧ m e = r}

@[simp] theorem mem_tailSupport_iff {g : Bilin V} {l : EmissionLine}
    {m : RadiativeEvent V → ReconstructedInvariants} {k p : V} {ω : ℝ}
    {r : ReconstructedInvariants} {t : TrueInvariants} :
    t ∈ tailSupport g l m k p ω r ↔
      ∃ e ∈ tailEvents g k p ω, m e = r ∧ e.trueInvariants g l = t := by
  simp only [tailSupport, Set.mem_image, Set.mem_ofPred_eq, and_assoc]

/-- Raising the photon energy bound enlarges the tail support. -/
theorem tailSupport_mono (g : Bilin V) (l : EmissionLine)
    (m : RadiativeEvent V → ReconstructedInvariants) (k p : V) (r : ReconstructedInvariants) :
    Monotone fun ω => tailSupport g l m k p ω r := by
  intro ω ω' hω t ht
  rw [mem_tailSupport_iff] at ht ⊢
  obtain ⟨e, he, hm, rfl⟩ := ht
  exact ⟨e, tailEvents_mono g k p hω he, hm, rfl⟩

/-! ### The hadronic method -/

/-- The tail support of the hadronic method lies on the single point `(x_h, Q²_h)` in `(x, Q²)`,
whichever line radiates: the hadronic method reconstructs the true `x` and `Q²` of every event
(`RadiativeEvent.shiftXQ2_hadronicMethod_eq_zero`). In particular it does not meet the elastic
line `x = 1` unless `x_h = 1`. -/
theorem tailSupport_hadronicMethod_subset (g : Bilin V) (l : EmissionLine) (k p : V) (ω : ℝ)
    (r : ReconstructedInvariants) :
    tailSupport g l (fun e => hadronicMethod g e.k e.p e.pX) k p ω r ⊆
      {t | t.x = r.x ∧ t.Q2 = r.Q2} := by
  intro t ht
  obtain ⟨e, -, rfl, rfl⟩ := mem_tailSupport_iff.1 ht
  exact ⟨(e.hadronicMethod_x_eq_trueInvariants_x g l).symm,
    (e.hadronicMethod_Q2_eq_trueInvariants_Q2 g l).symm⟩

/-! ### The electron method -/

section Electron

variable {g : Bilin V} {k p kPrime : V} {ω : ℝ}

/-- The electron-method reconstruction `r` of the measured momenta `k`, `p`, `k'` lies in the
electron-method tail support at `r`, whichever line radiates, as the true invariants of the event
without a photon, for a symmetric `g`, a scattered lepton on the lepton mass shell with
`0 < p·k'`, a target with `0 ≤ p²`, `0 < p·(k - k')`, `x_e ≤ 1` and a bound `0 ≤ ω`. -/
theorem exists_mem_tailSupport_electronMethod_toReconstructedInvariants_eq (hg : g.IsSymm)
    (l : EmissionLine) (hk' : g kPrime kPrime = g k k) (hpk' : 0 < g p kPrime) (hp : 0 ≤ g p p)
    (hpq : 0 < g p (k - kPrime)) (hx : (electronMethod g k p kPrime).x ≤ 1) (hω : 0 ≤ ω) :
    ∃ t ∈ tailSupport g l (fun e => electronMethod g e.k e.p e.kPrime) k p ω
        (electronMethod g k p kPrime),
      t.toReconstructedInvariants = electronMethod g k p kPrime := by
  -- The event without a photon, whose hadrons carry `p + q_e`.
  obtain ⟨e, hek, hep, hekp, he, hepX⟩ : ∃ e : RadiativeEvent V, e.k = k ∧ e.p = p ∧
      e.kPrime = kPrime ∧ e.photon = 0 ∧ e.pX = p + (k - kPrime) :=
    ⟨⟨k, p, kPrime, 0, p + (k - kPrime), by abel⟩, rfl, rfl, rfl, rfl, rfl⟩
  have hpX : e.pX - e.p = k - kPrime := by rw [hepX, hep, add_sub_cancel_left]
  -- Its invariant mass exceeds the target mass by `2 p·q_e (1 - x_e) ≥ 0`.
  have hW : g e.pX e.pX = g p p + 2 * g p (k - kPrime) - (electronMethod g k p kPrime).Q2 := by
    rw [e.apply_pX_self g hg l, trueInvariants_Q2_eq_neg_apply_pX_sub_p, hpX, hep,
      electronMethod_Q2]
  have hQ : (electronMethod g k p kPrime).Q2 ≤ 2 * g p (k - kPrime) := by
    rw [electronMethod_x, div_le_one (by positivity)] at hx
    rwa [electronMethod_Q2]
  have hm : electronMethod g e.k e.p e.kPrime = electronMethod g k p kPrime := by
    rw [hek, hep, hekp]
  refine ⟨e.trueInvariants g l, mem_tailSupport_iff.2 ⟨e, ?_, hm, rfl⟩, ?_⟩
  · rw [mem_tailEvents_iff, hekp, he]
    refine ⟨hek, hep, hk', hpk', by simp, by simp, by simpa using hω, ?_, by linarith⟩
    rw [hepX, map_add]
    linarith
  · rw [← hm]
    exact (e.electronMethod_eq_trueInvariants_of_photon_eq_zero g l he).symm

/-- For massless leptons and a symmetric `g`, the electron-method tail support for initial-state
emission at the reconstruction of `k`, `p`, `k'` contains the true invariants of the event in which
the beam lepton radiates the fraction `1 - z` of its momentum as a collinear photon: `Q² = z Q²_e`,
`x = z Q²_e / (2 p·(z k - k'))` and `y = p·(z k - k') / p·(z k)`. This holds for every
`0 < z ≤ 1` with `(1 - z) p·k ≤ ω` at which the hard scattering is above the elastic threshold
`W² ≥ p²`, which is `2 p·k' ≤ z (2 p·k - Q²_e)`, for `0 < p·k'`, `0 ≤ p²` and `Q²_e > 0`. -/
theorem mk_mem_tailSupport_electronMethod_initialState (hg : g.IsSymm) (hk : g k k = 0)
    (hk' : g kPrime kPrime = 0) (hpk' : 0 < g p kPrime) (hp : 0 ≤ g p p)
    (hQ : 0 < (electronMethod g k p kPrime).Q2) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1)
    (hW : 2 * g p kPrime ≤ z * (2 * g p k - (electronMethod g k p kPrime).Q2))
    (hω : (1 - z) * g p k ≤ ω) :
    (⟨z * (electronMethod g k p kPrime).Q2 / (2 * (z * g p k - g p kPrime)),
        z * (electronMethod g k p kPrime).Q2,
        (z * g p k - g p kPrime) / (z * g p k)⟩ : TrueInvariants) ∈
      tailSupport g .initialState (fun e => electronMethod g e.k e.p e.kPrime) k p ω
        (electronMethod g k p kPrime) := by
  -- Write `a = p·k`, `b = p·k'` and `Q = Q²_e`; above the elastic threshold
  -- `0 < z Q ≤ 2 (z a - b)`.
  generalize ha : g p k = a at *
  generalize hb : g p kPrime = b at *
  generalize hQe : (electronMethod g k p kPrime).Q2 = Q at *
  have hzQ : 0 < z * Q := mul_pos hz0 hQ
  have ha0 : 0 < a := by nlinarith
  -- The event in which the beam lepton radiates the fraction `1 - z` of its momentum.
  obtain ⟨e, hek, hep, hekp, hel, hepX⟩ : ∃ e : RadiativeEvent V, e.k = k ∧ e.p = p ∧
      e.kPrime = kPrime ∧ e.photon = (1 - z) • k ∧ e.pX = z • k + p - kPrime :=
    ⟨⟨k, p, kPrime, (1 - z) • k, z • k + p - kPrime, by rw [sub_smul, one_smul]; abel⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  have hcol : e.photon = (1 - z) • e.k := by rw [hel, hek]
  have hm : electronMethod g e.k e.p e.kPrime = electronMethod g k p kPrime := by
    rw [hek, hep, hekp]
  have hpqt : g e.p (e.pX - e.p) = z * a - b := by
    rw [e.apply_pX_sub_p_of_collinear_initialState g hcol, hek, hep, hekp, ha, hb]
  have hQt : (e.trueInvariants g .initialState).Q2 = z * Q := by
    rw [e.trueInvariants_Q2_of_collinear_initialState g hcol, hm, hQe, hek, hekp, hk, hk']
    ring
  -- The hadrons have the invariant mass `W² = p² + 2 p·q - Q²` of the hard scattering.
  have hWt : g e.pX e.pX = g p p + 2 * (z * a - b) - z * Q := by
    rw [e.apply_pX_self g hg .initialState, hQt, hpqt, hep]
  refine mem_tailSupport_iff.2 ⟨e, ?_, hm, ?_⟩
  · rw [mem_tailEvents_iff, hekp, hel]
    refine ⟨hek, hep, by rw [hk', hk], by rwa [hb], by simp [hk], ?_, ?_, ?_, by linarith⟩
    · rw [map_smul, smul_eq_mul, ha]
      nlinarith
    · rwa [map_smul, smul_eq_mul, ha]
    · rw [hepX, map_sub, map_add, map_smul, smul_eq_mul, ha, hb]
      nlinarith
  · ext
    · rw [e.trueInvariants_x_of_collinear_initialState g (by rwa [hek]) (by rwa [hekp]) hcol, hm,
        hQe, hek, hep, hekp, ha, hb]
    · exact hQt
    · rw [e.trueInvariants_y_of_collinear_initialState g hcol, hek, hep, hekp, ha, hb]

/-- For massless leptons and a symmetric `g`, the electron-method tail support for initial-state
emission at the measured invariants `(x_e, Q²_e, y_e)` of `k`, `p`, `k'` meets the elastic line
`x = 1`, `0 < Q² ≤ 2 p·k`, whenever the bound `ω` on `p·ℓ` is at least
`(1 - z) p·k = y_e (1 - x_e) / (1 - x_e y_e) · p·k`. This is the value of `p·ℓ` for the
initial-state photon collinear with the beam lepton that makes the hard scattering elastic: it
carries the fraction `1 - z = y_e (1 - x_e) / (1 - x_e y_e)` of the beam-lepton energy, with
`z = (1 - y_e) / (1 - x_e y_e)`, the endpoint of the collinear tail of
`mk_mem_tailSupport_electronMethod_initialState`. The bound is sufficient and is not asserted to be
the least one. The hypotheses are `0 < p·k'`, `0 ≤ p²`,
`0 < p·(k - k')`, `x_e ≤ 1` and `Q²_e > 0`, which say that `0 < y_e < 1` and that `(x_e, Q²_e)`
lies in the kinematic domain. -/
theorem exists_mem_tailSupport_electronMethod_mem_elasticLine (hg : g.IsSymm)
    (hk : g k k = 0) (hk' : g kPrime kPrime = 0) (hpk' : 0 < g p kPrime) (hp : 0 ≤ g p p)
    (hpq : 0 < g p (k - kPrime)) (hQ : 0 < (electronMethod g k p kPrime).Q2)
    (hx : (electronMethod g k p kPrime).x ≤ 1)
    (hω : (electronMethod g k p kPrime).y * (1 - (electronMethod g k p kPrime).x) /
      (1 - (electronMethod g k p kPrime).x * (electronMethod g k p kPrime).y) * g p k ≤ ω) :
    ∃ t ∈ tailSupport g .initialState (fun e => electronMethod g e.k e.p e.kPrime) k p ω
        (electronMethod g k p kPrime),
      (t.x, t.Q2) ∈ elasticLine (2 * g p k) := by
  -- Write `a = p·k`, `b = p·k'` and `Q = Q²_e`; then `y_e = (a - b) / a` and
  -- `x_e = Q / (2 (a - b))`, with `0 < Q ≤ 2 (a - b)`.
  have hab : 0 < g p k - g p kPrime := by rwa [map_sub] at hpq
  have hxe : (electronMethod g k p kPrime).x =
      (electronMethod g k p kPrime).Q2 / (2 * (g p k - g p kPrime)) := by
    rw [electronMethod_x, electronMethod_Q2, map_sub (g p)]
  have hye : (electronMethod g k p kPrime).y = (g p k - g p kPrime) / g p k := by
    rw [electronMethod_y, map_sub]
  rw [hxe, div_le_one (by linarith)] at hx
  rw [hxe, hye] at hω
  generalize ha : g p k = a at *
  generalize hb : g p kPrime = b at *
  generalize hQe : (electronMethod g k p kPrime).Q2 = Q at *
  have hd : 0 < 2 * a - Q := by linarith
  -- The elastic point of the collinear tail, at the fraction `z` of the beam lepton.
  set z := 2 * b / (2 * a - Q) with hz
  have hzd : z * (2 * a - Q) = 2 * b := div_mul_cancel₀ _ hd.ne'
  have hz0 : 0 < z := div_pos (by linarith) hd
  have hz1 : z ≤ 1 := (div_le_one hd).2 (by linarith)
  have hω' : (1 - z) * a ≤ ω := by
    have ha0 : a ≠ 0 := by linarith
    have hxy : 1 - Q / (2 * (a - b)) * ((a - b) / a) = (2 * a - Q) / (2 * a) := by
      field_simp
    convert hω using 1
    rw [hxy, hz]
    field_simp
    ring
  have hmem := mk_mem_tailSupport_electronMethod_initialState (ω := ω) hg hk hk'
    (by rwa [hb]) hp (by rwa [hQe]) hz0 hz1 (by rw [ha, hb, hQe, hzd]) (by rwa [ha])
  rw [ha, hb, hQe] at hmem
  refine ⟨_, hmem, ?_⟩
  have hzQ : 2 * (z * a - b) = z * Q := by linarith
  rw [mem_elasticLine, hzQ, div_self (mul_pos hz0 hQ).ne']
  refine ⟨rfl, mul_pos hz0 hQ, ?_⟩
  nlinarith

end Electron

end Kinematics
end DIS
end Scattering
end QFT
end EpsilonEridani
