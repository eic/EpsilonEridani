/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Domain
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Radiative
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.HodgeIndexExtensions

/-!
# The support of the radiative tail

An experiment that measures the invariants `r` by a reconstruction method collects every
radiative event whose reconstruction is `r`, and the hard scatterings of those events take place
at true invariants that in general differ from `r`. The observed cross section at `r` is therefore
an integral of the Born cross section over the set of those true invariants, the *tail support*
of the method at `r`. This module defines that set, shows that the hadronic method's support lies
at the measured `(x, Q²)`, and shows that the electron method's support contains the collinear
initial-state tail and reaches the elastic line. It also shows that the supports of the electron,
mixed and Sigma methods shrink to `r` as the bound on the photon energy goes to zero, with explicit
bounds on their widths that are linear in the bound for small bounds.

The width bounds need the signature of the Minkowski product, which a general bilinear form `g`
does not have. They take it as the hypothesis that `g` is negative semidefinite on the vectors
orthogonal to the target, `g v p = 0 → g v v ≤ 0`, for a target with `0 < p²`, as in
`TauCeti.LinearAlgebra.BilinearForm.HodgeIndex`. For the Minkowski product of signature
`(+,-,-,-)` and a timelike `p` this is
`Lorentz.Vector.minkowskiProduct_self_nonpos_of_causal_of_orthogonal`. It bounds the product of
the photon with a lepton of momentum `k` by `2 (p·k)(p·ℓ) / p²`
(`LinearMap.BilinForm.apply_mul_apply_le_two_mul_apply_mul_apply`), twice the product of their
energies in the target rest frame.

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
* `abs_Q2_sub_le_of_mem_tailSupport_of_Q2_eq_electronMethod_Q2`: every point of the tail support
  at `r` of a method that takes `Q²` from the scattered lepton has `|Q² - Q²_r| ≤ 4 (p·k) ω / p²`,
  whichever line radiates.
* `abs_y_sub_le_of_mem_tailSupport_of_y_eq_hadronicMethod_y`: every point of the tail support at
  `r` of a method that takes `y` from the hadrons, such as the hadronic and mixed methods, has
  `|y - y_r| ≤ ω / (p·k)`, whichever line radiates.
* `eventually_forall_mem_tailSupport_abs_sub_lt_of_tendsto`: the tail support of any method
  shrinks into every neighbourhood of `r` as `ω → 0` once its points obey bounds on `|x - x_r|`,
  `|Q² - Q²_r|` and `|y - y_r|` that tend to `0`.
* `abs_Q2_sub_le_of_mem_tailSupport_electronMethod`,
  `abs_x_sub_le_of_mem_tailSupport_electronMethod`,
  `abs_y_sub_le_of_mem_tailSupport_electronMethod`: every point of the electron-method tail
  support at `r` has `|Q² - Q²_r| ≤ 4 (p·k) ω / p²`, for `ω < y_r (p·k)` it has
  `|x - x_r| ≤ (2 (p·k) / p² + |x_r|) ω / (y_r (p·k) - ω)`, and for `ω < p·k` it has
  `|y - y_r| ≤ ω / (p·k - ω)`, whichever line radiates.
* `eventually_forall_mem_tailSupport_electronMethod_abs_sub_lt`: the electron-method tail support
  at `r` lies within any `ε` of `r` once the bound `ω` is small enough, so the support shrinks
  into every neighbourhood of `r` as `ω → 0`.
* `toReconstructedInvariants_eq_of_mem_tailSupport_electronMethod_zero`: at `ω = 0` the
  electron-method tail support at `r` contains no point other than `r`.
* `abs_x_sub_le_of_mem_tailSupport_mixedMethod`, `abs_y_sub_le_of_mem_tailSupport_mixedMethod`:
  the mixed method takes `Q²` from the scattered lepton and `y` from the hadrons, so every point of
  its tail support at `r` obeys the same bound on `|Q² - Q²_r|` as the electron method, has
  `|y - y_r| ≤ ω / (p·k)`, and for `0 < y_r` has `|x - x_r| ≤ 2 ω / (p² y_r)`.
* `abs_x_sub_le_of_mem_tailSupport_sigmaMethod`, `abs_y_sub_le_of_mem_tailSupport_sigmaMethod`:
  every point of the Sigma-method tail support at `r` obeys the same bound on `|Q² - Q²_r|`, has
  `|y - y_r| ≤ ω / (p·k)`, and for `0 < y_r` and `ω < p·k` has
  `|x - x_r| ≤ (2 (p·k) / (p² y_r) + |x_r|) ω / (p·k - ω)`.
* `eventually_forall_mem_tailSupport_mixedMethod_abs_sub_lt`,
  `eventually_forall_mem_tailSupport_sigmaMethod_abs_sub_lt`: the mixed-method and Sigma-method
  tail supports at `r` shrink into every neighbourhood of `r` as `ω → 0`, and at `ω = 0` they
  contain no point other than `r`
  (`toReconstructedInvariants_eq_of_mem_tailSupport_mixedMethod_zero`,
  `toReconstructedInvariants_eq_of_mem_tailSupport_sigmaMethod_zero`).

## References

* L. W. Mo and Y. S. Tsai, *Radiative corrections to elastic and inelastic ep and μp scattering*,
  Rev. Mod. Phys. **41** (1969) 205, for the radiative tail and its elastic part.
* A. Kwiatkowski, H. Spiesberger and H.-J. Möhring, *HERACLES: an event generator for ep
  interactions at HERA energies including radiative processes*, Comput. Phys. Commun. **69**
  (1992) 155, for the kinematics of the hard scattering after initial-state emission.
* S. Bentvelsen, J. Engelen and P. Kooijman, *Reconstruction of (x, Q²) and extraction of
  structure functions in neutral current scattering at HERA*, Proceedings of the Workshop
  Physics at HERA, vol. 1 (1992) 23, for the mixed method.
* U. Bassler and G. Bernardi, *On the kinematic reconstruction of deep inelastic scattering at
  HERA: the Σ method*, Nucl. Instrum. Meth. A **361** (1995) 197, arXiv:hep-ex/9412004, for the
  Sigma method and its insensitivity to initial-state radiation.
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

/-- For a symmetric form, a specified event lies in the tail when the scattered lepton is on
the common mass shell with `0 < p·k'`, the null photon satisfies the contraction bound,
the hadronic target contraction is positive, and the true virtuality satisfies the hadronic
threshold for the chosen emission line. -/
theorem mem_tailEvents_of_Q2_le_two_mul_pq {g : Bilin V} (hg : g.IsSymm)
    (l : EmissionLine) {e : RadiativeEvent V} {ω : ℝ}
    (hk' : g e.kPrime e.kPrime = g e.k e.k) (hpk' : 0 < g e.p e.kPrime)
    (hll : g e.photon e.photon = 0) (hu : g e.p e.photon ∈ Set.Icc 0 ω)
    (henergy_pos : 0 < g e.p e.p + g e.p (e.pX - e.p))
    (hW : (e.trueInvariants g l).Q2 ≤ 2 * g e.p (e.pX - e.p)) :
    e ∈ tailEvents g e.k e.p ω := by
  refine mem_tailEvents_iff.2 ⟨rfl, rfl, hk', hpk', hll, hu.1, hu.2, ?_, ?_⟩
  · rw [map_sub] at henergy_pos
    linarith
  · have hthreshold := (e.hardKinematics l).M2_le_W2_iff_Q2_le_two_mul_pq g hg
    rw [DisKinematics.M2_def, e.hardKinematics_W2, ← trueInvariants_Q2, hardKinematics_p,
      hardKinematics_q, trueMomentumTransfer_def] at hthreshold
    exact hthreshold.2 hW

/-- For a symmetric form and a scattered lepton on the common lepton mass shell with positive
target contraction, a null photon with `0 ≤ p·ℓ ≤ ω` yields a tail event if the hadronic
target contraction is positive and the hadronic invariant mass squared is at least `p²`.
The event has the given scattered lepton and photon, with the displayed true invariants. -/
theorem exists_mem_tailEvents_of_photon {g : Bilin V} (hg : g.IsSymm) (l : EmissionLine)
    {k p kPrime photon : V} {ω : ℝ} (hk' : g kPrime kPrime = g k k) (hpk' : 0 < g p kPrime)
    (hll : g photon photon = 0) (hu : g p photon ∈ Set.Icc 0 ω)
    (henergy_pos : 0 < g p p + (g p (k - kPrime) - g p photon))
    (hW : (electronMethod g k p kPrime).Q2 + 2 * g (k - kPrime) photon ≤
      2 * (g p (k - kPrime) - g p photon)) :
    let ν := g p (k - kPrime) - g p photon
    let Q2 := (electronMethod g k p kPrime).Q2 + 2 * g (k - kPrime) photon
    ∃ e ∈ tailEvents g k p ω, e.kPrime = kPrime ∧ e.photon = photon ∧
      e.trueInvariants g l = ⟨Q2 / (2 * ν), Q2,
        ν / (g p k - if l = .initialState then g p photon else 0)⟩ := by
  let e := RadiativeEvent.ofPhoton k p kPrime photon
  have hlle : g e.photon e.photon = 0 := by simpa only [e, ofPhoton_photon] using hll
  have hQ2 : (e.trueInvariants g l).Q2 =
      (electronMethod g k p kPrime).Q2 + 2 * g (k - kPrime) photon := by
    simpa only [e, ofPhoton_k, ofPhoton_p, ofPhoton_kPrime, ofPhoton_photon] using
      e.trueInvariants_Q2_eq_electronMethod_Q2_add hg l hlle
  have htransfer : g e.p (e.pX - e.p) = g p (k - kPrime) - g p photon := by
    rw [e.pX_sub_p_eq_k_sub_kPrime_sub_photon, map_sub (g e.p)]
    simp only [e, ofPhoton_p, ofPhoton_k, ofPhoton_kPrime, ofPhoton_photon]
  have he : e ∈ tailEvents g e.k e.p ω := by
    refine mem_tailEvents_of_Q2_le_two_mul_pq hg l ?_ ?_ hlle ?_ ?_ ?_
    · simpa only [e, ofPhoton_kPrime, ofPhoton_k] using hk'
    · simpa only [e, ofPhoton_p, ofPhoton_kPrime] using hpk'
    · simpa only [e, ofPhoton_p, ofPhoton_photon] using hu
    · rw [htransfer]
      simpa only [e, ofPhoton_p] using henergy_pos
    · rwa [hQ2, htransfer]
  refine ⟨e, by simpa only [e, ofPhoton_k, ofPhoton_p] using he,
    by simp only [e, ofPhoton_kPrime], by simp only [e, ofPhoton_photon], ?_⟩
  ext
  · rw [trueInvariants_x_eq_Q2_div_two_mul_apply_pX_sub_p, htransfer, hQ2]
  · exact hQ2
  · simpa only [e, ofPhoton_k, ofPhoton_p, ofPhoton_kPrime, ofPhoton_photon] using
      e.trueInvariants_y_eq_apply_k_sub_kPrime_sub_div g l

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
  have hQ : (electronMethod g k p kPrime).Q2 ≤ 2 * g p (k - kPrime) := by
    rw [electronMethod_x, div_le_one (by positivity)] at hx
    rwa [electronMethod_Q2]
  obtain ⟨e, he, hekp, hphoton, -⟩ :=
    exists_mem_tailEvents_of_photon hg l (photon := 0) hk' hpk' (by simp)
      (by simpa using hω) (by simpa using add_pos_of_nonneg_of_pos hp hpq)
      (by simpa using hQ)
  obtain ⟨hek, hep, -⟩ := mem_tailEvents_iff.1 he
  have hm : electronMethod g e.k e.p e.kPrime = electronMethod g k p kPrime := by
    rw [hek, hep, hekp]
  exact ⟨e.trueInvariants g l, mem_tailSupport_iff.2 ⟨e, he, hm, rfl⟩,
    (e.electronMethod_eq_trueInvariants_of_photon_eq_zero g l hphoton).symm.trans hm⟩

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
  have hzQ := mul_pos hz0 hQ
  have hthreshold : z * (electronMethod g k p kPrime).Q2 ≤ 2 * (z * g p k - g p kPrime) := by
    linarith
  have hpk : 0 < g p k := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hz0.le h]
  let e := RadiativeEvent.ofPhoton k p kPrime ((1 - z) • k)
  have hcol : e.photon = (1 - z) • e.k := by simp only [e, ofPhoton_photon, ofPhoton_k]
  have hke : g e.k e.k = 0 := by simpa only [e, ofPhoton_k] using hk
  have hk'e : g e.kPrime e.kPrime = 0 := by simpa only [e, ofPhoton_kPrime] using hk'
  have htransfer : g e.p (e.pX - e.p) = z * g p k - g p kPrime := by
    simpa only [e, ofPhoton_p, ofPhoton_k, ofPhoton_kPrime] using
      e.apply_pX_sub_p_of_collinear_initialState g hcol
  have hQ2 : (e.trueInvariants g .initialState).Q2 = z * (electronMethod g k p kPrime).Q2 := by
    rw [e.trueInvariants_Q2_of_collinear_initialState g hcol, hke, hk'e]
    simp only [e, ofPhoton_k, ofPhoton_p, ofPhoton_kPrime, mul_zero, sub_zero, add_zero]
  have he : e ∈ tailEvents g e.k e.p ω := by
    refine mem_tailEvents_of_Q2_le_two_mul_pq hg .initialState (hk'e.trans hke.symm) ?_ ?_ ?_ ?_ ?_
    · simpa only [e, ofPhoton_p, ofPhoton_kPrime] using hpk'
    · rw [hcol]
      simp [hke]
    · rw [hcol, map_smul, smul_eq_mul]
      have hu : (1 - z) * g p k ∈ Set.Icc 0 ω :=
        ⟨mul_nonneg (sub_nonneg.mpr hz1) hpk.le, hω⟩
      simpa only [e, ofPhoton_p, ofPhoton_k] using hu
    · rw [htransfer]
      simp only [e, ofPhoton_p]
      linarith
    · rwa [hQ2, htransfer]
  refine mem_tailSupport_iff.2 ⟨e, ?_, ?_, ?_⟩
  · simpa only [e, ofPhoton_k, ofPhoton_p] using he
  · simp only [e, ofPhoton_k, ofPhoton_p, ofPhoton_kPrime]
  · ext
    · simpa only [e, ofPhoton_k, ofPhoton_p, ofPhoton_kPrime] using
        e.trueInvariants_x_of_collinear_initialState g hke hk'e hcol
    · exact hQ2
    · simpa only [e, ofPhoton_k, ofPhoton_p, ofPhoton_kPrime] using
        e.trueInvariants_y_of_collinear_initialState g hcol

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
    rw [electronMethod_x_eq_Q2_div_two_mul_apply, map_sub (g p)]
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

/-! ### The tail support shrinks to the reconstruction point -/

section Width

variable {g : Bilin V} {k p : V} {ω : ℝ}

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²`, every event of `tailEvents g k p ω` transfers a non-negative energy `p·q ≥ 0` to the
hadrons, `q = p_X - p`: by the reverse Cauchy–Schwarz inequality, `p_X² ≥ p²` and `0 < p·p_X` give
`p·p_X ≥ p²`. -/
theorem apply_pX_sub_p_nonneg_of_mem_tailEvents (hg : g.IsSymm) (hp : 0 < g p p)
    (hneg : ∀ v, g v p = 0 → g v v ≤ 0) {e : RadiativeEvent V} (he : e ∈ tailEvents g k p ω) :
    0 ≤ g p (e.pX - e.p) := by
  obtain ⟨-, rfl, -, -, -, -, -, hpX, hW⟩ := mem_tailEvents_iff.1 he
  have h := LinearMap.BilinForm.apply_mul_apply_le_sq hg hp.le hneg e.pX
  have h2 : g e.p e.p * g e.p e.p ≤ g e.p e.pX ^ 2 := (mul_le_mul_of_nonneg_left hW hp.le).trans h
  rw [map_sub, sub_nonneg]
  nlinarith

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²`, the photon of every event of `tailEvents g k p ω` has `p·ℓ ≤ p·k - p·k'`: the
difference `p·k - p·k' = p·q + p·ℓ` is the energy transfer to the hadrons plus the photon energy,
and the former is non-negative. -/
theorem apply_photon_le_apply_k_sub_apply_kPrime_of_mem_tailEvents (hg : g.IsSymm)
    (hp : 0 < g p p) (hneg : ∀ v, g v p = 0 → g v v ≤ 0) {e : RadiativeEvent V}
    (he : e ∈ tailEvents g k p ω) :
    g p e.photon ≤ g p k - g p e.kPrime := by
  have hν := apply_pX_sub_p_nonneg_of_mem_tailEvents hg hp hneg he
  obtain ⟨rfl, rfl, -⟩ := mem_tailEvents_iff.1 he
  linarith [e.apply_k_eq_apply_pX_sub_p_add_apply_kPrime_add_apply_photon g e.p]

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²`, every event of `tailEvents g k p ω` has `p·k' ≤ p·k`: the difference
`p·k - p·k' = p·q + p·ℓ` is the energy transfer to the hadrons plus the photon energy, both
non-negative. -/
theorem apply_kPrime_le_apply_k_of_mem_tailEvents (hg : g.IsSymm) (hp : 0 < g p p)
    (hneg : ∀ v, g v p = 0 → g v v ≤ 0) {e : RadiativeEvent V} (he : e ∈ tailEvents g k p ω) :
    g p e.kPrime ≤ g p k := by
  have hν := apply_photon_le_apply_k_sub_apply_kPrime_of_mem_tailEvents hg hp hneg he
  obtain ⟨-, rfl, -, -, -, hpl, -, -, -⟩ := mem_tailEvents_iff.1 he
  linarith

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²`, the beam lepton of every event of `tailEvents g k p ω` has `0 < p·k`, since
`0 < p·k' ≤ p·k`. In particular `tailEvents g k p ω` is empty when `p·k ≤ 0`. -/
theorem apply_k_pos_of_mem_tailEvents (hg : g.IsSymm) (hp : 0 < g p p)
    (hneg : ∀ v, g v p = 0 → g v v ≤ 0) {e : RadiativeEvent V} (he : e ∈ tailEvents g k p ω) :
    0 < g p k := by
  have h := apply_kPrime_le_apply_k_of_mem_tailEvents hg hp hneg he
  obtain ⟨-, -, -, hpk', -⟩ := mem_tailEvents_iff.1 he
  exact hpk'.trans_le h

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²`, the photon of every event of `tailEvents g k p ω` has a product with every `a` with
`0 ≤ a²` and `0 ≤ p·a ≤ p·k` in `[0, 2 (p·k) ω / p²]`. For the Minkowski product and a
future-directed causal `a` this bounds `a·ℓ` by twice the product of the energies of the beam lepton
and the largest admitted photon in the target rest frame. -/
theorem apply_photon_mem_Icc_of_mem_tailEvents (hg : g.IsSymm) (hp : 0 < g p p)
    (hneg : ∀ v, g v p = 0 → g v v ≤ 0) {e : RadiativeEvent V} (he : e ∈ tailEvents g k p ω)
    {a : V} (ha : 0 ≤ g a a) (hpa : 0 ≤ g p a) (hpak : g p a ≤ g p k) :
    g a e.photon ∈ Set.Icc 0 (2 * g p k * ω / g p p) := by
  obtain ⟨-, rfl, -, -, hl, hpl, hlω, -, -⟩ := mem_tailEvents_iff.1 he
  have hap : 0 ≤ g a e.p := by rwa [hg.eq]
  have hlp : 0 ≤ g e.photon e.p := by rwa [hg.eq]
  refine ⟨LinearMap.BilinForm.apply_nonneg_of_apply_self_nonneg hg hp hneg ha hl.ge hap hlp, ?_⟩
  have h := LinearMap.BilinForm.apply_mul_apply_le_two_mul_apply_mul_apply hg hp hneg ha hl.ge
    hap hlp
  rw [hg.eq a e.p, hg.eq e.photon e.p] at h
  rw [le_div_iff₀ hp, mul_comm]
  nlinarith [mul_le_mul hpak hlω hpl (hpa.trans hpak)]

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²` and a beam lepton with `0 ≤ k²`, the true virtuality of an event of
`tailEvents g k p ω` differs from its electron-method virtuality by at most `4 (p·k) ω / p²`,
whichever line radiates. In the target rest frame, of target mass `M`, the bound is `4 E E_γ` for
the beam energy `E = p·k / M` and the largest admitted photon energy `E_γ = ω / M`. -/
theorem abs_trueInvariants_Q2_sub_electronMethod_Q2_le (hg : g.IsSymm) (hp : 0 < g p p)
    (hneg : ∀ v, g v p = 0 → g v v ≤ 0) (hk : 0 ≤ g k k) (l : EmissionLine)
    {e : RadiativeEvent V} (he : e ∈ tailEvents g k p ω) :
    |(e.trueInvariants g l).Q2 - (electronMethod g k p e.kPrime).Q2| ≤ 4 * g p k * ω / g p p := by
  have hkk' := apply_kPrime_le_apply_k_of_mem_tailEvents hg hp hneg he
  have hpk := apply_k_pos_of_mem_tailEvents hg hp hneg he
  -- Both products with the photon lie in `[0, 2 (p·k) ω / p²]`.
  obtain ⟨h1, h2⟩ := apply_photon_mem_Icc_of_mem_tailEvents hg hp hneg he hk hpk.le le_rfl
  obtain ⟨rfl, rfl, hk', hpk', hl, -, -, -, -⟩ := mem_tailEvents_iff.1 he
  obtain ⟨h3, h4⟩ := apply_photon_mem_Icc_of_mem_tailEvents hg hp hneg he (hk'.symm ▸ hk)
    hpk'.le hkk'
  rw [e.trueInvariants_Q2_eq_electronMethod_Q2_add hg l hl, add_sub_cancel_left, map_sub,
    LinearMap.sub_apply]
  rw [abs_le, show 4 * g e.p e.k * ω / g e.p e.p = 2 * (2 * g e.p e.k * ω / g e.p e.p) by ring]
  constructor <;> linarith

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²`, the true virtuality of every event of `tailEvents g k p 0` equals its electron-method
virtuality, whichever line radiates: a photon with `p·ℓ = 0` and `ℓ² = 0` lies in the radical of
`g`. -/
theorem trueInvariants_Q2_eq_electronMethod_Q2_of_mem_tailEvents_zero (hg : g.IsSymm)
    (hp : 0 < g p p) (hneg : ∀ v, g v p = 0 → g v v ≤ 0) (l : EmissionLine)
    {e : RadiativeEvent V} (he : e ∈ tailEvents g k p 0) :
    (e.trueInvariants g l).Q2 = (electronMethod g k p e.kPrime).Q2 := by
  obtain ⟨rfl, rfl, -, -, hl, hpl, hl0, -, -⟩ := mem_tailEvents_iff.1 he
  have hrad : ∀ m, g e.photon m = 0 := LinearMap.BilinForm.apply_eq_zero_of_apply_self_eq_zero hg
    hp.ne' hneg ((hg.eq _ _).trans (le_antisymm hl0 hpl)) hl
  rw [e.trueInvariants_Q2_eq_electronMethod_Q2_add hg l hl, hg.eq (e.k - e.kPrime), hrad,
    mul_zero, add_zero]

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²`, the Sigma-method and hadronic inelasticities of every event of `tailEvents g k p ω`
differ by at most `ω / (p·k)`: both divide the energy transfer `p·q` to the hadrons, the first by
`p·q + p·k' = p·k - p·ℓ` and the second by `p·k`. -/
theorem abs_sigmaMethod_y_sub_hadronicMethod_y_le_of_mem_tailEvents (hg : g.IsSymm)
    (hp : 0 < g p p) (hneg : ∀ v, g v p = 0 → g v v ≤ 0) {e : RadiativeEvent V}
    (he : e ∈ tailEvents g k p ω) :
    |(sigmaMethod g e.k e.p e.kPrime e.pX).y - (hadronicMethod g e.k e.p e.pX).y| ≤
      ω / g p k := by
  have hν := apply_pX_sub_p_nonneg_of_mem_tailEvents hg hp hneg he
  obtain ⟨rfl, rfl, -, hpk', -, hpl, hlω, -, -⟩ := mem_tailEvents_iff.1 he
  rw [sigmaMethod_y, hadronicMethod_y,
    e.apply_k_eq_apply_pX_sub_p_add_apply_kPrime_add_apply_photon g e.p]
  -- Write `ν = p·q`, `b = p·k'` and `u = p·ℓ`, so that `p·k = ν + b + u`.
  generalize g e.p (e.pX - e.p) = ν at *
  generalize g e.p e.kPrime = b at *
  generalize g e.p e.photon = u at *
  have hd : 0 < ν + b := by linarith
  have ha : 0 < ν + b + u := by linarith
  rw [show ν / (ν + b) - ν / (ν + b + u) = ν * u / ((ν + b + u) * (ν + b)) by
    field_simp; ring, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) ha]
  have h1 : ν * u ≤ (ν + b) * ω := by nlinarith
  nlinarith

/-- If for all small enough `ω` every point of the tail support at `r` of a method `m` obeys
`|x - x_r| ≤ fx ω`, `|Q² - Q²_r| ≤ fQ ω` and `|y - y_r| ≤ fy ω`, with bounds that tend to `0` as
`ω → 0`, then for every `ε > 0` and all small enough `ω` every point of that support lies within
`ε` of `r` in each of `x`, `Q²` and `y`. -/
theorem eventually_forall_mem_tailSupport_abs_sub_lt_of_tendsto {l : EmissionLine}
    {m : RadiativeEvent V → ReconstructedInvariants} {r : ReconstructedInvariants}
    {fx fQ fy : ℝ → ℝ} (hfx : Tendsto fx (𝓝 0) (𝓝 0)) (hfQ : Tendsto fQ (𝓝 0) (𝓝 0))
    (hfy : Tendsto fy (𝓝 0) (𝓝 0))
    (hS : ∀ᶠ ω in 𝓝 0, ∀ t ∈ tailSupport g l m k p ω r,
      |t.x - r.x| ≤ fx ω ∧ |t.Q2 - r.Q2| ≤ fQ ω ∧ |t.y - r.y| ≤ fy ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ω in 𝓝 0, ∀ t ∈ tailSupport g l m k p ω r,
      |t.x - r.x| < ε ∧ |t.Q2 - r.Q2| < ε ∧ |t.y - r.y| < ε := by
  filter_upwards [hS, hfx.eventually_lt_const hε, hfQ.eventually_lt_const hε,
    hfy.eventually_lt_const hε] with ω h h1 h2 h3 t ht
  obtain ⟨hx, hQ, hy⟩ := h t ht
  exact ⟨hx.trans_lt h1, hQ.trans_lt h2, hy.trans_lt h3⟩

section Support

variable (hg : g.IsSymm) (hp : 0 < g p p) (hneg : ∀ v, g v p = 0 → g v v ≤ 0)
  {l : EmissionLine} {r : ReconstructedInvariants} {t : TrueInvariants}
include hg hp hneg

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²` and a beam lepton with `0 ≤ k²`, every point `t` of the tail support at `r` of a method
`m` that takes its virtuality from the scattered lepton, as the electron, mixed and Sigma methods
do, has `|Q² - Q²_r| ≤ 4 (p·k) ω / p²`, whichever line radiates. -/
theorem abs_Q2_sub_le_of_mem_tailSupport_of_Q2_eq_electronMethod_Q2
    {m : RadiativeEvent V → ReconstructedInvariants}
    (hm : ∀ e, (m e).Q2 = (electronMethod g e.k e.p e.kPrime).Q2) (hk : 0 ≤ g k k)
    (ht : t ∈ tailSupport g l m k p ω r) :
    |t.Q2 - r.Q2| ≤ 4 * g p k * ω / g p p := by
  obtain ⟨e, he, rfl, rfl⟩ := mem_tailSupport_iff.1 ht
  have h := abs_trueInvariants_Q2_sub_electronMethod_Q2_le hg hp hneg hk l he
  obtain ⟨rfl, rfl, -⟩ := mem_tailEvents_iff.1 he
  rwa [hm]

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²` and a beam lepton with `0 ≤ k²`, every point `t` of the electron-method tail support at
`r` has `|Q² - Q²_r| ≤ 4 (p·k) ω / p²`, whichever line radiates. -/
theorem abs_Q2_sub_le_of_mem_tailSupport_electronMethod (hk : 0 ≤ g k k)
    (ht : t ∈ tailSupport g l (fun e => electronMethod g e.k e.p e.kPrime) k p ω r) :
    |t.Q2 - r.Q2| ≤ 4 * g p k * ω / g p p :=
  abs_Q2_sub_le_of_mem_tailSupport_of_Q2_eq_electronMethod_Q2 hg hp hneg (fun _ => rfl) hk ht

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²` and a bound `ω < p·k`, every point `t` of the electron-method tail support at `r` has
`|y - y_r| ≤ ω / (p·k - ω)`, whichever line radiates. -/
theorem abs_y_sub_le_of_mem_tailSupport_electronMethod (hω : ω < g p k)
    (ht : t ∈ tailSupport g l (fun e => electronMethod g e.k e.p e.kPrime) k p ω r) :
    |t.y - r.y| ≤ ω / (g p k - ω) := by
  obtain ⟨e, he, rfl, rfl⟩ := mem_tailSupport_iff.1 ht
  have hν := apply_photon_le_apply_k_sub_apply_kPrime_of_mem_tailEvents hg hp hneg he
  obtain ⟨rfl, rfl, -, hpk', -, hpl, hlω, -, -⟩ := mem_tailEvents_iff.1 he
  rw [e.trueInvariants_y_eq_apply_k_sub_kPrime_sub_div g l, electronMethod_y]
  -- Write `a = p·k`, `b = p·k'` and `u = p·ℓ`, with `0 ≤ u ≤ ω < a` and `u ≤ a - b < a`.
  cases l <;> simp only [eq_self, reduceCtorEq, ite_true, ite_false, sub_zero, map_sub] <;>
    generalize g e.p e.k = a at * <;> generalize g e.p e.kPrime = b at * <;>
    generalize g e.p e.photon = u at * <;> have ha : 0 < a - ω := by linarith
  · -- After initial-state emission, `y - y_r = -u b / (a (a - u))`.
    have hd : 0 < a - u := by linarith
    have ha0 : 0 < a := by linarith
    rw [show (a - b - u) / (a - u) - (a - b) / a = -(u * b / (a * (a - u))) by
      field_simp; ring, abs_neg,
      abs_of_nonneg (div_nonneg (mul_nonneg hpl hpk'.le) (mul_pos ha0 hd).le),
      div_le_div_iff₀ (mul_pos ha0 hd) ha]
    have h1 : u * (a - ω) ≤ ω * a := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right (show b ≤ a - u by linarith) (mul_nonneg hpl ha.le),
      mul_le_mul_of_nonneg_right h1 hd.le]
  · -- After final-state emission, `y - y_r = -u / a`.
    have ha0 : 0 < a := by linarith
    rw [← sub_div, show a - b - u - (a - b) = -u by ring, neg_div, abs_neg,
      abs_of_nonneg (div_nonneg hpl ha0.le), div_le_div_iff₀ ha0 ha]
    nlinarith

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²`, a beam lepton with `0 ≤ k²` and a bound `ω < y_r (p·k)`, every point `t` of the
electron-method tail support at `r` has
`|x - x_r| ≤ (2 (p·k) / p² + |x_r|) ω / (y_r (p·k) - ω)`, whichever line radiates. Here
`y_r (p·k) = p·q_e` is the energy transfer reconstructed from the scattered lepton. -/
theorem abs_x_sub_le_of_mem_tailSupport_electronMethod (hk : 0 ≤ g k k) (hω : ω < r.y * g p k)
    (ht : t ∈ tailSupport g l (fun e => electronMethod g e.k e.p e.kPrime) k p ω r) :
    |t.x - r.x| ≤ (2 * g p k / g p p + |r.x|) * ω / (r.y * g p k - ω) := by
  have hQ := abs_Q2_sub_le_of_mem_tailSupport_electronMethod hg hp hneg hk ht
  obtain ⟨e, he, rfl, rfl⟩ := mem_tailSupport_iff.1 ht
  have hpk := apply_k_pos_of_mem_tailEvents hg hp hneg he
  obtain ⟨rfl, rfl, -, -, -, hpl, hlω, -, -⟩ := mem_tailEvents_iff.1 he
  -- The reconstructed and the true energy transfers `ν = p·q_e` and `ν - u`, with `u = p·ℓ`.
  have hν := electronMethod_y_mul_apply g e.k e.p e.kPrime hpk.ne'
  rw [hν] at hω ⊢
  rw [e.trueInvariants_x_eq_Q2_div_two_mul_apply_k_sub_kPrime_sub,
    electronMethod_x_eq_Q2_div_two_mul_apply]
  generalize g e.p (e.k - e.kPrime) = ν at *
  generalize g e.p e.photon = u at *
  generalize (e.trueInvariants g l).Q2 = Q at *
  generalize (electronMethod g e.k e.p e.kPrime).Q2 = Qr at *
  have hd : 0 < ν - ω := by linarith
  have hdu : 0 < ν - u := by linarith
  have hν0 : 0 < ν := by linarith
  -- `x - x_r = (Q² - Q²_r) / (2 (ν - u)) + x_r u / (ν - u)`.
  rw [show Q / (2 * (ν - u)) - Qr / (2 * ν) =
      (Q - Qr) / (2 * (ν - u)) + Qr / (2 * ν) * u / (ν - u) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (ν - u)), abs_mul,
    abs_of_pos hdu, abs_of_nonneg hpl]
  calc |Q - Qr| / (2 * (ν - u)) + |Qr / (2 * ν)| * u / (ν - u)
      ≤ 4 * g e.p e.k * ω / g e.p e.p / (2 * (ν - ω)) + |Qr / (2 * ν)| * ω / (ν - ω) := by
        have hω0 : 0 ≤ ω := hpl.trans hlω
        gcongr
    _ = (2 * g e.p e.k / g e.p e.p + |Qr / (2 * ν)|) * ω / (ν - ω) := by
        field_simp
        ring

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²` and a reconstructed inelasticity `y_r ≤ 0`, every point `t` of the electron-method tail
support at `r` has `x = x_r`, whichever line radiates: the reconstructed and the true energy
transfers both vanish, so that `x = x_r = 0`. -/
theorem x_eq_of_mem_tailSupport_electronMethod_of_y_nonpos (hy : r.y ≤ 0)
    (ht : t ∈ tailSupport g l (fun e => electronMethod g e.k e.p e.kPrime) k p ω r) :
    t.x = r.x := by
  obtain ⟨e, he, rfl, rfl⟩ := mem_tailSupport_iff.1 ht
  have hν := apply_photon_le_apply_k_sub_apply_kPrime_of_mem_tailEvents hg hp hneg he
  have hpk := apply_k_pos_of_mem_tailEvents hg hp hneg he
  obtain ⟨rfl, rfl, -, -, -, hpl, -, -, -⟩ := mem_tailEvents_iff.1 he
  have hνr := electronMethod_y_mul_apply g e.k e.p e.kPrime hpk.ne'
  have hyk : (electronMethod g e.k e.p e.kPrime).y * g e.p e.k ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hy hpk.le
  rw [map_sub] at hνr
  have h0 : g e.p (e.k - e.kPrime) = 0 := by rw [map_sub]; linarith
  have h0' : g e.p (e.k - e.kPrime) - g e.p e.photon = 0 := by rw [h0]; linarith
  rw [trueInvariants_x_eq_Q2_div_two_mul_apply_k_sub_kPrime_sub, h0',
    electronMethod_x_eq_Q2_div_two_mul_apply, h0]
  simp

/-- **The electron-method tail support shrinks to the reconstruction point.** For a symmetric `g`
that is negative semidefinite on the vectors orthogonal to a target with `0 < p²` and a beam
lepton with `0 ≤ k²`, for every `ε > 0` there is a bound on the photon energy below which every
point of the electron-method tail support at `r` lies within `ε` of `r` in each of `x`, `Q²` and
`y`, whichever line radiates. When `r` is the electron-method
reconstruction of a photonless event with `0 < p·q_e` and `x_r ≤ 1`,
`exists_mem_tailSupport_electronMethod_toReconstructedInvariants_eq` puts a point with the
invariants `r` in the support, which then degenerates to that point as the photon energy bound goes
to zero. -/
theorem eventually_forall_mem_tailSupport_electronMethod_abs_sub_lt (hk : 0 ≤ g k k) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ ω in 𝓝 0, ∀ t ∈ tailSupport g l (fun e => electronMethod g e.k e.p e.kPrime) k p ω r,
      |t.x - r.x| < ε ∧ |t.Q2 - r.Q2| < ε ∧ |t.y - r.y| < ε := by
  -- If `p·k ≤ 0` there are no events, so the support is empty for every bound.
  by_cases hpk : 0 < g p k
  swap
  · refine Eventually.of_forall fun ω t ht => ?_
    obtain ⟨e, he, -, -⟩ := mem_tailSupport_iff.1 ht
    exact absurd (apply_k_pos_of_mem_tailEvents hg hp hneg he) hpk
  -- The bounds on `Q²` and `y` are continuous in `ω` and vanish at `ω = 0`.
  have hQ : Tendsto (fun ω => 4 * g p k * ω / g p p) (𝓝 0) (𝓝 0) :=
    ((continuous_const.mul continuous_id).div_const _).tendsto' 0 0 (by simp)
  have hy' : Tendsto (fun ω => ω / (g p k - ω)) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun ω => ω / (g p k - ω)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hpk.ne')
    simpa using h.tendsto
  rcases le_or_gt r.y 0 with hy | hy
  · -- If `y_r ≤ 0`, every point of the support has `x = x_r`.
    refine eventually_forall_mem_tailSupport_abs_sub_lt_of_tendsto tendsto_const_nhds hQ hy' ?_ hε
    filter_upwards [eventually_lt_nhds hpk] with ω hω t ht
    refine ⟨?_, abs_Q2_sub_le_of_mem_tailSupport_electronMethod hg hp hneg hk ht,
      abs_y_sub_le_of_mem_tailSupport_electronMethod hg hp hneg hω ht⟩
    simp [x_eq_of_mem_tailSupport_electronMethod_of_y_nonpos hg hp hneg hy ht]
  · -- If `0 < y_r`, the bound on `x` is continuous in `ω` and vanishes at `ω = 0` as well.
    have hν : 0 < r.y * g p k := mul_pos hy hpk
    have hx : Tendsto (fun ω => (2 * g p k / g p p + |r.x|) * ω / (r.y * g p k - ω)) (𝓝 0)
        (𝓝 0) := by
      have h : ContinuousAt (fun ω => (2 * g p k / g p p + |r.x|) * ω / (r.y * g p k - ω)) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hν.ne')
      simpa using h.tendsto
    refine eventually_forall_mem_tailSupport_abs_sub_lt_of_tendsto hx hQ hy' ?_ hε
    filter_upwards [eventually_lt_nhds hν, eventually_lt_nhds hpk] with ω hω hω' t ht
    exact ⟨abs_x_sub_le_of_mem_tailSupport_electronMethod hg hp hneg hk hω ht,
      abs_Q2_sub_le_of_mem_tailSupport_electronMethod hg hp hneg hk ht,
      abs_y_sub_le_of_mem_tailSupport_electronMethod hg hp hneg hω' ht⟩

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²`, every point of the electron-method tail support at `r` for the photon energy bound
`ω = 0` has the invariants `r`, whichever line radiates, so that this support is at most the single
point `r`. -/
theorem toReconstructedInvariants_eq_of_mem_tailSupport_electronMethod_zero
    (ht : t ∈ tailSupport g l (fun e => electronMethod g e.k e.p e.kPrime) k p 0 r) :
    t.toReconstructedInvariants = r := by
  obtain ⟨e, he, rfl, rfl⟩ := mem_tailSupport_iff.1 ht
  have hy' := abs_y_sub_le_of_mem_tailSupport_electronMethod hg hp hneg
    (apply_k_pos_of_mem_tailEvents hg hp hneg he) ht
  simp only [zero_div, abs_nonpos_iff, sub_eq_zero] at hy'
  -- With no photon energy the true and reconstructed virtualities and energy transfers agree.
  have hQ := trueInvariants_Q2_eq_electronMethod_Q2_of_mem_tailEvents_zero hg hp hneg l he
  obtain ⟨rfl, rfl, -, -, -, hpl, hl0, -, -⟩ := mem_tailEvents_iff.1 he
  have hu : g e.p e.photon = 0 := le_antisymm hl0 hpl
  have hx : (e.trueInvariants g l).x = (electronMethod g e.k e.p e.kPrime).x := by
    rw [trueInvariants_x_eq_Q2_div_two_mul_apply_k_sub_kPrime_sub, hu, sub_zero, hQ,
      electronMethod_x_eq_Q2_div_two_mul_apply]
  ext
  · rw [TrueInvariants.toReconstructedInvariants_x, hx]
  · rw [TrueInvariants.toReconstructedInvariants_Q2, hQ]
  · rw [TrueInvariants.toReconstructedInvariants_y, hy']

/-! ### The mixed method -/

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²` and a beam lepton with `0 ≤ k²`, every point `t` of the mixed-method tail support at `r`
has `|Q² - Q²_r| ≤ 4 (p·k) ω / p²`, whichever line radiates, since the mixed method takes its
virtuality from the scattered lepton. -/
theorem abs_Q2_sub_le_of_mem_tailSupport_mixedMethod (hk : 0 ≤ g k k)
    (ht : t ∈ tailSupport g l (fun e => mixedMethod g e.k e.p e.kPrime e.pX) k p ω r) :
    |t.Q2 - r.Q2| ≤ 4 * g p k * ω / g p p :=
  abs_Q2_sub_le_of_mem_tailSupport_of_Q2_eq_electronMethod_Q2 hg hp hneg
    (fun e => mixedMethod_Q2 g e.k e.p e.kPrime e.pX) hk ht

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²`, every point `t` of the tail support at `r` of a method `m` that takes `y` from the
hadrons, as the hadronic and mixed methods do, has `|y - y_r| ≤ ω / (p·k)`, whichever line
radiates. The hadronic `y` is exact after final-state emission; after initial-state emission it
underestimates `y` by the factor `1 - p·ℓ / p·k`. -/
theorem abs_y_sub_le_of_mem_tailSupport_of_y_eq_hadronicMethod_y
    {m : RadiativeEvent V → ReconstructedInvariants}
    (hm : ∀ e, (m e).y = (hadronicMethod g e.k e.p e.pX).y)
    (ht : t ∈ tailSupport g l m k p ω r) :
    |t.y - r.y| ≤ ω / g p k := by
  obtain ⟨e, he, rfl, rfl⟩ := mem_tailSupport_iff.1 ht
  have h := abs_sigmaMethod_y_sub_hadronicMethod_y_le_of_mem_tailEvents hg hp hneg he
  have hpk := apply_k_pos_of_mem_tailEvents hg hp hneg he
  obtain ⟨rfl, rfl, -, -, -, hpl, hlω, -, -⟩ := mem_tailEvents_iff.1 he
  rw [hm]
  cases l
  · rwa [← sigmaMethod_y_eq_trueInvariants_y_initialState]
  · rw [e.hadronicMethod_eq_trueInvariants_finalState g,
      TrueInvariants.toReconstructedInvariants_y, sub_self, abs_zero]
    exact div_nonneg (hpl.trans hlω) hpk.le

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²`, every point `t` of the mixed-method tail support at `r` has `|y - y_r| ≤ ω / (p·k)`,
whichever line radiates, since the mixed method takes `y` from the hadrons. -/
theorem abs_y_sub_le_of_mem_tailSupport_mixedMethod
    (ht : t ∈ tailSupport g l (fun e => mixedMethod g e.k e.p e.kPrime e.pX) k p ω r) :
    |t.y - r.y| ≤ ω / g p k :=
  abs_y_sub_le_of_mem_tailSupport_of_y_eq_hadronicMethod_y hg hp hneg
    (fun e => mixedMethod_y g e.k e.p e.kPrime e.pX) ht

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²`, a beam lepton with `0 ≤ k²` and a reconstructed inelasticity `0 < y_r`, every point `t`
of the mixed-method tail support at `r` has `|x - x_r| ≤ 2 ω / (p² y_r)`, whichever line
radiates: the mixed method divides its virtuality by the true energy transfer `p·q = y_r (p·k)`.
-/
theorem abs_x_sub_le_of_mem_tailSupport_mixedMethod (hk : 0 ≤ g k k) (hy : 0 < r.y)
    (ht : t ∈ tailSupport g l (fun e => mixedMethod g e.k e.p e.kPrime e.pX) k p ω r) :
    |t.x - r.x| ≤ 2 * ω / (g p p * r.y) := by
  have hQ := abs_Q2_sub_le_of_mem_tailSupport_mixedMethod hg hp hneg hk ht
  obtain ⟨e, he, rfl, rfl⟩ := mem_tailSupport_iff.1 ht
  have hpk := apply_k_pos_of_mem_tailEvents hg hp hneg he
  obtain ⟨rfl, rfl, -⟩ := mem_tailEvents_iff.1 he
  rw [mixedMethod_Q2] at hQ
  rw [mixedMethod_y, hadronicMethod_y] at hy ⊢
  rw [trueInvariants_x_eq_Q2_div_two_mul_apply_pX_sub_p, mixedMethod_x, ← sub_div, abs_div]
  generalize g e.p (e.pX - e.p) = ν at *
  generalize g e.p e.k = a at *
  have hν : 0 < ν := (div_pos_iff_of_pos_right hpk).1 hy
  rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * ν)]
  calc |(e.trueInvariants g l).Q2 - (electronMethod g e.k e.p e.kPrime).Q2| / (2 * ν)
      ≤ 4 * a * ω / g e.p e.p / (2 * ν) := by gcongr
    _ = 2 * ω / (g e.p e.p * (ν / a)) := by
        field_simp
        ring

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²` and a reconstructed inelasticity `y_r ≤ 0`, every point `t` of the mixed-method tail
support at `r` has `x = x_r`, whichever line radiates: the true energy transfer vanishes, so that
`x = x_r = 0`. -/
theorem x_eq_of_mem_tailSupport_mixedMethod_of_y_nonpos (hy : r.y ≤ 0)
    (ht : t ∈ tailSupport g l (fun e => mixedMethod g e.k e.p e.kPrime e.pX) k p ω r) :
    t.x = r.x := by
  obtain ⟨e, he, rfl, rfl⟩ := mem_tailSupport_iff.1 ht
  have hν := apply_pX_sub_p_nonneg_of_mem_tailEvents hg hp hneg he
  have hpk := apply_k_pos_of_mem_tailEvents hg hp hneg he
  obtain ⟨rfl, rfl, -⟩ := mem_tailEvents_iff.1 he
  rw [mixedMethod_y, hadronicMethod_y] at hy
  have h0 : g e.p (e.pX - e.p) = 0 := le_antisymm (by simpa using (div_le_iff₀ hpk).1 hy) hν
  rw [trueInvariants_x_eq_Q2_div_two_mul_apply_pX_sub_p, mixedMethod_x]
  simp [h0]

/-- **The mixed-method tail support shrinks to the reconstruction point.** For a symmetric `g`
that is negative semidefinite on the vectors orthogonal to a target with `0 < p²` and a beam
lepton with `0 ≤ k²`, for every `ε > 0` there is a bound on the photon energy below which every
point of the mixed-method tail support at `r` lies within `ε` of `r` in each of `x`, `Q²` and
`y`, whichever line radiates. -/
theorem eventually_forall_mem_tailSupport_mixedMethod_abs_sub_lt (hk : 0 ≤ g k k) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ ω in 𝓝 0, ∀ t ∈ tailSupport g l (fun e => mixedMethod g e.k e.p e.kPrime e.pX) k p ω r,
      |t.x - r.x| < ε ∧ |t.Q2 - r.Q2| < ε ∧ |t.y - r.y| < ε := by
  -- The bounds on `Q²` and `y` are linear in `ω`.
  have hQ : Tendsto (fun ω => 4 * g p k * ω / g p p) (𝓝 0) (𝓝 0) :=
    ((continuous_const.mul continuous_id).div_const _).tendsto' 0 0 (by simp)
  have hy' : Tendsto (fun ω => ω / g p k) (𝓝 0) (𝓝 0) :=
    (continuous_id.div_const _).tendsto' 0 0 (zero_div _)
  rcases le_or_gt r.y 0 with hy | hy
  · -- If `y_r ≤ 0`, every point of the support has `x = x_r`.
    refine eventually_forall_mem_tailSupport_abs_sub_lt_of_tendsto tendsto_const_nhds hQ hy'
      (Eventually.of_forall fun ω t ht => ⟨?_,
        abs_Q2_sub_le_of_mem_tailSupport_mixedMethod hg hp hneg hk ht,
        abs_y_sub_le_of_mem_tailSupport_mixedMethod hg hp hneg ht⟩) hε
    simp [x_eq_of_mem_tailSupport_mixedMethod_of_y_nonpos hg hp hneg hy ht]
  · -- If `0 < y_r`, the bound on `x` is linear in `ω`.
    have hx : Tendsto (fun ω => 2 * ω / (g p p * r.y)) (𝓝 0) (𝓝 0) :=
      ((continuous_const.mul continuous_id).div_const _).tendsto' 0 0 (by simp)
    exact eventually_forall_mem_tailSupport_abs_sub_lt_of_tendsto hx hQ hy'
      (Eventually.of_forall fun ω t ht =>
        ⟨abs_x_sub_le_of_mem_tailSupport_mixedMethod hg hp hneg hk hy ht,
          abs_Q2_sub_le_of_mem_tailSupport_mixedMethod hg hp hneg hk ht,
          abs_y_sub_le_of_mem_tailSupport_mixedMethod hg hp hneg ht⟩) hε

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²`, every point of the mixed-method tail support at `r` for the photon energy bound `ω = 0`
has the invariants `r`, whichever line radiates, so that this support is at most the single point
`r`. -/
theorem toReconstructedInvariants_eq_of_mem_tailSupport_mixedMethod_zero
    (ht : t ∈ tailSupport g l (fun e => mixedMethod g e.k e.p e.kPrime e.pX) k p 0 r) :
    t.toReconstructedInvariants = r := by
  have hy' := abs_y_sub_le_of_mem_tailSupport_mixedMethod hg hp hneg ht
  simp only [zero_div, abs_nonpos_iff, sub_eq_zero] at hy'
  obtain ⟨e, he, rfl, rfl⟩ := mem_tailSupport_iff.1 ht
  have hQ := trueInvariants_Q2_eq_electronMethod_Q2_of_mem_tailEvents_zero hg hp hneg l he
  obtain ⟨rfl, rfl, -⟩ := mem_tailEvents_iff.1 he
  ext
  · rw [TrueInvariants.toReconstructedInvariants_x,
      trueInvariants_x_eq_Q2_div_two_mul_apply_pX_sub_p, hQ, mixedMethod_x]
  · rw [TrueInvariants.toReconstructedInvariants_Q2, hQ, mixedMethod_Q2]
  · rw [TrueInvariants.toReconstructedInvariants_y, hy']

/-! ### The Sigma method -/

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²` and a beam lepton with `0 ≤ k²`, every point `t` of the Sigma-method tail support at `r`
has `|Q² - Q²_r| ≤ 4 (p·k) ω / p²`, whichever line radiates, since the Sigma method takes its
virtuality from the scattered lepton. -/
theorem abs_Q2_sub_le_of_mem_tailSupport_sigmaMethod (hk : 0 ≤ g k k)
    (ht : t ∈ tailSupport g l (fun e => sigmaMethod g e.k e.p e.kPrime e.pX) k p ω r) :
    |t.Q2 - r.Q2| ≤ 4 * g p k * ω / g p p :=
  abs_Q2_sub_le_of_mem_tailSupport_of_Q2_eq_electronMethod_Q2 hg hp hneg
    (fun e => sigmaMethod_Q2 g e.k e.p e.kPrime e.pX) hk ht

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²`, every point `t` of the Sigma-method tail support at `r` has `|y - y_r| ≤ ω / (p·k)`,
whichever line radiates. The Sigma method is exact in `y` after initial-state emission
(`RadiativeEvent.sigmaMethod_y_eq_trueInvariants_y_initialState`); after final-state emission it
overestimates `y` by the factor `p·k / (p·k - p·ℓ)`. -/
theorem abs_y_sub_le_of_mem_tailSupport_sigmaMethod
    (ht : t ∈ tailSupport g l (fun e => sigmaMethod g e.k e.p e.kPrime e.pX) k p ω r) :
    |t.y - r.y| ≤ ω / g p k := by
  obtain ⟨e, he, rfl, rfl⟩ := mem_tailSupport_iff.1 ht
  have h := abs_sigmaMethod_y_sub_hadronicMethod_y_le_of_mem_tailEvents hg hp hneg he
  have hpk := apply_k_pos_of_mem_tailEvents hg hp hneg he
  obtain ⟨rfl, rfl, -, -, -, hpl, hlω, -, -⟩ := mem_tailEvents_iff.1 he
  cases l
  · rw [← sigmaMethod_y_eq_trueInvariants_y_initialState, sub_self, abs_zero]
    exact div_nonneg (hpl.trans hlω) hpk.le
  · -- After final-state emission the true `y` is the hadronic `y`.
    rwa [abs_sub_comm, ← TrueInvariants.toReconstructedInvariants_y,
      ← e.hadronicMethod_eq_trueInvariants_finalState g]

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²`, a beam lepton with `0 ≤ k²`, a reconstructed inelasticity `0 < y_r` and a bound
`ω < p·k`, every point `t` of the Sigma-method tail support at `r` has
`|x - x_r| ≤ (2 (p·k) / (p² y_r) + |x_r|) ω / (p·k - ω)`, whichever line radiates. -/
theorem abs_x_sub_le_of_mem_tailSupport_sigmaMethod (hk : 0 ≤ g k k) (hy : 0 < r.y)
    (hω : ω < g p k)
    (ht : t ∈ tailSupport g l (fun e => sigmaMethod g e.k e.p e.kPrime e.pX) k p ω r) :
    |t.x - r.x| ≤ (2 * g p k / (g p p * r.y) + |r.x|) * ω / (g p k - ω) := by
  have hQ := abs_Q2_sub_le_of_mem_tailSupport_sigmaMethod hg hp hneg hk ht
  obtain ⟨e, he, rfl, rfl⟩ := mem_tailSupport_iff.1 ht
  have hν := apply_pX_sub_p_nonneg_of_mem_tailEvents hg hp hneg he
  obtain ⟨rfl, rfl, -, hpk', -, hpl, hlω, -, -⟩ := mem_tailEvents_iff.1 he
  have hcons := e.apply_k_eq_apply_pX_sub_p_add_apply_kPrime_add_apply_photon g e.p
  have hX := sigmaMethod_x_eq_Q2_div g e.k e.p e.kPrime e.pX
  rw [sigmaMethod_Q2] at hQ hX
  rw [sigmaMethod_y] at hX hy ⊢
  rw [trueInvariants_x_eq_Q2_div_two_mul_apply_pX_sub_p]
  generalize (sigmaMethod g e.k e.p e.kPrime e.pX).x = X at *
  generalize (e.trueInvariants g l).Q2 = Q at *
  generalize (electronMethod g e.k e.p e.kPrime).Q2 = Qe at *
  rw [hcons] at hX hQ hω ⊢
  generalize g e.p (e.pX - e.p) = ν at *
  generalize g e.p e.kPrime = b at *
  generalize g e.p e.photon = u at *
  generalize g e.p e.p = M at *
  have hd : 0 < ν + b := by linarith
  have hν0 : 0 < ν := (div_pos_iff_of_pos_right hd).1 hy
  have hdω : 0 < ν + b + u - ω := by linarith
  -- With `y_r = ν / (ν + b)` and `ν + b = p·k - p·ℓ`,
  -- `x - x_r = ((Q² - Q²_r) / (2 y_r) + x_r u) / (ν + b)`.
  rw [show Q / (2 * ν) - X = ((Q - Qe) / (2 * (ν / (ν + b))) + X * u) / (ν + b) by
    rw [hX]; field_simp; ring, abs_div, abs_of_pos hd]
  have h1 : |(Q - Qe) / (2 * (ν / (ν + b))) + X * u| ≤
      4 * (ν + b + u) * ω / M / (2 * (ν / (ν + b))) + |X| * ω := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (ν / (ν + b))), abs_mul,
      abs_of_nonneg hpl]
    gcongr
  calc |(Q - Qe) / (2 * (ν / (ν + b))) + X * u| / (ν + b)
      ≤ (4 * (ν + b + u) * ω / M / (2 * (ν / (ν + b))) + |X| * ω) / (ν + b + u - ω) := by
        refine div_le_div₀ ?_ h1 hdω (by linarith)
        have hω0 : 0 ≤ ω := hpl.trans hlω
        positivity
    _ = (2 * (ν + b + u) / (M * (ν / (ν + b))) + |X|) * ω / (ν + b + u - ω) := by
        field_simp
        ring

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²` and a reconstructed inelasticity `y_r ≤ 0`, every point `t` of the Sigma-method tail
support at `r` has `x = x_r`, whichever line radiates: the true energy transfer vanishes, so that
`x = x_r = 0`. -/
theorem x_eq_of_mem_tailSupport_sigmaMethod_of_y_nonpos (hy : r.y ≤ 0)
    (ht : t ∈ tailSupport g l (fun e => sigmaMethod g e.k e.p e.kPrime e.pX) k p ω r) :
    t.x = r.x := by
  obtain ⟨e, he, rfl, rfl⟩ := mem_tailSupport_iff.1 ht
  have hν := apply_pX_sub_p_nonneg_of_mem_tailEvents hg hp hneg he
  obtain ⟨rfl, rfl, -, hpk', -⟩ := mem_tailEvents_iff.1 he
  rw [sigmaMethod_y] at hy
  have hd : 0 < g e.p (e.pX - e.p) + g e.p e.kPrime := by linarith
  have h0 : g e.p (e.pX - e.p) = 0 := le_antisymm (by simpa using (div_le_iff₀ hd).1 hy) hν
  rw [trueInvariants_x_eq_Q2_div_two_mul_apply_pX_sub_p, sigmaMethod_x]
  simp [h0]

/-- **The Sigma-method tail support shrinks to the reconstruction point.** For a symmetric `g`
that is negative semidefinite on the vectors orthogonal to a target with `0 < p²` and a beam
lepton with `0 ≤ k²`, for every `ε > 0` there is a bound on the photon energy below which every
point of the Sigma-method tail support at `r` lies within `ε` of `r` in each of `x`, `Q²` and
`y`, whichever line radiates. -/
theorem eventually_forall_mem_tailSupport_sigmaMethod_abs_sub_lt (hk : 0 ≤ g k k) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ ω in 𝓝 0, ∀ t ∈ tailSupport g l (fun e => sigmaMethod g e.k e.p e.kPrime e.pX) k p ω r,
      |t.x - r.x| < ε ∧ |t.Q2 - r.Q2| < ε ∧ |t.y - r.y| < ε := by
  -- If `p·k ≤ 0` there are no events, so the support is empty for every bound.
  by_cases hpk : 0 < g p k
  swap
  · refine Eventually.of_forall fun ω t ht => ?_
    obtain ⟨e, he, -, -⟩ := mem_tailSupport_iff.1 ht
    exact absurd (apply_k_pos_of_mem_tailEvents hg hp hneg he) hpk
  -- The bounds on `Q²` and `y` are linear in `ω`.
  have hQ : Tendsto (fun ω => 4 * g p k * ω / g p p) (𝓝 0) (𝓝 0) :=
    ((continuous_const.mul continuous_id).div_const _).tendsto' 0 0 (by simp)
  have hy' : Tendsto (fun ω => ω / g p k) (𝓝 0) (𝓝 0) :=
    (continuous_id.div_const _).tendsto' 0 0 (zero_div _)
  rcases le_or_gt r.y 0 with hy | hy
  · -- If `y_r ≤ 0`, every point of the support has `x = x_r`.
    refine eventually_forall_mem_tailSupport_abs_sub_lt_of_tendsto tendsto_const_nhds hQ hy'
      (Eventually.of_forall fun ω t ht => ⟨?_,
        abs_Q2_sub_le_of_mem_tailSupport_sigmaMethod hg hp hneg hk ht,
        abs_y_sub_le_of_mem_tailSupport_sigmaMethod hg hp hneg ht⟩) hε
    simp [x_eq_of_mem_tailSupport_sigmaMethod_of_y_nonpos hg hp hneg hy ht]
  · -- If `0 < y_r`, the bound on `x` is continuous in `ω` near `0` and vanishes there as well.
    have hx : Tendsto (fun ω => (2 * g p k / (g p p * r.y) + |r.x|) * ω / (g p k - ω)) (𝓝 0)
        (𝓝 0) := by
      have h : ContinuousAt (fun ω => (2 * g p k / (g p p * r.y) + |r.x|) * ω / (g p k - ω)) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hpk.ne')
      simpa using h.tendsto
    refine eventually_forall_mem_tailSupport_abs_sub_lt_of_tendsto hx hQ hy' ?_ hε
    filter_upwards [eventually_lt_nhds hpk] with ω hω t ht
    exact ⟨abs_x_sub_le_of_mem_tailSupport_sigmaMethod hg hp hneg hk hy hω ht,
      abs_Q2_sub_le_of_mem_tailSupport_sigmaMethod hg hp hneg hk ht,
      abs_y_sub_le_of_mem_tailSupport_sigmaMethod hg hp hneg ht⟩

/-- For a symmetric `g` that is negative semidefinite on the vectors orthogonal to a target with
`0 < p²`, every point of the Sigma-method tail support at `r` for the photon energy bound `ω = 0`
has the invariants `r`, whichever line radiates, so that this support is at most the single point
`r`. -/
theorem toReconstructedInvariants_eq_of_mem_tailSupport_sigmaMethod_zero
    (ht : t ∈ tailSupport g l (fun e => sigmaMethod g e.k e.p e.kPrime e.pX) k p 0 r) :
    t.toReconstructedInvariants = r := by
  have hy' := abs_y_sub_le_of_mem_tailSupport_sigmaMethod hg hp hneg ht
  simp only [zero_div, abs_nonpos_iff, sub_eq_zero] at hy'
  obtain ⟨e, he, rfl, rfl⟩ := mem_tailSupport_iff.1 ht
  have hQ := trueInvariants_Q2_eq_electronMethod_Q2_of_mem_tailEvents_zero hg hp hneg l he
  have hpk := apply_k_pos_of_mem_tailEvents hg hp hneg he
  obtain ⟨rfl, rfl, -, -, -, hpl, hl0, -, -⟩ := mem_tailEvents_iff.1 he
  -- Without photon energy the hard lepton line enters with `p·k`, so that
  -- `x_Σ = Q²_e / (2 (p·k) y_Σ)` divides by the true energy transfer `p·q = (p·k) y`.
  have hlep : g e.p (e.leptonIn l) = g e.p e.k := by
    cases l <;> simp [map_sub, le_antisymm hl0 hpl]
  ext
  · rw [TrueInvariants.toReconstructedInvariants_x,
      trueInvariants_x_eq_Q2_div_two_mul_apply_pX_sub_p, hQ, sigmaMethod_x_eq_Q2_div,
      sigmaMethod_Q2, ← hy', trueInvariants_y_eq_div_leptonIn, hlep]
    field_simp [hpk.ne']
  · rw [TrueInvariants.toReconstructedInvariants_Q2, hQ, sigmaMethod_Q2]
  · rw [TrueInvariants.toReconstructedInvariants_y, hy']

end Support

end Width

end Kinematics
end DIS
end Scattering
end QFT
end EpsilonEridani
