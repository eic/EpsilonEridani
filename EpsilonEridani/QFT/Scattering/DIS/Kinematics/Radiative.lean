/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.BasicExtensions
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.AccessMethods
public import Mathlib.LinearAlgebra.BilinearForm.Isometry
import EpsilonEridani.QFT.Scattering.DIS.Kinematics.TargetMass
import Mathlib.Tactic.LinearCombination

/-!
# Radiative events and the shift of the reconstructed invariants

When the lepton of `e(k) + N(p) → e(k') + X` radiates a real photon `ℓ`, the invariants of the
hard scattering differ from the invariants an experiment computes from the measured momenta, and
the difference depends on which momenta are used. This module makes that statement precise for
the covariant reconstruction methods of `Kinematics.AccessMethods`.

The invariants of the hard scattering and the invariants computed from a measurement are carried
by two distinct types of `Kinematics.AccessMethods`, `TrueInvariants` and
`ReconstructedInvariants`, so that one cannot be used for the other by accident; the only passage
between them is the explicit `TrueInvariants.toReconstructedInvariants`, and their difference is
the shift `ReconstructedInvariants.shiftXQ2` (or `ReconstructedInvariants.shiftXY`).

## Main definitions

* `RadiativeEvent`: the momenta `k, p, k', ℓ, p_X` of a radiative event, with momentum
  conservation `k + p = k' + ℓ + p_X`.
* `EmissionLine`: whether the photon was radiated by the incoming or by the outgoing lepton. This
  is a label on the amplitude, not a property of the photon momentum, so it is data supplied
  alongside the event.
* `RadiativeEvent.trueMomentumTransfer`: the momentum `p_X - p` transferred to the hadrons.
* `RadiativeEvent.hardKinematics`, `RadiativeEvent.trueInvariants`: the kinematics of the hard
  scattering, whose lepton enters with `k - ℓ` after initial-state emission and leaves with
  `k' + ℓ` after final-state emission, and its invariants.
* `RadiativeEvent.addSMul`: the event `e + t δ`, for events `e` and `δ` and a real `t`, so that
  `t ↦ e.addSMul δ t` is a line of radiative events through `e`.
* `RadiativeEvent.map`: the event whose momenta are the images of those of `e` under an additive
  map, such as a change of frame.

## Main statements

* `RadiativeEvent.trueInvariants_map`: the true invariants are unchanged when the momenta are
  carried along an isometry of the bilinear form, in particular under a Lorentz transformation
  (`Lorentz.Vector.actionIsometry`). The corresponding statements for the reconstructed
  invariants of the covariant methods are in `Kinematics.AccessMethods`.
* `RadiativeEvent.electronMethod_eq_trueInvariants_of_photon_eq_zero` and its analogues: without
  a photon, every method returns the true invariants.
* `RadiativeEvent.mixedMethod_eq_electronMethod_of_apply_photon_eq_zero`,
  `RadiativeEvent.sigmaMethod_eq_electronMethod_of_apply_photon_eq_zero`: for `p·ℓ = 0` the mixed
  method, and for `p·k ≠ 0` the Sigma method, return the electron-method invariants.
* `RadiativeEvent.trueInvariants_Q2_eq_electronMethod_Q2_add`: for a real photon the true
  virtuality is the electron-method virtuality plus `2 (k - k')·ℓ`, whichever line radiates.
* `RadiativeEvent.shiftXQ2_hadronicMethod_eq_zero`: the hadronic method recovers `x` and `Q²`
  whichever line radiates, and `RadiativeEvent.hadronicMethod_eq_trueInvariants_finalState` it is
  exact for final-state radiation, while after collinear final-state emission the electron method
  rescales the virtuality by the fraction `z` of the hard outgoing lepton momentum retained by the
  measured `k'`, up to explicit lepton-mass remainders
  (`RadiativeEvent.electronMethod_Q2_of_collinear_finalState`), and `Q²_e = z Q²` for massless
  leptons (`RadiativeEvent.electronMethod_Q2_of_collinear_finalState_of_apply_kPrime_self_eq_zero`).
  Collinear final-state emission is the condition `z ℓ = (1 - z) k'` on the measured momenta
  (`RadiativeEvent.photon_eq_smul_kPrime_add_photon_iff`), under which the hard lepton leaves
  with `k' / z` (`RadiativeEvent.leptonOut_of_collinear_finalState`).
* `RadiativeEvent.sigmaMethod_y_eq_trueInvariants_y_initialState`: the Sigma method recovers the
  true inelasticity after any initial-state emission, and
  `RadiativeEvent.shiftXY_sigmaMethod_eq_zero_of_collinear_initialState` it is exact in `(x, y)`
  after an exactly collinear one, for massless leptons.
* `RadiativeEvent.x_eq_mul_trueInvariants_x_initialState`,
  `RadiativeEvent.shiftXQ2_ne_zero_or_shiftXY_ne_zero_initialState`: after initial-state emission
  of a photon with `p·ℓ = (1 - z) p·k`, collinear or not, a reconstruction that closes
  `x_r = Q²_r / (2 (p·k) y_r)` with the nominal beam momentum `k` and returns the true `Q²` and `y`
  returns `x_r = z x`, so for `z ≠ 1` and `x ≠ 0` no such reconstruction is exact in all of `x`,
  `Q²` and `y`. For the Sigma method, whose `y` is exact after any initial-state emission, the
  `(x, Q²)` shift therefore does not vanish
  (`RadiativeEvent.shiftXQ2_sigmaMethod_ne_zero_initialState`).
* `RadiativeEvent.electronMethod_x_of_collinear_initialState`,
  `RadiativeEvent.electronMethod_x_ne_trueInvariants_x_of_collinear_initialState`: after collinear
  initial-state emission of energy fraction `1 - z` the electron method returns
  `x_e = x y / (1 - z (1 - y))` in terms of the true `x` and `y`, which differs from a nonzero `x`
  for `z < 1` and `0 < y < 1`, so that its `(x, y)` shift does not vanish
  (`RadiativeEvent.shiftXY_electronMethod_ne_zero_of_collinear_initialState`), and `Q² = z Q²_e`
  for massless leptons (`RadiativeEvent.trueInvariants_Q2_of_collinear_initialState`, which holds
  with explicit mass remainders in general).

The scalar products are those of an arbitrary bilinear form `g` on the momentum space, as for
`DisKinematics`. A nonzero on-shell photon exactly collinear with a lepton forces that lepton to be
massless, `k² = 0` for initial-state and `k'² = 0` for final-state emission. For massless incoming
and scattered leptons, initial-state collinear emission gives
`x = z Q²_e / (2 p·(z k - k'))` and `Q² = z Q²_e`
(`RadiativeEvent.trueInvariants_x_of_collinear_initialState` and
the massless case of `RadiativeEvent.trueInvariants_Q2_of_collinear_initialState`).

## References

* F. Jacquet and A. Blondel, in *Proceedings of the Study of an ep Facility for Europe*,
  ed. U. Amaldi, DESY 79/48 (1979) 391, for the hadronic method.
* S. Bentvelsen, J. Engelen and P. Kooijman, *Reconstruction of (x, Q²) and extraction of
  structure functions in neutral current scattering at HERA*, Proceedings of the Workshop
  Physics at HERA, vol. 1 (1992) 23.
* U. Bassler and G. Bernardi, *On the kinematic reconstruction of deep inelastic scattering at
  HERA: the Σ method*, Nucl. Instrum. Meth. A **361** (1995) 197, arXiv:hep-ex/9412004.
* A. Kwiatkowski, H. Spiesberger and H.-J. Möhring, *HERACLES: an event generator for ep
  interactions at HERA energies including radiative processes*, Comput. Phys. Commun. **69**
  (1992) 155, and J. Blümlein, *Leading log radiative corrections to deep inelastic neutral and
  charged current scattering at HERA*, Z. Phys. C **65** (1995) 293, arXiv:hep-ph/9403342, for
  the kinematics of the hard scattering after collinear emission. For initial-state radiation
  the direct inelasticity formula is `y = p·(z k - k') / p·(z k)`
  (`RadiativeEvent.trueInvariants_y_of_collinear_initialState`). The corresponding Bjorken and
  virtuality formulas for massless leptons are given above.
-/

@[expose] public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Kinematics

variable {V : Type} [AddCommGroup V]

/-- The lepton line from which the photon of a radiative event is emitted. -/
inductive EmissionLine
  /-- Initial-state radiation, from the incoming lepton. -/
  | initialState
  /-- Final-state radiation, from the outgoing lepton. -/
  | finalState
  deriving DecidableEq

/-- A radiative event `e(k) + N(p) → e(k') + γ(ℓ) + X(p_X)`: the incoming lepton and target, the
scattered lepton, the radiated photon and the hadronic final state, subject to momentum
conservation. -/
@[ext] structure RadiativeEvent (V : Type) [AddCommGroup V] where
  /-- The incoming lepton momentum `k`. -/
  k : V
  /-- The target momentum `p`. -/
  p : V
  /-- The scattered lepton momentum `k'`. -/
  kPrime : V
  /-- The radiated photon momentum `ℓ`. -/
  photon : V
  /-- The momentum `p_X` of the hadronic final state. -/
  pX : V
  /-- Momentum conservation `k + p = k' + ℓ + p_X`. -/
  conservation : k + p = kPrime + photon + pX

namespace RadiativeEvent

/-- Construct a radiative event from the measured lepton momenta, target and photon.
Momentum conservation determines the hadronic momentum as `p + (k - k' - ℓ)`. -/
@[no_expose] def ofPhoton (k p kPrime photon : V) : RadiativeEvent V :=
  ⟨k, p, kPrime, photon, p + (k - kPrime - photon), by abel⟩

@[simp] theorem ofPhoton_k (k p kPrime photon : V) :
    (ofPhoton k p kPrime photon).k = k := (rfl)

@[simp] theorem ofPhoton_p (k p kPrime photon : V) :
    (ofPhoton k p kPrime photon).p = p := (rfl)

@[simp] theorem ofPhoton_kPrime (k p kPrime photon : V) :
    (ofPhoton k p kPrime photon).kPrime = kPrime := (rfl)

@[simp] theorem ofPhoton_photon (k p kPrime photon : V) :
    (ofPhoton k p kPrime photon).photon = photon := (rfl)

@[simp] theorem ofPhoton_pX (k p kPrime photon : V) :
    (ofPhoton k p kPrime photon).pX = p + (k - kPrime - photon) := (rfl)

/-- Photon-constructed events are equal exactly when their input momenta agree. -/
@[simp] theorem ofPhoton_inj (k p kPrime photon k' p' kPrime' photon' : V) :
    ofPhoton k p kPrime photon = ofPhoton k' p' kPrime' photon' ↔
      k = k' ∧ p = p' ∧ kPrime = kPrime' ∧ photon = photon' := by
  constructor
  · intro h
    exact ⟨congrArg RadiativeEvent.k h, congrArg RadiativeEvent.p h,
      congrArg RadiativeEvent.kPrime h, congrArg RadiativeEvent.photon h⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

variable [Module ℝ V] (e : RadiativeEvent V)

/-! ### The hard scattering and the true invariants -/

/-- The lepton momentum entering the hard scattering: `k - ℓ` after initial-state emission and
`k` after final-state emission. -/
def leptonIn : EmissionLine → V
  | .initialState => e.k - e.photon
  | .finalState => e.k

/-- The lepton momentum leaving the hard scattering: `k'` after initial-state emission and
`k' + ℓ` after final-state emission. -/
def leptonOut : EmissionLine → V
  | .initialState => e.kPrime
  | .finalState => e.kPrime + e.photon

omit [Module ℝ V] in
@[simp] theorem leptonIn_initialState : e.leptonIn .initialState = e.k - e.photon := (rfl)

omit [Module ℝ V] in
@[simp] theorem leptonIn_finalState : e.leptonIn .finalState = e.k := (rfl)

omit [Module ℝ V] in
@[simp] theorem leptonOut_initialState : e.leptonOut .initialState = e.kPrime := (rfl)

omit [Module ℝ V] in
@[simp] theorem leptonOut_finalState : e.leptonOut .finalState = e.kPrime + e.photon := (rfl)

/-- The true momentum transfer `q = p_X - p` to the hadrons, carried by the hard lepton line
whichever line radiates (`leptonIn_sub_leptonOut_eq_pX_sub_p`). -/
def trueMomentumTransfer : V := e.pX - e.p

omit [Module ℝ V] in
/-- The true momentum transfer is `p_X - p`, the simp normal form in which both the true and the
reconstructed invariants are stated. -/
@[simp] theorem trueMomentumTransfer_def : e.trueMomentumTransfer = e.pX - e.p := (rfl)

omit [Module ℝ V] in
/-- The momentum transferred to the hadrons, `p_X - p`, is what the leptons lose besides the
photon. -/
theorem pX_sub_p_eq_k_sub_kPrime_sub_photon : e.pX - e.p = e.k - e.kPrime - e.photon :=
  calc e.pX - e.p = e.kPrime + e.photon + e.pX - e.kPrime - e.photon - e.p := by abel
    _ = e.k + e.p - e.kPrime - e.photon - e.p := by rw [e.conservation]
    _ = e.k - e.kPrime - e.photon := by abel

omit [Module ℝ V] in
/-- Reconstructing an event from its measured momenta and photon recovers the event. -/
@[simp] theorem ofPhoton_eq_self : ofPhoton e.k e.p e.kPrime e.photon = e := by
  have hpX : e.p + (e.k - e.kPrime - e.photon) = e.pX := by
    rw [← e.pX_sub_p_eq_k_sub_kPrime_sub_photon, add_sub_cancel]
  cases e
  simpa only [ofPhoton, RadiativeEvent.mk.injEq, true_and] using hpX

/-- The energy balance of a radiative event as measured by any vector `a`, for any bilinear form:
`a·k = a·(p_X - p) + a·k' + a·ℓ`. For the target, `a = p`, it splits the beam-lepton energy in the
target rest frame into the energy transfer to the hadrons, the scattered-lepton energy and the
photon energy. -/
theorem apply_k_eq_apply_pX_sub_p_add_apply_kPrime_add_apply_photon (g : Bilin V) (a : V) :
    g a e.k = g a (e.pX - e.p) + g a e.kPrime + g a e.photon := by
  rw [pX_sub_p_eq_k_sub_kPrime_sub_photon]
  simp only [map_sub]
  ring

omit [Module ℝ V] in
/-- Whichever line radiates, the hard lepton line transfers `p_X - p` to the hadrons. -/
theorem leptonIn_sub_leptonOut_eq_pX_sub_p (l : EmissionLine) :
    e.leptonIn l - e.leptonOut l = e.pX - e.p := by
  rw [pX_sub_p_eq_k_sub_kPrime_sub_photon]
  cases l <;> simp only [leptonIn, leptonOut] <;> abel

/-- The kinematics of the hard scattering of a radiative event: the target, the hard lepton line
of `leptonIn` and `leptonOut`, the hadronic final state, and the true momentum transfer
`trueMomentumTransfer`. -/
@[simps]
def hardKinematics (l : EmissionLine) : DisKinematics V where
  p := e.p
  pPrime := e.pX
  k := e.leptonIn l
  kPrime := e.leptonOut l
  q := e.trueMomentumTransfer
  hq := by rw [trueMomentumTransfer_def, leptonIn_sub_leptonOut_eq_pX_sub_p]

/-- The true invariants of a radiative event whose photon was radiated by the line `l`: the
invariants of its hard scattering. -/
@[simps]
def trueInvariants (g : Bilin V) (l : EmissionLine) : TrueInvariants where
  x := (e.hardKinematics l).xBj g
  Q2 := (e.hardKinematics l).Q2 g
  y := (e.hardKinematics l).yInel g

/-- An exact measurement of the true invariants returns the canonical invariants of the hard
scattering. -/
theorem trueInvariants_toReconstructedInvariants_eq_xBj_Q2_yInel (g : Bilin V) (l : EmissionLine) :
    (e.trueInvariants g l).toReconstructedInvariants =
      ⟨(e.hardKinematics l).xBj g, (e.hardKinematics l).Q2 g, (e.hardKinematics l).yInel g⟩ := by
  ext <;> simp

/-- The true virtuality is `-q²`, for the true momentum transfer `q = p_X - p`. -/
theorem trueInvariants_Q2_eq_neg_apply_pX_sub_p (g : Bilin V) (l : EmissionLine) :
    (e.trueInvariants g l).Q2 = -g (e.pX - e.p) (e.pX - e.p) := by
  rw [trueInvariants_Q2, DisKinematics.Q2_def, hardKinematics_q, trueMomentumTransfer_def]

/-- The hard scattering's hadronic invariant mass squared is `p_X²` for either emission line. -/
@[simp] theorem hardKinematics_W2 (g : Bilin V) (l : EmissionLine) :
    (e.hardKinematics l).W2 g = g e.pX e.pX := by
  rw [DisKinematics.W2, hardKinematics_p, hardKinematics_q,
    trueMomentumTransfer_def, add_sub_cancel]

/-- For a symmetric form, the hadronic invariant mass squared is at least the target mass
squared exactly when the true virtuality is at most twice the target-transfer pairing. -/
theorem apply_p_self_le_apply_pX_self_iff_trueInvariants_Q2_le_two_mul_apply_pX_sub_p
    (g : Bilin V) (hg : g.IsSymm) (l : EmissionLine) :
    g e.p e.p ≤ g e.pX e.pX ↔ (e.trueInvariants g l).Q2 ≤ 2 * g e.p (e.pX - e.p) := by
  simpa [DisKinematics.M2_def] using (e.hardKinematics l).M2_le_W2_iff_Q2_le_two_mul_pq g hg

/-- For a symmetric `g`, the hadronic invariant mass is `W² = p_X² = p² + 2 p·q - Q²`, for the
true momentum transfer `q = p_X - p` and the true virtuality `Q²`, whichever line radiates. -/
theorem apply_pX_self (g : Bilin V) (hg : g.IsSymm) (l : EmissionLine) :
    g e.pX e.pX = g e.p e.p + 2 * g e.p (e.pX - e.p) - (e.trueInvariants g l).Q2 := by
  simpa only [hardKinematics_W2, hardKinematics_p, hardKinematics_q,
    trueMomentumTransfer_def, ← trueInvariants_Q2] using (e.hardKinematics l).W2_eq_with_Q2 g hg

/-- The true Bjorken variable is `Q² / (2 p·q)`, for the true momentum transfer `q = p_X - p`. -/
theorem trueInvariants_x_eq_Q2_div_two_mul_apply_pX_sub_p (g : Bilin V) (l : EmissionLine) :
    (e.trueInvariants g l).x = (e.trueInvariants g l).Q2 / (2 * g e.p (e.pX - e.p)) := by
  rw [trueInvariants_x, trueInvariants_Q2, DisKinematics.xBj_def, hardKinematics_p,
    hardKinematics_q, trueMomentumTransfer_def]

/-- The true inelasticity is `p·q / p·k_hard`, for the true momentum transfer `q = p_X - p` and
the lepton momentum `k_hard` entering the hard scattering. -/
theorem trueInvariants_y_eq_div_leptonIn (g : Bilin V) (l : EmissionLine) :
    (e.trueInvariants g l).y = g e.p (e.pX - e.p) / g e.p (e.leptonIn l) := by
  rw [trueInvariants_y, DisKinematics.yInel_def, hardKinematics_p, hardKinematics_q,
    hardKinematics_k, trueMomentumTransfer_def]

/-- The true inelasticity is that of the true momentum transfer `p_X - p` from the lepton
`leptonIn l` entering the hard scattering. -/
theorem trueInvariants_y_eq_ofTransfer_y (g : Bilin V) (l : EmissionLine) :
    (e.trueInvariants g l).y =
      (ReconstructedInvariants.ofTransfer g (e.leptonIn l) e.p (e.pX - e.p)).y := by
  rw [ReconstructedInvariants.ofTransfer_y, trueInvariants_y_eq_div_leptonIn]

/-! ### Change of frame -/

section Map

variable {W : Type} [AddCommGroup W] {F : Type*} [FunLike F V W] [AddMonoidHomClass F V W]

omit [Module ℝ V] in
/-- The radiative event whose momenta are the images of those of `e` under an additive map `f`,
such as a change of frame; momentum conservation is carried along. Its body is not exposed
outside this module; the projections `map_k`, `map_p`, `map_kPrime`, `map_photon` and `map_pX`
characterize it. -/
@[no_expose] def map (f : F) : RadiativeEvent W where
  k := f e.k
  p := f e.p
  kPrime := f e.kPrime
  photon := f e.photon
  pX := f e.pX
  conservation := by simp only [← map_add, e.conservation]

omit [Module ℝ V] in
/-- The incoming lepton of the image of an event. -/
@[simp] theorem map_k (f : F) : (e.map f).k = f e.k := (rfl)

omit [Module ℝ V] in
/-- The target of the image of an event. -/
@[simp] theorem map_p (f : F) : (e.map f).p = f e.p := (rfl)

omit [Module ℝ V] in
/-- The scattered lepton of the image of an event. -/
@[simp] theorem map_kPrime (f : F) : (e.map f).kPrime = f e.kPrime := (rfl)

omit [Module ℝ V] in
/-- The photon of the image of an event. -/
@[simp] theorem map_photon (f : F) : (e.map f).photon = f e.photon := (rfl)

omit [Module ℝ V] in
/-- The hadronic final state of the image of an event. -/
@[simp] theorem map_pX (f : F) : (e.map f).pX = f e.pX := (rfl)

omit [Module ℝ V] in
/-- Carrying an event along the identity leaves it unchanged. -/
@[simp] theorem map_id : e.map (AddMonoidHom.id V) = e := by
  ext <;> simp

omit [Module ℝ V] in
/-- Carrying an event along `f` and then along `f'` is carrying it along their composite, so
two successive changes of frame merge into one. It is not `@[simp]`: the composite is a bare
`→+`, so merging first would stop the frame-independence `_map` lemmas for isometries, such as
`trueInvariants_map`, from firing on each layer. -/
theorem map_map {U : Type} [AddCommGroup U] {G : Type*} [FunLike G W U]
    [AddMonoidHomClass G W U] (f : F) (f' : G) :
    (e.map f).map f' = e.map ((f' : W →+ U).comp (f : V →+ W)) := by
  ext <;> simp

/-- Carrying an event along the identity isometry of a bilinear form leaves it unchanged. -/
@[simp] theorem map_isometryId (g : Bilin V) : e.map (LinearMap.BilinForm.Isometry.id g) = e := by
  ext <;> simp

/-- Carrying an event along an isometry `f` and then along an isometry `f'` is carrying it along
the composite isometry `f'.comp f`, so two successive changes of Lorentz frame merge into one
(`Lorentz.Vector.actionIsometry_mul`). It is not `@[simp]`, like `map_map`, so that the
frame-independence `_map` lemmas fire on each layer. -/
theorem map_isometryComp [Module ℝ W] {U : Type} [AddCommGroup U] [Module ℝ U] {g : Bilin V}
    {h : Bilin W} {k : Bilin U} (f : g →bᵢ h) (f' : h →bᵢ k) :
    (e.map f).map f' = e.map (f'.comp f) := by
  ext <;> simp

omit [Module ℝ V] in
/-- The hard incoming lepton of the image of an event is the image of its hard incoming lepton. -/
@[simp] theorem leptonIn_map (f : F) (l : EmissionLine) :
    (e.map f).leptonIn l = f (e.leptonIn l) := by
  cases l <;> simp

omit [Module ℝ V] in
/-- The hard outgoing lepton of the image of an event is the image of its hard outgoing lepton. -/
@[simp] theorem leptonOut_map (f : F) (l : EmissionLine) :
    (e.map f).leptonOut l = f (e.leptonOut l) := by
  cases l <;> simp

/-- **Frame independence of the true invariants.** The true invariants of a radiative event are
unchanged when all its momenta are carried along an isometry `f : g →bᵢ h` of the bilinear
forms, whichever line radiates. For the Minkowski product this is their invariance under the
Lorentz group, whose action is such an isometry by the invariance of the Minkowski product. -/
@[simp] theorem trueInvariants_map [Module ℝ W] {g : Bilin V} {h : Bilin W} (f : g →bᵢ h)
    (l : EmissionLine) : (e.map f).trueInvariants h l = e.trueInvariants g l := by
  ext
  · simp only [trueInvariants_x_eq_Q2_div_two_mul_apply_pX_sub_p,
      trueInvariants_Q2_eq_neg_apply_pX_sub_p, map_p, map_pX, ← map_sub, f.map_app]
  · simp only [trueInvariants_Q2_eq_neg_apply_pX_sub_p, map_p, map_pX, ← map_sub, f.map_app]
  · simp only [trueInvariants_y_eq_div_leptonIn, leptonIn_map, map_p, map_pX, ← map_sub,
      f.map_app]

end Map

/-! ### The hadronic method -/

section Hadronic

variable (g : Bilin V)

/-- The hadronic method reconstructs the true virtuality whichever line radiates, since the hard
lepton line transfers exactly `p_X - p` to the hadrons (`leptonIn_sub_leptonOut_eq_pX_sub_p`). -/
theorem hadronicMethod_Q2_eq_trueInvariants_Q2 (l : EmissionLine) :
    (hadronicMethod g e.k e.p e.pX).Q2 = (e.trueInvariants g l).Q2 := by
  rw [hadronicMethod_Q2, trueInvariants_Q2_eq_neg_apply_pX_sub_p]

/-- The hadronic method reconstructs the true Bjorken variable whichever line radiates. -/
theorem hadronicMethod_x_eq_trueInvariants_x (l : EmissionLine) :
    (hadronicMethod g e.k e.p e.pX).x = (e.trueInvariants g l).x := by
  rw [hadronicMethod_x, trueInvariants_x_eq_Q2_div_two_mul_apply_pX_sub_p,
    trueInvariants_Q2_eq_neg_apply_pX_sub_p]

/-- The `(x, Q²)` shift of the hadronic method vanishes whichever line radiates. -/
theorem shiftXQ2_hadronicMethod_eq_zero (l : EmissionLine) :
    (hadronicMethod g e.k e.p e.pX).shiftXQ2 (e.trueInvariants g l) = 0 :=
  ReconstructedInvariants.shiftXQ2_eq_zero_iff.2
    ⟨e.hadronicMethod_x_eq_trueInvariants_x g l, e.hadronicMethod_Q2_eq_trueInvariants_Q2 g l⟩

/-- The hadronic method is exact for final-state radiation. -/
theorem hadronicMethod_eq_trueInvariants_finalState :
    hadronicMethod g e.k e.p e.pX =
      (e.trueInvariants g .finalState).toReconstructedInvariants := by
  ext
  · rw [TrueInvariants.toReconstructedInvariants_x]
    exact e.hadronicMethod_x_eq_trueInvariants_x g .finalState
  · rw [TrueInvariants.toReconstructedInvariants_Q2]
    exact e.hadronicMethod_Q2_eq_trueInvariants_Q2 g .finalState
  · rw [hadronicMethod_y, TrueInvariants.toReconstructedInvariants_y,
      trueInvariants_y_eq_div_leptonIn, leptonIn_finalState]

end Hadronic

/-! ### The Sigma inelasticity -/

section SigmaInelasticity

variable {e} (g : Bilin V)

omit [Module ℝ V] in
/-- Initial-state emission leaves the hard lepton line with the momentum `k - ℓ` that the target
and the measured final state `p_X`, `k'` balance. -/
theorem p_add_leptonIn_initialState_eq_pX_add_kPrime :
    e.p + e.leptonIn .initialState = e.pX + e.kPrime := by
  rw [leptonIn_initialState, ← add_sub_assoc, add_comm e.p, e.conservation]
  abel

/-- The Sigma method recovers the true inelasticity after any initial-state emission: the
denominator `p·(p_X - p) + p·k'` of `y_Σ` is `p·(k - ℓ)`, the projection of the lepton momentum
that enters the hard scattering. -/
theorem sigmaMethod_y_eq_trueInvariants_y_initialState :
    (sigmaMethod g e.k e.p e.kPrime e.pX).y = (e.trueInvariants g .initialState).y := by
  rw [trueInvariants_y]
  refine sigmaMethod_y_eq_yInel g _ _ _ _ _ (e.hardKinematics_p _)
    ((e.hardKinematics_kPrime _).trans e.leptonOut_initialState) ?_
  rw [hardKinematics_k]
  exact e.p_add_leptonIn_initialState_eq_pX_add_kPrime

end SigmaInelasticity

/-! ### Without a photon, every method is exact -/

section BornLimit

variable {e} (g : Bilin V) (l : EmissionLine)

omit [Module ℝ V] in
/-- Without a photon, the hard scattering is entered by the beam lepton `k`. -/
theorem leptonIn_of_photon_eq_zero (h : e.photon = 0) : e.leptonIn l = e.k := by
  cases l <;> simp [h]

omit [Module ℝ V] in
/-- Without a photon, the hard scattering is left by the scattered lepton `k'`. -/
theorem leptonOut_of_photon_eq_zero (h : e.photon = 0) : e.leptonOut l = e.kPrime := by
  cases l <;> simp [h]

omit [Module ℝ V] in
/-- Without a photon, the hard scattering does not depend on the emission line. -/
theorem hardKinematics_eq_of_photon_eq_zero (h : e.photon = 0) :
    e.hardKinematics l = e.hardKinematics .finalState := by
  ext <;> simp [leptonIn_of_photon_eq_zero, leptonOut_of_photon_eq_zero, h]

/-- Without a photon, the true invariants do not depend on the emission line. -/
theorem trueInvariants_eq_of_photon_eq_zero (h : e.photon = 0) :
    e.trueInvariants g l = e.trueInvariants g .finalState := by
  simp only [trueInvariants, hardKinematics_eq_of_photon_eq_zero l h]

/-- Without a photon, the electron method returns the true invariants. -/
theorem electronMethod_eq_trueInvariants_of_photon_eq_zero (h : e.photon = 0) :
    electronMethod g e.k e.p e.kPrime = (e.trueInvariants g l).toReconstructedInvariants := by
  rw [trueInvariants_toReconstructedInvariants_eq_xBj_Q2_yInel, ← electronMethod_eq_xBj_Q2_yInel,
    hardKinematics_k, hardKinematics_p, hardKinematics_kPrime, leptonIn_of_photon_eq_zero l h,
    leptonOut_of_photon_eq_zero l h]

/-- Without a photon, the electron method returns the true virtuality. -/
theorem electronMethod_Q2_eq_trueInvariants_Q2_of_photon_eq_zero (h : e.photon = 0) :
    (electronMethod g e.k e.p e.kPrime).Q2 = (e.trueInvariants g l).Q2 := by
  rw [electronMethod_eq_trueInvariants_of_photon_eq_zero g l h,
    TrueInvariants.toReconstructedInvariants_Q2]

/-- Without a photon, the hadronic method returns the true invariants. -/
theorem hadronicMethod_eq_trueInvariants_of_photon_eq_zero (h : e.photon = 0) :
    hadronicMethod g e.k e.p e.pX = (e.trueInvariants g l).toReconstructedInvariants := by
  rw [trueInvariants_eq_of_photon_eq_zero g l h]
  exact e.hadronicMethod_eq_trueInvariants_finalState g

/-- Without a photon, the Sigma method returns the true invariants. -/
theorem sigmaMethod_eq_trueInvariants_of_photon_eq_zero (h : e.photon = 0)
    (hpk : g e.p e.k ≠ 0) :
    sigmaMethod g e.k e.p e.kPrime e.pX = (e.trueInvariants g l).toReconstructedInvariants := by
  have hQ := electronMethod_Q2_eq_trueInvariants_Q2_of_photon_eq_zero g l h
  have hy : (sigmaMethod g e.k e.p e.kPrime e.pX).y = (e.trueInvariants g l).y := by
    rw [trueInvariants_eq_of_photon_eq_zero g l h,
      ← trueInvariants_eq_of_photon_eq_zero g .initialState h]
    exact sigmaMethod_y_eq_trueInvariants_y_initialState g
  ext
  · rw [sigmaMethod_x_eq_Q2_div, sigmaMethod_Q2, hy, hQ, TrueInvariants.toReconstructedInvariants_x,
      trueInvariants_x_eq_Q2_div_two_mul_apply_pX_sub_p, trueInvariants_y_eq_div_leptonIn,
      leptonIn_of_photon_eq_zero l h, mul_assoc,
      mul_div_cancel₀ _ hpk]
  · rw [sigmaMethod_Q2, hQ, TrueInvariants.toReconstructedInvariants_Q2]
  · rw [hy, TrueInvariants.toReconstructedInvariants_y]

/-- Without a photon, the mixed method returns the true invariants. -/
theorem mixedMethod_eq_trueInvariants_of_photon_eq_zero (h : e.photon = 0) :
    mixedMethod g e.k e.p e.kPrime e.pX = (e.trueInvariants g l).toReconstructedInvariants := by
  have hQ := electronMethod_Q2_eq_trueInvariants_Q2_of_photon_eq_zero g l h
  have hy : (hadronicMethod g e.k e.p e.pX).y = (e.trueInvariants g l).y := by
    rw [hadronicMethod_eq_trueInvariants_of_photon_eq_zero g l h,
      TrueInvariants.toReconstructedInvariants_y]
  ext
  · rw [mixedMethod_x, hQ, TrueInvariants.toReconstructedInvariants_x,
      trueInvariants_x_eq_Q2_div_two_mul_apply_pX_sub_p]
  · rw [mixedMethod_Q2, hQ, TrueInvariants.toReconstructedInvariants_Q2]
  · rw [mixedMethod_y, hy, TrueInvariants.toReconstructedInvariants_y]

end BornLimit

/-! ### With `p·ℓ = 0`, the mixed and Sigma methods agree with the electron method -/

section ApplyPhotonEqZero

variable {e} (g : Bilin V)

/-- For a photon with `p·ℓ = 0` the energy transfer to the hadrons is that of the lepton line,
`p·(p_X - p) = p·(k - k')`. -/
theorem apply_pX_sub_p_of_apply_photon_eq_zero (h : g e.p e.photon = 0) :
    g e.p (e.pX - e.p) = g e.p (e.k - e.kPrime) := by
  rw [pX_sub_p_eq_k_sub_kPrime_sub_photon, map_sub _ (e.k - e.kPrime), h, sub_zero]

/-- For a photon with `p·ℓ = 0` the mixed method returns the electron-method invariants. -/
theorem mixedMethod_eq_electronMethod_of_apply_photon_eq_zero (h : g e.p e.photon = 0) :
    mixedMethod g e.k e.p e.kPrime e.pX = electronMethod g e.k e.p e.kPrime := by
  have hν := apply_pX_sub_p_of_apply_photon_eq_zero g h
  ext
  · rw [mixedMethod_x, hν, electronMethod_x_eq_Q2_div_two_mul_apply]
  · rw [mixedMethod_Q2]
  · rw [mixedMethod_y, hadronicMethod_y, hν, electronMethod_y]

/-- For a photon with `p·ℓ = 0` and `p·k ≠ 0` the Sigma method returns the electron-method
invariants: the denominator `p·(p_X - p) + p·k'` of `y_Σ` is then `p·k`. -/
theorem sigmaMethod_eq_electronMethod_of_apply_photon_eq_zero (h : g e.p e.photon = 0)
    (hpk : g e.p e.k ≠ 0) :
    sigmaMethod g e.k e.p e.kPrime e.pX = electronMethod g e.k e.p e.kPrime := by
  have hy : (sigmaMethod g e.k e.p e.kPrime e.pX).y = (electronMethod g e.k e.p e.kPrime).y := by
    rw [sigmaMethod_y, apply_pX_sub_p_of_apply_photon_eq_zero g h, ← map_add, sub_add_cancel,
      electronMethod_y]
  ext
  · rw [sigmaMethod_x_eq_Q2_div, hy, sigmaMethod_Q2, electronMethod_x_eq_Q2_div g _ _ _ hpk]
  · rw [sigmaMethod_Q2]
  · exact hy

end ApplyPhotonEqZero

/-! ### The true invariants in terms of the measured lepton transfer -/

/-- For a symmetric `g` and a real photon, `ℓ² = 0`, the true virtuality equals the
electron-method virtuality plus `2 q_e·ℓ`, for the lepton momentum transfer `q_e = k - k'`,
whichever line radiates. -/
theorem trueInvariants_Q2_eq_electronMethod_Q2_add {g : Bilin V} (hg : g.IsSymm)
    (l : EmissionLine) (hl : g e.photon e.photon = 0) :
    (e.trueInvariants g l).Q2 =
      (electronMethod g e.k e.p e.kPrime).Q2 + 2 * g (e.k - e.kPrime) e.photon := by
  rw [trueInvariants_Q2_eq_neg_apply_pX_sub_p, pX_sub_p_eq_k_sub_kPrime_sub_photon,
    electronMethod_Q2]
  simp only [map_sub, LinearMap.sub_apply, hl, hg.eq e.photon]
  ring

/-- The true Bjorken variable is `Q² / (2 (p·q_e - p·ℓ))`, for the lepton momentum transfer
`q_e = k - k'`, whichever line radiates. -/
theorem trueInvariants_x_eq_Q2_div_two_mul_apply_k_sub_kPrime_sub (g : Bilin V)
    (l : EmissionLine) :
    (e.trueInvariants g l).x =
      (e.trueInvariants g l).Q2 / (2 * (g e.p (e.k - e.kPrime) - g e.p e.photon)) := by
  rw [trueInvariants_x_eq_Q2_div_two_mul_apply_pX_sub_p,
    e.pX_sub_p_eq_k_sub_kPrime_sub_photon, map_sub (g e.p)]

/-- The true inelasticity is the target contraction of the measured lepton transfer minus the
photon contraction, divided by the target contraction of the incoming hard lepton. The latter
excludes the photon only for initial-state emission. -/
theorem trueInvariants_y_eq_apply_k_sub_kPrime_sub_div (g : Bilin V) (l : EmissionLine) :
    (e.trueInvariants g l).y =
      (g e.p (e.k - e.kPrime) - g e.p e.photon) /
        (g e.p e.k - if l = .initialState then g e.p e.photon else 0) := by
  rw [trueInvariants_y_eq_div_leptonIn, e.pX_sub_p_eq_k_sub_kPrime_sub_photon, map_sub (g e.p)]
  cases l <;> simp [map_sub]

/-- For a symmetric bilinear form and a null photon, the true invariants of the constructed
event are determined by the target, measured lepton and photon momenta and the emission line.
The emission line enters only through the denominator of `y`. -/
@[simp] theorem trueInvariants_ofPhoton {g : Bilin V} (hg : g.IsSymm) (l : EmissionLine)
    {k p kPrime photon : V} (hll : g photon photon = 0) :
    let ν := g p (k - kPrime) - g p photon
    let Q2 := (electronMethod g k p kPrime).Q2 + 2 * g (k - kPrime) photon
    (ofPhoton k p kPrime photon).trueInvariants g l =
      ⟨Q2 / (2 * ν), Q2, ν / (g p k - if l = .initialState then g p photon else 0)⟩ := by
  dsimp only
  let e := ofPhoton k p kPrime photon
  have hQ2 := e.trueInvariants_Q2_eq_electronMethod_Q2_add hg l
    (by simpa only [e, ofPhoton_photon] using hll)
  ext
  · rw [trueInvariants_x_eq_Q2_div_two_mul_apply_k_sub_kPrime_sub, hQ2]
    simp only [e, ofPhoton_k, ofPhoton_p, ofPhoton_kPrime, ofPhoton_photon]
  · simpa only [e, ofPhoton_k, ofPhoton_p, ofPhoton_kPrime, ofPhoton_photon] using hQ2
  · simpa only [e, ofPhoton_k, ofPhoton_p, ofPhoton_kPrime, ofPhoton_photon] using
      e.trueInvariants_y_eq_apply_k_sub_kPrime_sub_div g l

/-! ### Initial-state radiation -/

section InitialState

variable {e} (g : Bilin V) {z : ℝ}

/-- After initial-state emission of the fraction `1 - z` of the incoming lepton momentum, the
hard lepton enters with `z k`. -/
theorem leptonIn_of_collinear_initialState (hcol : e.photon = (1 - z) • e.k) :
    e.leptonIn .initialState = z • e.k := by
  rw [leptonIn_initialState, hcol, sub_smul, one_smul, sub_sub_cancel]

/-- After initial-state emission of the fraction `1 - z` of the incoming lepton momentum, the
momentum transferred to the hadrons is `z k - k'`. -/
theorem pX_sub_p_of_collinear_initialState (hcol : e.photon = (1 - z) • e.k) :
    e.pX - e.p = z • e.k - e.kPrime := by
  rw [← e.leptonIn_sub_leptonOut_eq_pX_sub_p .initialState, leptonIn_of_collinear_initialState hcol,
    leptonOut_initialState]

/-- After initial-state emission of the fraction `1 - z` of the incoming lepton momentum, the
projection on the target of the momentum transferred to the hadrons is `p·(z k - k')`. -/
theorem apply_pX_sub_p_of_collinear_initialState (hcol : e.photon = (1 - z) • e.k) :
    g e.p (e.pX - e.p) = z * g e.p e.k - g e.p e.kPrime := by
  rw [pX_sub_p_of_collinear_initialState hcol, map_sub, map_smul, smul_eq_mul]

/-- After initial-state emission of the fraction `1 - z` of the incoming lepton momentum, the true
inelasticity is `y = p·(z k - k') / p·(z k)` in terms of the measured momenta. -/
theorem trueInvariants_y_of_collinear_initialState (hcol : e.photon = (1 - z) • e.k) :
    (e.trueInvariants g .initialState).y =
      (z * g e.p e.k - g e.p e.kPrime) / (z * g e.p e.k) := by
  rw [trueInvariants_y_eq_div_leptonIn, apply_pX_sub_p_of_collinear_initialState g hcol,
    leptonIn_of_collinear_initialState hcol, map_smul, smul_eq_mul]

/-- After exactly collinear initial-state emission of the fraction `1 - z` of the incoming lepton
momentum, the true virtuality is `Q² = z Q²_e + (1 - z) (z k² - k'²)` in terms of the
electron-method one. For nonzero `1 - z`, an on-shell photon forces `k² = 0`. Then
`Q² = z Q²_e - (1 - z) k'²`, giving `Q² = z Q²_e` for a massless scattered lepton. -/
theorem trueInvariants_Q2_of_collinear_initialState (hcol : e.photon = (1 - z) • e.k) :
    (e.trueInvariants g .initialState).Q2 = z * (electronMethod g e.k e.p e.kPrime).Q2 +
      (1 - z) * (z * g e.k e.k - g e.kPrime e.kPrime) := by
  rw [trueInvariants_Q2_eq_neg_apply_pX_sub_p, pX_sub_p_of_collinear_initialState hcol,
    LinearMap.BilinForm.apply_smul_sub_self, electronMethod_Q2]
  ring

/-- After exactly collinear initial-state emission of the fraction `1 - z` of the momentum of a
massless lepton, the true Bjorken variable is `x = z Q²_e / (2 p·(z k - k'))` in terms of the
measured momenta, for a massless scattered lepton. -/
theorem trueInvariants_x_of_collinear_initialState (hk : g e.k e.k = 0)
    (hk' : g e.kPrime e.kPrime = 0) (hcol : e.photon = (1 - z) • e.k) :
    (e.trueInvariants g .initialState).x =
      z * (electronMethod g e.k e.p e.kPrime).Q2 / (2 * (z * g e.p e.k - g e.p e.kPrime)) := by
  rw [trueInvariants_x_eq_Q2_div_two_mul_apply_pX_sub_p,
    trueInvariants_Q2_of_collinear_initialState g hcol, hk, hk',
    apply_pX_sub_p_of_collinear_initialState g hcol]
  ring

/-- After exactly collinear initial-state emission of the fraction `1 - z > 0` of the momentum of
a massless incoming lepton, the electron method overestimates the virtuality, `Q² < Q²_e`, for a
scattered lepton of nonnegative mass squared and a positive electron-method virtuality `Q²_e`. -/
theorem trueInvariants_Q2_lt_electronMethod_Q2_of_collinear_initialState (hk : g e.k e.k = 0)
    (hk' : 0 ≤ g e.kPrime e.kPrime) (hcol : e.photon = (1 - z) • e.k) (hz1 : z < 1)
    (hQ : 0 < (electronMethod g e.k e.p e.kPrime).Q2) :
    (e.trueInvariants g .initialState).Q2 < (electronMethod g e.k e.p e.kPrime).Q2 := by
  have h := trueInvariants_Q2_of_collinear_initialState g hcol
  rw [hk] at h
  nlinarith

/-- After exactly collinear initial-state emission, the electron-method inelasticity satisfies
`1 - y_e = z (1 - y)` in terms of the true inelasticity `y`. -/
theorem one_sub_electronMethod_y_of_collinear_initialState (hcol : e.photon = (1 - z) • e.k)
    (hz : z ≠ 0) (hpk : g e.p e.k ≠ 0) :
    1 - (electronMethod g e.k e.p e.kPrime).y =
      z * (1 - (e.trueInvariants g .initialState).y) := by
  rw [trueInvariants_y_of_collinear_initialState g hcol, electronMethod_y, map_sub]
  field_simp
  ring

/-- After exactly collinear initial-state emission, for massless leptons (`k² = k'² = 0`), the
electron method returns the Bjorken variable `x_e = x y / (1 - z (1 - y))` in terms of the true
`x` and `y`. -/
theorem electronMethod_x_of_collinear_initialState (hk : g e.k e.k = 0)
    (hk' : g e.kPrime e.kPrime = 0) (hcol : e.photon = (1 - z) • e.k)
    (hy : (e.trueInvariants g .initialState).y ≠ 0) :
    (electronMethod g e.k e.p e.kPrime).x =
      (e.trueInvariants g .initialState).x * (e.trueInvariants g .initialState).y /
        (1 - z * (1 - (e.trueInvariants g .initialState).y)) := by
  rw [trueInvariants_y_of_collinear_initialState g hcol] at hy
  have hz : z ≠ 0 := by
    rintro rfl
    exact hy (by rw [zero_mul, div_zero])
  have hzk : z * g e.p e.k - g e.p e.kPrime ≠ 0 := (div_ne_zero_iff.mp hy).1
  have hpk : g e.p e.k ≠ 0 := right_ne_zero_of_mul (div_ne_zero_iff.mp hy).2
  rw [← one_sub_electronMethod_y_of_collinear_initialState g hcol hz hpk, sub_sub_cancel,
    trueInvariants_x_of_collinear_initialState g hk hk' hcol,
    trueInvariants_y_of_collinear_initialState g hcol, electronMethod_x, electronMethod_y,
    electronMethod_Q2, map_sub (g e.p)]
  rcases eq_or_ne (g e.p e.k - g e.p e.kPrime) 0 with h | h
  · -- Here `p·q_e = 0`, so `x_e` and `y_e` both divide by zero and both sides are the junk
    -- value `0` of Lean's division.
    simp [h]
  · -- `p·(z k - k')` enters only through its ratio with itself.
    generalize z * g e.p e.k - g e.p e.kPrime = D at hzk ⊢
    field_simp

/-- After exactly collinear initial-state emission of the fraction `1 - z > 0` of the lepton
momentum, for massless leptons (`k² = k'² = 0`), the electron-method Bjorken variable differs from
a nonvanishing true one, in the physical region `0 < y < 1` of the true inelasticity. -/
theorem electronMethod_x_ne_trueInvariants_x_of_collinear_initialState (hk : g e.k e.k = 0)
    (hk' : g e.kPrime e.kPrime = 0) (hcol : e.photon = (1 - z) • e.k) (hz1 : z < 1)
    (hy0 : 0 < (e.trueInvariants g .initialState).y)
    (hy1 : (e.trueInvariants g .initialState).y < 1)
    (hx : (e.trueInvariants g .initialState).x ≠ 0) :
    (electronMethod g e.k e.p e.kPrime).x ≠ (e.trueInvariants g .initialState).x := by
  rw [electronMethod_x_of_collinear_initialState g hk hk' hcol hy0.ne']
  set x := (e.trueInvariants g .initialState).x
  set y := (e.trueInvariants g .initialState).y
  have hd : y < 1 - z * (1 - y) := by nlinarith
  rw [Ne, div_eq_iff (by linarith), mul_right_inj' hx]
  exact hd.ne

/-- After exactly collinear initial-state emission, the `(x, y)` shift of the electron method
does not vanish, under the hypotheses of
`electronMethod_x_ne_trueInvariants_x_of_collinear_initialState`. -/
theorem shiftXY_electronMethod_ne_zero_of_collinear_initialState (hk : g e.k e.k = 0)
    (hk' : g e.kPrime e.kPrime = 0) (hcol : e.photon = (1 - z) • e.k) (hz1 : z < 1)
    (hy0 : 0 < (e.trueInvariants g .initialState).y)
    (hy1 : (e.trueInvariants g .initialState).y < 1)
    (hx : (e.trueInvariants g .initialState).x ≠ 0) :
    (electronMethod g e.k e.p e.kPrime).shiftXY (e.trueInvariants g .initialState) ≠ 0 :=
  fun h => electronMethod_x_ne_trueInvariants_x_of_collinear_initialState g hk hk' hcol hz1 hy0
    hy1 hx (ReconstructedInvariants.shiftXY_eq_zero_iff.1 h).1

/-- The Sigma method recovers the true Bjorken variable after exactly collinear initial-state
emission, for massless leptons (`k² = k'² = 0`). With
`sigmaMethod_y_eq_trueInvariants_y_initialState`, the Sigma method is exact in `(x, y)`
(`shiftXY_sigmaMethod_eq_zero_of_collinear_initialState`). Its virtuality `Q²_Σ := Q²_e` is taken
from the electron method (`sigmaMethod`), and so exceeds the true `Q² = z Q²_e` for `z < 1` and
`Q²_e > 0` (`trueInvariants_Q2_lt_electronMethod_Q2_of_collinear_initialState`). The exactness of
`x` proved here depends on that choice: with `x_Σ = Q²_Σ / (2 (p·k) y_Σ)`
(`sigmaMethod_x_eq_Q2_div`) only one of `x` and `Q²` can be exact for `z ≠ 1` and `x ≠ 0`
(`shiftXQ2_ne_zero_or_shiftXY_ne_zero_initialState`), and the transverse-momentum
virtuality of Bassler and Bernardi, which gives the true `Q²`, would instead give `x_Σ = z x`
(`x_eq_mul_trueInvariants_x_initialState`). -/
theorem sigmaMethod_x_eq_trueInvariants_x_of_collinear_initialState (hk : g e.k e.k = 0)
    (hk' : g e.kPrime e.kPrime = 0) (hcol : e.photon = (1 - z) • e.k) (hpk : g e.p e.k ≠ 0) :
    (sigmaMethod g e.k e.p e.kPrime e.pX).x = (e.trueInvariants g .initialState).x := by
  rw [sigmaMethod_x_eq_Q2_div, sigmaMethod_Q2, sigmaMethod_y_eq_trueInvariants_y_initialState g,
    trueInvariants_x_of_collinear_initialState g hk hk' hcol,
    trueInvariants_y_of_collinear_initialState g hcol]
  field_simp

/-- After exactly collinear initial-state emission, for massless leptons (`k² = k'² = 0`), the
`(x, y)` shift of the Sigma method vanishes. -/
theorem shiftXY_sigmaMethod_eq_zero_of_collinear_initialState (hk : g e.k e.k = 0)
    (hk' : g e.kPrime e.kPrime = 0) (hcol : e.photon = (1 - z) • e.k) (hpk : g e.p e.k ≠ 0) :
    (sigmaMethod g e.k e.p e.kPrime e.pX).shiftXY (e.trueInvariants g .initialState) = 0 :=
  ReconstructedInvariants.shiftXY_eq_zero_iff.2
    ⟨sigmaMethod_x_eq_trueInvariants_x_of_collinear_initialState g hk hk' hcol hpk,
      sigmaMethod_y_eq_trueInvariants_y_initialState g⟩

/-- After initial-state emission of a photon carrying the fraction `1 - z` of the projection of
the incoming lepton momentum on the target, `p·ℓ = (1 - z) p·k`, the true virtuality and
inelasticity, closed with the nominal `2 p·k`, give `Q² / (2 (p·k) y) = z x` rather than the true
Bjorken variable `x = Q² / (2 p·(k - ℓ) y)`. The photon need not be collinear, and no mass-shell
condition is needed. -/
theorem trueInvariants_Q2_div_eq_mul_trueInvariants_x_initialState
    (hfrac : g e.p e.photon = (1 - z) * g e.p e.k) (hpk : g e.p e.k ≠ 0) :
    (e.trueInvariants g .initialState).Q2 /
        (2 * g e.p e.k * (e.trueInvariants g .initialState).y) =
      z * (e.trueInvariants g .initialState).x := by
  have hin : g e.p (e.leptonIn .initialState) = z * g e.p e.k := by
    rw [leptonIn_initialState, map_sub, hfrac]
    ring
  rw [trueInvariants_x_eq_Q2_div_two_mul_apply_pX_sub_p, trueInvariants_y_eq_div_leptonIn, hin]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rcases eq_or_ne (g e.p (e.pX - e.p)) 0 with h | h
    · simp [h]
    · field_simp

/-- After initial-state emission with `p·ℓ = (1 - z) p·k`, a reconstruction that closes
`x_r = Q²_r / (2 (p·k) y_r)` with the nominal beam momentum `k`, and whose `Q²_r` and `y_r` are
the true ones, returns `x_r = z x`. -/
theorem x_eq_mul_trueInvariants_x_initialState {r : ReconstructedInvariants}
    (hr : r.x = r.Q2 / (2 * g e.p e.k * r.y)) (hfrac : g e.p e.photon = (1 - z) * g e.p e.k)
    (hpk : g e.p e.k ≠ 0) (hQ : r.Q2 = (e.trueInvariants g .initialState).Q2)
    (hy : r.y = (e.trueInvariants g .initialState).y) :
    r.x = z * (e.trueInvariants g .initialState).x := by
  rw [hr, hQ, hy, trueInvariants_Q2_div_eq_mul_trueInvariants_x_initialState g hfrac hpk]

/-- No reconstruction at the nominal beam energy is exact in all of `x`, `Q²` and `y` after
initial-state radiation: if `x_r = Q²_r / (2 (p·k) y_r)` and the photon has `p·ℓ = (1 - z) p·k`,
then for `z ≠ 1` and a nonvanishing true Bjorken variable the `(x, Q²)` and `(x, y)` shifts do not
both vanish. This covers exactly collinear emission `ℓ = (1 - z) k` in particular. Exactness in all
three requires the radiatively reduced `2 p·(k - ℓ)` in place of `2 p·k`. -/
theorem shiftXQ2_ne_zero_or_shiftXY_ne_zero_initialState
    {r : ReconstructedInvariants} (hr : r.x = r.Q2 / (2 * g e.p e.k * r.y))
    (hfrac : g e.p e.photon = (1 - z) * g e.p e.k) (hz1 : z ≠ 1)
    (hx : (e.trueInvariants g .initialState).x ≠ 0) :
    r.shiftXQ2 (e.trueInvariants g .initialState) ≠ 0 ∨
      r.shiftXY (e.trueInvariants g .initialState) ≠ 0 := by
  by_contra! h
  obtain ⟨hrx, hQ⟩ := ReconstructedInvariants.shiftXQ2_eq_zero_iff.1 h.1
  have hy := (ReconstructedInvariants.shiftXY_eq_zero_iff.1 h.2).2
  rcases eq_or_ne (g e.p e.k) 0 with hpk | hpk
  · -- Here the nominal closure divides by zero and returns `x_r = 0`.
    rw [hpk, mul_zero, zero_mul, div_zero] at hr
    exact hx (hrx.symm.trans hr)
  · have hzx := x_eq_mul_trueInvariants_x_initialState g hr hfrac hpk hQ hy
    rw [hrx] at hzx
    exact hz1 (mul_right_cancel₀ hx (by rw [one_mul, ← hzx])).symm

/-- After initial-state emission with `p·ℓ = (1 - z) p·k` and `z ≠ 1`, the `(x, Q²)` shift of the
Sigma method does not vanish for a nonvanishing true Bjorken variable: its inelasticity is exact
after any initial-state emission (`sigmaMethod_y_eq_trueInvariants_y_initialState`), so an exact
`x` and `Q²` would make it exact in all three invariants. This covers exactly collinear emission
`ℓ = (1 - z) k`, after which its `(x, y)` shift does vanish for massless leptons
(`shiftXY_sigmaMethod_eq_zero_of_collinear_initialState`). -/
theorem shiftXQ2_sigmaMethod_ne_zero_initialState
    (hfrac : g e.p e.photon = (1 - z) * g e.p e.k) (hz1 : z ≠ 1)
    (hx : (e.trueInvariants g .initialState).x ≠ 0) :
    (sigmaMethod g e.k e.p e.kPrime e.pX).shiftXQ2 (e.trueInvariants g .initialState) ≠ 0 :=
  fun h => (shiftXQ2_ne_zero_or_shiftXY_ne_zero_initialState g
    (sigmaMethod_x_eq_Q2_div g e.k e.p e.kPrime e.pX) hfrac hz1 hx).elim (· h)
    (· (ReconstructedInvariants.shiftXY_eq_zero_iff.2
      ⟨(ReconstructedInvariants.shiftXQ2_eq_zero_iff.1 h).1,
        sigmaMethod_y_eq_trueInvariants_y_initialState g⟩))

end InitialState

/-! ### Final-state radiation -/

section FinalState

variable {e} {z : ℝ}

/-- Final-state emission of the fraction `1 - z` of the outgoing hard lepton momentum `k' + ℓ` is
equivalently `z ℓ = (1 - z) k'`, a condition on the measured momenta alone. -/
theorem photon_eq_smul_kPrime_add_photon_iff :
    e.photon = (1 - z) • (e.kPrime + e.photon) ↔ z • e.photon = (1 - z) • e.kPrime := by
  constructor <;> intro h <;> linear_combination (norm := module) h

/-- After final-state emission of the fraction `1 - z` of the outgoing hard lepton momentum, the
measured lepton keeps `k' = z (k' + ℓ)`. -/
theorem kPrime_eq_smul_leptonOut_of_collinear_finalState
    (hcol : e.photon = (1 - z) • (e.kPrime + e.photon)) :
    e.kPrime = z • e.leptonOut .finalState := by
  rw [leptonOut_finalState, smul_add, photon_eq_smul_kPrime_add_photon_iff.1 hcol]
  module

/-- After final-state emission of the fraction `1 - z ≠ 1` of the outgoing hard lepton momentum,
the hard lepton leaves with `k' / z`. -/
theorem leptonOut_of_collinear_finalState (hcol : e.photon = (1 - z) • (e.kPrime + e.photon))
    (hz : z ≠ 0) : e.leptonOut .finalState = z⁻¹ • e.kPrime := by
  rw [kPrime_eq_smul_leptonOut_of_collinear_finalState hcol, inv_smul_smul₀ hz]

/-- After final-state emission of the fraction `1 - z ≠ 1` of the outgoing hard lepton momentum,
the momentum transferred to the hadrons is `k - k' / z`. -/
theorem pX_sub_p_of_collinear_finalState (hcol : e.photon = (1 - z) • (e.kPrime + e.photon))
    (hz : z ≠ 0) : e.pX - e.p = e.k - z⁻¹ • e.kPrime := by
  rw [← e.leptonIn_sub_leptonOut_eq_pX_sub_p .finalState, leptonIn_finalState,
    leptonOut_of_collinear_finalState hcol hz]

/-- After exactly collinear final-state emission of the fraction `1 - z ≠ 1` of the outgoing hard
lepton momentum from a massless measured lepton (`k'² = 0`), the hard outgoing lepton is massless
too. -/
theorem apply_leptonOut_self_eq_zero_of_collinear_finalState (g : Bilin V)
    (hk' : g e.kPrime e.kPrime = 0) (hcol : e.photon = (1 - z) • (e.kPrime + e.photon))
    (hz : z ≠ 0) : g (e.leptonOut .finalState) (e.leptonOut .finalState) = 0 := by
  rw [kPrime_eq_smul_leptonOut_of_collinear_finalState hcol] at hk'
  simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, hz, false_or] using hk'

/-- After exactly collinear final-state emission, in which the photon carries the fraction
`1 - z` of the outgoing hard lepton momentum `k_out = k' + ℓ`, the electron method rescales the
virtuality by `z` up to the lepton masses: `Q²_e = z Q² - (1 - z) k² + z (1 - z) k_out²`. -/
theorem electronMethod_Q2_of_collinear_finalState (g : Bilin V)
    (hcol : e.photon = (1 - z) • (e.kPrime + e.photon)) :
    (electronMethod g e.k e.p e.kPrime).Q2 =
      z * (e.trueInvariants g .finalState).Q2 - (1 - z) * g e.k e.k +
        z * (1 - z) * g (e.leptonOut .finalState) (e.leptonOut .finalState) := by
  rw [electronMethod_Q2, trueInvariants_Q2_eq_neg_apply_pX_sub_p,
    ← e.leptonIn_sub_leptonOut_eq_pX_sub_p .finalState,
    leptonIn_finalState, kPrime_eq_smul_leptonOut_of_collinear_finalState hcol,
    LinearMap.BilinForm.apply_sub_smul_self]
  ring

/-- After exactly collinear final-state emission of the fraction `1 - z ≠ 1` of the outgoing hard
lepton momentum from a massless measured lepton (`k'² = 0`), the electron method rescales the
virtuality by `z` up to the mass of the incoming lepton: `Q²_e = z Q² - (1 - z) k²`, and
`Q²_e = z Q²` for a massless incoming lepton. -/
theorem electronMethod_Q2_of_collinear_finalState_of_apply_kPrime_self_eq_zero (g : Bilin V)
    (hk' : g e.kPrime e.kPrime = 0) (hcol : e.photon = (1 - z) • (e.kPrime + e.photon))
    (hz : z ≠ 0) :
    (electronMethod g e.k e.p e.kPrime).Q2 =
      z * (e.trueInvariants g .finalState).Q2 - (1 - z) * g e.k e.k := by
  rw [electronMethod_Q2_of_collinear_finalState g hcol,
    apply_leptonOut_self_eq_zero_of_collinear_finalState g hk' hcol hz, mul_zero, add_zero]

end FinalState

/-! ### Lines of events -/

section Lines

/-- The event `e + t δ`: every momentum of `e` displaced by `t` times the corresponding momentum
of `δ`. It conserves momentum because `e` and `δ` do. For a Born event `e` (`e.photon = 0`) it
carries the photon `t δ.photon`, so that `t ↦ e.addSMul δ t` is a line of radiative events
through `e` along which the shift of a reconstruction method is expanded. Its body is not
exposed outside this module; the projections `addSMul_k`, `addSMul_p`, `addSMul_kPrime`,
`addSMul_photon` and `addSMul_pX` characterize it. -/
@[no_expose] def addSMul (e δ : RadiativeEvent V) (t : ℝ) : RadiativeEvent V where
  k := e.k + t • δ.k
  p := e.p + t • δ.p
  kPrime := e.kPrime + t • δ.kPrime
  photon := e.photon + t • δ.photon
  pX := e.pX + t • δ.pX
  conservation := by
    linear_combination (norm := module) e.conservation + t • δ.conservation

variable (δ : RadiativeEvent V)

/-- The incoming lepton of `e + t δ`. -/
@[simp] theorem addSMul_k (t : ℝ) : (e.addSMul δ t).k = e.k + t • δ.k := (rfl)

/-- The target of `e + t δ`. -/
@[simp] theorem addSMul_p (t : ℝ) : (e.addSMul δ t).p = e.p + t • δ.p := (rfl)

/-- The scattered lepton of `e + t δ`. -/
@[simp] theorem addSMul_kPrime (t : ℝ) : (e.addSMul δ t).kPrime = e.kPrime + t • δ.kPrime := (rfl)

/-- The photon of `e + t δ`. -/
@[simp] theorem addSMul_photon (t : ℝ) : (e.addSMul δ t).photon = e.photon + t • δ.photon := (rfl)

/-- The hadronic final state of `e + t δ`. -/
@[simp] theorem addSMul_pX (t : ℝ) : (e.addSMul δ t).pX = e.pX + t • δ.pX := (rfl)

/-- The line of events through `e` passes through `e` at `t = 0`. -/
@[simp] theorem addSMul_zero : e.addSMul δ 0 = e := by
  ext <;> simp

/-- The lepton entering the hard scattering moves along the line with the events. -/
@[simp] theorem leptonIn_addSMul (l : EmissionLine) (t : ℝ) :
    (e.addSMul δ t).leptonIn l = e.leptonIn l + t • δ.leptonIn l := by
  cases l
  · simp only [leptonIn_initialState, addSMul_k, addSMul_photon]
    module
  · simp only [leptonIn_finalState, addSMul_k]

/-- The momentum transferred to the hadrons moves along the line with the events. -/
theorem addSMul_pX_sub_p (t : ℝ) :
    (e.addSMul δ t).pX - (e.addSMul δ t).p = e.pX - e.p + t • (δ.pX - δ.p) := by
  simp only [addSMul_pX, addSMul_p]
  module

/-- Along a line of events, the lepton momentum transfer `k - k'` is the hadronic one `p_X - p`
plus the photon, each displaced by `t` times the corresponding momentum of `δ`. -/
theorem addSMul_k_sub_kPrime (t : ℝ) :
    (e.addSMul δ t).k - (e.addSMul δ t).kPrime =
      e.pX - e.p + e.photon + t • (δ.pX - δ.p + δ.photon) := by
  rw [e.pX_sub_p_eq_k_sub_kPrime_sub_photon, δ.pX_sub_p_eq_k_sub_kPrime_sub_photon, addSMul_k,
    addSMul_kPrime]
  module

/-- Along a line of events, the true Bjorken variable is that of the true momentum transfer
`p_X - p` moved along `δ.pX - δ.p`, from the beam lepton `k` moved along `δ.k`: the `x` of a
momentum transfer does not depend on the lepton, so this is
`hadronicMethod_x_eq_trueInvariants_x` along the line. -/
theorem trueInvariants_x_addSMul (g : Bilin V) (l : EmissionLine) (t : ℝ) :
    ((e.addSMul δ t).trueInvariants g l).x =
      (ReconstructedInvariants.ofTransfer g (e.k + t • δ.k) (e.p + t • δ.p)
        (e.pX - e.p + t • (δ.pX - δ.p))).x := by
  rw [← hadronicMethod_x_eq_trueInvariants_x _ g l, hadronicMethod_eq_ofTransfer, addSMul_k,
    addSMul_pX_sub_p, addSMul_p]

/-- Along a line of events, the true virtuality is that of the true momentum transfer
`p_X - p` moved along `δ.pX - δ.p`, from the beam lepton `k` moved along `δ.k`: the `Q²` of a
momentum transfer does not depend on the lepton, so this is
`hadronicMethod_Q2_eq_trueInvariants_Q2` along the line. -/
theorem trueInvariants_Q2_addSMul (g : Bilin V) (l : EmissionLine) (t : ℝ) :
    ((e.addSMul δ t).trueInvariants g l).Q2 =
      (ReconstructedInvariants.ofTransfer g (e.k + t • δ.k) (e.p + t • δ.p)
        (e.pX - e.p + t • (δ.pX - δ.p))).Q2 := by
  rw [← hadronicMethod_Q2_eq_trueInvariants_Q2 _ g l, hadronicMethod_eq_ofTransfer, addSMul_k,
    addSMul_pX_sub_p, addSMul_p]

/-- Along a line of events, the true inelasticity is that of the true momentum transfer
`p_X - p` moved along `δ.pX - δ.p`, from the lepton `leptonIn l` moved along `δ.leptonIn l`. -/
theorem trueInvariants_y_addSMul (g : Bilin V) (l : EmissionLine) (t : ℝ) :
    ((e.addSMul δ t).trueInvariants g l).y =
      (ReconstructedInvariants.ofTransfer g (e.leptonIn l + t • δ.leptonIn l) (e.p + t • δ.p)
        (e.pX - e.p + t • (δ.pX - δ.p))).y := by
  rw [trueInvariants_y_eq_ofTransfer_y, leptonIn_addSMul, addSMul_pX_sub_p, addSMul_p]

end Lines

end RadiativeEvent

end Kinematics
end DIS
end Scattering
end QFT
end EpsilonEridani
