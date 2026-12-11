/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Analysis.Calculus.Deriv.BilinearForm
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Radiative
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The first-order shift of the reconstructed invariants

Without a photon every covariant reconstruction method returns the true invariants
(`RadiativeEvent.electronMethod_eq_trueInvariants_of_photon_eq_zero` and its analogues), so the
shift of a method vanishes on Born events. This module computes the first term of its expansion
about a Born event: the derivative of the shift along a line of radiative events through it.

Radiative events form a linear family, since the conservation law `k + p = k' + ℓ + p_X` is
linear, so a Born event `e` (with `e.photon = 0`) and a second event `δ` give the line of events
`e.addSMul δ t = e + t δ`, along which the photon momentum `t δ.photon` grows from zero while the
other momenta recoil as `δ` prescribes. Along every such line the shift is differentiable at the
Born event wherever `p·q ≠ 0`, and `p·k ≠ 0` where the inelasticity enters, and its derivative
depends on `δ` only through the photon direction `δ.photon`: the recoil of the beams, the
scattered lepton and the hadrons drops out at first order. In terms of the
Born momentum transfer `q = p_X - p`, the target momentum `p`, the incoming lepton `k`, the Born
invariants `x` and `y`, and `ℓ = δ.photon`, the first-order shifts are as follows, with
`q·ℓ + ℓ·q` written for `g q ℓ + g ℓ q` (that is `2 q·ℓ` for a symmetric form).

* the electron method: `-(q·ℓ + ℓ·q + 2 x p·ℓ) / (2 p·q)` in `x`, `-(q·ℓ + ℓ·q)` in `Q²`, and
  `(1 - y) p·ℓ / p·k` in `y` after initial-state and `p·ℓ / p·k` after final-state emission;
* the hadronic method, which is exact in `x` and `Q²`: `-y p·ℓ / p·k` in `y` after initial-state
  and `0` after final-state emission;
* the Sigma method: `-(q·ℓ + ℓ·q) / (2 p·q) - x p·ℓ / p·k` in `x`, `-(q·ℓ + ℓ·q)` in `Q²`, and `0`
  in `y` after initial-state and `y p·ℓ / p·k` after final-state emission;
* the mixed method: `-(q·ℓ + ℓ·q) / (2 p·q)` in `x`, `-(q·ℓ + ℓ·q)` in `Q²`, and `-y p·ℓ / p·k`
  in `y` after initial-state and `0` after final-state emission.

The shifts in `x` and `Q²` do not depend on which line radiates, because the true `x` and `Q²` are
those of the momentum transfer `p_X - p` whichever line radiates; only the true `y` does. For an
initial-state photon along the incoming lepton, `ℓ = k`, and massless leptons,
`q·ℓ + ℓ·q = -Q²`, so the Sigma entry in `x` vanishes, the first-order trace of the exactness
`RadiativeEvent.shiftXY_sigmaMethod_eq_zero_of_collinear_initialState`, while the electron entry
is `x (1 - 1/y)`, the derivative in the emitted fraction `1 - z` at `z = 1` of
`x_e = x y / (1 - z (1 - y))` (`RadiativeEvent.electronMethod_x_of_collinear_initialState`).

## Main definitions

* `RadiativeEvent.addSMul`: the event `e + t δ`, for events `e` and `δ` and a real `t`.

## Main statements

* `ReconstructedInvariants.hasDerivAt_ofTransfer_x` and its analogues for `Q²` and `y`: the
  first-order variation of the invariants of a momentum transfer moved along lines.
* `RadiativeEvent.hasDerivAt_trueInvariants_x_addSMul` and its analogues for `Q²` and `y`: the
  first-order variation of the true invariants along a line of events.
* `RadiativeEvent.hasDerivAt_shiftXQ2_electronMethod_addSMul`,
  `RadiativeEvent.hasDerivAt_shiftXY_electronMethod_addSMul_initialState`,
  `RadiativeEvent.hasDerivAt_shiftXY_electronMethod_addSMul_finalState`: the first-order shift of
  the electron method.
* `RadiativeEvent.hasDerivAt_shiftXY_hadronicMethod_addSMul_initialState`: the first-order shift
  of the hadronic method, which is exact in `(x, Q²)` for any emission
  (`RadiativeEvent.shiftXQ2_hadronicMethod_eq_zero`) and exact for final-state emission
  (`RadiativeEvent.hadronicMethod_eq_trueInvariants_finalState`).
* `RadiativeEvent.hasDerivAt_shiftXQ2_sigmaMethod_addSMul`,
  `RadiativeEvent.hasDerivAt_shiftXY_sigmaMethod_addSMul_initialState`,
  `RadiativeEvent.hasDerivAt_shiftXY_sigmaMethod_addSMul_finalState`: the first-order shift of the
  Sigma method.
* `RadiativeEvent.hasDerivAt_shiftXQ2_mixedMethod_addSMul`,
  `RadiativeEvent.hasDerivAt_shiftXY_mixedMethod_addSMul_initialState`,
  `RadiativeEvent.hasDerivAt_shiftXY_mixedMethod_addSMul_finalState`: the first-order shift of the
  mixed method.

## References

* A. Kwiatkowski, H. Spiesberger and H.-J. Möhring, *HERACLES: an event generator for ep
  interactions at HERA energies including radiative processes*, Comput. Phys. Commun. **69**
  (1992) 155, for the shifted kinematics of the radiative event.
* U. Bassler and G. Bernardi, *On the kinematic reconstruction of deep inelastic scattering at
  HERA: the Σ method*, Nucl. Instrum. Meth. A **361** (1995) 197, arXiv:hep-ex/9412004, for the
  sensitivity of the reconstruction methods to radiation.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Kinematics

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-! ### The invariants of a momentum transfer along lines -/

namespace ReconstructedInvariants

variable (g : Bilin V) (k p q dk dp dq : V)

/-- The first-order variation of the virtuality of a momentum transfer moved along a line:
`d(-q²) = -(q·dq + dq·q)`. -/
theorem hasDerivAt_ofTransfer_Q2 :
    HasDerivAt (fun t : ℝ => (ofTransfer g (k + t • dk) (p + t • dp) (q + t • dq)).Q2)
      (-(g q dq + g dq q)) 0 := by
  simp only [ofTransfer_Q2]
  simpa using (g.hasDerivAt_apply_add_smul_add_smul q dq q dq 0).fun_neg

/-- The first-order variation of the inelasticity of a momentum transfer moved along a line,
`dy = (d(p·q) - y d(p·k)) / (p·k)`. -/
theorem hasDerivAt_ofTransfer_y (hpk : g p k ≠ 0) :
    HasDerivAt (fun t : ℝ => (ofTransfer g (k + t • dk) (p + t • dp) (q + t • dq)).y)
      ((g p dq + g dp q - (ofTransfer g k p q).y * (g p dk + g dp k)) / g p k) 0 := by
  have hq := g.hasDerivAt_apply_add_smul_add_smul p dp q dq 0
  have hk := g.hasDerivAt_apply_add_smul_add_smul p dp k dk 0
  simp only [zero_smul, add_zero] at hq hk
  simp only [ofTransfer_y]
  refine (hq.fun_div hk ?_).congr_deriv ?_
  · simpa using hpk
  · simp only [zero_smul, add_zero]
    field_simp

/-- The first-order variation of the Bjorken variable of a momentum transfer moved along a line,
`dx = (dQ² - 2 x d(p·q)) / (2 p·q)`. -/
theorem hasDerivAt_ofTransfer_x (hpq : g p q ≠ 0) :
    HasDerivAt (fun t : ℝ => (ofTransfer g (k + t • dk) (p + t • dp) (q + t • dq)).x)
      ((-(g q dq + g dq q) - 2 * (ofTransfer g k p q).x * (g p dq + g dp q)) / (2 * g p q)) 0 := by
  have hQ := hasDerivAt_ofTransfer_Q2 g k p q dk dp dq
  have hP := (g.hasDerivAt_apply_add_smul_add_smul p dp q dq 0).const_mul 2
  simp only [ofTransfer_Q2] at hQ
  simp only [zero_smul, add_zero] at hP
  simp only [ofTransfer_x]
  refine (hQ.fun_div hP ?_).congr_deriv ?_
  · simpa using hpq
  · simp only [zero_smul, add_zero]
    field_simp

end ReconstructedInvariants

/-! ### Lines of radiative events -/

namespace RadiativeEvent

/-- The event `e + t δ`: every momentum of `e` displaced by `t` times the corresponding momentum
of `δ`. It conserves momentum because `e` and `δ` do. For a Born event `e` (`e.photon = 0`) it
carries the photon `t δ.photon`, so that `t ↦ e.addSMul δ t` is a line of radiative events
through `e` along which the shift of a reconstruction method is expanded. -/
def addSMul (e δ : RadiativeEvent V) (t : ℝ) : RadiativeEvent V where
  k := e.k + t • δ.k
  p := e.p + t • δ.p
  kPrime := e.kPrime + t • δ.kPrime
  photon := e.photon + t • δ.photon
  pX := e.pX + t • δ.pX
  conservation := by
    linear_combination (norm := module) e.conservation + t • δ.conservation

variable (e δ : RadiativeEvent V)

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

/-- Along a line through a Born event, the lepton momentum transfer `k - k'` is the hadronic one
`p_X - p` of the Born event displaced by `t` times the hadronic transfer of `δ` plus its photon. -/
theorem addSMul_k_sub_kPrime_of_photon_eq_zero (h0 : e.photon = 0) (t : ℝ) :
    (e.addSMul δ t).k - (e.addSMul δ t).kPrime = e.pX - e.p + t • (δ.pX - δ.p + δ.photon) := by
  rw [e.pX_sub_p_eq_k_sub_kPrime_sub_photon, δ.pX_sub_p_eq_k_sub_kPrime_sub_photon, h0,
    addSMul_k, addSMul_kPrime]
  module

/-! ### The first-order shifts -/

section FirstOrder

variable (g : Bilin V) {e}

open ReconstructedInvariants

/-- Along a line, the electron method is the invariants of a momentum transfer moved along a
line. -/
private theorem electronMethod_addSMul (h0 : e.photon = 0) (t : ℝ) :
    electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p (e.addSMul δ t).kPrime =
      ofTransfer g (e.k + t • δ.k) (e.p + t • δ.p)
        (e.pX - e.p + t • (δ.pX - δ.p + δ.photon)) := by
  rw [electronMethod_eq_ofTransfer, addSMul_k_sub_kPrime_of_photon_eq_zero e δ h0, addSMul_k,
    addSMul_p]

/-! #### The true invariants along a line -/

/-- Along a line of events, the true invariants are the invariants of the true momentum transfer
`p_X - p` moved along `δ.pX - δ.p`, from the lepton `leptonIn l` moved along `δ.leptonIn l`. -/
theorem trueInvariants_toReconstructedInvariants_addSMul (l : EmissionLine) (t : ℝ) :
    ((e.addSMul δ t).trueInvariants g l).toReconstructedInvariants =
      ofTransfer g (e.leptonIn l + t • δ.leptonIn l) (e.p + t • δ.p)
        (e.pX - e.p + t • (δ.pX - δ.p)) := by
  rw [trueInvariants_toReconstructedInvariants_eq_ofTransfer, leptonIn_addSMul, addSMul_pX_sub_p,
    addSMul_p]

/-- The first-order variation of the true Bjorken variable along a line of events through `e`,
`dx = (dQ² - 2 x d(p·q)) / (2 p·q)` for the true momentum transfer `q = p_X - p` moved along
`δ.pX - δ.p`. -/
theorem hasDerivAt_trueInvariants_x_addSMul (l : EmissionLine) (hpq : g e.p (e.pX - e.p) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((e.addSMul δ t).trueInvariants g l).x)
      ((-(g (e.pX - e.p) (δ.pX - δ.p) + g (δ.pX - δ.p) (e.pX - e.p)) -
          2 * (e.trueInvariants g l).x * (g e.p (δ.pX - δ.p) + g δ.p (e.pX - e.p))) /
        (2 * g e.p (e.pX - e.p))) 0 := by
  simp only [← TrueInvariants.toReconstructedInvariants_x,
    trueInvariants_toReconstructedInvariants_addSMul]
  rw [trueInvariants_toReconstructedInvariants_eq_ofTransfer]
  exact hasDerivAt_ofTransfer_x g _ _ _ _ _ _ hpq

/-- The first-order variation of the true virtuality along a line of events through `e`,
`dQ² = -(q·dq + dq·q)` for the true momentum transfer `q = p_X - p` moved along
`dq = δ.pX - δ.p`. -/
theorem hasDerivAt_trueInvariants_Q2_addSMul (l : EmissionLine) :
    HasDerivAt (fun t : ℝ => ((e.addSMul δ t).trueInvariants g l).Q2)
      (-(g (e.pX - e.p) (δ.pX - δ.p) + g (δ.pX - δ.p) (e.pX - e.p))) 0 := by
  simp only [← TrueInvariants.toReconstructedInvariants_Q2,
    trueInvariants_toReconstructedInvariants_addSMul]
  exact hasDerivAt_ofTransfer_Q2 g _ _ _ _ _ _

/-- The first-order variation of the true inelasticity along a line of events through `e`,
`dy = (d(p·q) - y d(p·k_hard)) / (p·k_hard)` for the true momentum transfer `q = p_X - p` moved
along `δ.pX - δ.p` and the lepton `k_hard = leptonIn l` entering the hard scattering moved along
`δ.leptonIn l`. -/
theorem hasDerivAt_trueInvariants_y_addSMul (l : EmissionLine)
    (hpk : g e.p (e.leptonIn l) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((e.addSMul δ t).trueInvariants g l).y)
      ((g e.p (δ.pX - δ.p) + g δ.p (e.pX - e.p) -
          (e.trueInvariants g l).y * (g e.p (δ.leptonIn l) + g δ.p (e.leptonIn l))) /
        g e.p (e.leptonIn l)) 0 := by
  simp only [← TrueInvariants.toReconstructedInvariants_y,
    trueInvariants_toReconstructedInvariants_addSMul]
  rw [trueInvariants_toReconstructedInvariants_eq_ofTransfer]
  exact hasDerivAt_ofTransfer_y g _ _ _ _ _ _ hpk

/-- At a Born event, the true invariants are those of the momentum transfer `p_X - p` from the
beam lepton `k`: the Born bridge `hadronicMethod_eq_trueInvariants_of_photon_eq_zero` read through
`hadronicMethod_eq_ofTransfer`. -/
private theorem trueInvariants_toReconstructedInvariants_eq_ofTransfer_of_photon_eq_zero
    (l : EmissionLine) (h0 : e.photon = 0) :
    (e.trueInvariants g l).toReconstructedInvariants = ofTransfer g e.k e.p (e.pX - e.p) :=
  (hadronicMethod_eq_trueInvariants_of_photon_eq_zero g l h0).symm.trans
    (hadronicMethod_eq_ofTransfer g e.k e.p e.pX)

/-- `hasDerivAt_trueInvariants_x_addSMul` at a Born event, with the true Bjorken variable written
as that of the momentum transfer `p_X - p` from the beam lepton `k`. -/
private theorem hasDerivAt_trueInvariants_x_addSMul_of_photon_eq_zero (l : EmissionLine)
    (h0 : e.photon = 0) (hpq : g e.p (e.pX - e.p) ≠ 0) :
    HasDerivAt (fun t : ℝ => ((e.addSMul δ t).trueInvariants g l).x)
      ((-(g (e.pX - e.p) (δ.pX - δ.p) + g (δ.pX - δ.p) (e.pX - e.p)) -
          2 * (ofTransfer g e.k e.p (e.pX - e.p)).x * (g e.p (δ.pX - δ.p) + g δ.p (e.pX - e.p))) /
        (2 * g e.p (e.pX - e.p))) 0 := by
  have h := hasDerivAt_trueInvariants_x_addSMul δ g l hpq
  rwa [← TrueInvariants.toReconstructedInvariants_x,
    trueInvariants_toReconstructedInvariants_eq_ofTransfer_of_photon_eq_zero g l h0] at h

/-- `hasDerivAt_trueInvariants_y_addSMul` at a Born event, where the lepton entering the hard
scattering is the beam lepton `k` and the true inelasticity is that of the momentum transfer
`p_X - p` from `k`. -/
private theorem hasDerivAt_trueInvariants_y_addSMul_of_photon_eq_zero (l : EmissionLine)
    (h0 : e.photon = 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => ((e.addSMul δ t).trueInvariants g l).y)
      ((g e.p (δ.pX - δ.p) + g δ.p (e.pX - e.p) -
          (ofTransfer g e.k e.p (e.pX - e.p)).y * (g e.p (δ.leptonIn l) + g δ.p e.k)) /
        g e.p e.k) 0 := by
  have h := hasDerivAt_trueInvariants_y_addSMul δ g l (by rwa [leptonIn_of_photon_eq_zero l h0])
  rwa [leptonIn_of_photon_eq_zero l h0, ← TrueInvariants.toReconstructedInvariants_y,
    trueInvariants_toReconstructedInvariants_eq_ofTransfer_of_photon_eq_zero g l h0] at h

/-! #### The reconstruction methods -/

private theorem hasDerivAt_electronMethod_x_addSMul (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) :
    HasDerivAt (fun t : ℝ => (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime).x)
      ((-(g (e.pX - e.p) (δ.pX - δ.p + δ.photon) + g (δ.pX - δ.p + δ.photon) (e.pX - e.p)) -
          2 * (ofTransfer g e.k e.p (e.pX - e.p)).x *
            (g e.p (δ.pX - δ.p + δ.photon) + g δ.p (e.pX - e.p))) /
        (2 * g e.p (e.pX - e.p))) 0 := by
  simp only [electronMethod_addSMul δ g h0]
  exact hasDerivAt_ofTransfer_x g _ _ _ _ _ _ hpq

private theorem hasDerivAt_electronMethod_Q2_addSMul (h0 : e.photon = 0) :
    HasDerivAt (fun t : ℝ => (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime).Q2)
      (-(g (e.pX - e.p) (δ.pX - δ.p + δ.photon) + g (δ.pX - δ.p + δ.photon) (e.pX - e.p))) 0 := by
  simp only [electronMethod_addSMul δ g h0]
  exact hasDerivAt_ofTransfer_Q2 g _ _ _ _ _ _

private theorem hasDerivAt_electronMethod_y_addSMul (h0 : e.photon = 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime).y)
      ((g e.p (δ.pX - δ.p + δ.photon) + g δ.p (e.pX - e.p) -
          (ofTransfer g e.k e.p (e.pX - e.p)).y * (g e.p δ.k + g δ.p e.k)) / g e.p e.k) 0 := by
  simp only [electronMethod_addSMul δ g h0]
  exact hasDerivAt_ofTransfer_y g _ _ _ _ _ _ hpk

/-- The Bjorken variable `x_Σ = Q²_e / (2 (p·k) y_Σ)` of the Sigma method along a line, whose
inelasticity `y_Σ` is the true one for initial-state emission. -/
private theorem hasDerivAt_sigmaMethod_x_addSMul (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (sigmaMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).x)
      ((-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p))) / (2 * g e.p (e.pX - e.p)) -
        (ofTransfer g e.k e.p (e.pX - e.p)).x * g e.p δ.photon / g e.p e.k +
        ((-(g (e.pX - e.p) (δ.pX - δ.p) + g (δ.pX - δ.p) (e.pX - e.p)) -
          2 * (ofTransfer g e.k e.p (e.pX - e.p)).x *
            (g e.p (δ.pX - δ.p) + g δ.p (e.pX - e.p))) / (2 * g e.p (e.pX - e.p)))) 0 := by
  have hQ := hasDerivAt_electronMethod_Q2_addSMul δ g h0
  have hK := (g.hasDerivAt_apply_add_smul_add_smul e.p δ.p e.k δ.k 0).const_mul 2
  have hY := hasDerivAt_trueInvariants_y_addSMul_of_photon_eq_zero δ g .initialState h0 hpk
  simp only [zero_smul, add_zero] at hK
  have hfun : (fun t : ℝ => (sigmaMethod g (e.addSMul δ t).k (e.addSMul δ t).p
      (e.addSMul δ t).kPrime (e.addSMul δ t).pX).x) = fun t =>
      (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p (e.addSMul δ t).kPrime).Q2 /
        (2 * g (e.p + t • δ.p) (e.k + t • δ.k) *
          ((e.addSMul δ t).trueInvariants g .initialState).y) := by
    funext t
    rw [sigmaMethod_x_eq_Q2_div, sigmaMethod_Q2, sigmaMethod_y_eq_trueInvariants_y_initialState,
      addSMul_p, addSMul_k]
  have hy0 : (e.trueInvariants g .initialState).y = g e.p (e.pX - e.p) / g e.p e.k := by
    rw [trueInvariants_y_eq_div_leptonIn, leptonIn_of_photon_eq_zero _ h0]
  rw [hfun]
  refine (hQ.fun_div (hK.fun_mul hY) ?_).congr_deriv ?_
  · simp only [zero_smul, add_zero, addSMul_zero, hy0]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpk) (div_ne_zero hpq hpk)
  · simp only [zero_smul, add_zero, addSMul_zero, hy0, leptonIn_initialState, ofTransfer_x,
      ofTransfer_y, electronMethod_eq_trueInvariants_of_photon_eq_zero g .initialState h0,
      TrueInvariants.toReconstructedInvariants_Q2, trueInvariants_Q2_eq_neg_apply_pX_sub_p]
    set q := e.pX - e.p
    set dq := δ.pX - δ.p
    simp only [map_add, map_sub, LinearMap.add_apply]
    field_simp
    ring

/-- The Bjorken variable `x_m = Q²_e / (2 p·q_h)` of the mixed method along a line. -/
private theorem hasDerivAt_mixedMethod_x_addSMul (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) :
    HasDerivAt (fun t : ℝ => (mixedMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).x)
      ((-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p))) / (2 * g e.p (e.pX - e.p)) +
        ((-(g (e.pX - e.p) (δ.pX - δ.p) + g (δ.pX - δ.p) (e.pX - e.p)) -
          2 * (ofTransfer g e.k e.p (e.pX - e.p)).x *
            (g e.p (δ.pX - δ.p) + g δ.p (e.pX - e.p))) / (2 * g e.p (e.pX - e.p)))) 0 := by
  have hQ := hasDerivAt_electronMethod_Q2_addSMul δ g h0
  have hP := (g.hasDerivAt_apply_add_smul_add_smul e.p δ.p (e.pX - e.p) (δ.pX - δ.p) 0).const_mul 2
  simp only [zero_smul, add_zero] at hP
  have hfun : (fun t : ℝ => (mixedMethod g (e.addSMul δ t).k (e.addSMul δ t).p
      (e.addSMul δ t).kPrime (e.addSMul δ t).pX).x) = fun t =>
      (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p (e.addSMul δ t).kPrime).Q2 /
        (2 * g (e.p + t • δ.p) (e.pX - e.p + t • (δ.pX - δ.p))) := by
    funext t
    rw [mixedMethod_x, addSMul_pX_sub_p, addSMul_p]
  rw [hfun]
  refine (hQ.fun_div hP ?_).congr_deriv ?_
  · simpa using hpq
  · simp only [zero_smul, add_zero, addSMul_zero, ofTransfer_x,
      electronMethod_eq_trueInvariants_of_photon_eq_zero g .initialState h0,
      TrueInvariants.toReconstructedInvariants_Q2, trueInvariants_Q2_eq_neg_apply_pX_sub_p]
    set q := e.pX - e.p
    set dq := δ.pX - δ.p
    simp only [map_add, LinearMap.add_apply]
    field_simp
    ring

/-! #### The shifts of the components

The method and the truth move with the same hadronic transfer `δ.pX - δ.p`, and, in `y`, with
the same target recoil `δ.p`, so the recoil cancels from the derivative of each shifted component
and only the photon direction `ℓ = δ.photon` survives. At the Born event the coefficients of the
method and of the truth are both written through the invariants of the Born momentum transfer
`p_X - p` from the beam lepton `k`. -/

/-- The first-order shift of the electron method in `Q²`: `-(q·ℓ + ℓ·q)`. -/
private theorem hasDerivAt_electronMethod_Q2_sub_trueInvariants_Q2_addSMul (l : EmissionLine)
    (h0 : e.photon = 0) :
    HasDerivAt (fun t : ℝ => (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime).Q2 - ((e.addSMul δ t).trueInvariants g l).Q2)
      (-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p))) 0 := by
  refine ((hasDerivAt_electronMethod_Q2_addSMul δ g h0).fun_sub
    (hasDerivAt_trueInvariants_Q2_addSMul (e := e) δ g l)).congr_deriv ?_
  simp only [map_add, LinearMap.add_apply]
  ring

/-- The first-order shift of the electron method in `x`: `-(q·ℓ + ℓ·q + 2 x p·ℓ) / (2 p·q)`. -/
private theorem hasDerivAt_electronMethod_x_sub_trueInvariants_x_addSMul (l : EmissionLine)
    (h0 : e.photon = 0) (hpq : g e.p (e.pX - e.p) ≠ 0) :
    HasDerivAt (fun t : ℝ => (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime).x - ((e.addSMul δ t).trueInvariants g l).x)
      ((-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) -
          2 * (e.trueInvariants g l).x * g e.p δ.photon) / (2 * g e.p (e.pX - e.p))) 0 := by
  refine ((hasDerivAt_electronMethod_x_addSMul δ g h0 hpq).fun_sub
    (hasDerivAt_trueInvariants_x_addSMul_of_photon_eq_zero δ g l h0 hpq)).congr_deriv ?_
  rw [← TrueInvariants.toReconstructedInvariants_x,
    trueInvariants_toReconstructedInvariants_eq_ofTransfer_of_photon_eq_zero g l h0]
  simp only [map_add, LinearMap.add_apply]
  ring

/-- The first-order shift of the electron method in `y` after initial-state emission:
`(1 - y) p·ℓ / p·k`. -/
private theorem hasDerivAt_electronMethod_y_sub_trueInvariants_y_addSMul_initialState
    (h0 : e.photon = 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime).y - ((e.addSMul δ t).trueInvariants g .initialState).y)
      ((1 - (e.trueInvariants g .initialState).y) * g e.p δ.photon / g e.p e.k) 0 := by
  refine ((hasDerivAt_electronMethod_y_addSMul δ g h0 hpk).fun_sub
    (hasDerivAt_trueInvariants_y_addSMul_of_photon_eq_zero δ g .initialState h0 hpk)).congr_deriv ?_
  rw [← TrueInvariants.toReconstructedInvariants_y,
    trueInvariants_toReconstructedInvariants_eq_ofTransfer_of_photon_eq_zero g .initialState h0]
  simp only [leptonIn_initialState, map_add, map_sub]
  ring

/-- The first-order shift of the electron method in `y` after final-state emission:
`p·ℓ / p·k`. -/
private theorem hasDerivAt_electronMethod_y_sub_trueInvariants_y_addSMul_finalState
    (h0 : e.photon = 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime).y - ((e.addSMul δ t).trueInvariants g .finalState).y)
      (g e.p δ.photon / g e.p e.k) 0 := by
  refine ((hasDerivAt_electronMethod_y_addSMul δ g h0 hpk).fun_sub
    (hasDerivAt_trueInvariants_y_addSMul_of_photon_eq_zero δ g .finalState h0 hpk)).congr_deriv ?_
  simp only [leptonIn_finalState, map_add]
  ring

/-- The first-order shift of the hadronic method in `y` after initial-state emission:
`-y p·ℓ / p·k`. -/
private theorem hasDerivAt_hadronicMethod_y_sub_trueInvariants_y_addSMul_initialState
    (h0 : e.photon = 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (hadronicMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).pX).y - ((e.addSMul δ t).trueInvariants g .initialState).y)
      (-((e.trueInvariants g .initialState).y * g e.p δ.photon / g e.p e.k)) 0 := by
  simp only [hadronicMethod_eq_trueInvariants_finalState _ g,
    TrueInvariants.toReconstructedInvariants_y]
  refine ((hasDerivAt_trueInvariants_y_addSMul_of_photon_eq_zero δ g .finalState h0 hpk).fun_sub
    (hasDerivAt_trueInvariants_y_addSMul_of_photon_eq_zero δ g .initialState h0 hpk)).congr_deriv ?_
  rw [← TrueInvariants.toReconstructedInvariants_y,
    trueInvariants_toReconstructedInvariants_eq_ofTransfer_of_photon_eq_zero g .initialState h0]
  simp only [leptonIn_initialState, leptonIn_finalState, map_sub]
  ring

/-- The first-order shift of the Sigma method in `x`: `-(q·ℓ + ℓ·q) / (2 p·q) - x p·ℓ / p·k`. -/
private theorem hasDerivAt_sigmaMethod_x_sub_trueInvariants_x_addSMul (l : EmissionLine)
    (h0 : e.photon = 0) (hpq : g e.p (e.pX - e.p) ≠ 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (sigmaMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).x - ((e.addSMul δ t).trueInvariants g l).x)
      (-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) / (2 * g e.p (e.pX - e.p)) -
        (e.trueInvariants g l).x * g e.p δ.photon / g e.p e.k) 0 := by
  refine ((hasDerivAt_sigmaMethod_x_addSMul δ g h0 hpq hpk).fun_sub
    (hasDerivAt_trueInvariants_x_addSMul_of_photon_eq_zero δ g l h0 hpq)).congr_deriv ?_
  rw [← TrueInvariants.toReconstructedInvariants_x,
    trueInvariants_toReconstructedInvariants_eq_ofTransfer_of_photon_eq_zero g l h0]
  ring

/-- The first-order shift of the Sigma method in `y` after final-state emission: `y p·ℓ / p·k`,
since `y_Σ` is the true inelasticity of initial-state emission. -/
private theorem hasDerivAt_sigmaMethod_y_sub_trueInvariants_y_addSMul_finalState
    (h0 : e.photon = 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (sigmaMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).y -
          ((e.addSMul δ t).trueInvariants g .finalState).y)
      ((e.trueInvariants g .finalState).y * g e.p δ.photon / g e.p e.k) 0 := by
  simp only [sigmaMethod_y_eq_trueInvariants_y_initialState]
  refine ((hasDerivAt_trueInvariants_y_addSMul_of_photon_eq_zero δ g .initialState h0 hpk).fun_sub
    (hasDerivAt_trueInvariants_y_addSMul_of_photon_eq_zero δ g .finalState h0 hpk)).congr_deriv ?_
  rw [← TrueInvariants.toReconstructedInvariants_y,
    trueInvariants_toReconstructedInvariants_eq_ofTransfer_of_photon_eq_zero g .finalState h0]
  simp only [leptonIn_initialState, leptonIn_finalState, map_sub]
  ring

/-- The first-order shift of the mixed method in `x`: `-(q·ℓ + ℓ·q) / (2 p·q)`. -/
private theorem hasDerivAt_mixedMethod_x_sub_trueInvariants_x_addSMul (l : EmissionLine)
    (h0 : e.photon = 0) (hpq : g e.p (e.pX - e.p) ≠ 0) :
    HasDerivAt (fun t : ℝ => (mixedMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).x - ((e.addSMul δ t).trueInvariants g l).x)
      (-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) / (2 * g e.p (e.pX - e.p))) 0 := by
  refine ((hasDerivAt_mixedMethod_x_addSMul δ g h0 hpq).fun_sub
    (hasDerivAt_trueInvariants_x_addSMul_of_photon_eq_zero δ g l h0 hpq)).congr_deriv (by ring)

/-! #### The first-order shifts -/

/-- The first-order `(x, Q²)` shift of the electron method along a line of events through a Born
event: `-(q·ℓ + ℓ·q + 2 x p·ℓ) / (2 p·q)` in `x` and `-(q·ℓ + ℓ·q)` in `Q²`, for the Born
momentum transfer `q = p_X - p`, the Born Bjorken variable `x` and the photon direction
`ℓ = δ.photon`, whichever line radiates. -/
theorem hasDerivAt_shiftXQ2_electronMethod_addSMul (l : EmissionLine) (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) :
    HasDerivAt (fun t : ℝ => (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime).shiftXQ2 ((e.addSMul δ t).trueInvariants g l))
      ((-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) -
          2 * (e.trueInvariants g l).x * g e.p δ.photon) / (2 * g e.p (e.pX - e.p)),
        -(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p))) 0 := by
  simp only [ReconstructedInvariants.shiftXQ2]
  exact (hasDerivAt_electronMethod_x_sub_trueInvariants_x_addSMul δ g l h0 hpq).prodMk
    (hasDerivAt_electronMethod_Q2_sub_trueInvariants_Q2_addSMul δ g l h0)

/-- The first-order `(x, y)` shift of the electron method along a line of events through a Born
event, for initial-state emission: `-(q·ℓ + ℓ·q + 2 x p·ℓ) / (2 p·q)` in `x` and
`(1 - y) p·ℓ / p·k` in `y`, for the Born momentum transfer `q = p_X - p`, the Born invariants `x`
and `y` and the photon direction `ℓ = δ.photon`. -/
theorem hasDerivAt_shiftXY_electronMethod_addSMul_initialState (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime).shiftXY ((e.addSMul δ t).trueInvariants g .initialState))
      ((-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) -
          2 * (e.trueInvariants g .initialState).x * g e.p δ.photon) / (2 * g e.p (e.pX - e.p)),
        (1 - (e.trueInvariants g .initialState).y) * g e.p δ.photon / g e.p e.k) 0 := by
  simp only [ReconstructedInvariants.shiftXY]
  exact (hasDerivAt_electronMethod_x_sub_trueInvariants_x_addSMul δ g .initialState h0 hpq).prodMk
    (hasDerivAt_electronMethod_y_sub_trueInvariants_y_addSMul_initialState δ g h0 hpk)

/-- The first-order `(x, y)` shift of the electron method along a line of events through a Born
event, for final-state emission: `-(q·ℓ + ℓ·q + 2 x p·ℓ) / (2 p·q)` in `x` and `p·ℓ / p·k` in
`y`, for the Born momentum transfer `q = p_X - p`, the Born Bjorken variable `x` and the photon
direction `ℓ = δ.photon`. -/
theorem hasDerivAt_shiftXY_electronMethod_addSMul_finalState (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (electronMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime).shiftXY ((e.addSMul δ t).trueInvariants g .finalState))
      ((-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) -
          2 * (e.trueInvariants g .finalState).x * g e.p δ.photon) / (2 * g e.p (e.pX - e.p)),
        g e.p δ.photon / g e.p e.k) 0 := by
  simp only [ReconstructedInvariants.shiftXY]
  exact (hasDerivAt_electronMethod_x_sub_trueInvariants_x_addSMul δ g .finalState h0 hpq).prodMk
    (hasDerivAt_electronMethod_y_sub_trueInvariants_y_addSMul_finalState δ g h0 hpk)

/-- The first-order `(x, y)` shift of the hadronic method along a line of events through a Born
event, for initial-state emission: `0` in `x` and `-y p·ℓ / p·k` in `y`, for the Born
inelasticity `y` and the photon direction `ℓ = δ.photon`. -/
theorem hasDerivAt_shiftXY_hadronicMethod_addSMul_initialState (h0 : e.photon = 0)
    (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (hadronicMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).pX).shiftXY ((e.addSMul δ t).trueInvariants g .initialState))
      (0, -((e.trueInvariants g .initialState).y * g e.p δ.photon / g e.p e.k)) 0 := by
  have hx : HasDerivAt (fun t : ℝ => (hadronicMethod g (e.addSMul δ t).k (e.addSMul δ t).p
      (e.addSMul δ t).pX).x - ((e.addSMul δ t).trueInvariants g .initialState).x) 0 0 := by
    simp only [hadronicMethod_x_eq_trueInvariants_x _ g .initialState, sub_self]
    exact hasDerivAt_const 0 0
  simp only [ReconstructedInvariants.shiftXY]
  exact hx.prodMk (hasDerivAt_hadronicMethod_y_sub_trueInvariants_y_addSMul_initialState δ g h0 hpk)

/-- The first-order `(x, Q²)` shift of the Sigma method along a line of events through a Born
event: `-(q·ℓ + ℓ·q) / (2 p·q) - x p·ℓ / p·k` in `x` and `-(q·ℓ + ℓ·q)` in `Q²`, for the Born
momentum transfer `q = p_X - p`, the Born Bjorken variable `x` and the photon direction
`ℓ = δ.photon`, whichever line radiates. -/
theorem hasDerivAt_shiftXQ2_sigmaMethod_addSMul (l : EmissionLine) (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (sigmaMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).shiftXQ2
          ((e.addSMul δ t).trueInvariants g l))
      (-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) / (2 * g e.p (e.pX - e.p)) -
          (e.trueInvariants g l).x * g e.p δ.photon / g e.p e.k,
        -(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p))) 0 := by
  simp only [ReconstructedInvariants.shiftXQ2, sigmaMethod_Q2]
  exact (hasDerivAt_sigmaMethod_x_sub_trueInvariants_x_addSMul δ g l h0 hpq hpk).prodMk
    (hasDerivAt_electronMethod_Q2_sub_trueInvariants_Q2_addSMul δ g l h0)

/-- The first-order `(x, y)` shift of the Sigma method along a line of events through a Born
event, for initial-state emission: `-(q·ℓ + ℓ·q) / (2 p·q) - x p·ℓ / p·k` in `x` and `0` in `y`,
for the Born momentum transfer `q = p_X - p`, the Born Bjorken variable `x` and the photon
direction `ℓ = δ.photon`. -/
theorem hasDerivAt_shiftXY_sigmaMethod_addSMul_initialState (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (sigmaMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).shiftXY
          ((e.addSMul δ t).trueInvariants g .initialState))
      (-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) / (2 * g e.p (e.pX - e.p)) -
          (e.trueInvariants g .initialState).x * g e.p δ.photon / g e.p e.k, 0) 0 := by
  have hy : HasDerivAt (fun t : ℝ => (sigmaMethod g (e.addSMul δ t).k (e.addSMul δ t).p
      (e.addSMul δ t).kPrime (e.addSMul δ t).pX).y -
        ((e.addSMul δ t).trueInvariants g .initialState).y) 0 0 := by
    simp only [sigmaMethod_y_eq_trueInvariants_y_initialState, sub_self]
    exact hasDerivAt_const 0 0
  simp only [ReconstructedInvariants.shiftXY]
  exact (hasDerivAt_sigmaMethod_x_sub_trueInvariants_x_addSMul δ g .initialState h0 hpq hpk).prodMk
    hy

/-- The first-order `(x, y)` shift of the Sigma method along a line of events through a Born
event, for final-state emission: `-(q·ℓ + ℓ·q) / (2 p·q) - x p·ℓ / p·k` in `x` and `y p·ℓ / p·k`
in `y`, for the Born momentum transfer `q = p_X - p`, the Born invariants `x` and `y` and the
photon direction `ℓ = δ.photon`. -/
theorem hasDerivAt_shiftXY_sigmaMethod_addSMul_finalState (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (sigmaMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).shiftXY
          ((e.addSMul δ t).trueInvariants g .finalState))
      (-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) / (2 * g e.p (e.pX - e.p)) -
          (e.trueInvariants g .finalState).x * g e.p δ.photon / g e.p e.k,
        (e.trueInvariants g .finalState).y * g e.p δ.photon / g e.p e.k) 0 := by
  simp only [ReconstructedInvariants.shiftXY]
  exact (hasDerivAt_sigmaMethod_x_sub_trueInvariants_x_addSMul δ g .finalState h0 hpq hpk).prodMk
    (hasDerivAt_sigmaMethod_y_sub_trueInvariants_y_addSMul_finalState δ g h0 hpk)

/-- The first-order `(x, Q²)` shift of the mixed method along a line of events through a Born
event: `-(q·ℓ + ℓ·q) / (2 p·q)` in `x` and `-(q·ℓ + ℓ·q)` in `Q²`, for the Born momentum
transfer `q = p_X - p` and the photon direction `ℓ = δ.photon`, whichever line radiates. -/
theorem hasDerivAt_shiftXQ2_mixedMethod_addSMul (l : EmissionLine) (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) :
    HasDerivAt (fun t : ℝ => (mixedMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).shiftXQ2
          ((e.addSMul δ t).trueInvariants g l))
      (-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) / (2 * g e.p (e.pX - e.p)),
        -(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p))) 0 := by
  simp only [ReconstructedInvariants.shiftXQ2, mixedMethod_Q2]
  exact (hasDerivAt_mixedMethod_x_sub_trueInvariants_x_addSMul δ g l h0 hpq).prodMk
    (hasDerivAt_electronMethod_Q2_sub_trueInvariants_Q2_addSMul δ g l h0)

/-- The first-order `(x, y)` shift of the mixed method along a line of events through a Born
event, for initial-state emission: `-(q·ℓ + ℓ·q) / (2 p·q)` in `x` and `-y p·ℓ / p·k` in `y`, for
the Born momentum transfer `q = p_X - p`, the Born inelasticity `y` and the photon direction
`ℓ = δ.photon`. -/
theorem hasDerivAt_shiftXY_mixedMethod_addSMul_initialState (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) (hpk : g e.p e.k ≠ 0) :
    HasDerivAt (fun t : ℝ => (mixedMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).shiftXY
          ((e.addSMul δ t).trueInvariants g .initialState))
      (-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) / (2 * g e.p (e.pX - e.p)),
        -((e.trueInvariants g .initialState).y * g e.p δ.photon / g e.p e.k)) 0 := by
  simp only [ReconstructedInvariants.shiftXY, mixedMethod_y]
  exact (hasDerivAt_mixedMethod_x_sub_trueInvariants_x_addSMul δ g .initialState h0 hpq).prodMk
    (hasDerivAt_hadronicMethod_y_sub_trueInvariants_y_addSMul_initialState δ g h0 hpk)

/-- The first-order `(x, y)` shift of the mixed method along a line of events through a Born
event, for final-state emission: `-(q·ℓ + ℓ·q) / (2 p·q)` in `x` and `0` in `y`, for the Born
momentum transfer `q = p_X - p` and the photon direction `ℓ = δ.photon`. -/
theorem hasDerivAt_shiftXY_mixedMethod_addSMul_finalState (h0 : e.photon = 0)
    (hpq : g e.p (e.pX - e.p) ≠ 0) :
    HasDerivAt (fun t : ℝ => (mixedMethod g (e.addSMul δ t).k (e.addSMul δ t).p
        (e.addSMul δ t).kPrime (e.addSMul δ t).pX).shiftXY
          ((e.addSMul δ t).trueInvariants g .finalState))
      (-(g (e.pX - e.p) δ.photon + g δ.photon (e.pX - e.p)) / (2 * g e.p (e.pX - e.p)), 0) 0 := by
  have hy : HasDerivAt (fun t : ℝ => (mixedMethod g (e.addSMul δ t).k (e.addSMul δ t).p
      (e.addSMul δ t).kPrime (e.addSMul δ t).pX).y -
        ((e.addSMul δ t).trueInvariants g .finalState).y) 0 0 := by
    simp only [mixedMethod_y, hadronicMethod_eq_trueInvariants_finalState _ g,
      TrueInvariants.toReconstructedInvariants_y, sub_self]
    exact hasDerivAt_const 0 0
  simp only [ReconstructedInvariants.shiftXY]
  exact (hasDerivAt_mixedMethod_x_sub_trueInvariants_x_addSMul δ g .finalState h0 hpq).prodMk hy

end FirstOrder

end RadiativeEvent

end Kinematics
end DIS
end Scattering
end QFT
end EpsilonEridani
