/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Basic
import Mathlib.Basic.Sign.Basic

/-!
# Charged external legs of a scattering process

An external charged leg of a scattering process is described by its momentum `p`, its charge `Q`
and whether it enters or leaves the process. The sign `η` is `+1` for an outgoing and `-1` for an
incoming leg, and `η Q` is the charge the leg carries out of the process. Summed over the legs this
is the net outgoing charge `∑ᵢ ηᵢ Qᵢ`, which vanishes for a process that conserves charge.

## Main definitions

* `LegDirection`, `LegDirection.sign`: incoming or outgoing, with the sign `η = ∓1`.
* `ChargedLeg`: the momentum, charge and direction of an external charged leg, and
  `ChargedLeg.signedCharge`, the product `η Q`.
* `ChargedLeg.mapMomentum f L`: the leg with momentum `f L.momentum` and the same charge and
  direction, hence the same signed charge. It lets us apply a Lorentz transformation to the
  momenta in a family of legs.
* `netCharge L`: the net outgoing charge `∑ᵢ ηᵢ Qᵢ` of a family of legs.
* `chargedLine p p' Q`: a charged particle entering the hard scattering with momentum `p` and
  leaving it with momentum `p'`.
* `DisKinematics.chargedLegs`: the lepton line and the hadron line of elastic lepton–hadron
  scattering `ℓ h → ℓ h` (a single outgoing hadron carrying the incoming charge; not the
  inclusive final state).

## Main statements

* `netCharge_sumElim`: the net charge of a union of legs is the sum of the net charges.
* `netCharge_chargedLine`, `DisKinematics.netCharge_chargedLegs`: a charged line, and hence
  elastic lepton–hadron scattering, conserves charge.
* `DisKinematics.chargedLegs_eq_sumElim`: the legs of elastic lepton–hadron scattering as the
  union of the lepton line and the hadron line; this is the reduction that lets
  `netCharge_sumElim` and `Corrections.eikonalCurrent_sumElim` apply to them.
-/

@[expose] public section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Kinematics

/-- Whether an external leg of a scattering process is incoming or outgoing. -/
inductive LegDirection
  /-- The leg enters the process. -/
  | incoming
  /-- The leg leaves the process. -/
  | outgoing
  deriving DecidableEq

namespace LegDirection

/-- The sign `η` of a leg: `-1` for incoming and `+1` for outgoing. -/
noncomputable def sign : LegDirection → ℝ
  | incoming => -1
  | outgoing => 1

@[simp] theorem sign_incoming : incoming.sign = -1 := (rfl)

@[simp] theorem sign_outgoing : outgoing.sign = 1 := (rfl)

@[simp] theorem sign_mul_self (d : LegDirection) : d.sign * d.sign = 1 := by
  cases d <;> norm_num

end LegDirection

variable {V : Type}

/-- An external charged leg of a scattering process: its four-momentum, its electric charge in
units of the positron charge, and whether it is incoming or outgoing. -/
@[ext] structure ChargedLeg (V : Type) where
  /-- The four-momentum of the leg. -/
  momentum : V
  /-- The electric charge of the leg, in units of the positron charge. -/
  charge : ℝ
  /-- Whether the leg is incoming or outgoing. -/
  direction : LegDirection

namespace ChargedLeg

/-- Apply a function to the momentum of a charged leg, preserving its charge and direction. -/
def mapMomentum {W : Type} (f : V → W) (L : ChargedLeg V) : ChargedLeg W :=
  ⟨f L.momentum, L.charge, L.direction⟩

@[simp] theorem mapMomentum_mk {W : Type} (f : V → W) (p : V) (Q : ℝ) (d : LegDirection) :
    (ChargedLeg.mk p Q d).mapMomentum f = ChargedLeg.mk (f p) Q d := (rfl)

@[simp] theorem mapMomentum_id (L : ChargedLeg V) : L.mapMomentum id = L := (rfl)

@[simp] theorem mapMomentum_comp {W U : Type} (f : V → W) (g : W → U) (L : ChargedLeg V) :
    (L.mapMomentum f).mapMomentum g = L.mapMomentum (g ∘ f) := (rfl)

@[simp] theorem mapMomentum_momentum {W : Type} (f : V → W) (L : ChargedLeg V) :
    (L.mapMomentum f).momentum = f L.momentum := (rfl)

@[simp] theorem mapMomentum_charge {W : Type} (f : V → W) (L : ChargedLeg V) :
    (L.mapMomentum f).charge = L.charge := (rfl)

@[simp] theorem mapMomentum_direction {W : Type} (f : V → W) (L : ChargedLeg V) :
    (L.mapMomentum f).direction = L.direction := (rfl)

/-- The signed charge `η Q` of a leg: the charge it carries out of the process. -/
noncomputable def signedCharge (L : ChargedLeg V) : ℝ := L.direction.sign * L.charge

@[simp] theorem signedCharge_mk (p : V) (Q : ℝ) (d : LegDirection) :
    (ChargedLeg.mk p Q d).signedCharge = d.sign * Q := (rfl)

@[simp] theorem signedCharge_mapMomentum {W : Type} (f : V → W) (L : ChargedLeg V) :
    (L.mapMomentum f).signedCharge = L.signedCharge := (rfl)

end ChargedLeg

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The net charge `∑ᵢ ηᵢ Qᵢ` flowing out of a process with charged legs `L`: the outgoing charge
minus the incoming charge. Charge conservation is the statement that it vanishes. -/
noncomputable def netCharge (L : ι → ChargedLeg V) : ℝ := ∑ i, (L i).signedCharge

/-- Mapping the momenta of a family of legs preserves its net charge. -/
@[simp] theorem netCharge_mapMomentum {W : Type} (f : V → W) (L : ι → ChargedLeg V) :
    netCharge (fun i => (L i).mapMomentum f) = netCharge L := by
  simp [netCharge]

/-- The net charge of a union of two families of legs is the sum of their net charges. -/
@[simp] theorem netCharge_sumElim (L₁ : ι → ChargedLeg V) (L₂ : κ → ChargedLeg V) :
    netCharge (Sum.elim L₁ L₂) = netCharge L₁ + netCharge L₂ := by
  simp [netCharge, Fintype.sum_sum_type]

/-- A charged particle passing through the hard scattering: it enters with momentum `p` and
charge `Q`, and leaves with momentum `p'` and the same charge. -/
def chargedLine (p p' : V) (Q : ℝ) : Fin 2 → ChargedLeg V :=
  ![⟨p, Q, .incoming⟩, ⟨p', Q, .outgoing⟩]

@[simp] theorem chargedLine_zero (p p' : V) (Q : ℝ) :
    chargedLine p p' Q 0 = ⟨p, Q, .incoming⟩ := (rfl)

@[simp] theorem chargedLine_one (p p' : V) (Q : ℝ) :
    chargedLine p p' Q 1 = ⟨p', Q, .outgoing⟩ := (rfl)

/-- A charged line carries no net charge out of the process. -/
@[simp] theorem netCharge_chargedLine (p p' : V) (Q : ℝ) : netCharge (chargedLine p p' Q) = 0 := by
  simp [netCharge, chargedLine]

namespace DisKinematics

variable [AddCommGroup V]

/-- The charged legs of elastic lepton–hadron scattering `ℓ h → ℓ h` with the kinematics `K`
(a single outgoing hadron carrying the incoming charge; not the inclusive final state): the
lepton line from `K.k` to `K.kPrime` with charge `eLepton`, and the hadron line from `K.p` to
`K.pPrime` with charge `eHadron`. -/
def chargedLegs (K : DisKinematics V) (eLepton eHadron : ℝ) : Fin 2 ⊕ Fin 2 → ChargedLeg V :=
  Sum.elim (chargedLine K.k K.kPrime eLepton) (chargedLine K.p K.pPrime eHadron)

@[simp] theorem chargedLegs_eq_sumElim (K : DisKinematics V) (eLepton eHadron : ℝ) :
    K.chargedLegs eLepton eHadron =
      Sum.elim (chargedLine K.k K.kPrime eLepton) (chargedLine K.p K.pPrime eHadron) := (rfl)

/-- Elastic lepton–hadron scattering conserves charge: its charged legs carry no net charge out
of the process. -/
theorem netCharge_chargedLegs (K : DisKinematics V) (eLepton eHadron : ℝ) :
    netCharge (K.chargedLegs eLepton eHadron) = 0 := by
  simp

end DisKinematics

end Kinematics
end DIS
end Scattering
end QFT
end EpsilonEridani
