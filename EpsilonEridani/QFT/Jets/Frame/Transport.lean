/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.Jets.Frame.Basic
public import EpsilonEridani.QFT.Jets.Observable.Transport
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv

/-!
# Transport of jet observables between frames

Mathlib's `LinearMap.BilinForm.IsometryEquiv` represents changes of frame that preserve
the metric, including Lorentz transformations. It transports a frame by sending its
reference vector to the target space. Energies, spatial projections and opening angles
are covariant when the frame and the momenta are transformed together. In particular,
total energy in the transported frame is the transport of the original total-energy observable.

Changing the reference vector while holding an event fixed can change the total energy.
When the form separates reference vectors in its second argument, an isometry that moves
the reference vector changes the energy of some singleton event.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Jets

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)

namespace Frame

variable {V W U : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {g : Bilin V} {h : Bilin W}

/-- The frame whose reference vector is the image of the original one under a bilinear
isometry. -/
def map (F : Frame g) (e : g.IsometryEquiv h) : Frame h where
  n := e F.n
  timelike := by simpa only [e.map_app] using F.timelike

/-- The reference vector of the transported frame. -/
@[simp]
theorem map_n (F : Frame g) (e : g.IsometryEquiv h) : (F.map e).n = e F.n :=
  (rfl)

/-- The identity isometry fixes the frame. -/
@[simp]
theorem map_refl (F : Frame g) : F.map (.refl g) = F := by
  ext
  rfl

/-- Frame transport composes in the order of the isometries. -/
theorem map_map [AddCommGroup U] [Module ℝ U] {i : Bilin U} (F : Frame g)
    (e : g.IsometryEquiv h) (f : h.IsometryEquiv i) :
    (F.map e).map f = F.map (e.trans f) := by
  ext
  rfl

/-- Energy is unchanged when both the momentum and the frame are transported. -/
@[simp]
theorem energy_map (F : Frame g) (e : g.IsometryEquiv h) (p : V) :
    (F.map e).energy (e p) = F.energy p := by
  simp only [energy_apply, map_n, e.map_app]

/-- The spatial projection transforms by the same isometry as the momentum. -/
@[simp]
theorem spatialPart_map (F : Frame g) (e : g.IsometryEquiv h) (p : V) :
    (F.map e).spatialPart (e p) = e (F.spatialPart p) := by
  simp only [spatialPart_apply, map_n, e.map_app, map_sub, map_smul]

/-- The magnitude of the spatial momentum is unchanged under simultaneous transport. -/
@[simp]
theorem spatialNorm_map (F : Frame g) (e : g.IsometryEquiv h) (p : V) :
    (F.map e).spatialNorm (e p) = F.spatialNorm p := by
  simp only [spatialNorm_def, spatialPart_map, e.map_app]

/-- The cosine of the opening angle is unchanged under simultaneous transport. -/
@[simp]
theorem cosAngle_map (F : Frame g) (e : g.IsometryEquiv h) (p q : V) :
    (F.map e).cosAngle (e p) (e q) = F.cosAngle p q := by
  simp only [cosAngle_def, spatialPart_map, spatialNorm_map, e.map_app]

/-- The opening angle is unchanged under simultaneous transport. -/
@[simp]
theorem angle_map (F : Frame g) (e : g.IsometryEquiv h) (p q : V) :
    (F.map e).angle (e p) (e q) = F.angle p q := by
  simp only [angle_def, cosAngle_map]

/-- The total-energy observable in the transported frame agrees with transport by inverse
image of the momenta. -/
theorem transportObservable_energy_sum (F : Frame g) (e : g.IsometryEquiv h) :
    transportObservable e.toLinearEquiv (fun s => F.energy s.sum) =
      fun s => (F.map e).energy s.sum := by
  ext s
  rw [transportObservable_apply, ← LinearEquiv.coe_toLinearMap, ← map_multiset_sum]
  have he : e (e.toLinearEquiv.symm s.sum) = s.sum := e.toLinearEquiv.apply_symm_apply _
  simpa only [LinearEquiv.coe_coe, he] using (F.energy_map e (e.toLinearEquiv.symm s.sum)).symm

/-- If the metric separates reference vectors in its second argument, recomputing energy
on the same momenta after transporting the frame preserves the energy functional exactly
when the isometry fixes the reference vector. -/
theorem energy_map_eq_iff (F : Frame g) (e : g.IsometryEquiv g) (hg : g.SeparatingRight) :
    (F.map e).energy = F.energy ↔ e F.n = F.n := by
  refine ⟨fun hE => ?_, fun hn => ?_⟩
  · have hd : Real.sqrt (g F.n F.n) ≠ 0 := (Real.sqrt_pos.mpr F.timelike).ne'
    apply sub_eq_zero.mp
    refine hg _ fun p => ?_
    have hp := LinearMap.congr_fun hE p
    simp only [energy_apply, map_n, e.map_app] at hp
    rw [map_sub, sub_eq_zero]
    exact (div_left_inj₀ hd).mp hp
  · have hF : F.map e = F := Frame.ext hn
    rw [hF]

end Frame

end EpsilonEridani.QFT.Jets
