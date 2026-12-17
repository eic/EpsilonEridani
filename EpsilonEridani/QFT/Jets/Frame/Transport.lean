/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.IsometryEquiv
public import EpsilonEridani.QFT.Jets.Frame.Basic
public import EpsilonEridani.QFT.Jets.Observable.Transport
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic

/-!
# Transport of jet observables between frames

Mathlib's `LinearMap.BilinForm.Isometry` transports a frame by sending its reference
vector to the target space. Energies, spatial projections and opening angles are covariant
when the frame and the momenta are transformed together. For an isometric equivalence,
including Lorentz transformations, total energy in the transported frame is the transport
of the original total-energy observable.

If the form is right-separating (`g.SeparatingRight`), a self-isometry leaves the energy
functional unchanged exactly when it fixes the frame's reference vector.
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
def map (F : Frame g) (e : g →bᵢ h) : Frame h where
  n := e F.n
  timelike := by simpa only [e.map_app] using F.timelike

/-- The reference vector of the transported frame. -/
@[simp]
theorem map_n (F : Frame g) (e : g →bᵢ h) : (F.map e).n = e F.n :=
  (rfl)

/-- The identity isometry fixes the frame. -/
@[simp]
theorem map_id (F : Frame g) : F.map (.id g) = F := by
  ext
  simp

/-- Frame transport composes in the order of the isometries. -/
@[simp]
theorem map_map [AddCommGroup U] [Module ℝ U] {i : Bilin U} (F : Frame g)
    (e : g →bᵢ h) (f : h →bᵢ i) : (F.map e).map f = F.map (f.comp e) := by
  ext
  simp

/-- Transport back along the inverse isometry recovers the source frame. -/
@[simp]
theorem map_symm_comp (F : Frame g) (e : g.IsometryEquiv h) :
    F.map (e.symm.toIsometry.comp e.toIsometry) = F := by
  ext
  simp only [map_n, LinearMap.BilinForm.Isometry.comp_apply,
    LinearMap.BilinForm.IsometryEquiv.toIsometry_apply,
    LinearMap.BilinForm.IsometryEquiv.symm_apply_apply]

/-- Transport back along the original isometry recovers the target frame. -/
@[simp]
theorem map_comp_symm (F : Frame h) (e : g.IsometryEquiv h) :
    F.map (e.toIsometry.comp e.symm.toIsometry) = F := by
  ext
  simp only [map_n, LinearMap.BilinForm.Isometry.comp_apply,
    LinearMap.BilinForm.IsometryEquiv.toIsometry_apply,
    LinearMap.BilinForm.IsometryEquiv.apply_symm_apply]

/-- Energy is unchanged when both the momentum and the frame are transported. -/
@[simp]
theorem energy_map (F : Frame g) (e : g →bᵢ h) (p : V) :
    (F.map e).energy (e p) = F.energy p := by
  simp only [energy_apply, map_n, e.map_app]

/-- Energy in the transported frame is evaluated on the inverse image of the momentum. -/
@[simp]
theorem energy_map_apply (F : Frame g) (e : g.IsometryEquiv h) (q : W) :
    (F.map e.toIsometry).energy q = F.energy (e.symm q) := by
  simpa only [e.toIsometry_apply, e.apply_symm_apply] using F.energy_map e.toIsometry (e.symm q)

/-- The spatial projection transforms by the same isometry as the momentum. -/
@[simp]
theorem spatialPart_map (F : Frame g) (e : g →bᵢ h) (p : V) :
    (F.map e).spatialPart (e p) = e (F.spatialPart p) := by
  simp only [spatialPart_apply, map_n, e.map_app, map_sub, map_smul]

/-- The spatial projection in the transported frame is the image of the spatial projection
of the inverse momentum. -/
@[simp]
theorem spatialPart_map_apply (F : Frame g) (e : g.IsometryEquiv h) (q : W) :
    (F.map e.toIsometry).spatialPart q = e (F.spatialPart (e.symm q)) := by
  simpa only [e.toIsometry_apply, e.apply_symm_apply] using
    F.spatialPart_map e.toIsometry (e.symm q)

/-- The magnitude of the spatial momentum is unchanged under simultaneous transport. -/
@[simp]
theorem spatialNorm_map (F : Frame g) (e : g →bᵢ h) (p : V) :
    (F.map e).spatialNorm (e p) = F.spatialNorm p := by
  simp only [spatialNorm_def, spatialPart_map, e.map_app]

/-- The spatial magnitude in the transported frame is evaluated on the inverse momentum. -/
@[simp]
theorem spatialNorm_map_apply (F : Frame g) (e : g.IsometryEquiv h) (q : W) :
    (F.map e.toIsometry).spatialNorm q = F.spatialNorm (e.symm q) := by
  simpa only [e.toIsometry_apply, e.apply_symm_apply] using
    F.spatialNorm_map e.toIsometry (e.symm q)

/-- The cosine of the opening angle is unchanged under simultaneous transport. -/
@[simp]
theorem cosAngle_map (F : Frame g) (e : g →bᵢ h) (p q : V) :
    (F.map e).cosAngle (e p) (e q) = F.cosAngle p q := by
  simp only [cosAngle_def, spatialPart_map, spatialNorm_map, e.map_app]

/-- The cosine in the transported frame is evaluated on the inverse images of both momenta. -/
@[simp]
theorem cosAngle_map_apply (F : Frame g) (e : g.IsometryEquiv h) (q q' : W) :
    (F.map e.toIsometry).cosAngle q q' = F.cosAngle (e.symm q) (e.symm q') := by
  simpa only [e.toIsometry_apply, e.apply_symm_apply] using
    F.cosAngle_map e.toIsometry (e.symm q) (e.symm q')

/-- The opening angle is unchanged under simultaneous transport. -/
@[simp]
theorem angle_map (F : Frame g) (e : g →bᵢ h) (p q : V) :
    (F.map e).angle (e p) (e q) = F.angle p q := by
  simp only [angle_def, cosAngle_map]

/-- The opening angle in the transported frame is evaluated on the inverse images of both
momenta. -/
@[simp]
theorem angle_map_apply (F : Frame g) (e : g.IsometryEquiv h) (q q' : W) :
    (F.map e.toIsometry).angle q q' = F.angle (e.symm q) (e.symm q') := by
  simpa only [e.toIsometry_apply, e.apply_symm_apply] using
    F.angle_map e.toIsometry (e.symm q) (e.symm q')

/-- The total-energy observable in the transported frame agrees with transport by inverse
image of the momenta. -/
theorem transportObservable_energy_sum (F : Frame g) (e : g.IsometryEquiv h) :
    transportObservable e.toLinearEquiv (fun s => F.energy s.sum) =
      fun s => (F.map e.toIsometry).energy s.sum := by
  ext s
  rw [transportObservable_apply, ← map_multiset_sum, energy_map_apply,
    coe_bilinFormIsometryEquiv_symm_toLinearEquiv]

/-- If the metric is right-separating (`g.SeparatingRight`), transporting the frame leaves
its energy functional unchanged exactly when the isometry fixes the reference vector. -/
theorem energy_map_eq_iff (F : Frame g) (e : g →bᵢ g) (hg : g.SeparatingRight) :
    (F.map e).energy = F.energy ↔ e F.n = F.n :=
  F.energy_eq_iff_n_eq (F.map e) hg (e.map_app _ _)

end Frame

end EpsilonEridani.QFT.Jets
