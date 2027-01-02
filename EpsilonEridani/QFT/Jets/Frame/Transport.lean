/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.IsometryExtensions
public import EpsilonEridani.QFT.Jets.Frame.Basic
public import EpsilonEridani.QFT.Jets.Observable.Transport
public import Mathlib.LinearAlgebra.BilinearForm.Isometry
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic

/-!
# Transport of jet observables between frames

`Frame.map F e` transports a frame along a bilinear isometry `e : g →bᵢ h`
(Mathlib's `LinearMap.BilinForm.Isometry`) by sending its reference vector to the target
space. Energies, spatial projections and opening angles are covariant
when the frame and the momenta are transformed together. For an isometric equivalence,
including Lorentz transformations, total energy in the transported frame is the transport
of the original total-energy observable.

The restriction `Frame.restrict` of a frame to a subspace containing its reference vector is
transported back to the frame by the inclusion, so energies, spatial parts, spatial norms and
opening angles of momenta in the subspace are the same relative to the restricted frame.

If the form is right-separating (`g.SeparatingRight`), a self-isometry leaves the energy
functional unchanged exactly when it fixes the frame's reference vector.

## Main definitions and statements

* `Frame.map` transports a frame along a bilinear isometry.
* `Frame.energy_map`, `Frame.spatialPart_map`, `Frame.spatialNorm_map`, `Frame.cosAngle_map`
  and `Frame.angle_map` establish covariance, with corresponding `*_map_apply` lemmas
  for isometric equivalences.
* `Frame.restrict` restricts a frame to a subspace containing its reference vector, and
  `Frame.map_restrictIsometry_restrict` transports it back along the inclusion;
  `Frame.energy_restrict`, `Frame.coe_spatialPart_restrict`, `Frame.spatialNorm_restrict`,
  `Frame.cosAngle_restrict` and `Frame.angle_restrict` compare it with the frame.
* `Frame.transportObservable_energy_sum` identifies the transported total-energy observable.
* `Frame.energy_map_eq_iff` characterizes when frame transport fixes the energy functional.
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

/-- Transport along an isometric equivalence followed by its inverse fixes the source frame. -/
@[simp]
theorem map_symm_comp (F : Frame g) (e : g.IsometryEquiv h) :
    F.map (e.symm.toIsometry.comp e.toIsometry) = F := by
  ext
  simp

/-- Transport along the inverse followed by the original equivalence fixes the target frame. -/
@[simp]
theorem map_comp_symm (F : Frame h) (e : g.IsometryEquiv h) :
    F.map (e.toIsometry.comp e.symm.toIsometry) = F := by
  ext
  simp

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
  have hinv : ⇑e.toLinearEquiv.symm = e.symm := e.symm.coe_toLinearEquiv
  rw [transportObservable_apply, ← map_multiset_sum, energy_map_apply, hinv]

/-- If the metric is right-separating (`g.SeparatingRight`), transporting the frame leaves
its energy functional unchanged exactly when the isometry fixes the reference vector. -/
theorem energy_map_eq_iff (F : Frame g) (e : g →bᵢ g) (hg : g.SeparatingRight) :
    (F.map e).energy = F.energy ↔ e F.n = F.n := by
  simpa only [map_n] using F.energy_eq_iff_n_eq (F.map e) hg (by rw [map_n, e.map_app])

/-! ### Restriction to a subspace -/

section Restrict

variable (F : Frame g) (S : Submodule ℝ V) (hn : F.n ∈ S)

/-- The restriction of a frame to a subspace of momenta containing the frame vector. -/
def restrict : Frame (g.restrict S) where
  n := ⟨F.n, hn⟩
  timelike := by simpa [LinearMap.BilinForm.restrict_apply] using F.timelike

@[simp]
theorem coe_n_restrict : ((F.restrict S hn).n : V) = F.n :=
  (rfl)

/-- The inclusion of the subspace transports the restricted frame back to the frame. -/
@[simp]
theorem map_restrictIsometry_restrict : (F.restrict S hn).map (g.restrictIsometry S) = F := by
  ext
  simp

@[simp]
theorem energy_restrict (p : S) : (F.restrict S hn).energy p = F.energy p := by
  simpa only [map_restrictIsometry_restrict, LinearMap.BilinForm.restrictIsometry_apply] using
    ((F.restrict S hn).energy_map (g.restrictIsometry S) p).symm

/-- Spatial parts relative to a restricted frame are those relative to the frame. -/
@[simp]
theorem coe_spatialPart_restrict (p : S) :
    ((F.restrict S hn).spatialPart p : V) = F.spatialPart p := by
  simpa only [map_restrictIsometry_restrict, LinearMap.BilinForm.restrictIsometry_apply] using
    ((F.restrict S hn).spatialPart_map (g.restrictIsometry S) p).symm

@[simp]
theorem spatialNorm_restrict (p : S) : (F.restrict S hn).spatialNorm p = F.spatialNorm p := by
  simpa only [map_restrictIsometry_restrict, LinearMap.BilinForm.restrictIsometry_apply] using
    ((F.restrict S hn).spatialNorm_map (g.restrictIsometry S) p).symm

@[simp]
theorem cosAngle_restrict (a b : S) : (F.restrict S hn).cosAngle a b = F.cosAngle a b := by
  simpa only [map_restrictIsometry_restrict, LinearMap.BilinForm.restrictIsometry_apply] using
    ((F.restrict S hn).cosAngle_map (g.restrictIsometry S) a b).symm

@[simp]
theorem angle_restrict (a b : S) : (F.restrict S hn).angle a b = F.angle a b := by
  simpa only [map_restrictIsometry_restrict, LinearMap.BilinForm.restrictIsometry_apply] using
    ((F.restrict S hn).angle_map (g.restrictIsometry S) a b).symm

end Restrict

end Frame

end EpsilonEridani.QFT.Jets
