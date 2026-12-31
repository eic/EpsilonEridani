/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.HalfAngleReflection
public import EpsilonEridani.QFT.Jets.Frame.MassShell
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import EpsilonEridani.Mathematics.MeasureTheory.Measure.Lebesgue.EqHaarExtensions
import EpsilonEridani.Mathematics.SpecialFunctions.Trigonometric.ZeroSet
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Spatial reflections and reflection-invariant measures on the momentum space

For a unit spatial direction `v`, one with `E(v) = 0` and `g v v = -1`, the reflection
`g.reflection v` changes neither energies nor spatial norms. This file defines the measures on the
momentum space that are invariant under all these reflections and nondegenerate, in the sense that
almost every momentum has a nonzero component along any given spatial direction.

In a plane spanned by two orthonormal spatial directions, reflecting a momentum `y` in the direction
at angle `φ / 2` (`LinearMap.BilinForm.halfAngleDirection`) turns its component in the plane through
a full circle as `φ` varies. The opening angle between `y`, reflected and shifted by a fixed
momentum, and another momentum then takes any given value only for a null set of `φ`.

## Main definitions

* `Frame.IsReflectionInvariantNondegenerate`: invariance under the reflections in spatial
  directions, together with nondegeneracy.

## Main statements

* `Frame.energy_reflection`: a reflection in a spatial direction preserves the energy.
* `Frame.apply_spatialPart_reflection_add`, `Frame.apply_spatialPart_reflection_add_self`: the
  products of spatial parts for a reflected and shifted momentum, as trigonometric polynomials in
  `φ`.
* `Frame.ae_cosAngle_reflection_add_ne`: for almost every `φ` the cosine of the opening angle
  between the reflected and shifted momentum and a fixed one differs from a given number.
* `Frame.isReflectionInvariantNondegenerate_of_isAddHaarMeasure`: additive Haar measure on the
  momentum space is reflection-invariant and nondegenerate.
* `Frame.isReflectionInvariantNondegenerate_map_onShellMomentum`: so is, for a fixed mass, the image
  of additive Haar measure on the spatial momenta under `Frame.onShellMomentum`.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Jets.Frame

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open LinearMap.BilinForm (halfAngleDirection halfAngleDirection_def)
open MeasureTheory

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V} (F : Frame g)

/-! ### Reflections in spatial directions -/

/-- A reflection in a spatial direction preserves the energy. -/
theorem energy_reflection {v : V} (hv : F.energy v = 0) (p : V) :
    F.energy (g.reflection v p) = F.energy p := by
  simp [LinearMap.BilinForm.reflection_apply, hv]

/-- A direction in a spatial plane carries no energy. -/
theorem energy_halfAngleDirection {e₁ e₂ : V} (h₁ : F.energy e₁ = 0) (h₂ : F.energy e₂ = 0)
    (φ : ℝ) : F.energy (halfAngleDirection e₁ e₂ φ) = 0 := by
  simp [halfAngleDirection_def, h₁, h₂]

/-- The product of the spatial parts of `y`, reflected in the direction at angle `φ / 2` and shifted
by `u`, and of `b` is a first-order trigonometric polynomial in `φ`. -/
theorem apply_spatialPart_reflection_add (hg : g.IsSymm) {e₁ e₂ : V} (hE₁ : F.energy e₁ = 0)
    (hE₂ : F.energy e₂ = 0) (h₁ : g e₁ e₁ = -1) (h₂ : g e₂ e₂ = -1) (h₁₂ : g e₁ e₂ = 0) (φ : ℝ)
    (y u b : V) :
    g (F.spatialPart (g.reflection (halfAngleDirection e₁ e₂ φ) y + u)) (F.spatialPart b) =
      (g y b + g e₁ y * g e₁ b + g e₂ y * g e₂ b + g u b - F.energy (y + u) * F.energy b) +
        (g e₁ y * g e₁ b - g e₂ y * g e₂ b) * Real.cos φ +
        (g e₁ y * g e₂ b + g e₂ y * g e₁ b) * Real.sin φ := by
  rw [F.spatialPart_pairing_spatialPart hg, map_add F.energy,
    F.energy_reflection (F.energy_halfAngleDirection hE₁ hE₂ φ), ← map_add F.energy, map_add g,
    LinearMap.add_apply, g.apply_reflection_halfAngleDirection hg h₁ h₂ h₁₂]
  ring

/-- The square of the spatial part of `y`, reflected in the direction at angle `φ / 2` and shifted
by `u`, is a first-order trigonometric polynomial in `φ`. -/
theorem apply_spatialPart_reflection_add_self (hg : g.IsSymm) {e₁ e₂ : V} (hE₁ : F.energy e₁ = 0)
    (hE₂ : F.energy e₂ = 0) (h₁ : g e₁ e₁ = -1) (h₂ : g e₂ e₂ = -1) (h₁₂ : g e₁ e₂ = 0) (φ : ℝ)
    (y u : V) :
    g (F.spatialPart (g.reflection (halfAngleDirection e₁ e₂ φ) y + u))
        (F.spatialPart (g.reflection (halfAngleDirection e₁ e₂ φ) y + u)) =
      (g y y + g u u - F.energy (y + u) ^ 2 +
          2 * (g y u + g e₁ y * g e₁ u + g e₂ y * g e₂ u)) +
        2 * (g e₁ y * g e₁ u - g e₂ y * g e₂ u) * Real.cos φ +
        2 * (g e₁ y * g e₂ u + g e₂ y * g e₁ u) * Real.sin φ := by
  set r := g.reflection (halfAngleDirection e₁ e₂ φ) y with hr
  have hE : F.energy (r + u) = F.energy (y + u) := by
    rw [map_add, hr, F.energy_reflection (F.energy_halfAngleDirection hE₁ hE₂ φ), map_add]
  have hrr : g r r = g y y := g.isOrthogonal_reflection hg _ y y
  have hru := g.apply_reflection_halfAngleDirection hg h₁ h₂ h₁₂ φ y u
  have hsq : g (r + u) (r + u) = g r r + 2 * g r u + g u u := by
    simp only [map_add, LinearMap.add_apply, hg.eq u r]
    ring
  rw [F.spatialPart_pairing_spatialPart hg, hE, hsq, hrr]
  linear_combination 2 * hru

/-- The opening angle between `y`, reflected in the direction at angle `φ / 2` and shifted by `u`,
and a momentum `b` has any given cosine only for a null set of `φ`, if `y` and `b` have a nonzero
component along `e₁`. -/
theorem ae_cosAngle_reflection_add_ne (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) {e₁ e₂ : V}
    (hE₁ : F.energy e₁ = 0) (hE₂ : F.energy e₂ = 0) (h₁ : g e₁ e₁ = -1)
    (h₂ : g e₂ e₂ = -1) (h₁₂ : g e₁ e₂ = 0) {y b : V} (hy : g e₁ y ≠ 0) (hb : g e₁ b ≠ 0)
    (u : V) (c : ℝ) :
    ∀ᵐ φ : ℝ, F.cosAngle (g.reflection (halfAngleDirection e₁ e₂ φ) y + u) b ≠ c := by
  set C := c ^ 2 * g (F.spatialPart b) (F.spatialPart b)
  filter_upwards [ae_sq_add_mul_cos_add_mul_sin_ne
    (mul_sub_mul_ne_zero_or_mul_add_mul_ne_zero (c := g e₂ y) (d := g e₂ b) hy hb)
    (g y b + g e₁ y * g e₁ b + g e₂ y * g e₂ b + g u b - F.energy (y + u) * F.energy b)
    (C * (g y y + g u u - F.energy (y + u) ^ 2 +
      2 * (g y u + g e₁ y * g e₁ u + g e₂ y * g e₂ u)))
    (C * (2 * (g e₁ y * g e₁ u - g e₂ y * g e₂ u)))
    (C * (2 * (g e₁ y * g e₂ u + g e₂ y * g e₁ u)))] with φ hφ h
  have hab := F.apply_spatialPart_reflection_add hg hE₁ hE₂ h₁ h₂ h₁₂ φ y u b
  have haa := F.apply_spatialPart_reflection_add_self hg hE₁ hE₂ h₁ h₂ h₁₂ φ y u
  set a := g.reflection (halfAngleDirection e₁ e₂ φ) y + u
  -- a given cosine `c` means `(g a_s b_s)² = c² (g a_s a_s) (g b_s b_s)`
  have key := F.cosAngle_mul_spatialNorm_mul_spatialNorm hg hs a b
  rw [h] at key
  have hsq : g (F.spatialPart a) (F.spatialPart b) ^ 2 =
      C * g (F.spatialPart a) (F.spatialPart a) := by
    have : g (F.spatialPart a) (F.spatialPart b) ^ 2 =
      c ^ 2 * (F.spatialNorm a ^ 2 * F.spatialNorm b ^ 2) := by
        linear_combination (-c * (F.spatialNorm a * F.spatialNorm b) +
          g (F.spatialPart a) (F.spatialPart b)) * key
    rw [this, F.spatialNorm_sq (hs a), F.spatialNorm_sq (hs b)]
    ring
  rw [hab, haa] at hsq
  exact hφ (by linear_combination hsq)

/-! ### Reflection-invariant measures -/

/-- A measure on the momentum space is *reflection-invariant and nondegenerate* in the frame if it
is invariant under the reflection in every unit spatial direction and gives measure zero to the
momenta with vanishing component along any one of them. -/
structure IsReflectionInvariantNondegenerate [MeasurableSpace V] (μ : Measure V) : Prop where
  /-- The measure is invariant under the reflection in every unit spatial direction. -/
  measurePreserving_reflection : ∀ v, F.energy v = 0 → g v v = -1 →
    MeasurePreserving (g.reflection v) μ μ
  /-- Almost every momentum has a nonzero component along any given unit spatial direction. -/
  ae_apply_ne_zero : ∀ v, F.energy v = 0 → g v v = -1 → ∀ᵐ p ∂μ, g v p ≠ 0

section Topology

variable [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V]

variable [MeasurableSpace V] [BorelSpace V]

/-! The canonical topology is that of a finite power of `ℝ`. -/

private local instance : IsTopologicalAddGroup V := IsModuleTopology.isTopologicalAddGroup ℝ V

private local instance : ContinuousSMul ℝ V := IsModuleTopology.toContinuousSMul ℝ V

private local instance : T2Space V := TauCeti.ModuleTopology.t2Space (Module.finBasis ℝ V)

private local instance : IsModuleTopology ℝ (LinearMap.ker F.energy) :=
  isModuleTopologyOfFiniteDimensional

/-- A linear involution has determinant `± 1`, so it preserves additive Haar measure. -/
private theorem measurePreserving_of_involutive {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsModuleTopology ℝ E] [Module.Finite ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (f : E →ₗ[ℝ] E)
    (hf : Function.Involutive f) : MeasurePreserving f μ μ := by
  refine (LinearEquiv.ofInvolutive f hf).measurePreserving_addHaar_of_det_sq_eq_one μ ?_
  rw [sq, ← map_mul, show LinearEquiv.ofInvolutive f hf * LinearEquiv.ofInvolutive f hf = 1 from
    LinearEquiv.ext hf, map_one]

/-- Every additive Haar measure on the momentum space is reflection-invariant and
nondegenerate. -/
theorem isReflectionInvariantNondegenerate_of_isAddHaarMeasure (μ : Measure V)
    [μ.IsAddHaarMeasure] : F.IsReflectionInvariantNondegenerate μ := by
  refine ⟨fun v _ _ => measurePreserving_of_involutive μ _
    (g.reflection_reflection_apply v), fun v _ hv => LinearMap.ae_apply_ne_zero μ fun h => ?_⟩
  simp [h] at hv

/-- For a fixed mass, the image of an additive Haar measure on the spatial momenta under
`Frame.onShellMomentum m` is reflection-invariant and nondegenerate. -/
theorem isReflectionInvariantNondegenerate_map_onShellMomentum (hg : g.IsSymm) (m : ℝ)
    (μ : Measure (LinearMap.ker F.energy))
    [μ.IsAddHaarMeasure] :
    F.IsReflectionInvariantNondegenerate
      (μ.map fun x : LinearMap.ker F.energy => F.onShellMomentum m x) := by
  have hP : Measurable fun x : LinearMap.ker F.energy => F.onShellMomentum m x := by
    fun_prop
  have hsymm {v : V} (hv : F.energy v = 0) (x : V) : g v (F.onShellMomentum m x) = g v x := by
    have hvn : g v F.n = 0 := F.energy_eq_zero_iff.1 hv
    simp [onShellMomentum_def, spatialPart_apply, hvn]
  refine ⟨fun v hv hvv => ?_, fun v hv hvv => ?_⟩
  · -- the reflection restricted to the spatial momenta
    have hmaps : ∀ x ∈ LinearMap.ker F.energy, g.reflection v x ∈ LinearMap.ker F.energy :=
      fun x hx => by rwa [LinearMap.mem_ker, F.energy_reflection hv]
    have hR := measurePreserving_of_involutive μ ((g.reflection v).restrict hmaps)
      fun x => Subtype.ext (g.reflection_reflection_apply v x)
    have hrefl : Measurable (g.reflection v) :=
      (IsModuleTopology.continuous_of_linearMap (R := ℝ) _).measurable
    refine ⟨hrefl, ?_⟩
    rw [Measure.map_map hrefl hP]
    conv_rhs => rw [← hR.map_eq, Measure.map_map hP hR.measurable]
    congr 1
    ext1 x
    have hx : F.spatialPart x = x := F.spatialPart_eq_self_of_energy_eq_zero x.property
    have hx' : F.spatialPart (g.reflection v x) = g.reflection v x :=
      F.spatialPart_eq_self_of_energy_eq_zero (hmaps x x.property)
    have hn : g.reflection v F.n = F.n :=
      g.reflection_apply_of_orthogonal _ _ (F.energy_eq_zero_iff.1 hv)
    have hnorm : F.spatialNorm (g.reflection v x) = F.spatialNorm (x : V) := by
      rw [spatialNorm_def, spatialNorm_def, hx, hx', g.isOrthogonal_reflection hg]
    simp [onShellMomentum_def, hx, hx', hn, hnorm]
  · have hm : MeasurableSet {p | g v p ≠ 0} :=
      ((IsModuleTopology.continuous_of_linearMap (R := ℝ) (g v)).measurable
        (measurableSet_singleton 0)).compl
    rw [ae_map_iff hP.aemeasurable hm]
    filter_upwards [LinearMap.ae_apply_ne_zero μ (F.domRestrict_ker_energy_ne_zero hv hvv)]
      with x hx
    rwa [hsymm hv]

/-- The image of a σ-finite measure on the spatial momenta under `Frame.onShellMomentum m` is
σ-finite. -/
theorem sigmaFinite_map_onShellMomentum (m : ℝ) (μ : Measure (LinearMap.ker F.energy))
    [SigmaFinite μ] :
    SigmaFinite (μ.map fun x : LinearMap.ker F.energy => F.onShellMomentum m x) := by
  have hP : Measurable fun x : LinearMap.ker F.energy => F.onShellMomentum m x := by
    fun_prop
  let Q : V → LinearMap.ker F.energy := fun p => ⟨F.spatialPart p, F.energy_spatialPart p⟩
  have hQ : Measurable Q := F.continuous_spatialPart.measurable.subtype_mk
  have hQP : Q ∘ (fun x : LinearMap.ker F.energy => F.onShellMomentum m x) = id := by
    ext x
    simpa [Q] using F.spatialPart_eq_self_of_energy_eq_zero x.property
  have h : SigmaFinite ((μ.map fun x : LinearMap.ker F.energy => F.onShellMomentum m x).map Q) := by
    rw [Measure.map_map hQ hP, hQP, Measure.map_id]
    infer_instance
  exact h.of_map _ hQ.aemeasurable

end Topology

end EpsilonEridani.QFT.Jets.Frame
