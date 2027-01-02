/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Tensors.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
/-!

# Hadronic tensor densities over final-state configurations

The hadronic tensor of a process is a sum over the final states that the process produces. When
the final states are described by a measure space `(Ω, ν)` of configurations, each configuration
`ω` contributes a tensor, and the hadronic tensor of a set `s` of accepted configurations is the
integral of these contributions over `s`. This file provides that integral, its dependence on
the set, and the transfer of `Tensors.Hadronic.Assumptions` from the contributions to the
integral. It feeds measurements that accept only part of the final state, such as the
dissociation bound of diffractive scattering.

## Main definitions

* `HadronicTensorDensity V ν`: a tensor-valued function on `Ω` whose components are
  `ν`-integrable, the contribution of each final-state configuration.
* `HadronicTensorDensity.tensorOn w s`: the tensor of the configurations in a set `s`, the
  integral of `w` over `s`.

## Main results

* `HadronicTensorDensity.assumptions_tensorOn`: if almost every configuration in `s` contributes a
  covariant, conserved, symmetric tensor, then so does the tensor of `s`.
* `HadronicTensorDensity.tensorOn_apply_self_nonneg`: if almost every configuration in `s`
  contributes a tensor that is non-negative along `v`, then so does the tensor of `s`.
* `HadronicTensorDensity.tensorOn_union`, `HadronicTensorDensity.tensorOn_union₀`: the tensor of a
  (almost) disjoint union is the sum of the tensors of the two sets.
* `HadronicTensorDensity.tensorOn_congr_set`, `HadronicTensorDensity.tensorOn_congr_ae`: the
  tensor of `s` depends on `s` and on the contributions only up to null sets.

## References

* Particle Data Group, *Structure Functions* review, for the hadronic tensor as a sum over
  final states.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.Tensors

open MeasureTheory Set
open Kinematics (Bilin DisKinematics)
open Hadronic (Assumptions)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {Ω : Type*} [MeasurableSpace Ω]
  {ν : Measure Ω}

/-- **A hadronic tensor density** on final-state configurations: `tensor ω` is the contribution
of the configuration `ω` to the hadronic tensor, every component of which is `ν`-integrable. The
kinematic point the density belongs to is implicit. The structure does not record it, so the
caller must keep it consistent with the `DisKinematics` used for the projections. -/
@[ext]
structure HadronicTensorDensity (V : Type) [AddCommGroup V] [Module ℝ V] (ν : Measure Ω) where
  /-- The contribution of each final-state configuration. -/
  tensor : Ω → Bilin V
  /-- Every component of the contribution is integrable. -/
  integrable : ∀ v u : V, Integrable (fun ω => tensor ω v u) ν

namespace HadronicTensorDensity

/-- **The tensor of a set of configurations**: the integral of the contributions `w` over the
configurations in `s`. -/
def tensorOn (w : HadronicTensorDensity V ν) (s : Set Ω) : Bilin V :=
  LinearMap.mk₂ ℝ (fun v u => ∫ ω in s, w.tensor ω v u ∂ν)
    (fun v v' u => by
      simp only [map_add, LinearMap.add_apply]
      exact integral_add (w.integrable v u).restrict (w.integrable v' u).restrict)
    (fun c v u => by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact integral_const_mul c _)
    (fun v u u' => by
      simp only [map_add]
      exact integral_add (w.integrable v u).restrict (w.integrable v u').restrict)
    (fun c v u => by
      simp only [map_smul, smul_eq_mul]
      exact integral_const_mul c _)

@[simp]
lemma tensorOn_apply (w : HadronicTensorDensity V ν) (s : Set Ω) (v u : V) :
    w.tensorOn s v u = ∫ ω in s, w.tensor ω v u ∂ν := (rfl)

/-- **The tensor of a set of configurations is covariant, conserved and symmetric** when almost
every configuration in `s` contributes a tensor satisfying `Tensors.Hadronic.Assumptions`. -/
theorem assumptions_tensorOn {g : Bilin V} {K : DisKinematics V} {w : HadronicTensorDensity V ν}
    {s : Set Ω} (h : ∀ᵐ ω ∂ν.restrict s, Assumptions g K (w.tensor ω)) :
    Assumptions g K (w.tensorOn s) := by
  refine ⟨fun f hf v u => ?_, fun v => ?_, fun v => ?_, ⟨fun v u => ?_⟩⟩ <;>
    simp only [tensorOn_apply]
  · exact integral_congr_ae (h.mono fun ω hω => hω.covariant f hf v u)
  · rw [integral_congr_ae (h.mono fun ω hω => hω.conserved_left v), integral_zero]
  · rw [integral_congr_ae (h.mono fun ω hω => hω.conserved_right v), integral_zero]
  · exact integral_congr_ae (h.mono fun ω hω => hω.symm.eq v u)

/-- **The tensor of a set of configurations is non-negative along `v`** when almost every
configuration in `s` contributes a tensor that is non-negative along `v`. -/
theorem tensorOn_apply_self_nonneg (w : HadronicTensorDensity V ν) {s : Set Ω} {v : V}
    (h : ∀ᵐ ω ∂ν.restrict s, 0 ≤ w.tensor ω v v) : 0 ≤ w.tensorOn s v v := by
  rw [tensorOn_apply]
  exact integral_nonneg_of_ae h

/-- The tensor of no configurations vanishes. -/
@[simp]
lemma tensorOn_empty (w : HadronicTensorDensity V ν) : w.tensorOn ∅ = 0 := by
  ext v u
  simp

/-- The tensor of all configurations is the integral of the contributions against `ν`. -/
lemma tensorOn_univ_apply (w : HadronicTensorDensity V ν) (v u : V) :
    w.tensorOn univ v u = ∫ ω, w.tensor ω v u ∂ν := by
  rw [tensorOn_apply, setIntegral_univ]

/-- **The tensor of an almost disjoint union** is the sum of the tensors of the two sets. -/
lemma tensorOn_union₀ (w : HadronicTensorDensity V ν) {s t : Set Ω} (hst : AEDisjoint ν s t)
    (ht : NullMeasurableSet t ν) : w.tensorOn (s ∪ t) = w.tensorOn s + w.tensorOn t := by
  ext v u
  rw [LinearMap.add_apply, LinearMap.add_apply, tensorOn_apply, tensorOn_apply, tensorOn_apply]
  exact setIntegral_union₀ hst ht (w.integrable v u).integrableOn (w.integrable v u).integrableOn

/-- **The tensor of a disjoint union** is the sum of the tensors of the two sets. -/
lemma tensorOn_union (w : HadronicTensorDensity V ν) {s t : Set Ω} (hst : Disjoint s t)
    (ht : MeasurableSet t) : w.tensorOn (s ∪ t) = w.tensorOn s + w.tensorOn t :=
  w.tensorOn_union₀ hst.aedisjoint ht.nullMeasurableSet

/-- The tensor of a set of configurations depends on the set only up to a `ν`-null set. -/
lemma tensorOn_congr_set (w : HadronicTensorDensity V ν) {s t : Set Ω} (h : s =ᵐ[ν] t) :
    w.tensorOn s = w.tensorOn t := by
  ext v u
  rw [tensorOn_apply, tensorOn_apply, setIntegral_congr_set h]

/-- The tensor of a set of configurations depends on the contributions only inside that set,
up to a `ν`-null set. -/
lemma tensorOn_congr_ae {w w' : HadronicTensorDensity V ν} (s : Set Ω)
    (h : ∀ᵐ ω ∂ν.restrict s, w.tensor ω = w'.tensor ω) : w.tensorOn s = w'.tensorOn s := by
  ext v u
  rw [tensorOn_apply, tensorOn_apply]
  exact integral_congr_ae (h.mono fun ω hω => congrArg (· v u) hω)

end HadronicTensorDensity

end EpsilonEridani.QFT.Scattering.DIS.Tensors
