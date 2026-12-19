/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.DissociationBound
public import EpsilonEridani.QFT.Scattering.DIS.Tensors.StructureFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.Set
/-!

# The diffractive hadronic tensor with a dissociation bound

At given kinematics `(p, q)` and given `(ξ, t)`, the hadronic tensor of the diffractive final
state is a sum over the target-side systems `Y` that the measurement accepts. Here the
target-side configurations form a measurable space `Ω` with a measure `ν`, each configuration
`ω` has a target-side mass `mY ω`, and the configuration contributes the tensor `w ω`, averaged
over the azimuth of the target-side momentum about `q`. The point `(p, q, ξ, t)` that the
density `w` belongs to is not a parameter of `w`: whoever supplies `w` must keep it consistent
with the `DisKinematics` used for the projections. The density is normalised per unit `ξ` and
`t`: its integral over the accepted configurations is the hadronic tensor differential in `ξ`
and `t` at that point. A measurement with dissociation bound
`M_Y^max` accepts the configurations with `M_Y ≤ M_Y^max`, so the restricted hadronic tensor is
the integral of `w` against `massBoundedCrossSection ν mY M_Y^max`. Its structure functions are
read off with the projections of `Tensors.StructureFunctions`, so they are functions of the bound.

## Main definitions

* `HadronicTensorDensity V ν`: a tensor-valued function on `Ω` whose components are
  `ν`-integrable, the contribution of each target-side configuration.
* `HadronicTensorDensity.tensorOn w s`: the tensor of the configurations in a set `s`, the
  integral of `w` over `s`; it depends on `s` and on the contributions `w` only up to null sets
  (`tensorOn_congr_set`, `tensorOn_congr_ae`).
* `hadronicTensorD4 w mY MYmax`: the diffractive hadronic tensor `W_D^{μν}` at fixed `(ξ, t)` with
  dissociation bound `M_Y^max`, the tensor of the configurations with `M_Y ≤ M_Y^max`.
* `F1D4`, `F2D4`, `FLD4`: the diffractive structure functions `F₁^{D(4)}`, `F₂^{D(4)}` and
  `F_L^{D(4)}` with dissociation bound `M_Y^max`, the transverse, rank-one and longitudinal
  projections of `hadronicTensorD4 w mY MYmax`.

## Main results

* `assumptions_hadronicTensorD4`: if almost every configuration with `M_Y ≤ M_Y^max` contributes
  a covariant, conserved, symmetric tensor, then so does the restricted tensor.
* `hadronicTensorD4_eq_add`: when `mY` is almost everywhere measurable, raising the bound from `a`
  to `b` adds the tensor of the mass band `a < M_Y ≤ b`, and so do `F1D4_eq_add`, `F2D4_eq_add`,
  `FLD4_eq_add` for the structure functions. With `a = M`, when almost every configuration has
  `M ≤ M_Y`, this splits them into their target-elastic and dissociative parts
  (`hadronicTensorD4_eq_tensorOn_preimage_singleton`).
* `isF1F2Decomposition_hadronicTensorD4`: a covariant, conserved, symmetric restricted tensor has
  the transverse decomposition of `Tensors.Basic` with coefficients `F₁^{D(4)}` and
  `projectedF2Coeff`, which is `F₂^{D(4)} / (p·q)` when `p·q ≠ 0`.
* `F1D4_eq_of_spectator`, `F2D4_eq_of_spectator`: for such a tensor, `F₁^{D(4)}` and `F₂^{D(4)}`
  do not depend on the choice of admissible spectator `e`.
* `FLD4_eq_FLExact`: `F_L^{D(4)} = (1 + 4 M² x² / Q²) F₂^{D(4)} - 2 x F₁^{D(4)}`, exactly in the
  target mass `M`.

## References

* H1 Collaboration, *Diffractive deep-inelastic scattering with a leading proton at HERA*,
  Eur. Phys. J. C **48** (2006) 749, §5.2, for the structure functions `F₂^{D(4)}` and
  `F_L^{D(4)}` at fixed `(ξ, t)`.
* H1 Collaboration, *Measurement and QCD analysis of the diffractive deep-inelastic scattering
  cross section at HERA*, Eur. Phys. J. C **48** (2006) 715, §2, for the diffractive variables
  and the `t`-integrated structure functions `F₂^{D(3)}`, `F_L^{D(3)}`.
* G. Wolf, *Review of high energy diffraction in real and virtual photon proton scattering at
  HERA*, Rept. Prog. Phys. **73** (2010) 116202, §3.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Diffractive

open MeasureTheory Set
open _root_.EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin DisKinematics)
open Tensors.Hadronic (Assumptions IsF1F2Decomposition SpectatorAssumptions pTransverse
  projectedF1 projectedF2 projectedF2Coeff projectedFL)
open Tensors.Longitudinal (FLExact)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {Ω : Type*} [MeasurableSpace Ω]
  {ν : Measure Ω}

/-- **A hadronic tensor density** on target-side configurations: `tensor ω` is the contribution
of the configuration `ω` to the diffractive hadronic tensor, every component of which is
`ν`-integrable. The kinematic point `(p, q, ξ, t)` the density belongs to is implicit. The
structure does not record it, so the caller must keep it consistent with the `DisKinematics`
used for the projections. The density is normalised per unit `ξ` and `t`: its integral over a
set of configurations is the hadronic tensor of that set, differential in `ξ` and `t`. -/
@[ext]
structure HadronicTensorDensity (V : Type) [AddCommGroup V] [Module ℝ V] (ν : Measure Ω) where
  /-- The contribution of each target-side configuration. -/
  tensor : Ω → Bilin V
  /-- Every component of the contribution is integrable. -/
  integrable : ∀ v u : V, Integrable (fun ω => tensor ω v u) ν

namespace HadronicTensorDensity

/-- **The tensor of a set of configurations**: the integral of the contributions `w` over the
target-side configurations in `s`. -/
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

/-- The tensor of no configurations vanishes. -/
@[simp]
lemma tensorOn_empty (w : HadronicTensorDensity V ν) : w.tensorOn ∅ = 0 := by
  ext v u
  rw [tensorOn_apply, setIntegral_empty, LinearMap.zero_apply, LinearMap.zero_apply]

/-- The tensor of all configurations is the integral of the contributions against `ν`. -/
lemma tensorOn_univ_apply (w : HadronicTensorDensity V ν) (v u : V) :
    w.tensorOn univ v u = ∫ ω, w.tensor ω v u ∂ν := by
  rw [tensorOn_apply, setIntegral_univ]

/-- The tensor of a set of configurations depends on the set only up to a `ν`-null set. -/
lemma tensorOn_congr_set (w : HadronicTensorDensity V ν) {s t : Set Ω} (h : s =ᵐ[ν] t) :
    w.tensorOn s = w.tensorOn t := by
  ext v u
  rw [tensorOn_apply, tensorOn_apply, setIntegral_congr_set h]

/-- The tensor of a set of configurations depends on the contributions only up to a `ν`-null
set. -/
lemma tensorOn_congr_ae {w w' : HadronicTensorDensity V ν}
    (h : ∀ᵐ ω ∂ν, w.tensor ω = w'.tensor ω) (s : Set Ω) : w.tensorOn s = w'.tensorOn s := by
  ext v u
  rw [tensorOn_apply, tensorOn_apply]
  exact integral_congr_ae (ae_restrict_of_ae (h.mono fun ω hω => congrArg (· v u) hω))

/-- **The tensor is additive over almost disjoint sets of configurations**, when the second set
is null-measurable. -/
theorem tensorOn_union (w : HadronicTensorDensity V ν) {s t : Set Ω} (hst : AEDisjoint ν s t)
    (ht : NullMeasurableSet t ν) : w.tensorOn (s ∪ t) = w.tensorOn s + w.tensorOn t := by
  ext v u
  rw [LinearMap.add_apply, LinearMap.add_apply, tensorOn_apply, tensorOn_apply, tensorOn_apply]
  exact setIntegral_union₀ hst ht (w.integrable v u).integrableOn (w.integrable v u).integrableOn

end HadronicTensorDensity

open HadronicTensorDensity (tensorOn_apply assumptions_tensorOn tensorOn_union
  tensorOn_congr_ae)

/-- **The diffractive hadronic tensor with dissociation bound `M_Y^max`**, at the `(ξ, t)` that
the density `w` belongs to: the tensor of the target-side configurations with
`M_Y ≤ M_Y^max`, the integral of the contributions `w` against
`massBoundedCrossSection ν mY MYmax` (`hadronicTensorD4_apply_eq_integral`). When
almost every configuration has `M ≤ M_Y`, the bound `M_Y^max = M` selects exactly the
configurations with `M_Y = M`, so the tensor at that bound is the tensor of the target-elastic
final state (`hadronicTensorD4_eq_tensorOn_preimage_singleton`). -/
def hadronicTensorD4 (w : HadronicTensorDensity V ν) (mY : Ω → ℝ) (MYmax : ℝ) : Bilin V :=
  w.tensorOn (mY ⁻¹' Iic MYmax)

lemma hadronicTensorD4_def (w : HadronicTensorDensity V ν) (mY : Ω → ℝ) (MYmax : ℝ) :
    hadronicTensorD4 w mY MYmax = w.tensorOn (mY ⁻¹' Iic MYmax) := (rfl)

@[simp]
lemma hadronicTensorD4_apply (w : HadronicTensorDensity V ν) (mY : Ω → ℝ) (MYmax : ℝ)
    (v u : V) :
    hadronicTensorD4 w mY MYmax v u = ∫ ω in mY ⁻¹' Iic MYmax, w.tensor ω v u ∂ν := (rfl)

/-- The restricted tensor is the integral of the contributions against the cross section
`massBoundedCrossSection ν mY MYmax` with dissociation bound `M_Y^max`. -/
lemma hadronicTensorD4_apply_eq_integral (w : HadronicTensorDensity V ν) (mY : Ω → ℝ)
    (MYmax : ℝ) (v u : V) :
    hadronicTensorD4 w mY MYmax v u =
      ∫ ω, w.tensor ω v u ∂massBoundedCrossSection ν mY MYmax := by
  rw [hadronicTensorD4_apply, massBoundedCrossSection_def]

/-- The restricted tensor depends on the contributions only up to a `ν`-null set
(`HadronicTensorDensity.tensorOn_congr_ae`); so do `F1D4`, `F2D4`, `FLD4` and `dSigmaD4`,
which are functions of it. -/
lemma hadronicTensorD4_congr_ae {w w' : HadronicTensorDensity V ν}
    (h : ∀ᵐ ω ∂ν, w.tensor ω = w'.tensor ω) (mY : Ω → ℝ) (MYmax : ℝ) :
    hadronicTensorD4 w mY MYmax = hadronicTensorD4 w' mY MYmax := by
  rw [hadronicTensorD4_def, hadronicTensorD4_def, tensorOn_congr_ae h]

/-- **The target-elastic tensor.** When almost every configuration has `M ≤ M_Y`, the tensor
with dissociation bound `M_Y^max = M` is the tensor of the configurations with `M_Y = M`
(`massBoundedCrossSection_eq_restrict_preimage_singleton`). -/
theorem hadronicTensorD4_eq_tensorOn_preimage_singleton (w : HadronicTensorDensity V ν)
    {mY : Ω → ℝ} {M : ℝ} (h : ∀ᵐ ω ∂ν, M ≤ mY ω) :
    hadronicTensorD4 w mY M = w.tensorOn (mY ⁻¹' {M}) := by
  ext v u
  rw [hadronicTensorD4_apply_eq_integral, massBoundedCrossSection_eq_restrict_preimage_singleton h,
    tensorOn_apply]

/-- **The restricted tensor is covariant, conserved and symmetric.** If almost every
target-side configuration accepted by the dissociation bound, that is almost every configuration
for `massBoundedCrossSection ν mY MYmax`, contributes a tensor satisfying
`Tensors.Hadronic.Assumptions`, then so does the diffractive hadronic tensor with that bound. -/
theorem assumptions_hadronicTensorD4 {g : Bilin V} {K : DisKinematics V}
    {w : HadronicTensorDensity V ν} {mY : Ω → ℝ} {MYmax : ℝ}
    (hw : ∀ᵐ ω ∂massBoundedCrossSection ν mY MYmax, Assumptions g K (w.tensor ω)) :
    Assumptions g K (hadronicTensorD4 w mY MYmax) := by
  rw [massBoundedCrossSection_def] at hw
  rw [hadronicTensorD4_def]
  exact assumptions_tensorOn hw

/-- **Additivity in the dissociation bound.** For `a ≤ b` and an almost everywhere measurable
target-side mass `mY`, the tensor with bound `b` is the tensor with bound `a` plus the tensor of
the mass band `a < M_Y ≤ b`. With `a = M` the target
mass, when almost every configuration has `M ≤ M_Y`, it is the target-elastic tensor plus the
dissociative tensor of the band `M < M_Y ≤ b`. -/
theorem hadronicTensorD4_eq_add (w : HadronicTensorDensity V ν) {mY : Ω → ℝ}
    (hmY : AEMeasurable mY ν) {a b : ℝ} (hab : a ≤ b) :
    hadronicTensorD4 w mY b = hadronicTensorD4 w mY a + w.tensorOn (mY ⁻¹' Ioc a b) := by
  ext v u
  rw [LinearMap.add_apply, LinearMap.add_apply, hadronicTensorD4_apply_eq_integral,
    hadronicTensorD4_apply_eq_integral,
    massBoundedCrossSection_eq_add_massBandCrossSection hmY hab, massBandCrossSection_def,
    integral_add_measure ((w.integrable v u).mono_measure (massBoundedCrossSection_le a))
      (w.integrable v u).restrict, tensorOn_apply]

/-! ## The diffractive structure functions -/

/-- **`F₁^{D(4)}` with dissociation bound `M_Y^max`**: the transverse projection of the
restricted tensor along a spectator `e`. -/
def F1D4 (g : Bilin V) (e : V) (w : HadronicTensorDensity V ν) (mY : Ω → ℝ) (MYmax : ℝ) : ℝ :=
  projectedF1 g e (hadronicTensorD4 w mY MYmax)

lemma F1D4_def (g : Bilin V) (e : V) (w : HadronicTensorDensity V ν) (mY : Ω → ℝ)
    (MYmax : ℝ) : F1D4 g e w mY MYmax = projectedF1 g e (hadronicTensorD4 w mY MYmax) := (rfl)

/-- **`F₂^{D(4)}` with dissociation bound `M_Y^max`**: the physical `F₂` projection of the
restricted tensor. -/
def F2D4 (g : Bilin V) (K : DisKinematics V) (e : V) (w : HadronicTensorDensity V ν)
    (mY : Ω → ℝ) (MYmax : ℝ) : ℝ :=
  projectedF2 g K e (hadronicTensorD4 w mY MYmax)

lemma F2D4_def (g : Bilin V) (K : DisKinematics V) (e : V) (w : HadronicTensorDensity V ν)
    (mY : Ω → ℝ) (MYmax : ℝ) :
    F2D4 g K e w mY MYmax = projectedF2 g K e (hadronicTensorD4 w mY MYmax) := (rfl)

/-- **`F_L^{D(4)}` with dissociation bound `M_Y^max`**: the longitudinal projection of the
restricted tensor along `p_T`. -/
def FLD4 (g : Bilin V) (K : DisKinematics V) (w : HadronicTensorDensity V ν) (mY : Ω → ℝ)
    (MYmax : ℝ) : ℝ :=
  projectedFL g K (hadronicTensorD4 w mY MYmax)

lemma FLD4_def (g : Bilin V) (K : DisKinematics V) (w : HadronicTensorDensity V ν)
    (mY : Ω → ℝ) (MYmax : ℝ) :
    FLD4 g K w mY MYmax = projectedFL g K (hadronicTensorD4 w mY MYmax) := (rfl)

section Additivity

variable {g : Bilin V} {K : DisKinematics V} {e : V} (w : HadronicTensorDensity V ν) {mY : Ω → ℝ}
  (hmY : AEMeasurable mY ν) {a b : ℝ} (hab : a ≤ b)
include hmY hab

/-- **`F₁^{D(4)}` is additive in the dissociation bound**: for an almost everywhere measurable
`mY`, raising it from `a` to `b` adds the transverse projection of the
tensor of the mass band `a < M_Y ≤ b`. -/
theorem F1D4_eq_add :
    F1D4 g e w mY b = F1D4 g e w mY a + projectedF1 g e (w.tensorOn (mY ⁻¹' Ioc a b)) := by
  rw [F1D4_def, F1D4_def, hadronicTensorD4_eq_add w hmY hab, map_add]

/-- **`F₂^{D(4)}` is additive in the dissociation bound**: for an almost everywhere measurable
`mY`, raising it from `a` to `b` adds the `F₂` projection of the
tensor of the mass band `a < M_Y ≤ b`. -/
theorem F2D4_eq_add :
    F2D4 g K e w mY b = F2D4 g K e w mY a + projectedF2 g K e (w.tensorOn (mY ⁻¹' Ioc a b)) := by
  rw [F2D4_def, F2D4_def, hadronicTensorD4_eq_add w hmY hab, map_add]

/-- **`F_L^{D(4)}` is additive in the dissociation bound**: for an almost everywhere measurable
`mY`, raising it from `a` to `b` adds the longitudinal projection of the
tensor of the mass band `a < M_Y ≤ b`. -/
theorem FLD4_eq_add :
    FLD4 g K w mY b = FLD4 g K w mY a + projectedFL g K (w.tensorOn (mY ⁻¹' Ioc a b)) := by
  rw [FLD4_def, FLD4_def, hadronicTensorD4_eq_add w hmY hab, map_add]

end Additivity

section Decomposition

variable {g : Bilin V} {K : DisKinematics V} {e : V} {w : HadronicTensorDensity V ν}
  {mY : Ω → ℝ} {MYmax : ℝ}

/-- **The transverse decomposition of the restricted tensor.** If the diffractive hadronic
tensor with dissociation bound `M_Y^max` is covariant, conserved and symmetric, as it is under
the hypothesis of `assumptions_hadronicTensorD4`, it decomposes on the transverse basis with
coefficients `F₁^{D(4)}` and the rank-one coefficient
`projectedF2Coeff g K e (hadronicTensorD4 w mY MYmax)`, for any non-zero spectator `e`. Since
`projectedF2 = (p·q) • projectedF2Coeff`, the rank-one coefficient is `F₂^{D(4)} / (p·q)` when
`p·q ≠ 0`. -/
theorem isF1F2Decomposition_hadronicTensorD4
    (hW : Assumptions g K (hadronicTensorD4 w mY MYmax))
    (hSymm : g.IsSymm) (hqq : g K.q K.q ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) (hS : SpectatorAssumptions g K)
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (he : e ≠ 0) :
    IsF1F2Decomposition g K (hadronicTensorD4 w mY MYmax) (F1D4 g e w mY MYmax)
      (projectedF2Coeff g K e (hadronicTensorD4 w mY MYmax)) := by
  rw [F1D4_def]
  exact hW.isF1F2Decomposition_projected hSymm hqq hTT hS hqe hTe he

/-- **`F₁^{D(4)}` does not depend on the spectator.** If the restricted tensor is covariant,
conserved and symmetric, any two admissible spectators `e`, `e'` give the same `F₁^{D(4)}`
(`Tensors.Hadronic.Assumptions.projectedF1_eq_of_spectator`). -/
theorem F1D4_eq_of_spectator (hW : Assumptions g K (hadronicTensorD4 w mY MYmax))
    (hSymm : g.IsSymm) (hqq : g K.q K.q ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) (hS : SpectatorAssumptions g K)
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (he : e ≠ 0) {e' : V}
    (hqe' : g K.q e' = 0) (hTe' : g (pTransverse g K) e' = 0) (he' : e' ≠ 0) :
    F1D4 g e' w mY MYmax = F1D4 g e w mY MYmax := by
  rw [F1D4_def, F1D4_def]
  exact hW.projectedF1_eq_of_spectator hSymm hqq hTT hS hqe hTe he hqe' hTe' he'

/-- **`F₂^{D(4)}` does not depend on the spectator.** If the restricted tensor is covariant,
conserved and symmetric, any two admissible spectators `e`, `e'` give the same `F₂^{D(4)}`
(`Tensors.Hadronic.Assumptions.projectedF2_eq_of_spectator`). -/
theorem F2D4_eq_of_spectator (hW : Assumptions g K (hadronicTensorD4 w mY MYmax))
    (hSymm : g.IsSymm) (hqq : g K.q K.q ≠ 0)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) (hS : SpectatorAssumptions g K)
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (he : e ≠ 0) {e' : V}
    (hqe' : g K.q e' = 0) (hTe' : g (pTransverse g K) e' = 0) (he' : e' ≠ 0) :
    F2D4 g K e' w mY MYmax = F2D4 g K e w mY MYmax := by
  rw [F2D4_def, F2D4_def]
  exact hW.projectedF2_eq_of_spectator hSymm hqq hTT hS hqe hTe he hqe' hTe' he'

/-- **`F_L^{D(4)}` in terms of `F₁^{D(4)}` and `F₂^{D(4)}`**, exactly in the target mass `M`:
`F_L^{D(4)} = (1 + 4 M² x² / Q²) F₂^{D(4)} - 2 x F₁^{D(4)}`
(`Tensors.Hadronic.Assumptions.projectedFL_eq_FLExact`). -/
theorem FLD4_eq_FLExact (hW : Assumptions g K (hadronicTensorD4 w mY MYmax))
    (hSymm : g.IsSymm) (hqq : g K.q K.q ≠ 0) (hpq : g K.p K.q ≠ 0) {M : ℝ}
    (hM : g K.p K.p = M ^ 2) (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0)
    (hS : SpectatorAssumptions g K) (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0)
    (he : e ≠ 0) :
    FLD4 g K w mY MYmax =
      FLExact M (K.xBj g) (K.Q2 g) (F1D4 g e w mY MYmax) (F2D4 g K e w mY MYmax) := by
  rw [FLD4_def, F1D4_def, F2D4_def]
  exact hW.projectedFL_eq_FLExact hSymm hqq hpq hM hTT hS hqe hTe he

end Decomposition

end Diffractive
end DIS
end Scattering
end QFT
end EpsilonEridani
