/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.HadronicTensor
public import EpsilonEridani.QFT.Scattering.DIS.Inclusive.CrossSection
/-!

# The four-fold diffractive cross section and the reduced cross section `σ_r^{D(4)}`

A diffractive deep-inelastic event has, besides the inclusive variables `x`, `Q²`, `y`, the
momentum fraction `ξ` lost by the target and the momentum transfer `t`. A measurement with
dissociation bound `M_Y^max` accepts the target-side systems with `M_Y ≤ M_Y^max`; the hadronic
tensor of that restricted final state is `hadronicTensorD4 w mY M_Y^max`, and its structure
functions `F₁^{D(4)}`, `F₂^{D(4)}`, `F_L^{D(4)}` (`F1D4`, `F2D4`, `FLD4`) are its transverse,
rank-one and longitudinal projections. The cross section is defined by inserting `F₁^{D(4)}` and
`F₂^{D(4)}` into the inclusive structure-function formula `Inclusive.dSigmaDxDQ2`; no contraction
with the leptonic tensor is formalised here. Reading the result as the cross section differential
in `x`, `Q²`, `ξ`, `t` is a convention that rests on the density `w` being normalised per unit
`ξ` and `t` (`Diffractive.HadronicTensor`). The cross section differential in `β`, `Q²`, `ξ`,
`t` carries in addition the absolute Jacobian `|∂x/∂β| = |ξ|` of `x = ξ β` at fixed `ξ`
(`Kinematics.integral_image_betaCoord`), which is `ξ` itself in the physical region, where
`0 < ξ` (`Kinematics.xi_pos_of_mem_physicalRegion`). The prefactor identities below are
accordingly stated under the hypothesis `0 < ξ`.

## Main definitions

* `dSigmaD4 Kf M g K e w mY MYmax`: the four-fold cross section `d⁴σ/dβ dQ² dξ dt` with
  dissociation bound `M_Y^max`, at the kinematics `K`, with flux factor `Kf` and target mass `M`.
  When every target-side system has `M ≤ M_Y`, the target-elastic cross section is the instance
  `M_Y^max = M` (`hadronicTensorD4_eq_tensorOn_preimage_singleton`).
* `dSigmaD4Band Kf M g K e w mY a b`: the four-fold cross section of the target-side systems in
  the mass band `a < M_Y ≤ b`; with `a = M` it is the dissociative cross section.
* `reducedCrossSectionD4 y F₂ F_L`: the diffractive reduced cross section
  `σ_r^{D(4)} = F₂^{D(4)} - (y² / Y₊) F_L^{D(4)}`, with `Y₊ = 1 + (1 - y)²`.

## Main results

* `dSigmaD4_eq_add`: when `mY` is almost everywhere measurable, raising the dissociation bound
  from `a` to `b` adds the cross section of the mass band `a < M_Y ≤ b`.
* `reducedCrossSection_eq_reducedCrossSectionD4_sub`: the inclusive reduced cross section is
  `σ_r^{D(4)}` with `F_L = F₂ - 2 x F₁`, minus its parity-odd and target-mass terms; at zero
  target mass and without a parity-odd term it is `σ_r^{D(4)}`
  (`reducedCrossSection_eq_reducedCrossSectionD4`).
* `reducedCrossSectionD4_add`, `reducedCrossSectionD4_const_mul`: `σ_r^{D(4)}` is linear in
  `(F₂, F_L)`, so for an almost everywhere measurable `mY` it splits by mass band like the
  structure functions (`reducedCrossSectionD4_F2D4_FLD4_eq_add`).
* `dSigmaD4_eq_of_spectator`: for a covariant restricted tensor, the cross section does not
  depend on the choice of admissible spectator `e`.
* `dSigmaD4_eq_mul_reducedCrossSection`: `d⁴σ/dβ dQ² dξ dt = (Kf / (β Q²)) Y₊ σ_r`, with `σ_r`
  the inclusive reduced cross section of `F₁^{D(4)}`, `F₂^{D(4)}`, exactly in the target mass.
* `dSigmaD4_eq_mul_reducedCrossSectionD4_add`: for a covariant, conserved, symmetric restricted
  tensor, when `p_T` is not null, `d⁴σ/dβ dQ² dξ dt` is the prefactor `(Kf / (β Q²)) Y₊` times
  the sum of `σ_r^{D(4)}` of the derived `F₂^{D(4)}` and `F_L^{D(4)}` and the target-mass term
  `(2 M² x² y² / (Q² Y₊)) F₂^{D(4)}`; the prefactor multiplies both terms. For a massless target
  it is `(Kf / (β Q²)) Y₊ σ_r^{D(4)}` (`dSigmaD4_eq_mul_reducedCrossSectionD4`).
* `dSigmaD4_eq_mul_yFactor_mul_reducedCrossSection`: the two common forms of the prefactor
  agree; for photon exchange, `Kf = 2π α² / Q²`, it is `(4π α² / (β Q⁴)) (1 - y + y²/2)`.
* `reducedCrossSectionD4_eq_F2_iff`: `σ_r^{D(4)} = F₂^{D(4)}` exactly when `y = 0` or
  `F_L^{D(4)} = 0` (the `simp` lemmas `reducedCrossSectionD4_zero_inelasticity` and
  `reducedCrossSectionD4_FL_zero`); the difference is `(y² / Y₊) F_L^{D(4)}`
  (`F2_sub_reducedCrossSectionD4`), bounded by `(y² / Y₊) r |F₂^{D(4)}|` under the relative
  absolute bound `|F_L^{D(4)}| ≤ r |F₂^{D(4)}|` (`abs_F2_sub_reducedCrossSectionD4_le`), and equal
  to `F_L^{D(4)} / 5` at `y = 1/2` (`reducedCrossSectionD4_one_half`).
* `reducedCrossSectionD4_mem_Icc`: if `0 ≤ F_L^{D(4)} ≤ F₂^{D(4)}`, then `σ_r^{D(4)}` lies
  between `(2 (1 - y) / Y₊) F₂^{D(4)}` and `F₂^{D(4)}`.

## References

* H1 Collaboration, *Diffractive deep-inelastic scattering with a leading proton at HERA*,
  Eur. Phys. J. C **48** (2006) 749, §5.2, equation (8), for the four-fold cross section
  `d⁴σ/dβ dQ² dξ dt = 4π α² / (β Q⁴) (1 - y + y²/2) σ_r^{D(4)}`, `F₂^{D(4)}` and `F_L^{D(4)}`.
* H1 Collaboration, *Measurement and QCD analysis of the diffractive deep-inelastic scattering
  cross section at HERA*, Eur. Phys. J. C **48** (2006) 715, §2, equations (4) and (5), for the
  relation `σ_r = F₂ - (y² / Y₊) F_L` of the `t`-integrated quantities, of which
  `reducedCrossSectionD4` is the form at fixed `t`.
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
open Tensors (HadronicTensorDensity)
open _root_.EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin DisKinematics)
open Inclusive (Yminus Yplus Yplus_pos Yplus_ne_zero dSigmaDxDQ2 reducedCrossSection)
open Tensors.Hadronic (Assumptions IsLorentzCovariant SpectatorAssumptions pTransverse projectedF1
  projectedF2 projectedFL)
open Tensors.Longitudinal (FL)
open _root_.EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics (xi beta
  xBj_eq_xi_mul_beta apply_deltaLost_q_ne_zero_of_xi_ne_zero pq_ne_zero_of_xi_ne_zero)

/-! ## The reduced cross section -/

/-- **The diffractive reduced cross section** `σ_r^{D(4)} = F₂^{D(4)} - (y² / Y₊) F_L^{D(4)}` at
inelasticity `y`, from the values `F₂` of `F₂^{D(4)}` and `F_L` of `F_L^{D(4)}`, with
`Y₊ = 1 + (1 - y)²`. It is the inclusive reduced cross section at zero target mass and without a
parity-odd term (`reducedCrossSection_eq_reducedCrossSectionD4`). -/
def reducedCrossSectionD4 (y F2 FL : ℝ) : ℝ :=
  F2 - y ^ 2 / Yplus y * FL

lemma reducedCrossSectionD4_def (y F2 FL : ℝ) :
    reducedCrossSectionD4 y F2 FL = F2 - y ^ 2 / Yplus y * FL := (rfl)

/-- **The inclusive reduced cross section in terms of `σ_r^{D(4)}`**, exactly in the target mass
`M`: it is `σ_r^{D(4)}` with `F_L = F₂ - 2 x F₁`, minus the parity-odd term
`s (Y₋ / Y₊) x F₃` and the target-mass term `(2 M² x² y² / (Q² Y₊)) F₂`
(`Inclusive.reducedCrossSection_eq_FL`). -/
theorem reducedCrossSection_eq_reducedCrossSectionD4_sub (M s x Q2 y F1 F2 F3 : ℝ) :
    reducedCrossSection M s x Q2 y F1 F2 F3 =
      reducedCrossSectionD4 y F2 (FL x F1 F2) - s * (Yminus y / Yplus y) * (x * F3)
        - 2 * M ^ 2 * x ^ 2 * y ^ 2 / (Q2 * Yplus y) * F2 := by
  rw [Inclusive.reducedCrossSection_eq_FL, reducedCrossSectionD4_def]
  ring

/-- At zero target mass and without a parity-odd term, the inclusive reduced cross section is
`σ_r^{D(4)}` with `F_L = F₂ - 2 x F₁` (`reducedCrossSection_eq_reducedCrossSectionD4_sub`). -/
theorem reducedCrossSection_eq_reducedCrossSectionD4 (s x Q2 y F1 F2 : ℝ) :
    reducedCrossSection 0 s x Q2 y F1 F2 0 = reducedCrossSectionD4 y F2 (FL x F1 F2) := by
  simp [reducedCrossSection_eq_reducedCrossSectionD4_sub]

/-- `σ_r^{D(4)}` is additive in the structure functions. -/
lemma reducedCrossSectionD4_add (y F2 FL F2' FL' : ℝ) :
    reducedCrossSectionD4 y (F2 + F2') (FL + FL') =
      reducedCrossSectionD4 y F2 FL + reducedCrossSectionD4 y F2' FL' := by
  rw [reducedCrossSectionD4_def, reducedCrossSectionD4_def, reducedCrossSectionD4_def]
  ring

/-- `σ_r^{D(4)}` is homogeneous in the structure functions. -/
lemma reducedCrossSectionD4_const_mul (y c F2 FL : ℝ) :
    reducedCrossSectionD4 y (c * F2) (c * FL) = c * reducedCrossSectionD4 y F2 FL := by
  rw [reducedCrossSectionD4_def, reducedCrossSectionD4_def]
  ring

/-! ## The four-fold cross section -/

section FourFold

variable {V : Type} [AddCommGroup V] [Module ℝ V] {Ω : Type*} [MeasurableSpace Ω]
  {ν : Measure Ω}

/-- **The four-fold diffractive cross section with dissociation bound `M_Y^max`**,
`d⁴σ/dβ dQ² dξ dt`, at the kinematics `K` with metric `g`. The density `w` must be the
target-side tensor density at the `(p, q, ξ, t)` of `K`; the definition does not enforce this,
and for any other density the value is not that cross section. The structure functions are those of
the diffractive hadronic tensor `hadronicTensorD4 w mY MYmax` of the target-side configurations
with `M_Y ≤ M_Y^max` (`F1D4`, `F2D4`, taken along the spectator `e`); when almost every
configuration has `M ≤ M_Y`, the target-elastic cross section is the instance `MYmax = M`
(`hadronicTensorD4_eq_tensorOn_preimage_singleton`). It is
`|ξ|` times the inclusive structure-function formula `Inclusive.dSigmaDxDQ2` at `x`, `Q²`, `y` of
`K` with `F₁^{D(4)}`, `F₂^{D(4)}` inserted. That value is read as `d⁴σ/dx dQ² dξ dt` because `w` is
normalised per unit `ξ` and `t`; this is a convention, not a derived contraction. The factor
`|ξ|` is the absolute Jacobian `|∂x/∂β|` of `x = ξ β` at fixed
`ξ`, the factor a density picks up under this change of variables for any `ξ ≠ 0`
(`Kinematics.integral_image_betaCoord`). In the physical region `0 < ξ`
(`Kinematics.xi_pos_of_mem_physicalRegion`), so there the factor is `ξ` itself. The flux factor
`Kf` and the target mass `M` are those of `Inclusive.dSigmaDxDQ2`. The parity-odd
term is set to zero; this is the physical cross section when the restricted tensor is symmetric,
as it is under the hypotheses of `assumptions_hadronicTensorD4`. -/
def dSigmaD4 (Kf M : ℝ) (g : Bilin V) (K : DisKinematics V) (e : V)
    (w : HadronicTensorDensity V ν) (mY : Ω → ℝ) (MYmax : ℝ) : ℝ :=
  |xi g K| * dSigmaDxDQ2 Kf M 0 (K.xBj g) (K.Q2 g) (K.yInel g) (F1D4 g e w mY MYmax)
    (F2D4 g K e w mY MYmax) 0

lemma dSigmaD4_def (Kf M : ℝ) (g : Bilin V) (K : DisKinematics V) (e : V)
    (w : HadronicTensorDensity V ν) (mY : Ω → ℝ) (MYmax : ℝ) :
    dSigmaD4 Kf M g K e w mY MYmax =
      |xi g K| * dSigmaDxDQ2 Kf M 0 (K.xBj g) (K.Q2 g) (K.yInel g) (F1D4 g e w mY MYmax)
        (F2D4 g K e w mY MYmax) 0 := (rfl)

/-- **The four-fold cross section of a mass band**: the cross section `dSigmaD4` with the
diffractive hadronic tensor replaced by the tensor of the target-side configurations with
`a < M_Y ≤ b`. With `a = M`, when almost every configuration has `M ≤ M_Y`, it is the
dissociative cross section restricted to `M < M_Y ≤ b`. The conventions (the factor `|ξ|`, the
flux factor `Kf`, the target mass `M`, the spectator `e` and the vanishing parity-odd term) are
those of `dSigmaD4`. -/
def dSigmaD4Band (Kf M : ℝ) (g : Bilin V) (K : DisKinematics V) (e : V)
    (w : HadronicTensorDensity V ν) (mY : Ω → ℝ) (a b : ℝ) : ℝ :=
  |xi g K| * dSigmaDxDQ2 Kf M 0 (K.xBj g) (K.Q2 g) (K.yInel g)
    (projectedF1 g e (w.tensorOn (mY ⁻¹' Ioc a b)))
    (projectedF2 g K e (w.tensorOn (mY ⁻¹' Ioc a b))) 0

lemma dSigmaD4Band_def (Kf M : ℝ) (g : Bilin V) (K : DisKinematics V) (e : V)
    (w : HadronicTensorDensity V ν) (mY : Ω → ℝ) (a b : ℝ) :
    dSigmaD4Band Kf M g K e w mY a b =
      |xi g K| * dSigmaDxDQ2 Kf M 0 (K.xBj g) (K.Q2 g) (K.yInel g)
        (projectedF1 g e (w.tensorOn (mY ⁻¹' Ioc a b)))
        (projectedF2 g K e (w.tensorOn (mY ⁻¹' Ioc a b))) 0 := (rfl)

variable {g : Bilin V} {K : DisKinematics V} {e : V} {w : HadronicTensorDensity V ν}

/-- **The four-fold cross section is additive in the dissociation bound**: for an almost
everywhere measurable `mY`, raising it from `a` to `b` adds the cross section `dSigmaD4Band` of
the mass band `a < M_Y ≤ b`. With `a = M`, when almost every configuration has `M ≤ M_Y`, this
is the target-elastic cross section plus the dissociative cross section of the band
`M < M_Y ≤ b`. -/
theorem dSigmaD4_eq_add (Kf M : ℝ) {mY : Ω → ℝ} (hmY : AEMeasurable mY ν) {a b : ℝ}
    (hab : a ≤ b) :
    dSigmaD4 Kf M g K e w mY b = dSigmaD4 Kf M g K e w mY a + dSigmaD4Band Kf M g K e w mY a b := by
  rw [dSigmaD4_def, dSigmaD4_def, dSigmaD4Band_def, F1D4_eq_add w hmY hab,
    F2D4_eq_add w hmY hab, ← mul_add, ← Inclusive.dSigmaDxDQ2_add, add_zero]

/-- **`σ_r^{D(4)}` is additive in the dissociation bound**: for an almost everywhere measurable
`mY`, raising the bound from `a` to `b` adds the reduced cross section of the `F₂` and
longitudinal projections of the tensor of the mass band `a < M_Y ≤ b`. -/
theorem reducedCrossSectionD4_F2D4_FLD4_eq_add (y : ℝ) {mY : Ω → ℝ} (hmY : AEMeasurable mY ν)
    {a b : ℝ} (hab : a ≤ b) :
    reducedCrossSectionD4 y (F2D4 g K e w mY b) (FLD4 g K w mY b) =
      reducedCrossSectionD4 y (F2D4 g K e w mY a) (FLD4 g K w mY a) +
        reducedCrossSectionD4 y (projectedF2 g K e (w.tensorOn (mY ⁻¹' Ioc a b)))
          (projectedFL g K (w.tensorOn (mY ⁻¹' Ioc a b))) := by
  rw [F2D4_eq_add w hmY hab, FLD4_eq_add w hmY hab, reducedCrossSectionD4_add]

/-- **The four-fold cross section does not depend on the spectator.** If the restricted tensor is
covariant, any two admissible spectators `e`, `e'` give the same `d⁴σ/dβ dQ² dξ dt`
(`F1D4_eq_of_spectator`, `F2D4_eq_of_spectator`). -/
theorem dSigmaD4_eq_of_spectator (Kf M : ℝ) {mY : Ω → ℝ} {MYmax : ℝ}
    (hW : IsLorentzCovariant g K (hadronicTensorD4 w mY MYmax)) (hS : SpectatorAssumptions g K)
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (he : e ≠ 0) {e' : V}
    (hqe' : g K.q e' = 0) (hTe' : g (pTransverse g K) e' = 0) (he' : e' ≠ 0) :
    dSigmaD4 Kf M g K e' w mY MYmax = dSigmaD4 Kf M g K e w mY MYmax := by
  rw [dSigmaD4_def, dSigmaD4_def, F1D4_eq_of_spectator hW hS hqe hTe he hqe' hTe' he',
    F2D4_eq_of_spectator hW hS hqe hTe he hqe' hTe' he']

/-- **The four-fold cross section in terms of the inclusive reduced cross section**, exactly in
the target mass: for `0 < ξ`, `d⁴σ/dβ dQ² dξ dt = (Kf / (β Q²)) Y₊ σ_r` with `σ_r` the inclusive
reduced cross section of `F₁^{D(4)}`, `F₂^{D(4)}` at `x = ξ β`. The hypothesis `0 < ξ`, which
holds in the physical region (`Kinematics.xi_pos_of_mem_physicalRegion`), is what identifies the
absolute Jacobian `|ξ|` of `dSigmaD4` with `ξ` itself. -/
theorem dSigmaD4_eq_mul_reducedCrossSection (Kf M : ℝ) (hxi : 0 < xi g K) (mY : Ω → ℝ)
    (MYmax : ℝ) :
    dSigmaD4 Kf M g K e w mY MYmax =
      Kf / (beta g K * K.Q2 g) * Yplus (K.yInel g) *
        reducedCrossSection M 0 (K.xBj g) (K.Q2 g) (K.yInel g) (F1D4 g e w mY MYmax)
          (F2D4 g K e w mY MYmax) 0 := by
  have hΔq := apply_deltaLost_q_ne_zero_of_xi_ne_zero g K hxi.ne'
  have hpre : xi g K * (Kf / (K.xBj g * K.Q2 g)) = Kf / (beta g K * K.Q2 g) := by
    rw [xBj_eq_xi_mul_beta g K hΔq, mul_assoc, ← mul_div_assoc,
      mul_div_mul_left Kf _ hxi.ne']
  rw [dSigmaD4_def, Inclusive.dSigmaDxDQ2_eq_mul_reducedCrossSection, abs_of_pos hxi, ← hpre]
  ring

/-- **The four-fold cross section in terms of `σ_r^{D(4)}`**, exactly in the target mass. If the
restricted tensor is covariant, conserved and symmetric, as it is under the hypothesis of
`assumptions_hadronicTensorD4`, then `d⁴σ/dβ dQ² dξ dt` is the prefactor `(Kf / (β Q²)) Y₊` times
the sum of the reduced cross section `σ_r^{D(4)} = F₂^{D(4)} - (y² / Y₊) F_L^{D(4)}` of the
structure functions derived from the restricted tensor and the target-mass term
`(2 M² x² y² / (Q² Y₊)) F₂^{D(4)}`; the prefactor multiplies both terms. As in
`dSigmaD4_eq_mul_reducedCrossSection` it assumes `0 < ξ`; it also needs `q² ≠ 0`, `p² = M²`,
a non-null `p_T` and an admissible spectator `e`. -/
theorem dSigmaD4_eq_mul_reducedCrossSectionD4_add (Kf : ℝ) {M : ℝ} {mY : Ω → ℝ} {MYmax : ℝ}
    (hW : Assumptions g K (hadronicTensorD4 w mY MYmax)) (hSymm : g.IsSymm)
    (hqq : g K.q K.q ≠ 0) (hxi : 0 < xi g K) (hM : g K.p K.p = M ^ 2)
    (hTT : g (pTransverse g K) (pTransverse g K) ≠ 0) (hS : SpectatorAssumptions g K)
    (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0) (he : e ≠ 0) :
    dSigmaD4 Kf M g K e w mY MYmax =
      Kf / (beta g K * K.Q2 g) * Yplus (K.yInel g) *
        (reducedCrossSectionD4 (K.yInel g) (F2D4 g K e w mY MYmax) (FLD4 g K w mY MYmax) +
          2 * M ^ 2 * K.xBj g ^ 2 * K.yInel g ^ 2 / (K.Q2 g * Yplus (K.yInel g)) *
            F2D4 g K e w mY MYmax) := by
  rw [dSigmaD4_eq_mul_reducedCrossSection Kf M hxi,
    reducedCrossSection_eq_reducedCrossSectionD4_sub,
    FLD4_eq_FLExact hW hSymm hqq (pq_ne_zero_of_xi_ne_zero g K hxi.ne') hM hTT hS hqe hTe he,
    Tensors.Longitudinal.FLExact_eq_FL_add]
  simp only [reducedCrossSectionD4_def]
  ring

/-- **The four-fold cross section of a massless target in terms of `σ_r^{D(4)}`**: for `0 < ξ`
and a covariant, conserved, symmetric restricted tensor,
`d⁴σ/dβ dQ² dξ dt = (Kf / (β Q²)) Y₊ σ_r^{D(4)}`, with `F₂^{D(4)}` and `F_L^{D(4)}` derived from
the restricted tensor. For a massless target the transverse momentum `p_T` is not null, since
`q² (p_T · p_T) = -(p·q)²` (`Tensors.Hadronic.q_sq_mul_pTransverse_self`) and `p·q ≠ 0` for
`ξ ≠ 0` (`Kinematics.pq_ne_zero_of_xi_ne_zero`), so that hypothesis of
`dSigmaD4_eq_mul_reducedCrossSectionD4_add` is not needed here. -/
theorem dSigmaD4_eq_mul_reducedCrossSectionD4 (Kf : ℝ) {mY : Ω → ℝ} {MYmax : ℝ}
    (hW : Assumptions g K (hadronicTensorD4 w mY MYmax)) (hSymm : g.IsSymm)
    (hqq : g K.q K.q ≠ 0) (hxi : 0 < xi g K) (hM : g K.p K.p = 0)
    (hS : SpectatorAssumptions g K) (hqe : g K.q e = 0) (hTe : g (pTransverse g K) e = 0)
    (he : e ≠ 0) :
    dSigmaD4 Kf 0 g K e w mY MYmax =
      Kf / (beta g K * K.Q2 g) * Yplus (K.yInel g) *
        reducedCrossSectionD4 (K.yInel g) (F2D4 g K e w mY MYmax) (FLD4 g K w mY MYmax) := by
  have hTT : g (pTransverse g K) (pTransverse g K) ≠ 0 := by
    intro hT
    have h := Tensors.Hadronic.q_sq_mul_pTransverse_self g K hSymm hqq
    rw [hT, hM] at h
    exact pow_ne_zero 2 (pq_ne_zero_of_xi_ne_zero g K hxi.ne') (by linear_combination h)
  rw [dSigmaD4_eq_mul_reducedCrossSectionD4_add Kf hW hSymm hqq hxi (by rw [hM]; ring) hTT hS
    hqe hTe he]
  ring

/-- **The two forms of the prefactor agree.** For `0 < ξ` and photon exchange, `Kf = 2π α² / Q²`,
the prefactor `(Kf / (β Q²)) Y₊` of `dSigmaD4_eq_mul_reducedCrossSection` is
`(4π α² / (β Q⁴)) (1 - y + y²/2)`. -/
theorem dSigmaD4_eq_mul_yFactor_mul_reducedCrossSection (α M : ℝ) (hxi : 0 < xi g K)
    (mY : Ω → ℝ) (MYmax : ℝ) :
    dSigmaD4 (2 * Real.pi * α ^ 2 / K.Q2 g) M g K e w mY MYmax =
      4 * Real.pi * α ^ 2 / (beta g K * K.Q2 g ^ 2) * yFactor (K.yInel g) *
        reducedCrossSection M 0 (K.xBj g) (K.Q2 g) (K.yInel g) (F1D4 g e w mY MYmax)
          (F2D4 g K e w mY MYmax) 0 := by
  rw [dSigmaD4_eq_mul_reducedCrossSection _ M hxi, Inclusive.Yplus_eq_two_mul_yFactor]
  by_cases hQ2 : K.Q2 g = 0
  · simp [hQ2]
  by_cases hβ : beta g K = 0
  · simp [hβ]
  field_simp
  ring

end FourFold

/-! ## `σ_r^{D(4)}` against `F₂^{D(4)}` -/

/-- The difference of `F₂^{D(4)}` and `σ_r^{D(4)}` is the longitudinal term
`(y² / Y₊) F_L^{D(4)}`. -/
theorem F2_sub_reducedCrossSectionD4 (y F2 FL : ℝ) :
    F2 - reducedCrossSectionD4 y F2 FL = y ^ 2 / Yplus y * FL := by
  rw [reducedCrossSectionD4_def]
  ring

/-- **`σ_r^{D(4)} = F₂^{D(4)}` exactly when `y = 0` or `F_L^{D(4)} = 0`.** So for
`F_L^{D(4)} ≠ 0`, the reduced cross section is `F₂^{D(4)}` only at `y = 0`. -/
theorem reducedCrossSectionD4_eq_F2_iff {y F2 FL : ℝ} :
    reducedCrossSectionD4 y F2 FL = F2 ↔ y = 0 ∨ FL = 0 := by
  rw [← sub_eq_zero, ← neg_sub, neg_eq_zero, F2_sub_reducedCrossSectionD4]
  simp [Yplus_ne_zero]

/-- At vanishing inelasticity `σ_r^{D(4)}` is `F₂^{D(4)}`. -/
@[simp] theorem reducedCrossSectionD4_zero_inelasticity (F2 FL : ℝ) :
    reducedCrossSectionD4 0 F2 FL = F2 :=
  reducedCrossSectionD4_eq_F2_iff.2 (Or.inl rfl)

/-- Without a longitudinal structure function `σ_r^{D(4)}` is `F₂^{D(4)}`. -/
@[simp] theorem reducedCrossSectionD4_FL_zero (y F2 : ℝ) :
    reducedCrossSectionD4 y F2 0 = F2 :=
  reducedCrossSectionD4_eq_F2_iff.2 (Or.inr rfl)

/-- At `y = 1/2`, `Y₊ = 5/4` and the longitudinal weight is `y² / Y₊ = 1/5`:
`σ_r^{D(4)} = F₂^{D(4)} - F_L^{D(4)} / 5`. -/
theorem reducedCrossSectionD4_one_half (F2 FL : ℝ) :
    reducedCrossSectionD4 (1 / 2) F2 FL = F2 - FL / 5 := by
  rw [reducedCrossSectionD4_def, Inclusive.Yplus_def]
  ring

/-- **The difference of `σ_r^{D(4)}` and `F₂^{D(4)}` under a relative bound on `F_L^{D(4)}`.** If
`|F_L^{D(4)}| ≤ r |F₂^{D(4)}|`, a bound on the absolute value of `F_L^{D(4)}` relative to that of
`F₂^{D(4)}` (no hypothesis `F₂^{D(4)} ≠ 0` is made, so `r` need not bound a ratio), then
`|F₂^{D(4)} - σ_r^{D(4)}| ≤ (y² / Y₊) r |F₂^{D(4)}|`. -/
theorem abs_F2_sub_reducedCrossSectionD4_le {y F2 FL r : ℝ} (h : |FL| ≤ r * |F2|) :
    |F2 - reducedCrossSectionD4 y F2 FL| ≤ y ^ 2 / Yplus y * r * |F2| := by
  have hw : 0 ≤ y ^ 2 / Yplus y := div_nonneg (sq_nonneg y) (Yplus_pos y).le
  rw [F2_sub_reducedCrossSectionD4, abs_mul, abs_of_nonneg hw, mul_assoc]
  exact mul_le_mul_of_nonneg_left h hw

/-- **`σ_r^{D(4)}` between `(2 (1 - y) / Y₊) F₂^{D(4)}` and `F₂^{D(4)}`.** If
`0 ≤ F_L^{D(4)} ≤ F₂^{D(4)}`, the reduced cross section is at most `F₂^{D(4)}` and at least
`(1 - y² / Y₊) F₂^{D(4)} = (2 (1 - y) / Y₊) F₂^{D(4)}`, which is non-negative for `y ≤ 1`. -/
theorem reducedCrossSectionD4_mem_Icc {y F2 FL : ℝ} (h0 : 0 ≤ FL) (h1 : FL ≤ F2) :
    reducedCrossSectionD4 y F2 FL ∈ Icc (2 * (1 - y) / Yplus y * F2) F2 := by
  have hw : 0 ≤ y ^ 2 / Yplus y := div_nonneg (sq_nonneg y) (Yplus_pos y).le
  have hc : 2 * (1 - y) / Yplus y = 1 - y ^ 2 / Yplus y := by
    rw [← Inclusive.Yplus_sub_sq, sub_div, div_self (Yplus_ne_zero y)]
  rw [hc, reducedCrossSectionD4_def]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 hw]
  · nlinarith [mul_nonneg hw h0]

end Diffractive
end DIS
end Scattering
end QFT
end EpsilonEridani
