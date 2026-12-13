/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.PhysicalRegion
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Function.Jacobian
/-!

# The change of variables `(x, Q², ξ, t) ↦ (β, Q², ξ, t)`

A diffractive deep-inelastic event is labelled either by the inclusive Bjorken variable `x` or by
the momentum fraction `β = x / ξ` of the exchange carried by the struck parton, together with
`Q²`, `ξ` and `t`. Since `x = ξ β` (`xBj_eq_xi_mul_beta`), the two labellings are related by the
map

  `(x, Q², ξ, t) ↦ (x / ξ, Q², ξ, t)`,

with inverse `(β, Q², ξ, t) ↦ (ξ β, Q², ξ, t)`. This file packages it as an open partial
homeomorphism `betaCoord` of `ℝ × ℝ × ℝ × ℝ` with source and target `{ξ ≠ 0}`, and proves:

* on the diffractive region in parameter space (`parameterRegion`), `betaCoord` sends the
  invariants `(x, Q², ξ, t)` of an event to its invariants `(β, Q², ξ, t)`
  (`betaCoord_xBj_Q2_xi_tMom_of_mem_physicalRegion`; `betaCoord_xBj_Q2_xi_tMom` is the
  version for any event with `Δ·q ≠ 0` and `P·q ≠ 0`), and it is a bijection of
  `parameterRegion g M M_Y` onto the region `betaParameterRegion g M M_Y` of values of
  `(β, Q², ξ, t)` taken on the physical region (`image_betaCoord_parameterRegion`,
  `bijOn_betaCoord_parameterRegion`), so that either set of variables may be used;
* the Jacobian: `betaCoord` has derivative `fderivBetaCoord v` at every `v` with `ξ ≠ 0`
  (`hasFDerivAt_betaCoord`), of determinant `∂(β, Q², ξ, t)/∂(x, Q², ξ, t) = 1 / ξ`
  (`det_fderivBetaCoord`);
* the change of variables formula: for a measurable set `s` of `(x, Q², ξ, t)` with `ξ ≠ 0` and
  any additive Haar measure (Lebesgue measure `volume = volume.prod volume` is one, by
  `Measure.prod.instIsAddHaarMeasure` applied factor by factor),
  `∫ over betaCoord '' s of f(β, Q², ξ, t) = ∫ over s of |ξ|⁻¹ f(x / ξ, Q², ξ, t)`
  (`integral_image_betaCoord`, `lintegral_image_betaCoord`), which is the relation
  `dσ/(dx dQ² dξ dt) = ξ⁻¹ dσ/(dβ dQ² dξ dt)` between the two differential cross sections;
* the limit `ξ → x` sends `β → 1`: at a point `(x, Q², x, t)` of the hyperplane `ξ = x` of `ℝ⁴`
  with `x ≠ 0` the `β` coordinate tends to `1`, jointly in all four variables
  (`tendsto_betaCoord_fst_nhds_one`).

## Implementation notes

The construction and its API follow Mathlib's polar coordinates (`polarCoord`,
`fderivPolarCoordSymm`, `hasFDerivAt_polarCoord_symm`, `integral_comp_polarCoord_symm` in
`Mathlib/Analysis/SpecialFunctions/PolarCoord.lean`): an open partial homeomorphism, a named
derivative, its determinant, and the change of variables formula from
`Mathlib/MeasureTheory/Function/Jacobian.lean`.

## References

* G. Wolf, *Review of high energy diffraction in real and virtual photon proton scattering at
  HERA*, Rept. Prog. Phys. **73** (2010) 116202, §2.

-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Diffractive
namespace Kinematics

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin DisKinematics)
open MeasureTheory Set Filter Topology

/-! ### The change of variables as an open partial homeomorphism -/

/-- **The change of variables `(x, Q², ξ, t) ↦ (β, Q², ξ, t)`**, `β = x / ξ`, as an open partial
homeomorphism of `ℝ × ℝ × ℝ × ℝ` with source and target the open set `{ξ ≠ 0}`. Its inverse is
`(β, Q², ξ, t) ↦ (ξ β, Q², ξ, t)`, and `Q²`, `ξ`, `t` are spectators. -/
def betaCoord : OpenPartialHomeomorph (ℝ × ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ × ℝ) where
  toFun v := (v.1 / v.2.2.1, v.2)
  invFun w := (w.2.2.1 * w.1, w.2)
  source := {v | v.2.2.1 ≠ 0}
  target := {w | w.2.2.1 ≠ 0}
  map_source' _ hv := hv
  map_target' _ hw := hw
  left_inv' v (hv : v.2.2.1 ≠ 0) := by simp [mul_div_cancel₀ _ hv]
  right_inv' w (hw : w.2.2.1 ≠ 0) := by simp [mul_div_cancel_left₀ _ hw]
  open_source := isOpen_ne_fun (by fun_prop) continuous_const
  open_target := isOpen_ne_fun (by fun_prop) continuous_const
  continuousOn_toFun :=
    (continuousOn_fst.div (by fun_prop) fun _ hv => hv).prodMk continuousOn_snd
  continuousOn_invFun := by fun_prop

@[simp]
theorem betaCoord_apply (v : ℝ × ℝ × ℝ × ℝ) : betaCoord v = (v.1 / v.2.2.1, v.2) := (rfl)

@[simp]
theorem betaCoord_symm_apply (w : ℝ × ℝ × ℝ × ℝ) :
    betaCoord.symm w = (w.2.2.1 * w.1, w.2) := (rfl)

@[simp]
theorem betaCoord_source : betaCoord.source = {v : ℝ × ℝ × ℝ × ℝ | v.2.2.1 ≠ 0} := (rfl)

@[simp]
theorem betaCoord_target : betaCoord.target = {w : ℝ × ℝ × ℝ × ℝ | w.2.2.1 ≠ 0} := (rfl)

/-! ### The Jacobian -/

/-- The linear map `(dx, dQ², dξ, dt) ↦ (dx / ξ - x dξ / ξ², dQ², dξ, dt)` attached to
`v = (x, Q², ξ, t)`. For `ξ ≠ 0` it is the derivative of `betaCoord` at `v`
(`hasFDerivAt_betaCoord`); at `ξ = 0` it is a junk value. -/
def fderivBetaCoord (v : ℝ × ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ × ℝ :=
  (v.2.2.1⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ) -
    (v.1 / v.2.2.1 ^ 2) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))))).prod
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))

@[simp]
theorem fderivBetaCoord_apply (v w : ℝ × ℝ × ℝ × ℝ) :
    fderivBetaCoord v w = (v.2.2.1⁻¹ * w.1 - v.1 / v.2.2.1 ^ 2 * w.2.2.1, w.2) := by
  simp [fderivBetaCoord]

/-- `betaCoord` is differentiable at every point of its source, with derivative
`fderivBetaCoord`. -/
theorem hasFDerivAt_betaCoord {v : ℝ × ℝ × ℝ × ℝ} (hv : v.2.2.1 ≠ 0) :
    HasFDerivAt betaCoord (fderivBetaCoord v) v := by
  have hξ : HasFDerivAt (fun w : ℝ × ℝ × ℝ × ℝ => w.2.2.1) (_ : (ℝ × ℝ × ℝ × ℝ) →L[ℝ] ℝ) v :=
    hasFDerivAt_snd.snd.fst
  have h := (hasFDerivAt_fst (p := v)).mul ((hasDerivAt_inv hv).comp_hasFDerivAt v hξ)
  have hf : (betaCoord : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ) = fun w => (w.1 * w.2.2.1⁻¹, w.2) :=
    funext fun w => by simp [div_eq_mul_inv]
  rw [hf]
  refine (h.prodMk (hasFDerivAt_snd (p := v))).congr_fderiv ?_
  ext <;> simp [div_eq_mul_inv]

/-- The determinant of `fderivBetaCoord v` is `ξ⁻¹`. On the source `ξ ≠ 0` this is
**the Jacobian of the change of variables**, `∂(β, Q², ξ, t)/∂(x, Q², ξ, t) = 1 / ξ`; at
`ξ = 0` both sides are junk values. -/
@[simp]
theorem det_fderivBetaCoord (v : ℝ × ℝ × ℝ × ℝ) : (fderivBetaCoord v).det = v.2.2.1⁻¹ := by
  let b := (Module.Basis.singleton Unit ℝ).prod (Module.Free.chooseBasis ℝ (ℝ × ℝ × ℝ))
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
  set A := LinearMap.toMatrix b b (fderivBetaCoord v : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ × ℝ)
  have h₂₁ : A.toBlocks₂₁ = 0 := by
    ext i j
    simp [A, Matrix.toBlocks₂₁, LinearMap.toMatrix_apply, b]
  have h₁₁ : A.toBlocks₁₁ = Matrix.of fun _ _ => v.2.2.1⁻¹ := by
    ext i j
    simp [A, Matrix.toBlocks₁₁, LinearMap.toMatrix_apply, b]
  have h₂₂ : A.toBlocks₂₂ = 1 := by
    ext i j
    simp [A, Matrix.toBlocks₂₂, LinearMap.toMatrix_apply, b, Matrix.one_apply,
      Finsupp.single_apply, eq_comm]
  rw [← Matrix.fromBlocks_toBlocks A, h₂₁, Matrix.det_fromBlocks_zero₂₁, h₁₁, h₂₂, Matrix.det_one,
    mul_one, Matrix.det_unique, Matrix.of_apply]

/-! ### The change of variables formula -/

section Integral

variable (μ : Measure (ℝ × ℝ × ℝ × ℝ)) [μ.IsAddHaarMeasure] {s : Set (ℝ × ℝ × ℝ × ℝ)}

/-- **Change of variables from `(x, Q², ξ, t)` to `(β, Q², ξ, t)`**, for the Lebesgue integral:
over a measurable set `s` on which `ξ ≠ 0`, integrating in `(β, Q², ξ, t)` over the image of `s`
is integrating in `(x, Q², ξ, t)` over `s` with the Jacobian `|ξ|⁻¹`. -/
theorem lintegral_image_betaCoord (hs : MeasurableSet s) (hs' : s ⊆ betaCoord.source)
    (f : ℝ × ℝ × ℝ × ℝ → ENNReal) :
    ∫⁻ w in betaCoord '' s, f w ∂μ =
      ∫⁻ v in s, ENNReal.ofReal |v.2.2.1|⁻¹ * f (betaCoord v) ∂μ := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs
    (fun v hv => (hasFDerivAt_betaCoord (hs' hv)).hasFDerivWithinAt)
    (betaCoord.injOn.mono hs')]
  simp_rw [det_fderivBetaCoord, abs_inv]

/-- **Change of variables from `(x, Q², ξ, t)` to `(β, Q², ξ, t)`**, for the Bochner integral:
over a measurable set `s` on which `ξ ≠ 0`, integrating in `(β, Q², ξ, t)` over the image of `s`
is integrating in `(x, Q², ξ, t)` over `s` with the Jacobian `|ξ|⁻¹`. -/
theorem integral_image_betaCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : MeasurableSet s) (hs' : s ⊆ betaCoord.source) (f : ℝ × ℝ × ℝ × ℝ → E) :
    ∫ w in betaCoord '' s, f w ∂μ = ∫ v in s, |v.2.2.1|⁻¹ • f (betaCoord v) ∂μ := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hs
    (fun v hv => (hasFDerivAt_betaCoord (hs' hv)).hasFDerivWithinAt)
    (betaCoord.injOn.mono hs')]
  simp_rw [det_fderivBetaCoord, abs_inv]

end Integral

/-! ### The limit `ξ → x` -/

/-- **The limit `ξ → x` sends `β → 1`**: at a point `(x, Q², x, t)` of the hyperplane `ξ = x` of
`ℝ⁴`, with `x ≠ 0`, the `β` coordinate tends to `1`, jointly in all four variables. This is a
statement about `ℝ⁴`, not about the physical region. -/
theorem tendsto_betaCoord_fst_nhds_one {x : ℝ} (hx : x ≠ 0) (Q2 t : ℝ) :
    Tendsto (fun v => (betaCoord v).1) (𝓝 (x, Q2, x, t)) (𝓝 1) := by
  have h : ContinuousAt (fun v : ℝ × ℝ × ℝ × ℝ => v.1 / v.2.2.1) (x, Q2, x, t) :=
    continuousAt_fst.div (by fun_prop) hx
  simpa [div_self hx] using h.tendsto

/-! ### The change of variables on the diffractive region -/

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V}

/-- On an event with `Δ·q ≠ 0` and `P·q ≠ 0`, `betaCoord` sends the invariants `(x, Q², ξ, t)` to
`(β, Q², ξ, t)`: `x / ξ = β` by `x = ξ β`. -/
theorem betaCoord_xBj_Q2_xi_tMom (K : DisKinematics V) (hΔq : g (deltaLost K) K.q ≠ 0)
    (hpq : g K.p K.q ≠ 0) :
    betaCoord (K.xBj g, K.Q2 g, xi g K, tMom g K) = (beta g K, K.Q2 g, xi g K, tMom g K) := by
  have hξ : xi g K ≠ 0 := by
    rw [xi_def]
    exact div_ne_zero hΔq hpq
  rw [betaCoord_apply, xBj_eq_xi_mul_beta g K hΔq, mul_div_cancel_left₀ _ hξ]

/-- **The diffractive region in the variables `(β, Q², ξ, t)`**: the values taken by the events of
the physical region, the image of `physicalRegion g M M_Y` under `(β, Q², ξ, t)`. -/
def betaParameterRegion (g : Bilin V) (M MY : ℝ) : Set (ℝ × ℝ × ℝ × ℝ) :=
  (fun K : DisKinematics V => (beta g K, K.Q2 g, xi g K, tMom g K)) '' physicalRegion g M MY

/-- Membership in the diffractive region in the variables `(β, Q², ξ, t)`: some event of the
physical region takes these values. -/
@[simp]
theorem mem_betaParameterRegion_iff {M MY : ℝ} {w : ℝ × ℝ × ℝ × ℝ} :
    w ∈ betaParameterRegion g M MY ↔
      ∃ K ∈ physicalRegion g M MY, (beta g K, K.Q2 g, xi g K, tMom g K) = w :=
  (Iff.rfl)

/-- On an event of the physical region, `betaCoord` sends `(x, Q², ξ, t)` to `(β, Q², ξ, t)`. -/
theorem betaCoord_xBj_Q2_xi_tMom_of_mem_physicalRegion (hg : g.IsSymm) {M MY : ℝ}
    {K : DisKinematics V} (hK : K ∈ physicalRegion g M MY) :
    betaCoord (K.xBj g, K.Q2 g, xi g K, tMom g K) = (beta g K, K.Q2 g, xi g K, tMom g K) :=
  betaCoord_xBj_Q2_xi_tMom K
    (apply_deltaLost_q_pos hg K (Q2_pos_of_mem_physicalRegion hK)
      (tMom_le_MX2_of_mem_physicalRegion hg hK)).ne'
    (apply_p_q_pos_of_mem_physicalRegion hK).ne'

/-- The diffractive region in parameter space lies in the source `{ξ ≠ 0}` of `betaCoord`. -/
theorem parameterRegion_subset_betaCoord_source (hg : g.IsSymm) (M MY : ℝ) :
    parameterRegion g M MY ⊆ betaCoord.source := by
  intro v hv
  obtain ⟨K, hK, rfl⟩ := mem_parameterRegion_iff.mp hv
  exact (xi_pos_of_mem_physicalRegion hg hK).ne'

/-- The diffractive region in the variables `(β, Q², ξ, t)` lies in the target `{ξ ≠ 0}` of
`betaCoord`. -/
theorem betaParameterRegion_subset_betaCoord_target (hg : g.IsSymm) (M MY : ℝ) :
    betaParameterRegion g M MY ⊆ betaCoord.target := by
  intro w hw
  obtain ⟨K, hK, rfl⟩ := mem_betaParameterRegion_iff.mp hw
  exact (xi_pos_of_mem_physicalRegion hg hK).ne'

/-- `betaCoord` maps the diffractive region in `(x, Q², ξ, t)` onto the diffractive region in
`(β, Q², ξ, t)`. -/
theorem image_betaCoord_parameterRegion (hg : g.IsSymm) (M MY : ℝ) :
    betaCoord '' parameterRegion g M MY = betaParameterRegion g M MY := by
  have hP : parameterRegion g M MY = (fun K : DisKinematics V =>
      (K.xBj g, K.Q2 g, xi g K, tMom g K)) '' physicalRegion g M MY :=
    Set.ext fun _ => mem_parameterRegion_iff
  rw [hP, betaParameterRegion, Set.image_image]
  exact Set.image_congr fun K hK => betaCoord_xBj_Q2_xi_tMom_of_mem_physicalRegion hg hK

/-- **`(x, Q², ξ, t) ↦ (β, Q², ξ, t)` is a bijection of the diffractive region onto its image**,
so that either set of variables may be used on the region. -/
theorem bijOn_betaCoord_parameterRegion (hg : g.IsSymm) (M MY : ℝ) :
    BijOn betaCoord (parameterRegion g M MY) (betaParameterRegion g M MY) := by
  rw [← image_betaCoord_parameterRegion hg]
  exact (betaCoord.injOn.mono (parameterRegion_subset_betaCoord_source hg M MY)).bijOn_image

end Kinematics
end Diffractive
end DIS
end Scattering
end QFT
end EpsilonEridani
