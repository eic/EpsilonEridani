/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.Homotopy.Path
public import TauCeti.Analysis.Contour.Winding.Number.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Contour.Curve.Integrability
import TauCeti.Analysis.Contour.HomologyCauchy
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Path
import TauCeti.Analysis.Contour.Winding.Number.Homotopy
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Path
import TauCeti.MeasureTheory.Integral.CurveIntegral.Basic

/-!
# Contour integrals along paths: Cauchy's theorem and parameter dependence

Contour integrals are Mathlib's `curveIntegral` of the `1`-form
`w ↦ f w • ContinuousLinearMap.id ℂ ℂ`, paths are absolutely continuous, and homotopies are
arbitrary continuous `Path.Homotopy`s.

## Main results

* `curveIntegral_smul_id_eq_intervalIntegral`, `curveIntegrable_smul_id_iff`: the contour integral
  of `f` along `γ`, and its integrability, in the interval-integral form
  `∫ t in 0..1, deriv γ.extend t • f (γ.extend t)` used by TauCeti's Cauchy theorems.
* `curveIntegrable_smul_id`: the `1`-form `w ↦ f w dw` is integrable along an absolutely
  continuous path when `f` is continuous on its trace.
* `isNullHomologous_trans_symm_of_pathHomotopy`: the closed path `p.trans q.symm` of two paths
  joined by a homotopy in `Ω` is null-homologous in `Ω`.
* `curveIntegral_eq_of_pathHomotopy`: Cauchy's theorem for two homotopic paths with common
  endpoints.
* `analyticAt_curveIntegral`: the contour integral along a fixed path of a jointly analytic
  integrand is analytic in the parameter.

## Provenance

The proofs of `isNullHomologous_trans_symm_of_pathHomotopy` and
`curveIntegral_eq_of_pathHomotopy` adapt the null-homology argument of
`AbsolutelyContinuousOnInterval.isNullHomologous_of_pathHomotopy_refl` and
`TauCeti.Contour.cauchyTheorem_of_pathHomotopy_refl` (TauCeti,
`TauCeti/Analysis/Contour/Cauchy/Homotopy.lean`) from loops to paths with common endpoints: the
winding number of `p.trans q.symm` is that of `p` minus that of `q`, which vanishes by
`TauCeti.Contour.windingNumber_eq_of_pathHomotopy`, and
`TauCeti.Contour.homologyCauchyTheorem` then applies. TauCeti's
`TauCeti.Contour.curveIntegral_inv_sub_smul_id_eq_of_pathHomotopy` is the Cauchy-kernel special
case of `curveIntegral_eq_of_pathHomotopy`. `analyticAt_curveIntegral` is
`TauCeti.analyticAt_integral_smul` along the path.

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., McGraw-Hill (1979), §4.4–4.6.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace EpsilonEridani
namespace Contour

/-- The `1`-form `c • id` sends `v` to `v • c`. -/
private lemma smul_id_apply (c v : ℂ) : (c • ContinuousLinearMap.id ℂ ℂ) v = v • c := by
  rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, smul_eq_mul,
    mul_comm]

/-- The contour integral of `f` along a path `γ`, as the interval integral over the
parametrization `γ.extend` on `[0, 1]`. -/
theorem curveIntegral_smul_id_eq_intervalIntegral (f : ℂ → ℂ) {x y : ℂ} (γ : Path x y) :
    ∫ᶜ w in γ, f w • ContinuousLinearMap.id ℂ ℂ =
      ∫ t in (0 : ℝ)..1, deriv γ.extend t • f (γ.extend t) := by
  simp_rw [curveIntegral_eq_intervalIntegral_deriv, smul_id_apply]

/-- The `1`-form `w ↦ f w dw` is integrable along a path `γ` if and only if
`t ↦ deriv γ.extend t • f (γ.extend t)` is interval integrable on `[0, 1]`. -/
theorem curveIntegrable_smul_id_iff (f : ℂ → ℂ) {x y : ℂ} (γ : Path x y) :
    CurveIntegrable (fun w ↦ f w • ContinuousLinearMap.id ℂ ℂ) γ ↔
      IntervalIntegrable (fun t ↦ deriv γ.extend t • f (γ.extend t)) volume 0 1 := by
  simp_rw [TauCeti.curveIntegrable_iff_intervalIntegrable_deriv, smul_id_apply]

/-- The contour-integral `1`-form `w ↦ f w dw` of a function continuous on the trace of an
absolutely continuous path is integrable along it. -/
theorem curveIntegrable_smul_id {f : ℂ → ℂ} {x y : ℂ} {γ : Path x y}
    (hγ : AbsolutelyContinuousOnInterval γ.extend 0 1) (hf : ContinuousOn f (range γ)) :
    CurveIntegrable (fun w ↦ f w • ContinuousLinearMap.id ℂ ℂ) γ :=
  (curveIntegrable_smul_id_iff f γ).2 <|
    hγ.intervalIntegrable_deriv_smul_comp_of_mapsTo hf
      (fun t _ ↦ γ.extend_range ▸ mem_range_self t)

/-- **Homotopic paths bound a null-homologous loop.** Let `p` and `q` be absolutely continuous
paths in `ℂ` with the same endpoints, joined by a continuous path homotopy (fixing the endpoints)
whose image lies in `Ω`. Then the closed path `p.trans q.symm`, along `p` and back along `q`, is
null-homologous in `Ω`. -/
theorem isNullHomologous_trans_symm_of_pathHomotopy {Ω : Set ℂ} {x y : ℂ} {p q : Path x y}
    (φ : p.Homotopy q) (hφΩ : ∀ st, φ st ∈ Ω) (hp : AbsolutelyContinuousOnInterval p.extend 0 1)
    (hq : AbsolutelyContinuousOnInterval q.extend 0 1) :
    TauCeti.Contour.IsNullHomologous (p.trans q.symm).extend 0 1 Ω := by
  rw [TauCeti.Contour.isNullHomologous_iff]
  intro w hw
  have hpw : ∀ t, p t ≠ w := fun t h ↦ hw (h ▸ by simpa using hφΩ (0, t))
  have hqw : ∀ t, q t ≠ w := fun t h ↦ hw (h ▸ by simpa using hφΩ (1, t))
  rw [hp.windingNumber_path_trans (Path.absolutelyContinuousOnInterval_extend_symm hq) hpw
      (fun t ↦ hqw _), hq.windingNumber_path_symm hqw,
    TauCeti.Contour.windingNumber_eq_of_pathHomotopy φ hp hq
      (fun st (h : φ st = w) ↦ hw (h ▸ hφΩ st)), add_neg_cancel]

/-- **Cauchy's theorem for homotopic paths.** Let `p` and `q` be absolutely continuous paths in
`ℂ` with the same endpoints, joined by a continuous path homotopy (fixing the endpoints) whose
image lies in an open set `Ω`. If `f` is holomorphic on `Ω`, then the contour integrals of `f`
along `p` and along `q` are equal. -/
theorem curveIntegral_eq_of_pathHomotopy {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) {x y : ℂ} {p q : Path x y} (φ : p.Homotopy q)
    (hφΩ : ∀ st, φ st ∈ Ω) (hp : AbsolutelyContinuousOnInterval p.extend 0 1)
    (hq : AbsolutelyContinuousOnInterval q.extend 0 1) :
    ∫ᶜ w in p, f w • ContinuousLinearMap.id ℂ ℂ = ∫ᶜ w in q, f w • ContinuousLinearMap.id ℂ ℂ := by
  have hpΩ : range p ⊆ Ω := by
    rintro _ ⟨t, rfl⟩
    simpa using hφΩ (0, t)
  have hqΩ : range q ⊆ Ω := by
    rintro _ ⟨t, rfl⟩
    simpa using hφΩ (1, t)
  -- The closed path `r` runs along `p` and back along `q`.
  set r := p.trans q.symm with hr_def
  have hrΩ : range r ⊆ Ω := by
    rw [hr_def, Path.trans_range, Path.symm_range]
    exact union_subset hpΩ hqΩ
  have hzero : ∫ᶜ w in r, f w • ContinuousLinearMap.id ℂ ℂ = 0 := by
    rw [curveIntegral_smul_id_eq_intervalIntegral]
    exact TauCeti.Contour.homologyCauchyTheorem hΩ r.extend 0 1
      (Path.absolutelyContinuousOnInterval_extend_trans hp
        (Path.absolutelyContinuousOnInterval_extend_symm hq))
      (fun t _ ↦ hrΩ (r.extend_range ▸ mem_range_self t)) (by simp) hf
      (isNullHomologous_trans_symm_of_pathHomotopy φ hφΩ hp hq)
  rw [hr_def, curveIntegral_trans (curveIntegrable_smul_id hp (hf.continuousOn.mono hpΩ))
    ((curveIntegrable_smul_id hq (hf.continuousOn.mono hqΩ)).symm), curveIntegral_symm]
    at hzero
  exact add_neg_eq_zero.mp hzero

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {f : V × ℂ → ℂ} {z₀ : V} {x y : ℂ}

/-- **Analytic dependence of a contour integral on a parameter.** If `f` is jointly analytic at
`(z₀, w)` for every point `w` of an absolutely continuous path `γ`, then the contour integral
`z ↦ ∫_γ f (z, w) dw` is analytic at `z₀`. -/
theorem analyticAt_curveIntegral {γ : Path x y}
    (hγ : AbsolutelyContinuousOnInterval γ.extend 0 1) (hf : ∀ t, AnalyticAt ℂ f (z₀, γ t)) :
    AnalyticAt ℂ (fun z ↦ ∫ᶜ w in γ, f (z, w) • ContinuousLinearMap.id ℂ ℂ) z₀ := by
  simp_rw [curveIntegral_smul_id_eq_intervalIntegral,
    intervalIntegral.integral_of_le zero_le_one]
  refine TauCeti.analyticAt_integral_smul (isCompact_range γ.continuous) γ.continuous_extend
    (fun t ↦ γ.extend_range ▸ mem_range_self t) ?_
    hγ.intervalIntegrable_deriv_of_finiteDimensional.1
  rintro _ ⟨t, rfl⟩
  exact hf t

end Contour
end EpsilonEridani
