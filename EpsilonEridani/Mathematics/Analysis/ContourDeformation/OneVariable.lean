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
import Mathlib.Analysis.Analytic.ChangeOrigin
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Contour.Curve.Integrability
import TauCeti.Analysis.Contour.HomologyCauchy
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Path
import TauCeti.Analysis.Contour.Winding.Number.Homotopy
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Path
import TauCeti.MeasureTheory.Integral.CurveIntegral.Basic

/-!
# Analyticity of a contour integral under deformation of the contour

Let `f (z, w)` be holomorphic in the integration variable `w ∈ ℂ` and in a parameter `z` from a
finite-dimensional complex space, and let `γ` be a path in `ℂ`. The contour integral
`z ↦ ∫_γ f (z, w) dw` is analytic at `z₀` even when `f (z₀, ·)` has singularities on `γ`, provided
that, for every `z` near `z₀`, the path `γ` can be deformed with its endpoints fixed, through
points where `f (z, ·)` is holomorphic, into one fixed path `γ'` along which `f` is jointly
analytic at `z₀`. This is the one-variable form of the statement that an integral can be singular
only where its contour is trapped between singularities of the integrand.

The two ingredients are Cauchy's theorem for two paths with common endpoints joined by a
homotopy inside a domain of holomorphy, and analytic dependence on a parameter of the contour
integral along a fixed path. The first reduces to the homology form of Cauchy's theorem,
`TauCeti.Contour.homologyCauchyTheorem`, applied to the closed path `p.trans q.symm`, which is
null-homologous by homotopy invariance of the winding number,
`TauCeti.Contour.windingNumber_eq_of_pathHomotopy`. The second is
`TauCeti.analyticAt_integral_smul`. Contour integrals are Mathlib's `curveIntegral` of the
`1`-form `w ↦ f w • ContinuousLinearMap.id ℂ ℂ`, paths are absolutely continuous, and homotopies
are arbitrary continuous `Path.Homotopy`s.

## Main results

* `curveIntegrable_smul_id`: the `1`-form `w ↦ f w dw` is integrable along an absolutely
  continuous path when `f` is continuous on its trace.
* `curveIntegral_eq_of_pathHomotopy`: Cauchy's theorem for two homotopic paths with common
  endpoints.
* `analyticAt_curveIntegral`: the contour integral along a fixed path of a jointly analytic
  integrand is analytic in the parameter.
* `analyticAt_curveIntegral_of_pathHomotopy`: analyticity under contour deformation.

## References

* R. J. Eden, P. V. Landshoff, D. I. Olive and J. C. Polkinghorne, *The Analytic S-Matrix*,
  Cambridge University Press (1966), §2.1.
* L. V. Ahlfors, *Complex Analysis*, 3rd ed., McGraw-Hill (1979), §4.4–4.6.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology

namespace EpsilonEridani
namespace ContourDeformation

/-- The contour-integral `1`-form `w ↦ f w dw` of a function continuous on the trace of an
absolutely continuous path is integrable along it. -/
theorem curveIntegrable_smul_id {f : ℂ → ℂ} {x y : ℂ} {γ : Path x y}
    (hγ : AbsolutelyContinuousOnInterval γ.extend 0 1) (hf : ContinuousOn f (range γ)) :
    CurveIntegrable (fun w ↦ f w • ContinuousLinearMap.id ℂ ℂ) γ := by
  rw [TauCeti.curveIntegrable_iff_intervalIntegrable_deriv]
  have h := hγ.intervalIntegrable_deriv_smul_comp_of_mapsTo hf
    (fun t _ ↦ γ.extend_range ▸ mem_range_self t)
  simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_comm] using h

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
  have hqs : AbsolutelyContinuousOnInterval q.symm.extend 0 1 :=
    Path.absolutelyContinuousOnInterval_extend_symm hq
  -- The closed path `r` runs along `p` and back along `q`.
  set r := p.trans q.symm with hr_def
  have hr : AbsolutelyContinuousOnInterval r.extend 0 1 :=
    Path.absolutelyContinuousOnInterval_extend_trans hp hqs
  have hrΩ : range r ⊆ Ω := by
    rw [hr_def, Path.trans_range, Path.symm_range]
    exact union_subset hpΩ hqΩ
  -- Its winding number about any point outside `Ω` is the difference of those of `p` and `q`,
  -- which agree by homotopy invariance.
  have hnull : TauCeti.Contour.IsNullHomologous r.extend 0 1 Ω := by
    rw [TauCeti.Contour.isNullHomologous_iff]
    intro w hw
    have hpw : ∀ t, p t ≠ w := fun t h ↦ hw (h ▸ hpΩ (mem_range_self t))
    have hqw : ∀ t, q t ≠ w := fun t h ↦ hw (h ▸ hqΩ (mem_range_self t))
    have hqsw : ∀ t, q.symm t ≠ w := fun t ↦ hqw _
    rw [hp.windingNumber_path_trans hqs hpw hqsw, hq.windingNumber_path_symm hqw,
      TauCeti.Contour.windingNumber_eq_of_pathHomotopy φ hp hq
        (fun st (h : φ st = w) ↦ hw (h ▸ hφΩ st)), add_neg_cancel]
  have hcauchy := TauCeti.Contour.homologyCauchyTheorem hΩ r.extend 0 1 hr
    (fun t _ ↦ hrΩ (r.extend_range ▸ mem_range_self t)) (by simp) hf hnull
  have hzero : ∫ᶜ w in r, f w • ContinuousLinearMap.id ℂ ℂ = 0 := by
    rw [curveIntegral_eq_intervalIntegral_deriv]
    simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      mul_comm] using hcauchy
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
  have heq : (fun z ↦ ∫ᶜ w in γ, f (z, w) • ContinuousLinearMap.id ℂ ℂ) =
      fun z ↦ ∫ t in Ioc (0 : ℝ) 1, deriv γ.extend t • f (z, γ.extend t) := by
    funext z
    rw [curveIntegral_eq_intervalIntegral_deriv, intervalIntegral.integral_of_le zero_le_one]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_comm]
  rw [heq]
  refine TauCeti.analyticAt_integral_smul (isCompact_range γ.continuous) γ.continuous_extend
    (fun t ↦ γ.extend_range ▸ mem_range_self t) ?_
    hγ.intervalIntegrable_deriv_of_finiteDimensional.1
  rintro _ ⟨t, rfl⟩
  exact hf t

/-- **Analyticity under contour deformation.** Let `γ` and `γ'` be absolutely continuous paths
in `ℂ` with the same endpoints. Suppose that `f` is jointly analytic at `(z₀, w)` for every
point `w` of `γ'`, and that for every `z` near `z₀` there is a path homotopy from `γ` to `γ'`
through points at which `f (z, ·)` is holomorphic. Then the contour integral
`z ↦ ∫_γ f (z, w) dw` is analytic at `z₀`.

No regularity of `f` on `γ` itself is assumed at `z₀` beyond holomorphy of each `f (z, ·)` along
a deformation: the integrand along `γ` may be singular in the parameter, provided the contour
can be moved away from the singularities. The homotopy may depend on `z`. -/
theorem analyticAt_curveIntegral_of_pathHomotopy {γ γ' : Path x y}
    (hγ : AbsolutelyContinuousOnInterval γ.extend 0 1)
    (hγ' : AbsolutelyContinuousOnInterval γ'.extend 0 1)
    (hdeform : ∀ᶠ z in 𝓝 z₀, ∃ φ : γ.Homotopy γ', ∀ st, AnalyticAt ℂ (fun w ↦ f (z, w)) (φ st))
    (hf : ∀ t, AnalyticAt ℂ f (z₀, γ' t)) :
    AnalyticAt ℂ (fun z ↦ ∫ᶜ w in γ, f (z, w) • ContinuousLinearMap.id ℂ ℂ) z₀ := by
  refine (analyticAt_curveIntegral hγ' hf).congr (hdeform.mono fun z ⟨φ, hφ⟩ ↦ ?_)
  exact (curveIntegral_eq_of_pathHomotopy (isOpen_analyticAt ℂ fun w ↦ f (z, w))
    (fun _ hw ↦ hw.differentiableAt.differentiableWithinAt) φ hφ hγ hγ').symm

end ContourDeformation
end EpsilonEridani
