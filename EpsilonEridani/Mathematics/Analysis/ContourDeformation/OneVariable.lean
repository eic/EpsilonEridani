/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Analysis.Complex.CurveIntegral
import Mathlib.Analysis.Analytic.ChangeOrigin

/-!
# Analyticity of a contour integral under deformation of the contour

Let `f : V × ℂ → ℂ` be a function of a parameter `z` in a finite-dimensional complex space `V`
and of the integration variable `w`, and let `γ` be a path in `ℂ`. The contour integral
`z ↦ ∫_γ f (z, w) dw` is analytic at `z₀` provided that, for every `z` near `z₀` (including `z₀`
itself), the path `γ` can be deformed with its endpoints fixed, through points where `f (z, ·)`
is holomorphic, into one fixed path `γ'` such that `f` is jointly analytic at `(z₀, w)` for every
point `w` of `γ'`. Each
`f (z, ·)`, in particular `f (z₀, ·)`, is then holomorphic on `γ`, the starting slice of the
deformation, but `f` need not be jointly analytic in `(z, w)` at the points `(z₀, w)` with `w` on
`γ`. This is the one-variable form of the statement that an integral can be singular only where
its contour is trapped between singularities of the integrand.

The proof combines Cauchy's theorem for homotopic paths,
`EpsilonEridani.Contour.curveIntegral_eq_of_pathHomotopy`, with analytic dependence on a
parameter of the contour integral along the fixed path `γ'`,
`EpsilonEridani.Contour.analyticAt_curveIntegral`.

## Main results

* `analyticAt_curveIntegral_of_pathHomotopy`: analyticity under contour deformation.

## References

* R. J. Eden, P. V. Landshoff, D. I. Olive and J. C. Polkinghorne, *The Analytic S-Matrix*,
  Cambridge University Press (1966), §2.1.
-/

public section

noncomputable section

open Filter Topology

namespace EpsilonEridani
namespace ContourDeformation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {f : V × ℂ → ℂ} {z₀ : V} {x y : ℂ}

/-- **Analyticity under contour deformation.** Let `γ` and `γ'` be absolutely continuous paths
in `ℂ` with the same endpoints. Suppose that `f` is jointly analytic at `(z₀, w)` for every
point `w` of `γ'`, and that for every `z` near `z₀` there is a path homotopy from `γ` to `γ'`
through points at which `f (z, ·)` is holomorphic. Then the contour integral
`z ↦ ∫_γ f (z, w) dw` is analytic at `z₀`.

Since `z₀` is itself near `z₀` and `γ` is the starting slice of each homotopy, `f (z₀, ·)` must
be holomorphic on `γ`. What is not assumed is joint analyticity of `f` in `(z, w)` at the points
`(z₀, w)` with `w` on `γ`: only each slice `f (z, ·)` must be holomorphic along a deformation of
`γ` into `γ'`. The homotopy may depend on `z`. -/
theorem analyticAt_curveIntegral_of_pathHomotopy {γ γ' : Path x y}
    (hγ : AbsolutelyContinuousOnInterval γ.extend 0 1)
    (hγ' : AbsolutelyContinuousOnInterval γ'.extend 0 1)
    (hdeform : ∀ᶠ z in 𝓝 z₀, ∃ φ : γ.Homotopy γ', ∀ st, AnalyticAt ℂ (fun w ↦ f (z, w)) (φ st))
    (hf : ∀ t, AnalyticAt ℂ f (z₀, γ' t)) :
    AnalyticAt ℂ (fun z ↦ ∫ᶜ w in γ, f (z, w) • ContinuousLinearMap.id ℂ ℂ) z₀ := by
  refine (Contour.analyticAt_curveIntegral hγ' hf).congr (hdeform.mono fun z ⟨φ, hφ⟩ ↦ ?_)
  exact (Contour.curveIntegral_eq_of_pathHomotopy (isOpen_analyticAt ℂ fun w ↦ f (z, w))
    (fun _ hw ↦ hw.differentiableAt.differentiableWithinAt) φ hφ hγ hγ').symm

end ContourDeformation
end EpsilonEridani
