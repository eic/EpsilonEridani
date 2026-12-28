/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

import EpsilonEridani.Mathematics.Analysis.Calculus.ContDiff.Complex
import EpsilonEridani.Mathematics.Analysis.Complex.ImaginaryPart
public import EpsilonEridani.Mathematics.Analysis.ContourDeformation.BoundaryValue
public import EpsilonEridani.Mathematics.Analysis.ContourDeformation.VectorField
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Landau necessity on a coordinate box

Suppose the numerator and active denominators of a regulated rational box integral are jointly
analytic at the base parameter along the real box, and the active denominators are real on the
box for nearby parameters in the slice. If the integral has no holomorphic boundary value at
the base parameter, then at some point of the box a nonnegative, nonzero Landau multiplier family
is supported on active denominators vanishing there. The multiplier-weighted derivative vanishes
along all directions tangent to the face through that point. In the interior this is the
unrestricted stationarity equation.

See R. J. Eden, P. V. Landshoff, D. I. Olive and J. C. Polkinghorne, *The Analytic S-Matrix*,
Cambridge University Press (1966), §2.1.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff

namespace EpsilonEridani.ContourDeformation

/-- **Landau necessity for a regulated box integral.** Suppose the numerator and active
denominators are jointly analytic at `z₀` along the real box and the active denominators are
real on the box for parameters in `S` near `z₀`. If no function analytic at `z₀` agrees with
the positive-regulator limit for parameters in `S` near `z₀`, there is a point in the box and
a nonnegative, nonzero multiplier family supported on vanishing denominator factors with
positive exponents. The weighted derivative in the real contour variables vanishes on the
directions fixing the boundary coordinates of that point. -/
theorem exists_landau_multipliers_of_no_analytic_box_limit
    {n : ℕ} {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {a b : Fin n → ℝ} {S : Set V} {z₀ : V}
    {N : V × (Fin n → ℂ) → ℂ} {D : ι → V × (Fin n → ℂ) → ℂ} {m : ι → ℕ}
    (hN : ∀ x ∈ Icc a b, AnalyticAt ℂ N (z₀, fun i ↦ (x i : ℂ)))
    (hD : ∀ j, m j ≠ 0 → ∀ x ∈ Icc a b,
      AnalyticAt ℂ (D j) (z₀, fun i ↦ (x i : ℂ)))
    (hreal : ∀ᶠ z in 𝓝[S] z₀, ∀ j, m j ≠ 0 → ∀ x ∈ Icc a b,
      (D j (z, fun i ↦ (x i : ℂ))).im = 0)
    (hsing : ¬ ∃ F : V → ℂ, AnalyticAt ℂ F z₀ ∧ ∀ᶠ z in 𝓝[S] z₀,
      Tendsto (fun ε : ℝ ↦ ∫ x in Icc a b, N (z, fun i ↦ (x i : ℂ)) /
        ∏ j, (D j (z, fun i ↦ (x i : ℂ)) + (ε : ℂ) * I) ^ m j)
        (𝓝[>] 0) (𝓝 (F z))) :
    ∃ x ∈ Icc a b, ∃ α : ι → ℝ, 0 ≤ α ∧ α ≠ 0 ∧
      (∀ j, α j ≠ 0 → m j ≠ 0 ∧ D j (z₀, fun i ↦ (x i : ℂ)) = 0) ∧
      ∀ v : Fin n → ℝ, (∀ i, x i = a i ∨ x i = b i → v i = 0) →
        ∑ j, α j * (fderiv ℂ (D j) (z₀, fun i ↦ (x i : ℂ))
          (0, fun i ↦ (v i : ℂ))).re = 0 := by
  classical
  have hz₀ : z₀ ∈ closure S := by
    by_contra h
    apply hsing
    refine ⟨fun _ ↦ 0, analyticAt_const, ?_⟩
    rw [notMem_closure_iff_nhdsWithin_eq_bot.mp h]
    exact eventually_bot
  let row : Fin n ⊕ Fin n → (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    Sum.elim LinearMap.proj fun i ↦ -LinearMap.proj i
  let bound : Fin n ⊕ Fin n → ℝ := Sum.elim a fun i ↦ -b i
  have hK : TauCeti.polyhedron row bound = Icc a b := polyhedron_proj_neg_proj_eq_Icc
  -- A factor with exponent zero is absent. Use the constant one for that index.
  let d (j : ι) (x : Fin n → ℝ) : ℝ :=
    if m j = 0 then 1 else (D j (z₀, fun i ↦ (x i : ℂ))).re
  have hd (j : ι) (x : Fin n → ℝ) (hx : x ∈ Icc a b) : ContDiffAt ℝ 1 (d j) x := by
    by_cases hj : m j = 0
    · simpa only [d, ite_eq_left hj] using
        (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : Fin n → ℝ ↦ (1 : ℝ)) x)
    · have hcont := contDiffAt_re_realContour (g := fun y ↦ D j (z₀, y)) (x := x) (k := 1)
      -- Use the standard `Fin n` enumeration for the product norms in this proof.
      rw [Subsingleton.elim (Fintype.ofFinite (Fin n)) (inferInstance : Fintype (Fin n))] at hcont
      simpa only [d, ite_eq_right hj] using hcont (hD j hj x hx).along_snd.contDiffAt
  have hderiv (j : ι) (hj : m j ≠ 0) (x : Fin n → ℝ) (hx : x ∈ Icc a b)
      (v : Fin n → ℝ) :
      fderiv ℝ (d j) x v =
        (fderiv ℂ (D j) (z₀, fun i ↦ (x i : ℂ)) (0, fun i ↦ (v i : ℂ))).re := by
    have h := ((hD j hj x hx).differentiableAt.hasFDerivAt.comp _
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) z₀ (fun i ↦ (x i : ℂ)))).fderiv
    simp only [Function.comp_def] at h
    simpa only [d, ite_eq_right hj, h, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply] using
      fderiv_re_realContour_apply (hD j hj x hx).along_snd.differentiableAt v
  have hre (j : ι) (hj : m j ≠ 0) (x : Fin n → ℝ) (hx : x ∈ Icc a b) :
      (D j (z₀, fun i ↦ (x i : ℂ))).im = 0 :=
    im_eq_zero_of_eventually_im_eq_zero (h := fun z ↦ D j (z, fun i ↦ (x i : ℂ))) hz₀
      (hD j hj x hx).along_fst.continuousAt.im.continuousWithinAt
      (hreal.mono fun z hz ↦ hz j hj x hx)
  -- Without a multiplier obstruction the local directions glue to one field on the box.
  by_contra hno
  apply hsing
  have hne (x : Fin n → ℝ) (hx : x ∈ Icc a b) :
      (admissibleDirections d (faceDirection row bound) x).Nonempty := by
    refine admissibleDirections_nonempty_iff.mpr fun α hα hzero hsum ↦ ?_
    by_contra hαne
    apply hno
    refine ⟨x, hx, α, hα, hαne, ?_, ?_⟩
    · intro j hj
      have hdj := (mul_eq_zero.mp (hzero j)).resolve_left hj
      have hm : m j ≠ 0 := fun hm ↦ by simp [d, hm] at hdj
      exact ⟨hm, Complex.ext (by simpa only [d, ite_eq_right hm, zero_re] using hdj)
        (by simpa only [zero_im] using hre j hm x hx)⟩
    · intro v hv
      calc
        _ = ∑ j, α j * fderiv ℝ (d j) x v := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : m j = 0
          · have hαj : α j = 0 := by simpa [d, hj] using hzero j
            simp [hαj]
          · rw [hderiv j hj x hx]
        _ = 0 := hsum v (mem_faceDirection_proj_neg_proj.mpr hv)
  obtain ⟨v, hv, hva⟩ := exists_contDiff_forall_mem_admissibleDirections_faceDirection
    (D := d) (f := row) (c := bound)
    (by rw [hK]; exact fun j x hx ↦ (hd j x hx).continuousAt.continuousWithinAt)
    (by rw [hK]; exact fun j x hx ↦ ((hd j x hx).continuousAt_fderiv (by simp)).continuousWithinAt)
    (by rwa [hK])
  rw [hK] at hva
  simp only [mem_admissibleDirections] at hva
  refine exists_analyticAt_and_eventually_tendsto_box_integral_div_prod_pow hz₀
    (fun x _ ↦ hv.contDiffAt.of_le (by simp))
    (fun x hx ↦ mem_faceDirection_proj_neg_proj.mp (hva x hx).1)
    hN hD hreal fun j hj x hx hzero ↦ ?_
  rw [← hderiv j hj x hx (v x)]
  exact (hva x hx).2 j (by simp [d, hj, hzero])

end EpsilonEridani.ContourDeformation
