/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

import EpsilonEridani.Mathematics.Analysis.Calculus.ContDiff.ComplexExtensions
public import EpsilonEridani.Mathematics.Analysis.ContourDeformation.BoundaryValue
public import EpsilonEridani.Mathematics.Analysis.ContourDeformation.VectorField
import EpsilonEridani.Mathematics.Topology.Separation.BasicExtensions
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Physlib.Mathematics.ForMathlib.FDerivCurry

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

/-- Real restriction of a denominator, with absent factors represented by one. -/
private def realDenominator {κ V : Type*} (D : V × (κ → ℂ) → ℂ) (z₀ : V) (m : ℕ)
    : (κ → ℝ) → ℝ :=
  if m = 0 then fun _ ↦ 1 else fun x ↦ (D (z₀, fun i ↦ (x i : ℂ))).re

private theorem contDiffAt_realDenominator {κ V : Type*} [Fintype κ]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {D : V × (κ → ℂ) → ℂ} {z₀ : V} {m : ℕ}
    {x : κ → ℝ} (hD : m ≠ 0 → AnalyticAt ℂ D (z₀, fun i ↦ (x i : ℂ))) :
    ContDiffAt ℝ 1 (realDenominator D z₀ m) x := by
  by_cases hm : m = 0
  · simpa only [realDenominator, ite_eq_left hm] using
      (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : κ → ℝ ↦ (1 : ℝ)) x)
  · simpa only [realDenominator, ite_eq_right hm] using
      ContDiffAt.re_ofReal_pi (k := 1) ((hD hm).along_snd.contDiffAt.restrict_scalars ℝ)

/-- The derivative along the real restriction uses the complex derivative in the second
coordinate. -/
private theorem fderiv_re_along_real_coordinates {κ V : Type*} [Fintype κ]
    [NormedAddCommGroup V] [NormedSpace ℂ V] {D : V × (κ → ℂ) → ℂ} {z₀ : V}
    {x : κ → ℝ} (hD : AnalyticAt ℂ D (z₀, fun i ↦ (x i : ℂ))) (v : κ → ℝ) :
    fderiv ℝ (fun y : κ → ℝ ↦ (D (z₀, fun i ↦ (y i : ℂ))).re) x v =
      (fderiv ℂ D (z₀, fun i ↦ (x i : ℂ)) (0, fun i ↦ (v i : ℂ))).re := by
  have h := fderiv_curry_snd D z₀ (fun i ↦ (x i : ℂ)) hD.differentiableAt
    (fun i ↦ (v i : ℂ))
  rw [← h]
  simpa only [Function.curry_apply] using
    DifferentiableAt.fderiv_re_ofReal_pi_apply
      (g := Function.curry D z₀) hD.along_snd.differentiableAt v

/-- At a point where the active denominators are real, either there is an admissible direction
or the multiplier-weighted derivative annihilates the prescribed subspace of directions. -/
private theorem admissibleDirections_nonempty_or_exists_landau_multipliers
    {n : ℕ} {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℂ V]
    {D : ι → V × (Fin n → ℂ) → ℂ} {z₀ : V} {m : ι → ℕ} {x : Fin n → ℝ}
    {L : (Fin n → ℝ) → Submodule ℝ (Fin n → ℝ)}
    (hD : ∀ j, m j ≠ 0 → AnalyticAt ℂ (D j) (z₀, fun i ↦ (x i : ℂ)))
    (hreal : ∀ j, m j ≠ 0 → (D j (z₀, fun i ↦ (x i : ℂ))).im = 0) :
    (admissibleDirections (fun j ↦ realDenominator (D j) z₀ (m j)) L x).Nonempty ∨
      ∃ α : ι → ℝ, 0 ≤ α ∧ α ≠ 0 ∧
        (∀ j, α j ≠ 0 → m j ≠ 0 ∧ D j (z₀, fun i ↦ (x i : ℂ)) = 0) ∧
        ∀ v ∈ L x, ∑ j, α j * (fderiv ℂ (D j) (z₀, fun i ↦ (x i : ℂ))
          (0, fun i ↦ (v i : ℂ))).re = 0 := by
  classical
  by_contra hno
  obtain ⟨hdir, hmulti⟩ := not_or.mp hno
  apply hdir
  refine admissibleDirections_nonempty_iff.mpr fun α hα hzero hsum ↦ ?_
  by_contra hαne
  refine hmulti ⟨α, hα, hαne, ?_, ?_⟩
  · intro j hj
    have hdj := (mul_eq_zero.mp (hzero j)).resolve_left hj
    have hm : m j ≠ 0 := fun hm ↦ by simp [realDenominator, hm] at hdj
    exact ⟨hm, Complex.ext (by simpa only [realDenominator, ite_eq_right hm, zero_re] using hdj)
      (by simpa only [zero_im] using hreal j hm)⟩
  · intro v hv
    calc
      _ = ∑ j, α j * fderiv ℝ (realDenominator (D j) z₀ (m j)) x v := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : m j = 0
        · have hαj : α j = 0 := by simpa [realDenominator, hj] using hzero j
          simp [hαj]
        · simp only [realDenominator, ite_eq_right hj, fderiv_re_along_real_coordinates (hD j hj)]
      _ = 0 := hsum v hv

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
  let d (j : ι) := realDenominator (D j) z₀ (m j)
  have hd (j : ι) (x : Fin n → ℝ) (hx : x ∈ Icc a b) : ContDiffAt ℝ 1 (d j) x :=
    contDiffAt_realDenominator fun hj ↦ hD j hj x hx
  -- Without a multiplier obstruction the local directions glue to one field on the box.
  by_contra hno
  apply hsing
  have hne (x : Fin n → ℝ) (hx : x ∈ Icc a b) :
      (admissibleDirections d (faceDirection row bound) x).Nonempty := by
    have hre (j : ι) (hj : m j ≠ 0) : (D j (z₀, fun i ↦ (x i : ℂ))).im = 0 :=
      ContinuousWithinAt.eq_const_of_mem_closure_of_eventually
        (f := fun z ↦ (D j (z, fun i ↦ (x i : ℂ))).im)
        (hD j hj x hx).along_fst.continuousAt.im.continuousWithinAt hz₀
        (hreal.mono fun z hz ↦ hz j hj x hx)
    rcases admissibleDirections_nonempty_or_exists_landau_multipliers
      (L := faceDirection row bound) (fun j hj ↦ hD j hj x hx) hre with hdir | hmulti
    · exact hdir
    · obtain ⟨α, hα, hαne, hzero, hsum⟩ := hmulti
      exact (hno ⟨x, hx, α, hα, hαne, hzero, fun v hv ↦
        hsum v (mem_faceDirection_proj_neg_proj.mpr hv)⟩).elim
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
  rw [← fderiv_re_along_real_coordinates (hD j hj x hx) (v x)]
  simpa only [d, realDenominator, ite_eq_right hj] using
    (hva x hx).2 j (by simp [d, realDenominator, hj, hzero])

end EpsilonEridani.ContourDeformation
