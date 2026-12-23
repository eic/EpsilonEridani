/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Complex.SlitPlane

/-!
# Avoiding poles by an imaginary contour displacement

For a compact parametrized real contour, a denominator which is real on the contour and has
strictly positive directional derivative at its zeros can be displaced away from the closed
negative imaginary axis by moving the contour a small distance in the imaginary direction.
Compactness gives one displacement scale for the entire contour and for finitely many
denominators. The displaced denominators stay nonzero upon addition of any nonnegative
imaginary regulator, with a uniform lower bound from TauCeti's
`exists_pos_forall_mem_mul_one_add_le_norm_add_of_isCompact` on compact subsets of the slit plane.

At each fixed sufficiently small positive displacement, this property persists for external
complex parameters in a neighbourhood of the original parameter value. Integrating a
holomorphic numerator over powers of the displaced denominators against an integrable
contour weight is then holomorphic in those parameters, by TauCeti's
`analyticAt_integral_smul`. These results supply the pole avoidance and analyticity parts of
the contour deformation argument for Feynman integrals.

Reference: R. J. Eden, P. V. Landshoff, D. I. Olive and J. C. Polkinghorne,
*The Analytic S-Matrix*, Cambridge University Press (1966), §2.1.
-/

public section

noncomputable section

open Complex Filter Set Topology MeasureTheory

namespace EpsilonEridani
namespace ContourDeformation

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {γ v : X → E} {D : E → ℂ}

/-- The derivative of the imaginary part along an imaginary displacement is the real part of
the complex derivative in the displacement direction. -/
private theorem hasDerivAt_im_displaced (w u : E) (t : ℝ)
    (h : DifferentiableAt ℂ D (w + t • (I • u))) :
    HasDerivAt (fun s : ℝ => (D (w + s • (I • u))).im)
      ((fderiv ℂ D (w + t • (I • u)) u).re) t := by
  have hline : HasDerivAt (fun s : ℝ => w + s • (I • u)) (I • u) t := by
    simpa using ((hasDerivAt_id t).smul_const (I • u)).const_add w
  have hc := (h.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hline
  simpa [Function.comp_def, map_smul, smul_eq_mul, I_mul_im] using
    (imCLM.hasFDerivAt.comp_hasDerivAt t hc)

/-- Local pole avoidance for a holomorphic denominator along a continuous imaginary
displacement. The conclusion holds on a neighbourhood in the displacement and contour
parameters, for positive displacement. -/
private theorem eventually_displaced_re_ne_zero_or_im_pos_at
    (hγ : Continuous γ) (hv : Continuous v) (hreal : ∀ x, (D (γ x)).im = 0)
    (hD : ∀ x, AnalyticAt ℂ D (γ x))
    (hpos : ∀ x, D (γ x) = 0 → 0 < (fderiv ℂ D (γ x) (v x)).re) (x : X) :
    ∀ᶠ p : ℝ × X in 𝓝 (0, x), 0 < p.1 →
      (D (γ p.2 + p.1 • (I • v p.2))).re ≠ 0 ∨
        0 < (D (γ p.2 + p.1 • (I • v p.2))).im := by
  let φ : ℝ × X → E := fun p => γ p.2 + p.1 • (I • v p.2)
  have hφ : Continuous φ := by fun_prop
  have hφ₀ : φ (0, x) = γ x := by simp [φ]
  have hφt : Tendsto φ (𝓝 (0, x)) (𝓝 (γ x)) := by
    rw [← hφ₀]
    exact hφ.continuousAt
  by_cases hre : (D (γ x)).re = 0
  · -- The denominator vanishes. Its imaginary part increases along nearby displaced paths.
    have hzero : D (γ x) = 0 := Complex.ext (by simpa using hre) (by simpa using hreal x)
    have hcont : ContinuousAt (fun p : ℝ × X => (fderiv ℂ D (φ p) (v p.2)).re) (0, x) :=
      continuous_re.continuousAt.comp (((hD x).fderiv.continuousAt.comp_of_eq
        hφ.continuousAt hφ₀).clm_apply (hv.comp continuous_snd).continuousAt)
    have hevent : ∀ᶠ p : ℝ × X in 𝓝 (0, x),
        AnalyticAt ℂ D (φ p) ∧ 0 < (fderiv ℂ D (φ p) (v p.2)).re :=
      (hφt.eventually (hD x).eventually_analyticAt).and
        (hcont.eventually (eventually_gt_nhds (by simpa [hφ₀] using hpos x hzero)))
    rw [nhds_prod_eq, Metric.eventually_nhds_prod_iff] at hevent
    obtain ⟨δ, hδ, P, hP, hlocal⟩ := hevent
    rw [nhds_prod_eq]
    refine Metric.eventually_nhds_prod_iff.2 ⟨δ, hδ, P, hP, ?_⟩
    intro t ht y hy htpos
    right
    have hderiv (s : ℝ) (hs : s ∈ Icc 0 t) :
        HasDerivAt (fun a : ℝ => (D (γ y + a • (I • v y))).im)
          ((fderiv ℂ D (φ (s, y)) (v y)).re) s ∧
        0 < (fderiv ℂ D (φ (s, y)) (v y)).re := by
      have hsδ : dist s 0 < δ := by
        rw [Real.dist_0_eq_abs, abs_of_nonneg hs.1]
        exact hs.2.trans_lt (by simpa [Real.dist_0_eq_abs, abs_of_pos htpos] using ht)
      exact ⟨hasDerivAt_im_displaced (γ y) (v y) s (hlocal hsδ hy).1.differentiableAt,
        (hlocal hsδ hy).2⟩
    have hmono : StrictMonoOn (fun a : ℝ => (D (γ y + a • (I • v y))).im) (Icc 0 t) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 t)
        (fun s hs => (hderiv s hs).1.continuousAt.continuousWithinAt)
        (fun s hs => by
          have hd := hderiv s (interior_subset hs)
          rw [hd.1.deriv]
          exact hd.2)
    simpa [hreal y] using hmono (left_mem_Icc.mpr htpos.le) (right_mem_Icc.mpr htpos.le) htpos
  · -- The real part is nonzero and remains nonzero by continuity.
    have hc : ContinuousAt (fun p => (D (φ p)).re) (0, x) :=
      continuous_re.continuousAt.comp ((hD x).continuousAt.comp_of_eq hφ.continuousAt hφ₀)
    filter_upwards [hc.eventually_ne (by simpa [hφ₀] using hre)] with p hp _
    exact Or.inl hp

/-- Analyticity on a compact contour persists under sufficiently small imaginary displacement. -/
theorem eventually_analyticAt_displaced [CompactSpace X]
    (hγ : Continuous γ) (hv : Continuous v) (hD : ∀ x, AnalyticAt ℂ D (γ x)) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ x, AnalyticAt ℂ D (γ x + t • (I • v x)) := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ (univ : Set X),
      AnalyticAt ℂ D (γ x + t • (I • v x)) :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ => by
      let φ : ℝ × X → E := fun p => γ p.2 + p.1 • (I • v p.2)
      have hφ : Continuous φ := by fun_prop
      have hzero : φ (0, x) = γ x := by simp [φ]
      have hlim : Tendsto φ (𝓝 (0, x)) (𝓝 (γ x)) := by
        rw [← hzero]
        exact hφ.continuousAt
      exact hlim.eventually (hD x).eventually_analyticAt
  exact h.mono fun _ ht x => ht x (mem_univ x)

/-- At sufficiently small positive displacement, a denominator is analytic along the displaced
compact contour and avoids the closed negative imaginary axis (equivalently, multiplication by
`-I` places it in the slit plane). The denominator must be analytic and real on the original
contour with strictly positive real directional derivative at its zeros.

The compact type `X` can in particular be a compact subset of a real vector space, with
`γ` its inclusion into the complexified space. -/
theorem eventually_displaced_analyticAt_and_mem_slitPlane [CompactSpace X]
    (hγ : Continuous γ) (hv : Continuous v) (hreal : ∀ x, (D (γ x)).im = 0)
    (hD : ∀ x, AnalyticAt ℂ D (γ x))
    (hpos : ∀ x, D (γ x) = 0 → 0 < (fderiv ℂ D (γ x) (v x)).re) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x,
      AnalyticAt ℂ D (γ x + t • (I • v x)) ∧
        -I * D (γ x + t • (I • v x)) ∈ slitPlane := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ (univ : Set X), 0 < t →
      (D (γ x + t • (I • v x))).re ≠ 0 ∨ 0 < (D (γ x + t • (I • v x))).im :=
    isCompact_univ.eventually_forall_of_forall_eventually
      fun x _ => eventually_displaced_re_ne_zero_or_im_pos_at hγ hv hreal hD hpos x
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,
    (eventually_analyticAt_displaced hγ hv hD).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht ha htpos x
  refine ⟨ha x, ?_⟩
  simpa [mem_slitPlane_iff, mul_re, mul_im, or_comm] using ht x (mem_univ x) htpos

section Parameters

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [Finite ι] [CompactSpace X]
  {z₀ : V} {denom : ι → V × E → ℂ}

/-- For a finite family of denominators jointly analytic in the external parameter and the
contour variable, one positive displacement scale works for the whole family. At each fixed
sufficiently small positive displacement the denominators are analytic and avoid the closed
negative imaginary axis, uniformly on the contour for external parameters near `z₀`. -/
theorem eventually_displaced_denominators_analyticAt_and_mem_slitPlane
    (hγ : Continuous γ) (hv : Continuous v)
    (hD : ∀ j x, AnalyticAt ℂ (denom j) (z₀, γ x))
    (hreal : ∀ j x, (denom j (z₀, γ x)).im = 0)
    (hpos : ∀ j x, denom j (z₀, γ x) = 0 →
      0 < (fderiv ℂ (denom j) (z₀, γ x) (0, v x)).re) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ z in 𝓝 z₀, ∀ j x,
      AnalyticAt ℂ (denom j) (z, γ x + t • (I • v x)) ∧
        -I * denom j (z, γ x + t • (I • v x)) ∈ slitPlane := by
  have hbase (j : ι) : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x,
      AnalyticAt ℂ (denom j) (z₀, γ x + t • (I • v x)) ∧
        -I * denom j (z₀, γ x + t • (I • v x)) ∈ slitPlane := by
    simpa using eventually_displaced_analyticAt_and_mem_slitPlane
      (γ := fun x => (z₀, γ x)) (v := fun x => ((0 : V), v x))
      (continuous_const.prodMk hγ) (continuous_const.prodMk hv) (hreal j) (hD j) (hpos j)
  filter_upwards [eventually_all.2 hbase] with t ht
  refine eventually_all.2 fun j => ?_
  have h : ∀ᶠ z in 𝓝 z₀, ∀ x ∈ (univ : Set X),
      AnalyticAt ℂ (denom j) (z, γ x + t • (I • v x)) ∧
        -I * denom j (z, γ x + t • (I • v x)) ∈ slitPlane :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ => by
      let φ : V × X → V × E := fun p => (p.1, γ p.2 + t • (I • v p.2))
      have hφ : Continuous φ := by fun_prop
      have hA : AnalyticAt ℂ (denom j) (φ (z₀, x)) := (ht j x).1
      have hcont : ContinuousAt (fun p => -I * denom j (φ p)) (z₀, x) :=
        continuousAt_const.mul (hA.continuousAt.comp (hφ.continuousAt (x := (z₀, x))))
      exact (hφ.continuousAt.eventually hA.eventually_analyticAt).and
        (hcont.eventually (isOpen_slitPlane.mem_nhds (ht j x).2))
  exact h.mono fun z hz x => hz x (mem_univ x)

/-- At each fixed sufficiently small positive displacement there is a uniform positive lower
bound, proportional to `1 + ε`, for the absolute values of all the regulated denominators on
the contour, for all nonnegative regulators and for nearby external complex parameters. -/
theorem eventually_displaced_denominators_norm_ge
    (hγ : Continuous γ) (hv : Continuous v)
    (hD : ∀ j x, AnalyticAt ℂ (denom j) (z₀, γ x))
    (hreal : ∀ j x, (denom j (z₀, γ x)).im = 0)
    (hpos : ∀ j x, denom j (z₀, γ x) = 0 →
      0 < (fderiv ℂ (denom j) (z₀, γ x) (0, v x)).re) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ c > (0 : ℝ), ∀ᶠ z in 𝓝 z₀,
      ∀ j x (ε : ℝ), 0 ≤ ε → c * (1 + ε) ≤ ‖denom j (z, γ x + t • (I • v x)) + (ε : ℂ) * I‖ := by
  have h := eventually_displaced_denominators_analyticAt_and_mem_slitPlane hγ hv hD hreal hpos
  filter_upwards [h] with t ht
  let φ : X → E := fun x => γ x + t • (I • v x)
  have hφ : Continuous φ := by fun_prop
  have hbase := mem_of_mem_nhds ht
  let K : Set ℂ := ⋃ j, range (fun x => -I * denom j (z₀, φ x))
  have hK : IsCompact K := isCompact_iUnion fun j => isCompact_range
    (continuous_const.mul (continuous_iff_continuousAt.2 fun x =>
      (hbase j x).1.continuousAt.comp_of_eq (f := fun y : X => (z₀, φ y))
        (continuous_const.prodMk hφ).continuousAt rfl))
  have hKsub : K ⊆ slitPlane := by
    intro w hw
    obtain ⟨j, x, rfl⟩ := mem_iUnion.1 hw
    exact (hbase j x).2
  obtain ⟨c, hc, hbound⟩ :=
    TauCeti.exists_pos_forall_mem_mul_one_add_le_norm_add_of_isCompact hK hKsub
  -- Small changes of the external parameter affect the unregulated denominators by less
  -- than half of the uniform lower bound at the original parameter value.
  have hdiff : ∀ᶠ z in 𝓝 z₀, ∀ j x,
      ‖denom j (z, φ x) - denom j (z₀, φ x)‖ < c / 2 :=
    eventually_all.2 fun j => by
      have h : ∀ᶠ z in 𝓝 z₀, ∀ x ∈ (univ : Set X),
          ‖denom j (z, φ x) - denom j (z₀, φ x)‖ < c / 2 :=
        isCompact_univ.eventually_forall_of_forall_eventually fun x _ => by
          have hA := (hbase j x).1.continuousAt
          have hn : ContinuousAt (fun p : V × X => denom j (p.1, φ p.2)) (z₀, x) :=
            hA.comp_of_eq (f := fun p : V × X => (p.1, φ p.2))
              (continuous_fst.prodMk (hφ.comp continuous_snd)).continuousAt rfl
          have hm : ContinuousAt (fun p : V × X => denom j (z₀, φ p.2)) (z₀, x) :=
            hA.comp_of_eq (f := fun p : V × X => (z₀, φ p.2))
              (continuous_const.prodMk (hφ.comp continuous_snd)).continuousAt rfl
          exact (hn.sub hm).norm.eventually (gt_mem_nhds (by simpa using half_pos hc))
      exact h.mono fun _ hz x => hz x (mem_univ x)
  refine ⟨c / 2, half_pos hc, hdiff.mono fun z hz j x ε hε => ?_⟩
  have h₀ : c * (1 + ε) ≤ ‖denom j (z₀, φ x) + (ε : ℂ) * I‖ := by
    have h := hbound (-I * denom j (z₀, φ x))
      (mem_iUnion.2 ⟨j, mem_range_self x⟩) ε hε
    have heq : -I * (denom j (z₀, φ x) + (ε : ℂ) * I) =
        -I * denom j (z₀, φ x) + (ε : ℂ) := by
      rw [mul_add]
      congr 1
      calc -I * ((ε : ℂ) * I) = (ε : ℂ) * (-(I * I)) := by ring
        _ = _ := by simp
    rw [← heq, norm_mul, norm_neg, norm_I, one_mul] at h
    exact h
  have htri : ‖denom j (z₀, φ x) + (ε : ℂ) * I‖ ≤
      ‖denom j (z, φ x) + (ε : ℂ) * I‖ +
        ‖denom j (z, φ x) - denom j (z₀, φ x)‖ := by
    simpa [add_sub_add_right_eq_sub, norm_sub_rev] using
      norm_le_norm_add_norm_sub (denom j (z, φ x) + (ε : ℂ) * I)
        (denom j (z₀, φ x) + (ε : ℂ) * I)
  nlinarith [hz j x, mul_nonneg hc.le hε]

/-- All the displaced denominators stay nonzero upon addition of any nonnegative imaginary
regulator, including zero, in a common parameter neighbourhood at each fixed displacement. -/
theorem eventually_displaced_denominators_ne_zero
    (hγ : Continuous γ) (hv : Continuous v)
    (hD : ∀ j x, AnalyticAt ℂ (denom j) (z₀, γ x))
    (hreal : ∀ j x, (denom j (z₀, γ x)).im = 0)
    (hpos : ∀ j x, denom j (z₀, γ x) = 0 →
      0 < (fderiv ℂ (denom j) (z₀, γ x) (0, v x)).re) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ z in 𝓝 z₀, ∀ j x (ε : ℝ), 0 ≤ ε →
      denom j (z, γ x + t • (I • v x)) + (ε : ℂ) * I ≠ 0 := by
  filter_upwards [eventually_displaced_denominators_norm_ge hγ hv hD hreal hpos] with t ht
  obtain ⟨c, hc, ht⟩ := ht
  filter_upwards [ht] with z hz j x ε hε
  exact norm_pos_iff.1 (lt_of_lt_of_le (mul_pos hc (by positivity)) (hz j x ε hε))

omit [Finite ι] in
/-- The displaced rational contour integral is analytic in the external parameter at
`z₀`, for all sufficiently small positive displacements and every nonnegative imaginary
regulator. The integrable weight may depend on the displacement (for instance through its
Jacobian determinant). -/
theorem eventually_analyticAt_displaced_integral [Fintype ι] [FiniteDimensional ℂ V]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {N : V × E → ℂ} {a : ι → ℕ} {weight : ℝ → X → ℂ}
    (hγ : Continuous γ) (hv : Continuous v)
    (hN : ∀ x, AnalyticAt ℂ N (z₀, γ x))
    (hD : ∀ j x, AnalyticAt ℂ (denom j) (z₀, γ x))
    (hreal : ∀ j x, (denom j (z₀, γ x)).im = 0)
    (hpos : ∀ j x, denom j (z₀, γ x) = 0 →
      0 < (fderiv ℂ (denom j) (z₀, γ x) (0, v x)).re)
    (hw : ∀ᶠ t : ℝ in 𝓝[>] 0, Integrable (weight t) μ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ ε : ℝ, 0 ≤ ε →
      AnalyticAt ℂ (fun z => ∫ x, weight t x *
        (N (z, γ x + t • (I • v x)) /
        ∏ j, (denom j (z, γ x + t • (I • v x)) + (ε : ℂ) * I) ^ a j) ∂μ) z₀ := by
  have hn : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, AnalyticAt ℂ N (z₀, γ x + t • (I • v x)) := by
    simpa using eventually_analyticAt_displaced
      (γ := fun x => (z₀, γ x)) (v := fun x => ((0 : V), v x))
      (continuous_const.prodMk hγ) (continuous_const.prodMk hv) hN
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds,
    eventually_displaced_denominators_analyticAt_and_mem_slitPlane hγ hv hD hreal hpos,
    eventually_displaced_denominators_ne_zero hγ hv hD hreal hpos, hw] with t ht hd hne hwt ε hε
  let φ : X → E := fun x => γ x + t • (I • v x)
  have hφ : Continuous φ := by fun_prop
  refine TauCeti.analyticAt_integral_smul
    (f := fun p : V × E => N p / ∏ j, (denom j p + (ε : ℂ) * I) ^ a j)
    (K := range φ) (φ := φ) (g := weight t) (isCompact_range hφ) hφ
    (fun x => mem_range_self x) ?_ hwt
  rintro y ⟨x, rfl⟩
  have ha (j : ι) : AnalyticAt ℂ (fun p => denom j p + (ε : ℂ) * I) (z₀, φ x) :=
    ((mem_of_mem_nhds hd) j x).1.add analyticAt_const
  have hprod : AnalyticAt ℂ (fun p => ∏ j, (denom j p + (ε : ℂ) * I) ^ a j) (z₀, φ x) :=
    Finset.analyticAt_fun_prod _ fun j _ => (ha j).pow (a j)
  exact (ht x).div hprod
    (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ ((mem_of_mem_nhds hne) j x ε hε))

end Parameters

end ContourDeformation
end EpsilonEridani
