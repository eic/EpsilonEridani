/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Mathematics.Analysis.ContourDeformation.Box
public import Mathlib.Analysis.Analytic.Basic
import EpsilonEridani.Mathematics.Analysis.ContourDeformation.PoleAvoidance
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import TauCeti.MeasureTheory.Measure.Comap

/-!
# Holomorphic extension of a regulated box integral

For real parameters the denominators are real on the original box. A face-tangent field
whose directional derivatives of the denominators are positive at their zeros moves the
integration contour away from the poles. The positive-regulator integrals on the two
contours coincide. The displaced integral at zero regulator then gives a holomorphic
extension of the boundary value.

The equality uses `integral_eq_integral_mul_det_fderiv_imaginary_displacement`. Pole
avoidance is applied on the product of a compact parameter neighbourhood in the real
slice and the box, so the displacement works for all nearby real parameters at once.

See Eden, Landshoff, Olive and Polkinghorne, *The Analytic S-Matrix*, Cambridge University
Press (1966), §2.1.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology

namespace EpsilonEridani.ContourDeformation

variable {n : ℕ} {ι V : Type*} [Fintype ι]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {a b : Fin n → ℝ} {v : (Fin n → ℝ) → Fin n → ℝ} {z₀ : V}
  {N : V × (Fin n → ℂ) → ℂ} {D : ι → V × (Fin n → ℂ) → ℂ} {m : ι → ℕ}

private abbrev realContour (x : Fin n → ℝ) : Fin n → ℂ := fun i ↦ x i

private def displacement (v : (Fin n → ℝ) → Fin n → ℝ) (t : ℝ)
    (x : Fin n → ℝ) : Fin n → ℂ :=
  fun i ↦ (x i : ℂ) + (t : ℂ) * (I * (v x i : ℂ))

private theorem displacement_eq (t : ℝ) (x : Fin n → ℝ) :
    displacement v t x = realContour x + t • (I • realContour (v x)) := by
  ext i
  simp [displacement, realContour, Complex.real_smul, smul_eq_mul]

private theorem continuous_realContour : Continuous (realContour (n := n)) :=
  continuous_pi fun i ↦ continuous_ofReal.comp (continuous_apply i)

omit [Fintype ι] in
/-- Analyticity and strict positivity at the zeros persist on the original box for nearby
parameters. Only the real part of each denominator enters this openness argument. -/
private theorem eventually_analyticAt_and_pos_on_box [Finite ι]
    (hv : ContinuousOn v (Icc a b))
    (hD : ∀ j, m j ≠ 0 → ∀ x ∈ Icc a b, AnalyticAt ℂ (D j) (z₀, realContour x))
    (hpos : ∀ j, m j ≠ 0 → ∀ x ∈ Icc a b, (D j (z₀, realContour x)).re = 0 →
      0 < (fderiv ℂ (D j) (z₀, realContour x) (0, realContour (v x))).re) :
    ∀ᶠ z in 𝓝 z₀, ∀ j, m j ≠ 0 → ∀ x ∈ Icc a b,
      AnalyticAt ℂ (D j) (z, realContour x) ∧ ((D j (z, realContour x)).re = 0 →
        0 < (fderiv ℂ (D j) (z, realContour x) (0, realContour (v x))).re) := by
  let K := Icc a b
  let p : V × K → V × (Fin n → ℂ) := fun q ↦ (q.1, realContour q.2)
  let w : V × K → V × (Fin n → ℂ) := fun q ↦ (0, realContour (v q.2))
  have hp : Continuous p := continuous_fst.prodMk
    (continuous_realContour.comp (continuous_subtypeVal.comp continuous_snd))
  have hw : Continuous w := continuous_const.prodMk
    (continuous_realContour.comp (hv.domRestrict.comp continuous_snd))
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  refine eventually_all.mpr fun j ↦ ?_
  by_cases hj : m j = 0
  · simp [hj]
  refine (isCompact_univ.eventually_forall_of_forall_eventually (K := (univ : Set K))
    (P := fun z x ↦ AnalyticAt ℂ (D j) (p (z, x)) ∧ ((D j (p (z, x))).re = 0 →
      0 < (fderiv ℂ (D j) (p (z, x)) (w (z, x))).re)) ?_).mono ?_
  · intro x _
    have ha := hD j hj x x.prop
    have hc : ContinuousAt (fun q ↦ (D j (p q)).re) (z₀, x) :=
      continuous_re.continuousAt.comp (ha.continuousAt.comp_of_eq hp.continuousAt rfl)
    have hd : ContinuousAt (fun q ↦ (fderiv ℂ (D j) (p q) (w q)).re) (z₀, x) :=
      continuous_re.continuousAt.comp
        ((ha.fderiv.continuousAt.comp_of_eq hp.continuousAt rfl).clm_apply hw.continuousAt)
    have hpx : Tendsto p (𝓝 (z₀, x)) (𝓝 (z₀, realContour x)) := hp.continuousAt
    have he := hpx.eventually ha.eventually_analyticAt
    by_cases hz : (D j (z₀, realContour x)).re = 0
    · filter_upwards [he, hd.eventually (eventually_gt_nhds (hpos j hj x x.prop hz))]
        with q hqa hqp
      exact ⟨hqa, fun _ ↦ hqp⟩
    · filter_upwards [he, hc.eventually_ne hz] with q hqa hqn
      exact ⟨hqa, fun h ↦ (hqn h).elim⟩
  · intro z hz _ x hx
    exact hz ⟨x, hx⟩ (mem_univ _)

private theorem tendsto_integral_displaced_density {z : V} {t : ℝ}
    {J : (Fin n → ℝ) → ℂ} (hJ : ContinuousOn J (Icc a b))
    (hγ : ContinuousOn (displacement v t) (Icc a b))
    (hN : ∀ x ∈ Icc a b, AnalyticAt ℂ N (z, displacement v t x))
    (hD : ∀ j, m j ≠ 0 → ∀ x ∈ Icc a b, AnalyticAt ℂ (D j) (z, displacement v t x))
    (hne : ∀ ε : ℝ, 0 ≤ ε → ∀ j, m j ≠ 0 → ∀ x ∈ Icc a b,
      D j (z, displacement v t x) + (ε : ℂ) * I ≠ 0) :
    Tendsto (fun ε : ℝ ↦ ∫ x in Icc a b, J x *
      (N (z, displacement v t x) /
        ∏ j, (D j (z, displacement v t x) + (ε : ℂ) * I) ^ m j))
      (𝓝[>] 0) (𝓝 (∫ x in Icc a b, J x *
        (N (z, displacement v t x) / ∏ j, D j (z, displacement v t x) ^ m j))) := by
  let K := Icc a b
  let μ : Measure K := volume.comap Subtype.val
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let p : K → V × (Fin n → ℂ) := fun x ↦ (z, displacement v t x)
  have hp : Continuous p := continuous_const.prodMk hγ.domRestrict
  let f : Ici (0 : ℝ) → K → ℂ := fun ε x ↦ J x *
    (N (p x) / ∏ j, (D j (p x) + (ε.val : ℂ) * I) ^ m j)
  have hN' : Continuous (fun x ↦ N (p x)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hN x x.prop).continuousAt.comp_of_eq hp.continuousAt rfl
  have hf : Continuous (Function.uncurry f) := by
    refine (hJ.domRestrict.comp continuous_snd).mul ((hN'.comp continuous_snd).div ?_ ?_)
    · refine continuous_finsetProd _ fun j _ ↦ ?_
      by_cases hj : m j = 0
      · simpa only [hj, pow_zero] using continuous_const (y := (1 : ℂ))
      have hd : Continuous (fun x ↦ D j (p x)) := continuous_iff_continuousAt.mpr
        fun x ↦ (hD j hj x x.prop).continuousAt.comp_of_eq hp.continuousAt rfl
      exact ((hd.comp continuous_snd).add
        ((continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)).mul
          continuous_const)).pow _
    · intro q
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      by_cases hj : m j = 0
      · simp [hj]
      · exact pow_ne_zero _ (hne q.1 q.1.prop j hj q.2 q.2.prop)
  let : LocallyCompactSpace (Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  let zero : Ici (0 : ℝ) := ⟨0, le_rfl⟩
  have hc : Continuous (fun ε ↦ ∫ x, f ε x ∂μ) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := μ) hf isCompact_univ
  have hlim := hc.continuousAt (x := zero) |>.tendsto
  have hEq (ε : Ici (0 : ℝ)) : (∫ x, f ε x ∂μ) = ∫ x in Icc a b, J x *
      (N (z, displacement v t x) /
        ∏ j, (D j (z, displacement v t x) + (ε.val : ℂ) * I) ^ m j) :=
    integral_subtype_comap (μ := volume) measurableSet_Icc (fun x ↦ J x *
      (N (z, displacement v t x) /
        ∏ j, (D j (z, displacement v t x) + (ε.val : ℂ) * I) ^ m j))
  simp only [hEq, zero, ofReal_zero, zero_mul, add_zero] at hlim
  let G (ε : ℝ) := ∫ x in Icc a b, J x *
    (N (z, displacement v t x) /
      ∏ j, (D j (z, displacement v t x) + (ε : ℂ) * I) ^ m j)
  have hmap := tendsto_map' (f := G) (g := Subtype.val) hlim
  rw [map_nhds_subtypeVal] at hmap
  exact hmap.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

/-- Suppose a `C¹` field tangent to all faces of a real box has a strictly positive
directional derivative for each active denominator at its zeros. Then the positive-regulator
boundary value extends holomorphically at `z₀`. The closed set `S` specifies the real
parameter slice on which the denominators are real near `z₀`. Only denominators with
positive exponents enter the hypotheses. -/
theorem exists_analyticAt_box_boundaryValue_of_tangent [FiniteDimensional ℂ V]
    {S : Set V} (hS : IsClosed S) (hz₀ : z₀ ∈ S)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x)
    (htangent : ∀ x ∈ Icc a b, ∀ j, x j = a j ∨ x j = b j → v x j = 0)
    (hN : ∀ x ∈ Icc a b, AnalyticAt ℂ N (z₀, fun i ↦ (x i : ℂ)))
    (hD : ∀ j, m j ≠ 0 → ∀ x ∈ Icc a b, AnalyticAt ℂ (D j) (z₀, fun i ↦ (x i : ℂ)))
    (hreal : ∀ᶠ z in 𝓝[S] z₀, ∀ j, m j ≠ 0 → ∀ x ∈ Icc a b,
      (D j (z, fun i ↦ (x i : ℂ))).im = 0)
    (hpos : ∀ j, m j ≠ 0 → ∀ x ∈ Icc a b, D j (z₀, fun i ↦ (x i : ℂ)) = 0 →
      0 < (fderiv ℂ (D j) (z₀, fun i ↦ (x i : ℂ)) (0, fun i ↦ (v x i : ℂ))).re) :
    ∃ F : V → ℂ, AnalyticAt ℂ F z₀ ∧ ∀ᶠ z in 𝓝[S] z₀,
      Tendsto (fun ε : ℝ ↦ ∫ x in Icc a b, N (z, fun i ↦ (x i : ℂ)) /
        ∏ j, (D j (z, fun i ↦ (x i : ℂ)) + (ε : ℂ) * I) ^ m j)
        (𝓝[>] 0) (𝓝 (F z)) := by
  let K := Icc a b
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc : ContinuousOn v K := fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt
  have hNnear : ∀ᶠ z in 𝓝 z₀, ∀ x ∈ K, AnalyticAt ℂ N (z, realContour x) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x hx ↦
      (continuous_fst.prodMk (continuous_realContour.comp continuous_snd)).continuousAt.eventually
        (hN x hx).eventually_analyticAt
  have hreal₀ := mem_of_mem_nhdsWithin hz₀ hreal
  have hDnear := eventually_analyticAt_and_pos_on_box hc hD fun j hj x hx hzero ↦
    hpos j hj x hx (Complex.ext hzero (by simpa using hreal₀ j hj x hx))
  -- Take a compact neighbourhood in the parameter slice before choosing the displacement.
  have hnear := hreal.and ((hNnear.and hDnear).filter_mono nhdsWithin_le_nhds)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnear
  let P := ball z₀ r ∩ S
  let Q := closedBall z₀ (r / 2) ∩ S
  let : ProperSpace V := FiniteDimensional.proper ℂ V
  have hQ : IsCompact Q := (isCompact_closedBall _ _).inter_right hS
  have hQP : Q ⊆ P := fun _ hz ↦
    ⟨closedBall_subset_ball (by linarith [hr]) hz.1, hz.2⟩
  have hQnear : Q ∈ 𝓝[S] z₀ :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ (by positivity)))
      self_mem_nhdsWithin
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  let p : Q × K → V × (Fin n → ℂ) := fun q ↦ (q.1, realContour q.2)
  let w : Q × K → V × (Fin n → ℂ) := fun q ↦ (0, realContour (v q.2))
  have hp : Continuous p := (continuous_subtypeVal.comp continuous_fst).prodMk
    (continuous_realContour.comp (continuous_subtypeVal.comp continuous_snd))
  have hw : Continuous w := continuous_const.prodMk
    (continuous_realContour.comp (hc.domRestrict.comp continuous_snd))
  have hNdis := eventually_analyticAt_displaced hp hw
    (fun q ↦ (hball (hQP q.1.prop)).2.1 q.2 q.2.prop)
  have hDdis : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ j, m j ≠ 0 → ∀ q : Q × K,
      AnalyticAt ℂ (D j) (p q + s • (I • w q)) ∧
        -I * D j (p q + s • (I • w q)) ∈ slitPlane := by
    refine eventually_all.mpr fun j ↦ ?_
    by_cases hj : m j = 0
    · simp [hj]
    · simpa only [hj, ne_eq, not_false_eq_true, forall_const] using
        (eventually_analyticAt_displaced_and_neg_I_mul_mem_slitPlane hp hw
          (fun q ↦ (hball (hQP q.1.prop)).1 j hj q.2 q.2.prop)
          (fun q ↦ ((hball (hQP q.1.prop)).2.2 j hj q.2 q.2.prop).1)
          (fun q h ↦ ((hball (hQP q.1.prop)).2.2 j hj q.2 q.2.prop).2
            (congrArg Complex.re h)))
  obtain ⟨δ, hδ, hδsweep⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hDdis.and (hNdis.filter_mono nhdsWithin_le_nhds))
  -- The displaced integral has a continuous Jacobian weight on the box.
  let J (s : ℝ) (x : Fin n → ℝ) : ℂ :=
    (Matrix.of fun j ↦ fderiv ℝ (displacement v s) x (Pi.single j 1)).det
  have hγ (s : ℝ) (x : Fin n → ℝ) (hx : x ∈ K) : ContDiffAt ℝ 1 (displacement v s) x := by
    refine contDiffAt_pi.mpr fun i ↦ ?_
    have hcast : ContDiff ℝ 1 (fun r : ℝ ↦ (r : ℂ)) := Complex.ofRealCLM.contDiff
    exact (hcast.contDiffAt.comp x (by fun_prop)).add (contDiffAt_const.mul
      (contDiffAt_const.mul (hcast.contDiffAt.comp x (contDiffAt_pi.mp (hv x hx) i))))
  have hJ (s : ℝ) : ContinuousOn (J s) K := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_matrix fun i j ↦ continuous_iff_continuousAt.mpr fun (x : K) ↦
      ?_).matrix_det
    exact (continuous_apply j).continuousAt.comp
      ((((hγ s x x.prop).continuousAt_fderiv (by simp)).comp
        continuous_subtypeVal.continuousAt).clm_apply continuousAt_const)
  let μ : Measure K := volume.comap Subtype.val
  have hbase : Continuous (fun x : K ↦ realContour (n := n) (x : Fin n → ℝ)) :=
    (continuous_realContour (n := n)).comp continuous_subtypeVal
  have hfield : Continuous (fun x : K ↦ realContour (v x)) :=
    (continuous_realContour (n := n)).comp hc.domRestrict
  have hhol := eventually_analyticAt_displaced_integral
    (μ := μ) (a := m) (weight := fun s x ↦ J s x) (denom := D) (N := N)
    (γ := fun x : K ↦ realContour x) (v := fun x : K ↦ realContour (v x))
    hbase hfield
    (fun x ↦ hN x x.prop) (fun j x ↦ hD j j.prop x x.prop)
    (fun j x ↦ hreal₀ j j.prop x x.prop) (fun j x ↦ hpos j j.prop x x.prop)
    (Eventually.of_forall fun s ↦ (hJ s).domRestrict.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc 0 δ := Ioc_mem_nhdsGT hδ
  obtain ⟨t, ht, hhol⟩ := (hsmall.and hhol).exists
  let F (z : V) := ∫ x in K, J t x *
    (N (z, displacement v t x) / ∏ j, D j (z, displacement v t x) ^ m j)
  refine ⟨F, ?_, ?_⟩
  · have heq : F = fun z ↦ ∫ x : K, J t x *
        (N (z, realContour x + t • (I • realContour (v x))) /
          ∏ j, (D j (z, realContour x + t • (I • realContour (v x))) + (0 : ℝ) * I) ^ m j)
          ∂μ := by
      funext z
      simpa only [F, displacement_eq, ofReal_zero, zero_mul, add_zero] using
        (integral_subtype_comap (μ := volume) (s := Icc a b) measurableSet_Icc
          (fun x : Fin n → ℝ ↦ J t x *
            (N (z, displacement v t x) / ∏ j, D j (z, displacement v t x) ^ m j))).symm
    rw [heq]
    exact hhol 0 le_rfl
  -- Identify the real-parameter limit using the same fixed displacement.
  filter_upwards [hQnear] with z hz
  have hpair (s : ℝ) (x : Fin n → ℝ) (hx : x ∈ K) :
      p (⟨z, hz⟩, ⟨x, hx⟩) + s • (I • w (⟨z, hz⟩, ⟨x, hx⟩)) =
        (z, displacement v s x) := by
    rw [displacement_eq]
    simp [p, w]
  have hdata (s : ℝ) (hs : s ∈ Ioc 0 δ) (x : Fin n → ℝ) (hx : x ∈ K) :
      AnalyticAt ℂ N (z, displacement v s x) ∧ ∀ j, m j ≠ 0 →
        AnalyticAt ℂ (D j) (z, displacement v s x) ∧
        -I * D j (z, displacement v s x) ∈ slitPlane := by
    rw [← hpair s x hx]
    exact ⟨(hδsweep hs).2 (⟨z, hz⟩, ⟨x, hx⟩),
      fun j hj ↦ (hδsweep hs).1 j hj (⟨z, hz⟩, ⟨x, hx⟩)⟩
  have hnonzero (s : ℝ) (hs : s ∈ Ioc 0 δ) (ε : ℝ) (hε : 0 ≤ ε)
      (j : ι) (hj : m j ≠ 0) (x : Fin n → ℝ) (hx : x ∈ K) :
      D j (z, displacement v s x) + (ε : ℂ) * I ≠ 0 := by
    have h := neg_I_mul_mem_slitPlane_iff.mp ((hdata s hs x hx).2 j hj).2
    intro he
    rcases h with him | hre
    · have he' := congrArg Complex.im he
      simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero,
        add_zero, zero_im] at he'
      linarith
    · apply hre
      simpa using congrArg Complex.re he
  refine (tendsto_integral_displaced_density (m := m) (hJ t)
    (fun x hx ↦ (hγ t x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hdata t ht x hx).1) (fun j hj x hx ↦ ((hdata t ht x hx).2 j hj).1)
    (hnonzero t ht)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  symm
  let f (u : Fin n → ℂ) := N (z, u) / ∏ j, (D j (z, u) + (ε : ℂ) * I) ^ m j
  have hf (s : ℝ) (hs : s ∈ Icc 0 t) (x : Fin n → ℝ) (hx : x ∈ K) :
      AnalyticAt ℂ f (displacement v s x) := by
    have han : AnalyticAt ℂ (fun q ↦ N q / ∏ j, (D j q + (ε : ℂ) * I) ^ m j)
        (z, displacement v s x) := by
      rcases hs.1.eq_or_lt with rfl | hspos
      · rw [displacement_eq, zero_smul, add_zero]
        refine analyticAt_regulated_density ((hball (hQP hz)).2.1 x hx)
          (fun j hj ↦ ((hball (hQP hz)).2.2 j hj x hx).1) ?_
        intro j hj he
        have him := congrArg Complex.im he
        simp [(hball (hQP hz)).1 j hj x hx, hε.ne'] at him
      · have hs' : s ∈ Ioc 0 δ := ⟨hspos, hs.2.trans ht.2⟩
        exact analyticAt_regulated_density (hdata s hs' x hx).1
          (fun j hj ↦ ((hdata s hs' x hx).2 j hj).1)
          (fun j hj ↦ hnonzero s hs' ε hε.le j hj x hx)
    exact han.comp ((analyticAt_const (v := z)).prod analyticAt_id)
  calc
    _ = ∫ x in K, f (displacement v t x) * J t x :=
      integral_eq_integral_mul_det_fderiv_imaginary_displacement (f := f) ht.1.le hv htangent hf
    _ = _ := setIntegral_congr_fun measurableSet_Icc fun x _ ↦ mul_comm _ _

end EpsilonEridani.ContourDeformation
