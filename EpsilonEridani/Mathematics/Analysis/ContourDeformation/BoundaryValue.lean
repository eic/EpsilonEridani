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

The theorem `exists_analyticAt_eventually_tendsto_box_integral` gives a holomorphic
extension of the right-hand regulator limit when the positive-regulator densities are
holomorphic along a face-tangent deformation and converge continuously on the displaced
box to a density jointly holomorphic in the external parameter and contour coordinate.
Holomorphy of the displaced integral uses `TauCeti.analyticAt_integral_smul`.

The rational corollary `exists_analyticAt_eventually_tendsto_box_integral_of_tangent`
applies when the active denominators are real on the original box for parameters in
a slice `S` near `z₀`, and the displacement direction is positive at their zeros
at `z₀`. For `z ∈ S` near `z₀`, the limit as `ε → 0⁺` agrees with a function
holomorphic at `z₀`. This gives analyticity of regulated Feynman-type integrals
away from pinches admitting such a deformation.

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

private theorem displacement_def (v : (Fin n → ℝ) → Fin n → ℝ) (t : ℝ) :
    displacement v t = fun x i ↦ (x i : ℂ) + (t : ℂ) * (I * (v x i : ℂ)) := rfl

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

private theorem contDiffAt_displacement {t : ℝ} {x : Fin n → ℝ}
    (hv : ContDiffAt ℝ 1 v x) : ContDiffAt ℝ 1 (displacement v t) x :=
  contDiffAt_imaginaryDisplacement (p := id) (τ := fun _ ↦ t)
    contDiffAt_id contDiffAt_const hv

private def displacementJacobian (v : (Fin n → ℝ) → Fin n → ℝ) (t : ℝ)
    (x : Fin n → ℝ) : ℂ :=
  (Matrix.of fun j ↦ fderiv ℝ (displacement v t) x (Pi.single j 1)).det

private theorem continuousOn_displacementJacobian {t : ℝ}
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x) :
    ContinuousOn (displacementJacobian v t) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_matrix fun i j ↦ continuous_iff_continuousAt.mpr
    fun (x : Icc a b) ↦ ?_).matrix_det
  exact (continuous_apply j).continuousAt.comp
    ((((contDiffAt_displacement (t := t) (hv x x.prop)).continuousAt_fderiv (by simp)).comp
      continuous_subtypeVal.continuousAt).clm_apply continuousAt_const)

/-- Let a face-tangent imaginary displacement deform a real box to a fixed contour.
If the positive-regulator densities are holomorphic along the sweep and jointly continuous
with the zero-regulator density on the displaced box, their integrals have a boundary value.
The limit as the regulator tends to zero from above agrees, for parameters in `S` near `z₀`,
with the displaced zero-regulator integral, which is holomorphic at `z₀`. -/
theorem exists_analyticAt_eventually_tendsto_box_integral [FiniteDimensional ℂ V]
    {S : Set V} {t : ℝ} {f : ℝ → V × (Fin n → ℂ) → ℂ}
    (ht : 0 ≤ t) (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x)
    (htangent : ∀ x ∈ Icc a b, ∀ j, x j = a j ∨ x j = b j → v x j = 0)
    (hzero : ∀ x ∈ Icc a b, AnalyticAt ℂ (f 0)
      (z₀, fun i ↦ (x i : ℂ) + (t : ℂ) * (I * (v x i : ℂ))))
    (hsweep : ∀ᶠ z in 𝓝[S] z₀, ∀ ε > 0, ∀ s ∈ Icc 0 t, ∀ x ∈ Icc a b,
      AnalyticAt ℂ (fun u ↦ f ε (z, u))
        (fun i ↦ (x i : ℂ) + (s : ℂ) * (I * (v x i : ℂ))))
    (hcont : ∀ᶠ z in 𝓝[S] z₀, ContinuousOn
      (fun p : ℝ × (Fin n → ℝ) ↦ f p.1
        (z, fun i ↦ (p.2 i : ℂ) + (t : ℂ) * (I * (v p.2 i : ℂ))))
      (Ici 0 ×ˢ Icc a b)) :
    ∃ F : V → ℂ, AnalyticAt ℂ F z₀ ∧ ∀ᶠ z in 𝓝[S] z₀,
      Tendsto (fun ε : ℝ ↦ ∫ x in Icc a b, f ε (z, fun i ↦ (x i : ℂ)))
        (𝓝[>] 0) (𝓝 (F z)) := by
  let K := Icc a b
  let μ : Measure K := volume.comap Subtype.val
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let φ : K → Fin n → ℂ := fun x ↦ displacement v t x
  have hφ : Continuous φ := ContinuousOn.domRestrict fun x hx ↦
    (contDiffAt_displacement (t := t) (hv x hx)).continuousAt.continuousWithinAt
  have hJ := continuousOn_displacementJacobian (t := t) hv
  let g (z : V) (ε : ℝ) :=
    ∫ x : K, displacementJacobian v t x * f ε (z, φ x) ∂μ
  refine ⟨fun z ↦ g z 0, ?_, ?_⟩
  · have ha := TauCeti.analyticAt_integral_smul (μ := μ) (φ := φ) (g := fun x ↦
      displacementJacobian v t x) (f := f 0) (p := z₀)
      (isCompact_range hφ) hφ (fun x ↦ mem_range_self x)
      (fun y ⟨x, hxy⟩ ↦ hxy ▸ hzero x x.prop)
      (hJ.domRestrict.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    simpa only [smul_eq_mul] using ha
  filter_upwards [hsweep, hcont] with z hzs hzc
  let zero : Ici (0 : ℝ) := ⟨0, le_rfl⟩
  let : LocallyCompactSpace (Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  have hg : Continuous (fun ε : Ici (0 : ℝ) ↦ g z ε) := by
    have hjoint : Continuous (fun p : Ici (0 : ℝ) × K ↦
        displacementJacobian v t p.2 * f p.1 (z, φ p.2)) :=
      (hJ.domRestrict.comp continuous_snd).mul
        (hzc.comp_continuous
          ((continuous_subtypeVal.comp continuous_fst).prodMk
            (continuous_subtypeVal.comp continuous_snd))
          (fun p ↦ ⟨p.1.prop, p.2.prop⟩))
    simpa only [g, Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := μ) hjoint isCompact_univ)
  have hlim := tendsto_map' (f := g z) (g := Subtype.val) (hg.continuousAt (x := zero)).tendsto
  rw [map_nhds_subtypeVal] at hlim
  refine (hlim.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have heq := integral_subtype_comap (μ := volume) (s := Icc a b) measurableSet_Icc
    (fun x ↦ displacementJacobian v t x * f ε (z, displacement v t x))
  dsimp only [g, μ, φ]
  rw [heq]
  calc
    _ = ∫ x in K, f ε (z, displacement v t x) * displacementJacobian v t x :=
      setIntegral_congr_fun measurableSet_Icc fun x _ ↦ mul_comm _ _
    _ = _ := by
      simp only [displacementJacobian, displacement_def]
      exact (integral_eq_integral_mul_det_fderiv_imaginary_displacement
        (f := fun u ↦ f ε (z, u)) ht hv htangent (hzs ε hε)).symm

omit [Fintype ι] in
/-- A compact neighbourhood within the slice on which the original contour data hold.
Taking the closure of a smaller slice allows the base point to lie on its boundary. -/
private theorem exists_compact_slice [FiniteDimensional ℂ V] {S : Set V}
    (hz₀ : z₀ ∈ closure S)
    (hN : ∀ᶠ z in 𝓝 z₀, ∀ x ∈ Icc a b, AnalyticAt ℂ N (z, realContour x))
    (hD : ∀ᶠ z in 𝓝 z₀, ∀ j, m j ≠ 0 → ∀ x ∈ Icc a b,
      AnalyticAt ℂ (D j) (z, realContour x) ∧ ((D j (z, realContour x)).re = 0 →
        0 < (fderiv ℂ (D j) (z, realContour x) (0, realContour (v x))).re))
    (hreal : ∀ᶠ z in 𝓝[S] z₀, ∀ j, m j ≠ 0 → ∀ x ∈ Icc a b,
      (D j (z, realContour x)).im = 0) :
    ∃ Q : Set V, IsCompact Q ∧ z₀ ∈ Q ∧ Q ∈ 𝓝[S] z₀ ∧ ∀ z ∈ Q,
      (∀ x ∈ Icc a b, AnalyticAt ℂ N (z, realContour x)) ∧
      ∀ j, m j ≠ 0 → ∀ x ∈ Icc a b, AnalyticAt ℂ (D j) (z, realContour x) ∧
        (D j (z, realContour x)).im = 0 ∧ (D j (z, realContour x) = 0 →
          0 < (fderiv ℂ (D j) (z, realContour x) (0, realContour (v x))).re) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hN.and (hD.and (eventually_nhdsWithin_iff.mp hreal)))
  let P := ball z₀ (r / 2) ∩ S
  let Q := closure P
  have hP : P ∈ 𝓝[S] z₀ :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity))) self_mem_nhdsWithin
  have hQball : Q ⊆ closedBall z₀ (r / 2) :=
    closure_minimal (fun _ hz ↦ ball_subset_closedBall hz.1) isClosed_closedBall
  let : ProperSpace V := FiniteDimensional.proper ℂ V
  have := mem_closure_iff_nhdsWithin_neBot.mp hz₀
  have hzP : z₀ ∈ Q :=
    mem_closure_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) hP
  refine ⟨Q, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hQball,
    hzP, mem_of_superset hP subset_closure, ?_⟩
  have hQr : Q ⊆ ball z₀ r := hQball.trans (closedBall_subset_ball (by linarith))
  intro z hz
  obtain ⟨hNz, hDz, _⟩ := hball (hQr hz)
  refine ⟨hNz, fun j hj x hx ↦ ⟨(hDz j hj x hx).1, ?_,
    fun h ↦ (hDz j hj x hx).2 (congrArg Complex.re h)⟩⟩
  have him : ContinuousAt (fun w ↦ (D j (w, realContour x)).im) z :=
    continuous_im.continuousAt.comp
      ((hDz j hj x hx).1.continuousAt.comp_of_eq
        (continuous_id.prodMk continuous_const).continuousAt rfl)
  exact him.continuousWithinAt.eq_const_of_mem_closure hz fun w hw ↦
    (hball (hQr (subset_closure hw))).2.2 hw.2 j hj x hx

omit [Fintype ι] in
/-- A single positive displacement scale works for the entire compact parameter slice
and box, with analyticity and slit-plane avoidance at every intermediate positive time. -/
private theorem exists_pos_displaced_slice [Finite ι] {Q : Set V} (hQ : IsCompact Q)
    (hv : ContinuousOn v (Icc a b))
    (hN : ∀ z ∈ Q, ∀ x ∈ Icc a b, AnalyticAt ℂ N (z, realContour x))
    (hD : ∀ z ∈ Q, ∀ j, m j ≠ 0 → ∀ x ∈ Icc a b,
      AnalyticAt ℂ (D j) (z, realContour x) ∧ (D j (z, realContour x)).im = 0 ∧
        (D j (z, realContour x) = 0 →
          0 < (fderiv ℂ (D j) (z, realContour x) (0, realContour (v x))).re)) :
    ∃ δ > 0, ∀ s ∈ Ioc 0 δ, ∀ z ∈ Q, ∀ x ∈ Icc a b,
      AnalyticAt ℂ N (z, displacement v s x) ∧ ∀ j, m j ≠ 0 →
        AnalyticAt ℂ (D j) (z, displacement v s x) ∧
          -I * D j (z, displacement v s x) ∈ slitPlane := by
  let K := Icc a b
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  let p : Q × K → V × (Fin n → ℂ) := fun q ↦ (q.1, realContour q.2)
  let w : Q × K → V × (Fin n → ℂ) := fun q ↦ (0, realContour (v q.2))
  have hp : Continuous p := (continuous_subtypeVal.comp continuous_fst).prodMk
    (continuous_realContour.comp (continuous_subtypeVal.comp continuous_snd))
  have hw : Continuous w := continuous_const.prodMk
    (continuous_realContour.comp (hv.domRestrict.comp continuous_snd))
  have hdata (q : Q × K) (j : ι) (hj : m j ≠ 0) := hD q.1 q.1.prop j hj q.2 q.2.prop
  have hNdis := eventually_analyticAt_displaced hp hw (fun q ↦ hN q.1 q.1.prop q.2 q.2.prop)
  have hDdis : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ j, m j ≠ 0 → ∀ q : Q × K,
      AnalyticAt ℂ (D j) (p q + s • (I • w q)) ∧
        -I * D j (p q + s • (I • w q)) ∈ slitPlane := by
    refine eventually_all.mpr fun j ↦ ?_
    by_cases hj : m j = 0
    · simp [hj]
    · simpa only [hj, ne_eq, not_false_eq_true, forall_const] using
        (eventually_analyticAt_displaced_and_neg_I_mul_mem_slitPlane hp hw
          (fun q ↦ (hdata q j hj).2.1) (fun q ↦ (hdata q j hj).1)
          (fun q ↦ (hdata q j hj).2.2))
  obtain ⟨δ, hδ, hδsweep⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((hNdis.filter_mono nhdsWithin_le_nhds).and hDdis)
  refine ⟨δ, hδ, fun s hs z hz x hx ↦ ?_⟩
  let q : Q × K := (⟨z, hz⟩, ⟨x, hx⟩)
  have heq : p q + s • (I • w q) = (z, displacement v s x) := by
    simp [q, p, w, displacement_eq]
  rw [← heq]
  exact ⟨(hδsweep hs).1 q, fun j hj ↦ (hδsweep hs).2 j hj q⟩

/-- The regulator and contour coordinates can vary jointly as complex variables wherever
the shifted active denominators are nonzero. -/
private theorem analyticAt_density_in_regulator {z : V} {u : Fin n → ℂ} {ε : ℂ}
    (hN : AnalyticAt ℂ N (z, u)) (hD : ∀ j, m j ≠ 0 → AnalyticAt ℂ (D j) (z, u))
    (hne : ∀ j, m j ≠ 0 → D j (z, u) + ε * I ≠ 0) :
    AnalyticAt ℂ (fun p : ℂ × (Fin n → ℂ) ↦ N (z, p.2) /
      ∏ j, (D j (z, p.2) + p.1 * I) ^ m j) (ε, u) := by
  have hp : AnalyticAt ℂ (fun p : ℂ × (Fin n → ℂ) ↦ (z, p.2)) (ε, u) :=
    analyticAt_const.prod analyticAt_snd
  exact analyticAt_div_prod_pow
    (D := fun j p ↦ D j (z, p.2) + p.1 * I) (hN.comp_of_eq hp rfl)
    (fun j hj ↦ ((hD j hj).comp_of_eq hp rfl).add (analyticAt_fst.mul analyticAt_const))
    hne

/-- Suppose a `C¹` field tangent to all faces of a real box gives a strictly positive
real part of the directional derivative at each active denominator zero at `z₀`.
If the active denominators are real on the box for parameters in `S` near `z₀`,
there is a function `F` analytic at `z₀` such that, for all `z ∈ S` sufficiently near
`z₀`, the regulated box integrals tend to `F z` as `ε → 0⁺`. Only denominators with
positive exponents enter the hypotheses. -/
theorem exists_analyticAt_eventually_tendsto_box_integral_of_tangent [FiniteDimensional ℂ V]
    {S : Set V}
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x)
    (htangent : ∀ x ∈ Icc a b, ∀ j, x j = a j ∨ x j = b j → v x j = 0)
    (hN : ∀ x ∈ Icc a b, AnalyticAt ℂ N (z₀, fun i ↦ (x i : ℂ)))
    (hD : ∀ j, m j ≠ 0 → ∀ x ∈ Icc a b,
      AnalyticAt ℂ (D j) (z₀, fun i ↦ (x i : ℂ)))
    (hreal : ∀ᶠ z in 𝓝[S] z₀, ∀ j, m j ≠ 0 → ∀ x ∈ Icc a b,
      (D j (z, fun i ↦ (x i : ℂ))).im = 0)
    (hpos : ∀ j, m j ≠ 0 → ∀ x ∈ Icc a b, D j (z₀, fun i ↦ (x i : ℂ)) = 0 →
      0 < (fderiv ℂ (D j) (z₀, fun i ↦ (x i : ℂ)) (0, fun i ↦ (v x i : ℂ))).re) :
    ∃ F : V → ℂ, AnalyticAt ℂ F z₀ ∧ ∀ᶠ z in 𝓝[S] z₀,
      Tendsto (fun ε : ℝ ↦ ∫ x in Icc a b, N (z, fun i ↦ (x i : ℂ)) /
        ∏ j, (D j (z, fun i ↦ (x i : ℂ)) + (ε : ℂ) * I) ^ m j)
        (𝓝[>] 0) (𝓝 (F z)) := by
  by_cases hz₀ : z₀ ∈ closure S
  swap
  · refine ⟨fun _ ↦ 0, analyticAt_const, ?_⟩
    simp [notMem_closure_iff_nhdsWithin_eq_bot.mp hz₀]
  have := mem_closure_iff_nhdsWithin_neBot.mp hz₀
  have hreal₀ (j : ι) (hj : m j ≠ 0) (x : Fin n → ℝ) (hx : x ∈ Icc a b) :
      (D j (z₀, realContour x)).im = 0 := by
    have hc : ContinuousAt (fun z ↦ (D j (z, realContour x)).im) z₀ :=
      continuous_im.continuousAt.comp
        ((hD j hj x hx).continuousAt.comp_of_eq
          (continuous_id.prodMk continuous_const).continuousAt rfl)
    exact tendsto_nhds_unique_of_eventuallyEq hc.continuousWithinAt tendsto_const_nhds
      (hreal.mono fun z hz ↦ hz j hj x hx)
  have hc : ContinuousOn v (Icc a b) := fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt
  have hNnear : ∀ᶠ z in 𝓝 z₀, ∀ x ∈ Icc a b, AnalyticAt ℂ N (z, realContour x) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x hx ↦
      (continuous_fst.prodMk (continuous_realContour.comp continuous_snd)).continuousAt.eventually
        (hN x hx).eventually_analyticAt
  have hDnear := eventually_analyticAt_and_pos_on_box hc hD fun j hj x hx hzero ↦
    hpos j hj x hx (Complex.ext hzero (by simpa using hreal₀ j hj x hx))
  obtain ⟨Q, hQ, hz₀Q, hQnear, hdata⟩ := exists_compact_slice hz₀ hNnear hDnear hreal
  obtain ⟨t, ht, hdis⟩ := exists_pos_displaced_slice hQ hc
    (fun z hz ↦ (hdata z hz).1) (fun z hz ↦ (hdata z hz).2)
  let f (ε : ℝ) (p : V × (Fin n → ℂ)) :=
    N p / ∏ j, (D j p + (ε : ℂ) * I) ^ m j
  have hshift (s : ℝ) (hs : s ∈ Ioc 0 t) (z : V) (hz : z ∈ Q) (x : Fin n → ℝ)
      (hx : x ∈ Icc a b) (ε : ℝ) (hε : 0 ≤ ε) (j : ι) (hj : m j ≠ 0) :
      D j (z, displacement v s x) + (ε : ℂ) * I ≠ 0 :=
    add_ofReal_mul_I_ne_zero_of_neg_I_mul_mem_slitPlane ((hdis s hs z hz x hx).2 j hj).2 hε
  have ht' : t ∈ Ioc 0 t := ⟨ht, le_rfl⟩
  refine exists_analyticAt_eventually_tendsto_box_integral (f := f) ht.le hv htangent ?_ ?_ ?_
  · intro x hx
    have ha := analyticAt_div_prod_pow (a := m) (hdis t ht' z₀ hz₀Q x hx).1
      (fun j hj ↦ ((hdis t ht' z₀ hz₀Q x hx).2 j hj).1)
      (fun j hj ↦ by simpa using hshift t ht' z₀ hz₀Q x hx 0 le_rfl j hj)
    rw [displacement_def] at ha
    simpa only [f, ofReal_zero, zero_mul, add_zero] using ha
  · filter_upwards [hQnear] with z hz
    intro ε hε s hs x hx
    have ha : AnalyticAt ℂ (f ε) (z, displacement v s x) := by
      rcases hs.1.eq_or_lt with rfl | hspos
      · rw [displacement_eq, zero_smul, add_zero]
        refine analyticAt_div_prod_pow (D := fun j p ↦ D j p + (ε : ℂ) * I)
          ((hdata z hz).1 x hx) (fun j hj ↦ ((hdata z hz).2 j hj x hx).1.add analyticAt_const) ?_
        intro j hj he
        have him := congrArg Complex.im he
        simp [((hdata z hz).2 j hj x hx).2.1, hε.ne'] at him
      · have hd := hdis s ⟨hspos, hs.2⟩ z hz x hx
        exact analyticAt_div_prod_pow (D := fun j p ↦ D j p + (ε : ℂ) * I) hd.1
          (fun j hj ↦ (hd.2 j hj).1.add analyticAt_const)
          (fun j hj ↦ hshift s ⟨hspos, hs.2⟩ z hz x hx ε hε.le j hj)
    exact ha.comp_of_eq ((analyticAt_const (v := z)).prod analyticAt_id) rfl
  · filter_upwards [hQnear] with z hz
    intro p hp
    have ha := analyticAt_density_in_regulator (hdis t ht' z hz p.2 hp.2).1
      (fun j hj ↦ ((hdis t ht' z hz p.2 hp.2).2 j hj).1)
      (hshift t ht' z hz p.2 hp.2 p.1 hp.1)
    exact (ha.continuousAt.comp_of_eq
      ((continuous_ofReal.comp continuous_fst).continuousAt.prodMk
        ((contDiffAt_displacement (t := t) (hv p.2 hp.2)).continuousAt.comp
          continuous_snd.continuousAt)) rfl).continuousWithinAt

end EpsilonEridani.ContourDeformation
