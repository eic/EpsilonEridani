/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
public import EpsilonEridani.Mathematics.Analysis.Complex.SlitPlaneExtensions
import EpsilonEridani.Mathematics.Analysis.Analytic.Constructions
import EpsilonEridani.Mathematics.Analysis.Complex.RealDerivExtensions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Topology.Compactness.Compact

/-!
# Avoiding poles by an imaginary contour displacement

For a compact parametrized real contour, a denominator which is real on the contour and whose
complex derivative in direction `v` has strictly positive real part at its zeros can be
displaced away from the closed negative imaginary axis by moving the contour a small distance
in the direction `I • v`. The imaginary part of the denominator increases along this
displacement near its zeros.
Compactness gives one displacement scale for the entire contour and for finitely many
denominators. The displaced denominators stay nonzero upon addition of any nonnegative
imaginary regulator, with a uniform positive lower bound proportional to one plus the regulator.

At each fixed sufficiently small positive displacement, this property persists for external
complex parameters in a neighbourhood of the original parameter value. Integrating a
holomorphic numerator over powers of the displaced denominators against an integrable
contour weight is then holomorphic in those parameters. These results supply the pole avoidance
and analyticity parts of the contour deformation argument for Feynman integrals.
The uniform slit-plane lower bound uses
`TauCeti.exists_pos_forall_mem_mul_one_add_le_norm_add_of_isCompact`, and holomorphy of the
parametric integral uses `TauCeti.analyticAt_integral_smul`.

On a compact relative neighbourhood in the real parameter slice, a single scale gives
analyticity and slit-plane avoidance uniformly at every smaller positive displacement.

Reference: R. J. Eden, P. V. Landshoff, D. I. Olive and J. C. Polkinghorne,
*The Analytic S-Matrix*, Cambridge University Press (1966), §2.1.
-/

public section

noncomputable section

open Complex Filter Metric Set Topology MeasureTheory

namespace EpsilonEridani
namespace ContourDeformation

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {γ v : X → E} {D : E → ℂ}

/-- Joint continuity and compactness make membership in an open set uniform in the contour
parameter for all external parameters near `p₀`. -/
private theorem eventually_forall_mem_of_continuousAt {P Y : Type*}
    [TopologicalSpace P] [TopologicalSpace Y] [CompactSpace X]
    {F : P → X → Y} {p₀ : P} {O : Set Y} (hO : IsOpen O)
    (hF : ∀ x, ContinuousAt (Function.uncurry F) (p₀, x)) (hmem : ∀ x, F p₀ x ∈ O) :
    ∀ᶠ p in 𝓝 p₀, ∀ x, F p x ∈ O := by
  simpa using isCompact_univ.eventually_forall_mem_of_continuousWithinAt
    (s := univ) (F := F) (p₀ := p₀) subset_rfl hO
    (fun x _ => (hF x).continuousWithinAt) (fun x _ => hmem x)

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
      exact ⟨hasDerivAt_im_comp_add_smul_I (γ y) (v y) s (hlocal hsδ hy).1.differentiableAt,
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
  have hφ : Continuous (fun p : ℝ × X => γ p.2 + p.1 • (I • v p.2)) := by fun_prop
  exact eventually_forall_mem_of_continuousAt (F := fun t x => γ x + t • (I • v x))
    (isOpen_analyticAt (𝕜 := ℂ) (f := D)) (fun _ => hφ.continuousAt)
    (fun x => by simpa using hD x)

/-- At sufficiently small positive displacement, a denominator is analytic along the displaced
compact contour and avoids the closed negative imaginary axis (equivalently, multiplication by
`-I` places it in the slit plane). The denominator must be analytic and real on the original
contour, and its complex derivative in direction `v` must have strictly positive real part
at its zeros.

The compact type `X` can in particular be a compact subset of a real vector space, with
`γ` its inclusion into the complexified space. -/
theorem eventually_analyticAt_displaced_and_neg_I_mul_mem_slitPlane [CompactSpace X]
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
  exact neg_I_mul_mem_slitPlane_iff.mpr (ht x (mem_univ x) htpos).symm

section CompactSlice

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompactSpace X]
  {z₀ : V} {N : V × E → ℂ} {D : ι → V × E → ℂ} {m : ι → ℕ}

/-- Imaginary displacement in the contour coordinate leaves the external parameter fixed. -/
private theorem prod_add_smul_I_zero (z : V) (w u : E) (t : ℝ) :
    (z, w) + t • (I • ((0 : V), u)) = (z, w + t • (I • u)) := by
  rw [Prod.smul_zero_mk, Prod.smul_zero_mk, Prod.mk_add_mk, add_zero]

/-- If the active denominators are analytic along the contour at `z₀` and their directional
derivatives have positive real part wherever their real parts vanish there, both properties
persist along the contour for nearby parameters. -/
theorem eventually_analyticAt_and_fderiv_re_pos_of_re_eq_zero_on_contour [Finite ι]
    (hγ : Continuous γ) (hv : Continuous v)
    (hD : ∀ j, m j ≠ 0 → ∀ x, AnalyticAt ℂ (D j) (z₀, γ x))
    (hpos : ∀ j, m j ≠ 0 → ∀ x, (D j (z₀, γ x)).re = 0 →
      0 < (fderiv ℂ (D j) (z₀, γ x) (0, v x)).re) :
    ∀ᶠ z in 𝓝 z₀, ∀ j, m j ≠ 0 → ∀ x,
      AnalyticAt ℂ (D j) (z, γ x) ∧ ((D j (z, γ x)).re = 0 →
        0 < (fderiv ℂ (D j) (z, γ x) (0, v x)).re) := by
  let p : V × X → V × E := fun q ↦ (q.1, γ q.2)
  let w : V × X → V × E := fun q ↦ (0, v q.2)
  have hp : Continuous p := continuous_fst.prodMk (hγ.comp continuous_snd)
  have hw : Continuous w := continuous_const.prodMk (hv.comp continuous_snd)
  refine eventually_all.mpr fun j ↦ ?_
  by_cases hj : m j = 0
  · simp [hj]
  refine (isCompact_univ.eventually_forall_of_forall_eventually (K := (univ : Set X))
    (P := fun z x ↦ AnalyticAt ℂ (D j) (p (z, x)) ∧ ((D j (p (z, x))).re = 0 →
      0 < (fderiv ℂ (D j) (p (z, x)) (w (z, x))).re)) ?_).mono ?_
  · intro x _
    have ha := hD j hj x
    have hc : ContinuousAt (fun q ↦ (D j (p q)).re) (z₀, x) :=
      continuous_re.continuousAt.comp (ha.continuousAt.comp_of_eq hp.continuousAt rfl)
    have hd : ContinuousAt (fun q ↦ (fderiv ℂ (D j) (p q) (w q)).re) (z₀, x) :=
      continuous_re.continuousAt.comp
        ((ha.fderiv.continuousAt.comp_of_eq hp.continuousAt rfl).clm_apply hw.continuousAt)
    have hpx : Tendsto p (𝓝 (z₀, x)) (𝓝 (z₀, γ x)) := hp.continuousAt
    have he := hpx.eventually ha.eventually_analyticAt
    by_cases hz : (D j (z₀, γ x)).re = 0
    · filter_upwards [he, hd.eventually (eventually_gt_nhds (hpos j hj x hz))]
        with q hqa hqp
      exact ⟨hqa, fun _ ↦ hqp⟩
    · filter_upwards [he, hc.eventually_ne hz] with q hqa hqn
      exact ⟨hqa, fun h ↦ (hqn h).elim⟩
  · intro z hz _ x
    exact hz x (mem_univ _)

/-- If an analytic function is eventually real along a parameter slice approaching `z₀`,
its value at `z₀` on that slice is real. -/
theorem im_eq_zero_of_eventually_im_eq_zero_on_slice {S : Set V} {g : V × E → ℂ} {w : E}
    (hz₀ : z₀ ∈ closure S) (hg : AnalyticAt ℂ g (z₀, w))
    (hreal : ∀ᶠ z in 𝓝[S] z₀, (g (z, w)).im = 0) : (g (z₀, w)).im = 0 := by
  have hneBot : NeBot (𝓝[S] z₀) := mem_closure_iff_nhdsWithin_neBot.mp hz₀
  exact tendsto_nhds_unique_of_eventuallyEq hg.along_fst.continuousAt.im.continuousWithinAt
    tendsto_const_nhds hreal

/-- Suppose `z₀` lies in the closure of `S` and the numerator and active denominators are
analytic along the contour at `z₀`. If the active denominators are real along the contour for
parameters in `S` near `z₀` and their directional derivatives have positive real part at their
zeros at `z₀`, then there is a compact set containing `z₀` that is a neighbourhood of `z₀`
within `S`. Analyticity, reality and positivity at zeros hold throughout this set. -/
theorem exists_isCompact_mem_nhdsWithin_forall_analyticAt_and_im_eq_zero
    [Finite ι] [ProperSpace V] {S : Set V}
    (hγ : Continuous γ) (hv : Continuous v)
    (hz₀ : z₀ ∈ closure S)
    (hN : ∀ x, AnalyticAt ℂ N (z₀, γ x))
    (hD : ∀ j, m j ≠ 0 → ∀ x, AnalyticAt ℂ (D j) (z₀, γ x))
    (hreal : ∀ᶠ z in 𝓝[S] z₀, ∀ j, m j ≠ 0 → ∀ x, (D j (z, γ x)).im = 0)
    (hpos : ∀ j, m j ≠ 0 → ∀ x, D j (z₀, γ x) = 0 →
      0 < (fderiv ℂ (D j) (z₀, γ x) (0, v x)).re) :
    ∃ Q : Set V, IsCompact Q ∧ z₀ ∈ Q ∧ Q ∈ 𝓝[S] z₀ ∧ ∀ z ∈ Q,
      (∀ x, AnalyticAt ℂ N (z, γ x)) ∧
      ∀ j, m j ≠ 0 → ∀ x, AnalyticAt ℂ (D j) (z, γ x) ∧
        (D j (z, γ x)).im = 0 ∧ (D j (z, γ x) = 0 →
          0 < (fderiv ℂ (D j) (z, γ x) (0, v x)).re) := by
  have hneBot : NeBot (𝓝[S] z₀) := mem_closure_iff_nhdsWithin_neBot.mp hz₀
  have hreal₀ (j : ι) (hj : m j ≠ 0) (x : X) : (D j (z₀, γ x)).im = 0 :=
    im_eq_zero_of_eventually_im_eq_zero_on_slice hz₀ (hD j hj x)
      (hreal.mono fun z hz ↦ hz j hj x)
  have hDnear := eventually_analyticAt_and_fderiv_re_pos_of_re_eq_zero_on_contour hγ hv hD
    fun j hj x hre ↦ hpos j hj x (Complex.ext hre (by simpa using hreal₀ j hj x))
  have hNnear := eventually_forall_mem_of_continuousAt (F := fun z x ↦ (z, γ x))
    (isOpen_analyticAt ℂ N) (fun _ ↦ (continuous_fst.prodMk (hγ.comp continuous_snd)).continuousAt)
    hN
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hNnear.and (hDnear.and (eventually_nhdsWithin_iff.mp hreal)))
  let P := ball z₀ (r / 2) ∩ S
  let Q := closure P
  have hP : P ∈ 𝓝[S] z₀ :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity))) self_mem_nhdsWithin
  have hQball : Q ⊆ closedBall z₀ (r / 2) :=
    closure_minimal (fun _ hz ↦ ball_subset_closedBall hz.1) isClosed_closedBall
  have hzP : z₀ ∈ Q :=
    mem_closure_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) hP
  refine ⟨Q, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hQball,
    hzP, mem_of_superset hP subset_closure, ?_⟩
  have hQr : Q ⊆ ball z₀ r := hQball.trans (closedBall_subset_ball (by linarith))
  intro z hz
  obtain ⟨hNz, hDz, _⟩ := hball (hQr hz)
  refine ⟨hNz, fun j hj x ↦ ⟨(hDz j hj x).1, ?_,
    fun h ↦ (hDz j hj x).2 (congrArg Complex.re h)⟩⟩
  have him := Complex.continuous_im.continuousAt.comp (hDz j hj x).1.along_fst.continuousAt
  exact him.continuousWithinAt.eq_const_of_mem_closure hz fun w hw ↦
    (hball (hQr (subset_closure hw))).2.2 hw.2 j hj x

/-- On a compact parameter set `Q`, suppose the numerator and active denominators are
analytic along the original contour, and the active denominators are real there with
directional derivatives in direction `v` of positive real part at their zeros. Then one
positive displacement scale gives analyticity and slit-plane avoidance for every parameter
in `Q`, every contour point and every positive time up to that scale. -/
theorem exists_pos_forall_analyticAt_displaced_and_neg_I_mul_mem_slitPlane
    [Finite ι] {Q : Set V} (hQ : IsCompact Q)
    (hγ : Continuous γ) (hv : Continuous v)
    (hN : ∀ z ∈ Q, ∀ x, AnalyticAt ℂ N (z, γ x))
    (hD : ∀ z ∈ Q, ∀ j, m j ≠ 0 → ∀ x,
      AnalyticAt ℂ (D j) (z, γ x) ∧ (D j (z, γ x)).im = 0 ∧
        (D j (z, γ x) = 0 →
          0 < (fderiv ℂ (D j) (z, γ x) (0, v x)).re)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioc 0 δ, ∀ z ∈ Q, ∀ x,
      AnalyticAt ℂ N (z, γ x + s • (I • v x)) ∧ ∀ j, m j ≠ 0 →
        AnalyticAt ℂ (D j) (z, γ x + s • (I • v x)) ∧
          -I * D j (z, γ x + s • (I • v x)) ∈ slitPlane := by
  let : CompactSpace Q := isCompact_iff_compactSpace.mp hQ
  let p : Q × X → V × E := fun q ↦ (q.1, γ q.2)
  let w : Q × X → V × E := fun q ↦ (0, v q.2)
  have hp : Continuous p := (continuous_subtypeVal.comp continuous_fst).prodMk
    (hγ.comp continuous_snd)
  have hw : Continuous w := continuous_const.prodMk (hv.comp continuous_snd)
  have hdata (q : Q × X) (j : ι) (hj : m j ≠ 0) := hD q.1 q.1.prop j hj q.2
  have hNdis := eventually_analyticAt_displaced hp hw (fun q ↦ hN q.1 q.1.prop q.2)
  have hDdis : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ j, m j ≠ 0 → ∀ q : Q × X,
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
  refine ⟨δ, hδ, fun s hs z hz x ↦ ?_⟩
  let q : Q × X := (⟨z, hz⟩, x)
  have heq : p q + s • (I • w q) = (z, γ x + s • (I • v x)) := by
    exact prod_add_smul_I_zero z (γ x) (v x) s
  rw [← heq]
  exact ⟨(hδsweep hs).1 q, fun j hj ↦ (hδsweep hs).2 j hj q⟩

end CompactSlice

section Parameters

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [Finite ι] [CompactSpace X]
  {z₀ : V} {denom : ι → V × E → ℂ}

omit [CompactSpace X] in
/-- An analytic denominator composed with a continuous contour is jointly continuous in the
external parameter and the contour parameter. -/
private theorem continuousAt_denominator {φ : X → E} {F : V × E → ℂ} {x : X}
    (hφ : Continuous φ) (hF : AnalyticAt ℂ F (z₀, φ x)) :
    ContinuousAt (fun p : V × X => F (p.1, φ p.2)) (z₀, x) :=
  hF.continuousAt.comp_of_eq (continuous_fst.prodMk (hφ.comp continuous_snd)).continuousAt rfl

/-- For a finite family of denominators jointly analytic in the external parameter and the
contour variable, one positive displacement scale works for the whole family. At each fixed
sufficiently small positive displacement the denominators are analytic and avoid the closed
negative imaginary axis, uniformly on the contour for external parameters near `z₀`. -/
theorem eventually_analyticAt_displaced_denominators_and_neg_I_mul_mem_slitPlane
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
    simpa only [prod_add_smul_I_zero] using
      eventually_analyticAt_displaced_and_neg_I_mul_mem_slitPlane
        (γ := fun x => (z₀, γ x)) (v := fun x => ((0 : V), v x))
        (continuous_const.prodMk hγ) (continuous_const.prodMk hv) (hreal j) (hD j) (hpos j)
  filter_upwards [eventually_all.2 hbase] with t ht
  refine eventually_all.2 fun j => ?_
  let φ : X → E := fun x => γ x + t • (I • v x)
  have hφ : Continuous φ := by fun_prop
  have ha : ∀ᶠ z in 𝓝 z₀, ∀ x, AnalyticAt ℂ (denom j) (z, φ x) :=
    eventually_forall_mem_of_continuousAt (F := fun z x => (z, φ x))
      (isOpen_analyticAt (𝕜 := ℂ) (f := denom j))
      (fun _ => (continuous_fst.prodMk (hφ.comp continuous_snd)).continuousAt)
      (fun x => (ht j x).1)
  have hs : ∀ᶠ z in 𝓝 z₀, ∀ x, -I * denom j (z, φ x) ∈ slitPlane :=
    eventually_forall_mem_of_continuousAt (F := fun z x => -I * denom j (z, φ x))
      isOpen_slitPlane (fun x => continuousAt_const.mul (continuousAt_denominator hφ (ht j x).1))
      (fun x => (ht j x).2)
  filter_upwards [ha, hs] with z hza hzs x
  exact ⟨hza x, hzs x⟩

/-- At each fixed sufficiently small positive displacement there is a uniform positive lower
bound, proportional to `1 + ε`, for the absolute values of all the regulated denominators on
the contour, for all nonnegative regulators and for nearby external complex parameters. -/
theorem eventually_exists_pos_forall_mul_one_add_le_norm_add_mul_I
    (hγ : Continuous γ) (hv : Continuous v)
    (hD : ∀ j x, AnalyticAt ℂ (denom j) (z₀, γ x))
    (hreal : ∀ j x, (denom j (z₀, γ x)).im = 0)
    (hpos : ∀ j x, denom j (z₀, γ x) = 0 →
      0 < (fderiv ℂ (denom j) (z₀, γ x) (0, v x)).re) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ c > (0 : ℝ), ∀ᶠ z in 𝓝 z₀,
      ∀ j x (ε : ℝ), 0 ≤ ε → c * (1 + ε) ≤ ‖denom j (z, γ x + t • (I • v x)) + (ε : ℂ) * I‖ := by
  have h := eventually_analyticAt_displaced_denominators_and_neg_I_mul_mem_slitPlane
    hγ hv hD hreal hpos
  filter_upwards [h] with t ht
  let φ : X → E := fun x => γ x + t • (I • v x)
  have hφ : Continuous φ := by fun_prop
  have hbase := mem_of_mem_nhds ht
  let K : Set ℂ := ⋃ j, range (fun x => -I * denom j (z₀, φ x))
  have hK : IsCompact K := isCompact_iUnion fun j => isCompact_range
    (continuous_const.mul (continuous_iff_continuousAt.2 fun x =>
      (continuousAt_denominator hφ (hbase j x).1).comp
        (continuous_const.prodMk continuous_id).continuousAt))
  have hKsub : K ⊆ slitPlane := by
    intro w hw
    obtain ⟨j, x, rfl⟩ := mem_iUnion.1 hw
    exact (hbase j x).2
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_cthickening_subset_open isOpen_slitPlane hKsub
  obtain ⟨c, hc, hbound⟩ :=
    TauCeti.exists_pos_forall_mem_mul_one_add_le_norm_add_of_isCompact hK.cthickening hδK
  have hnear : ∀ᶠ z in 𝓝 z₀, ∀ j x, -I * denom j (z, φ x) ∈ Metric.thickening δ K :=
    eventually_all.2 fun j =>
      eventually_forall_mem_of_continuousAt (F := fun z x => -I * denom j (z, φ x))
        Metric.isOpen_thickening
        (fun x => continuousAt_const.mul (continuousAt_denominator hφ (hbase j x).1))
        (fun x => Metric.self_subset_thickening hδ K (mem_iUnion.2 ⟨j, mem_range_self x⟩))
  refine ⟨c, hc, hnear.mono fun z hz j x ε hε => ?_⟩
  have h := hbound (-I * denom j (z, φ x))
    (Metric.thickening_subset_cthickening δ K (hz j x)) ε hε
  have heq : -I * (denom j (z, φ x) + (ε : ℂ) * I) =
      -I * denom j (z, φ x) + (ε : ℂ) := by
    linear_combination -(ε : ℂ) * I_sq
  rw [← heq] at h
  simpa using h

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
  filter_upwards [eventually_exists_pos_forall_mul_one_add_le_norm_add_mul_I hγ hv hD hreal hpos]
    with t ht
  obtain ⟨c, hc, ht⟩ := ht
  filter_upwards [ht] with z hz j x ε hε
  exact norm_pos_iff.1 (lt_of_lt_of_le (mul_pos hc (by positivity)) (hz j x ε hε))

omit [Finite ι] in
/-- The displaced contour integral of an analytic numerator over powers of the regulated
denominators is analytic in the external parameter at `z₀`, for all sufficiently small positive
displacements and every nonnegative imaginary regulator. The denominator hypotheses concern
only indices of nonzero exponent. The integrable weight may depend on the displacement (for
instance through its Jacobian determinant). -/
theorem eventually_analyticAt_displaced_integral [Fintype ι] [FiniteDimensional ℂ V]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {N : V × E → ℂ} {a : ι → ℕ} {weight : ℝ → X → ℂ}
    (hγ : Continuous γ) (hv : Continuous v)
    (hN : ∀ x, AnalyticAt ℂ N (z₀, γ x))
    (hD : ∀ j : {j // a j ≠ 0}, ∀ x, AnalyticAt ℂ (denom j) (z₀, γ x))
    (hreal : ∀ j : {j // a j ≠ 0}, ∀ x, (denom j (z₀, γ x)).im = 0)
    (hpos : ∀ j : {j // a j ≠ 0}, ∀ x, denom j (z₀, γ x) = 0 →
      0 < (fderiv ℂ (denom j) (z₀, γ x) (0, v x)).re)
    (hw : ∀ᶠ t : ℝ in 𝓝[>] 0, Integrable (weight t) μ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ ε : ℝ, 0 ≤ ε →
      AnalyticAt ℂ (fun z => ∫ x, weight t x *
        (N (z, γ x + t • (I • v x)) /
        ∏ j, (denom j (z, γ x + t • (I • v x)) + (ε : ℂ) * I) ^ a j) ∂μ) z₀ := by
  have hn : ∀ᶠ t : ℝ in 𝓝 0, ∀ x, AnalyticAt ℂ N (z₀, γ x + t • (I • v x)) := by
    simpa only [prod_add_smul_I_zero] using eventually_analyticAt_displaced
      (γ := fun x => (z₀, γ x)) (v := fun x => ((0 : V), v x))
      (continuous_const.prodMk hγ) (continuous_const.prodMk hv) hN
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds,
    eventually_analyticAt_displaced_denominators_and_neg_I_mul_mem_slitPlane
      (denom := fun j : {j // a j ≠ 0} => denom j) hγ hv hD hreal hpos,
    eventually_displaced_denominators_ne_zero
      (denom := fun j : {j // a j ≠ 0} => denom j) hγ hv hD hreal hpos, hw]
    with t ht hd hne hwt ε hε
  let φ : X → E := fun x => γ x + t • (I • v x)
  have hφ : Continuous φ := by fun_prop
  refine TauCeti.analyticAt_integral_smul
    (f := fun p : V × E => N p / ∏ j, (denom j p + (ε : ℂ) * I) ^ a j)
    (K := range φ) (φ := φ) (g := weight t) (isCompact_range hφ) hφ
    (fun x => mem_range_self x) ?_ hwt
  rintro y ⟨x, rfl⟩
  exact analyticAt_div_prod_pow (D := fun j q ↦ denom j q + (ε : ℂ) * I) a (ht x)
    (fun j hj ↦ ((mem_of_mem_nhds hd) ⟨j, hj⟩ x).1.add analyticAt_const)
    (fun j hj ↦ (mem_of_mem_nhds hne) ⟨j, hj⟩ x ε hε)

end Parameters

end ContourDeformation
end EpsilonEridani
