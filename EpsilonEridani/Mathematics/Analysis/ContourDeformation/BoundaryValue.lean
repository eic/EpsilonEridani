/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Mathematics.Analysis.ContourDeformation.Box
public import Mathlib.Analysis.Analytic.Basic
import EpsilonEridani.Mathematics.Analysis.Analytic.Constructions
import EpsilonEridani.Mathematics.Analysis.Calculus.ContDiff.Complex
import EpsilonEridani.Mathematics.Analysis.Calculus.FDeriv.Jacobian
import EpsilonEridani.Mathematics.Analysis.ContourDeformation.PoleAvoidance
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.MeasureTheory.Measure.Comap

/-!
# Holomorphic extension of a regulated box integral

The theorem `analyticAt_and_eventually_tendsto_box_integral` identifies the right-hand regulator
limit with the holomorphic zero-regulator integral on a fixed, face-tangent deformation of
the original box, including its complex Jacobian. For sufficiently small positive regulators,
the densities must be holomorphic along the sweep. On the displaced box the density must be
jointly continuous in the regulator and the box coordinate down to regulator zero. The
zero-regulator density must also be jointly holomorphic in the external parameter and contour
coordinate along the displaced box at the base parameter.

The rational corollary `exists_analyticAt_and_eventually_tendsto_box_integral_div_prod_pow`
assumes that the numerator and active denominators are jointly holomorphic along the original
box at `z₀`, and that the active denominators are real there for parameters in a slice `S`
near `z₀`, with `z₀` in the closure of `S`. A face-tangent field that gives a strictly positive
real part of the directional derivative at each active denominator zero at `z₀` yields a
holomorphic extension of the `ε → 0⁺` boundary value at `z₀`.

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
  simp [displacement_def, realContour, Complex.real_smul, smul_eq_mul]

private theorem continuous_realContour : Continuous (realContour (n := n)) :=
  continuous_pi fun i ↦ continuous_ofReal.comp (continuous_apply i)

private theorem contDiffAt_displacement {t : ℝ} {x : Fin n → ℝ}
    (hv : ContDiffAt ℝ 1 v x) : ContDiffAt ℝ 1 (displacement v t) x := by
  simpa only [displacement_def, id_eq] using
    contDiffAt_imaginary_displacement (p := id) (τ := fun _ ↦ t)
      contDiffAt_id hv contDiffAt_const

private def displacementJacobian (v : (Fin n → ℝ) → Fin n → ℝ) (t : ℝ)
    (x : Fin n → ℝ) : ℂ :=
  (Matrix.of fun j ↦ fderiv ℝ (displacement v t) x (Pi.single j 1)).det

private theorem analyticAt_displaced_box_integral [FiniteDimensional ℂ V] {t : ℝ}
    {f : V × (Fin n → ℂ) → ℂ} {μ : Measure (Icc a b)} [IsFiniteMeasureOnCompacts μ]
    (hφ : Continuous (fun x : Icc a b ↦ displacement v t x))
    (hJ : ContinuousOn (displacementJacobian v t) (Icc a b))
    (hf : ∀ x ∈ Icc a b, AnalyticAt ℂ f (z₀, displacement v t x)) :
    AnalyticAt ℂ (fun z ↦
      ∫ x : Icc a b, displacementJacobian v t x * f (z, displacement v t x) ∂μ) z₀ := by
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have ha := TauCeti.analyticAt_integral_smul (μ := μ) (g := fun x ↦ displacementJacobian v t x)
    (f := f) (p := z₀) (isCompact_range hφ) hφ (fun x ↦ mem_range_self x)
    (fun y ⟨x, hxy⟩ ↦ hxy ▸ hf x x.prop)
    (hJ.domRestrict.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simpa only [smul_eq_mul] using ha

private theorem continuousOn_displaced_box_integral {t : ℝ} {s : Set ℝ}
    {f : ℝ → (Fin n → ℂ) → ℂ} {μ : Measure (Icc a b)} [IsFiniteMeasureOnCompacts μ]
    (hJ : ContinuousOn (displacementJacobian v t) (Icc a b))
    (hf : ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ f p.1 (displacement v t p.2))
      (s ×ˢ Icc a b)) :
    ContinuousOn (fun ε ↦
      ∫ x : Icc a b, displacementJacobian v t x * f ε (displacement v t x) ∂μ) s := by
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hjoint : ContinuousOn (fun p : ℝ × Icc a b ↦
      displacementJacobian v t p.2 * f p.1 (displacement v t p.2)) (s ×ˢ univ) :=
    (hJ.domRestrict.comp continuous_snd).continuousOn.mul
      (hf.comp (continuous_fst.prodMk
        (continuous_subtypeVal.comp continuous_snd)).continuousOn fun p hp ↦ ⟨hp.1, p.2.prop⟩)
  exact continuousOn_integral_of_compact_support (k := univ) isCompact_univ hjoint
    (fun _ x _ hx ↦ (hx (mem_univ x)).elim)

/-- A face-tangent imaginary displacement of a real box gives a holomorphic boundary value
when the zero-regulator density is jointly analytic in the parameter and contour coordinate
at `z₀` along the displaced box. For each parameter in `S` sufficiently near `z₀`,
the densities at sufficiently small positive regulators must be holomorphic along the sweep.
On the displaced box the density must be jointly continuous in the regulator and box coordinate
down to regulator zero. Then the original integrals tend to the displaced zero-regulator
integral with its complex Jacobian. The convergence clause uses the filter `𝓝[S] z₀`,
which is nontrivial when `z₀ ∈ closure S`. -/
theorem analyticAt_and_eventually_tendsto_box_integral [FiniteDimensional ℂ V]
    {S : Set V} {t : ℝ} {f : ℝ → V × (Fin n → ℂ) → ℂ}
    (ht : 0 ≤ t) (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x)
    (htangent : ∀ x ∈ Icc a b, ∀ j, x j = a j ∨ x j = b j → v x j = 0)
    (hzero : ∀ x ∈ Icc a b, AnalyticAt ℂ (f 0)
      (z₀, fun i ↦ (x i : ℂ) + (t : ℂ) * (I * (v x i : ℂ))))
    (hlocal : ∀ᶠ z in 𝓝[S] z₀, ∃ ε₀ > 0,
      (∀ ε ∈ Ioc 0 ε₀, ∀ s ∈ Icc 0 t, ∀ x ∈ Icc a b,
        AnalyticAt ℂ (fun u ↦ f ε (z, u))
          (fun i ↦ (x i : ℂ) + (s : ℂ) * (I * (v x i : ℂ)))) ∧
      ContinuousOn
        (fun p : ℝ × (Fin n → ℝ) ↦ f p.1
          (z, fun i ↦ (p.2 i : ℂ) + (t : ℂ) * (I * (v p.2 i : ℂ))))
        (Icc 0 ε₀ ×ˢ Icc a b)) :
    let γ : (Fin n → ℝ) → Fin n → ℂ :=
      fun x i ↦ (x i : ℂ) + (t : ℂ) * (I * (v x i : ℂ))
    let F (z : V) := ∫ x in Icc a b, f 0 (z, γ x) *
      (Matrix.of fun j ↦ fderiv ℝ γ x (Pi.single j 1)).det
    AnalyticAt ℂ F z₀ ∧ ∀ᶠ z in 𝓝[S] z₀,
      Tendsto (fun ε : ℝ ↦ ∫ x in Icc a b, f ε (z, fun i ↦ (x i : ℂ)))
        (𝓝[>] 0) (𝓝 (F z)) := by
  intro γ F
  -- Put the displaced integral on the box subtype with its comapped volume.
  let K := Icc a b
  let μ : Measure K := volume.comap Subtype.val
  let φ : K → Fin n → ℂ := fun x ↦ displacement v t x
  have hd x (hx : x ∈ K) := contDiffAt_displacement (t := t) (hv x hx)
  have hφ : Continuous φ := ContinuousOn.domRestrict fun x hx ↦
    (hd x hx).continuousAt.continuousWithinAt
  have hJ : ContinuousOn (displacementJacobian v t) K := continuousOn_det_fderiv hd
  let g (z : V) (ε : ℝ) :=
    ∫ x : K, displacementJacobian v t x * f ε (z, φ x) ∂μ
  have hg_eq (z : V) (ε : ℝ) : g z ε =
      ∫ x in K, f ε (z, displacement v t x) * displacementJacobian v t x := by
    calc
      g z ε = ∫ x in K, displacementJacobian v t x * f ε (z, displacement v t x) :=
        integral_subtype_comap (μ := volume) (s := K) measurableSet_Icc
          (fun x ↦ displacementJacobian v t x * f ε (z, displacement v t x))
      _ = _ := setIntegral_congr_fun measurableSet_Icc fun x _ ↦ mul_comm _ _
  have hF : (fun z ↦ g z 0) = F := by
    funext z
    simpa only [F, γ, displacementJacobian, displacement_def] using hg_eq z 0
  rw [← hF]
  constructor
  · exact analyticAt_displaced_box_integral (μ := μ) hφ hJ fun x hx ↦ by
      simpa only [displacement_def] using hzero x hx
  -- Take the right-hand regulator limit on the fixed displaced contour.
  filter_upwards [hlocal] with z hz
  obtain ⟨ε₀, hε₀, hsweep, hcont⟩ := hz
  have hg : ContinuousOn (g z) (Icc 0 ε₀) :=
    continuousOn_displaced_box_integral (μ := μ) (f := fun ε u ↦ f ε (z, u)) hJ (by
      simpa only [displacement_def] using hcont)
  have hlim := ((hg 0 ⟨le_rfl, hε₀.le⟩).mono (Ioc_subset_Icc_self (a := 0) (b := ε₀))).tendsto
  rw [nhdsWithin_Ioc_eq_nhdsGT hε₀] at hlim
  -- Transfer the limit to the original box using the deformation equality.
  refine hlim.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  rw [hg_eq]
  simp only [displacementJacobian, displacement_def]
  exact (integral_eq_integral_mul_det_fderiv_imaginary_displacement
    (f := fun u ↦ f ε (z, u)) ht hv htangent (hsweep ε hε)).symm

/-- At time zero reality excludes a pole for a positive regulator. At positive times
the displaced denominators avoid the entire closed negative imaginary axis. -/
private theorem analyticAt_density_along_sweep {z : V} {t ε : ℝ} {x : Fin n → ℝ}
    (hε : 0 < ε)
    (hN : AnalyticAt ℂ N (z, realContour x))
    (hD : ∀ j, m j ≠ 0 → AnalyticAt ℂ (D j) (z, realContour x) ∧
      (D j (z, realContour x)).im = 0)
    (hdis : ∀ s ∈ Ioc 0 t, AnalyticAt ℂ N (z, displacement v s x) ∧
      ∀ j, m j ≠ 0 → AnalyticAt ℂ (D j) (z, displacement v s x) ∧
        -I * D j (z, displacement v s x) ∈ slitPlane)
    {s : ℝ} (hs : s ∈ Icc 0 t) :
    AnalyticAt ℂ (fun u ↦ N (z, u) / ∏ j, (D j (z, u) + (ε : ℂ) * I) ^ m j)
      (displacement v s x) := by
  have ha : AnalyticAt ℂ (fun p ↦ N p / ∏ j, (D j p + (ε : ℂ) * I) ^ m j)
      (z, displacement v s x) := by
    rcases hs.1.eq_or_lt with rfl | hspos
    · rw [displacement_eq, zero_smul, add_zero]
      refine analyticAt_div_prod_pow (D := fun j p ↦ D j p + (ε : ℂ) * I) hN
        (fun j hj ↦ (hD j hj).1.add analyticAt_const) ?_
      intro j hj he
      have him := congrArg Complex.im he
      simp [(hD j hj).2, hε.ne'] at him
    · obtain ⟨hNs, hDs⟩ := hdis s ⟨hspos, hs.2⟩
      exact analyticAt_div_prod_pow (D := fun j p ↦ D j p + (ε : ℂ) * I) hNs
        (fun j hj ↦ (hDs j hj).1.add analyticAt_const)
        (fun j hj ↦ add_ofReal_mul_I_ne_zero_of_neg_I_mul_mem_slitPlane (hDs j hj).2 hε.le)
  exact ha.along_snd

/-- Suppose the numerator and active denominators are jointly analytic in the parameter and
contour coordinate at `z₀` along the real box, and the active denominators are real on the box
for parameters in `S` near `z₀`, with `z₀` in the closure of `S`. If a `C¹` field tangent to
all faces gives a strictly positive real part of the directional derivative at each active
denominator zero at `z₀`, there is a function `F` analytic at `z₀` such that, for all `z ∈ S`
sufficiently near `z₀`, the regulated box integrals tend to `F z` as `ε → 0⁺`.
Only denominators with positive exponents enter the hypotheses. -/
theorem exists_analyticAt_and_eventually_tendsto_box_integral_div_prod_pow [FiniteDimensional ℂ V]
    {S : Set V}
    (hz₀ : z₀ ∈ closure S)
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
  -- Close a smaller slice to obtain compact parameter and contour data.
  let K := Icc a b
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  have hγ : Continuous (realContour ∘ (Subtype.val : K → Fin n → ℝ)) :=
    continuous_realContour.comp continuous_subtypeVal
  have hc : ContinuousOn v K := fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt
  have hw : Continuous (fun x : K ↦ realContour (v x)) := continuous_realContour.comp hc.domRestrict
  let : ProperSpace V := FiniteDimensional.proper ℂ V
  obtain ⟨Q, hQ, hz₀Q, hQnear, hdata⟩ :=
    exists_isCompact_mem_nhdsWithin_forall_analyticAt_and_im_eq_zero (m := m) hγ hw hz₀
      (fun x ↦ hN x x.prop) (fun j hj x ↦ hD j hj x x.prop)
      (hreal.mono fun z hz j hj x ↦ hz j hj x x.prop) (fun j hj x ↦ hpos j hj x x.prop)
  -- A single positive displacement works for the entire compact slice.
  obtain ⟨t, ht, hdis⟩ :=
    exists_pos_forall_analyticAt_displaced_and_neg_I_mul_mem_slitPlane hQ hγ hw
      (fun z hz ↦ (hdata z hz).1) (fun z hz ↦ (hdata z hz).2)
  have hdis' (s : ℝ) (hs : s ∈ Ioc 0 t) (z : V) (hz : z ∈ Q) (x : K) :
      AnalyticAt ℂ N (z, displacement v s x) ∧ ∀ j, m j ≠ 0 →
        AnalyticAt ℂ (D j) (z, displacement v s x) ∧
          -I * D j (z, displacement v s x) ∈ slitPlane := by
    simpa only [displacement_eq, Function.comp_apply] using hdis s hs z hz x
  let f (ε : ℝ) (p : V × (Fin n → ℂ)) :=
    N p / ∏ j, (D j p + (ε : ℂ) * I) ^ m j
  have ht' : t ∈ Ioc 0 t := ⟨ht, le_rfl⟩
  refine ⟨_, analyticAt_and_eventually_tendsto_box_integral (f := f) ht.le hv htangent ?_ ?_⟩
  · -- The zero-regulator density is jointly analytic on the displaced box.
    intro x hx
    obtain ⟨hNt, hDt⟩ := hdis' t ht' z₀ hz₀Q ⟨x, hx⟩
    have ha := analyticAt_div_prod_pow (a := m) hNt (fun j hj ↦ (hDt j hj).1)
      (fun j hj ↦ by
        simpa using add_ofReal_mul_I_ne_zero_of_neg_I_mul_mem_slitPlane (hDt j hj).2 le_rfl)
    simpa only [f, displacement_def, ofReal_zero, zero_mul, add_zero] using ha
  · filter_upwards [hQnear] with z hz
    refine ⟨1, zero_lt_one, ?_, ?_⟩
    · -- For positive regulators the entire sweep is holomorphic.
      intro ε hε s hs x hx
      simpa only [f, displacement_def] using analyticAt_density_along_sweep hε.1
        ((hdata z hz).1 ⟨x, hx⟩)
        (fun j hj ↦ ⟨((hdata z hz).2 j hj ⟨x, hx⟩).1, ((hdata z hz).2 j hj ⟨x, hx⟩).2.1⟩)
        (fun r hr ↦ hdis' r hr z hz ⟨x, hx⟩) hs
    · -- On the final contour, analyticity in the regulator gives continuity down to zero.
      intro p hp
      obtain ⟨hNt, hDt⟩ := hdis' t ht' z hz ⟨p.2, hp.2⟩
      have ha := analyticAt_div_prod_pow_add_mul_I hNt.along_snd
        (fun j hj ↦ (hDt j hj).1.along_snd)
        (fun j hj ↦ add_ofReal_mul_I_ne_zero_of_neg_I_mul_mem_slitPlane (hDt j hj).2 hp.1.1)
      have hcomp : ContinuousWithinAt
          (fun q : ℝ × (Fin n → ℝ) ↦ f q.1 (z, displacement v t q.2))
          (Icc 0 1 ×ˢ K) p :=
        (ha.continuousAt.comp_of_eq
          ((continuous_ofReal.comp continuous_fst).continuousAt.prodMk
            ((contDiffAt_displacement (t := t) (hv p.2 hp.2)).continuousAt.comp
              continuous_snd.continuousAt)) rfl).continuousWithinAt
      simpa only [displacement_def] using hcomp

end EpsilonEridani.ContourDeformation
