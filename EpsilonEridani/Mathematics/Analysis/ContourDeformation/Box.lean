/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import EpsilonEridani.Mathematics.Analysis.Calculus.DifferentialForm.Box
import EpsilonEridani.Mathematics.Analysis.Calculus.DifferentialForm.RestrictScalars
import EpsilonEridani.Mathematics.Analysis.Calculus.FDeriv.FinInsertNth
import EpsilonEridani.Mathematics.Analysis.Calculus.FDeriv.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.Analysis.Normed.Module.Alternating.TopDegree

/-!
# Contour deformation on real coordinate boxes

A holomorphic density on complex coordinate space defines a closed top-degree
holomorphic form. Its integrals on the two ends of a real box homotopy agree
when every lateral face remains in a complex coordinate hyperplane. This is
the situation for an imaginary displacement tangent to every face of the
original real box.

The homotopy is `C¹`, with the first coordinate of the box as its parameter.
The complex Jacobian determinants on the two end faces are the pullback
coefficients of the form. See Eden, Landshoff, Olive and Polkinghorne,
*The Analytic S-Matrix* (1966), §2.1, for deformation in the analysis of singularities.
-/

public section

noncomputable section

open MeasureTheory Set ContinuousAlternatingMap

namespace EpsilonEridani.ContourDeformation

variable {n : ℕ}

private theorem pullback_det_apply_face {H : (Fin (n + 1) → ℝ) → Fin n → ℂ}
    {f : (Fin n → ℂ) → ℂ} (i : Fin (n + 1)) (c : ℝ) (x : Fin n → ℝ)
    (hH : DifferentiableAt ℝ H (i.insertNth c x)) :
    compContinuousLinearMap
        ((f (H (i.insertNth c x)) • (Pi.basisFun ℂ (Fin n)).continuousDet).restrictScalars ℝ)
        (fderiv ℝ H (i.insertNth c x))
        (i.removeNth (α := fun _ ↦ Fin (n + 1) → ℝ) fun j ↦ Pi.single j 1) =
      f (H (i.insertNth c x)) * (Matrix.of fun j ↦
        fderiv ℝ (fun y ↦ H (i.insertNth (α := fun _ ↦ ℝ) c y)) x (Pi.single j 1)).det := by
  simp only [compContinuousLinearMap_apply, coe_restrictScalars, smul_apply, smul_eq_mul,
    Module.Basis.continuousDet_apply, Pi.basisFun_det_apply, Function.comp_def,
    Fin.removeNth_apply, fderiv_comp_finInsertNth_const_apply_single hH]

/-- Deforming a contour parametrised by a real coordinate box preserves its holomorphic
integral when each lateral face stays in a complex coordinate hyperplane. The first
coordinate of `H` is the homotopy parameter. The determinant uses the derivatives of
the remaining coordinates, with their columns written as rows before taking the determinant.

The hypothesis `hside` fixes the `j`-th complex coordinate on each of the two faces
normal to the `j`-th spatial coordinate. The two constants may differ. -/
theorem integral_mul_det_fderiv_eq_of_box_homotopy
    {a b : Fin (n + 1) → ℝ} {H : (Fin (n + 1) → ℝ) → Fin n → ℂ}
    {f : (Fin n → ℂ) → ℂ}
    (h0 : a 0 ≤ b 0)
    (hH : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 H x)
    (hf : ∀ x ∈ Icc a b, AnalyticAt ℂ f (H x))
    (hside : ∀ j : Fin n, ∀ c ∈ ({a j.succ, b j.succ} : Set ℝ), ∃ z : ℂ,
      ∀ x ∈ Icc a b, x j.succ = c → H x j = z) :
    let K := Icc (a ∘ Fin.succ) (b ∘ Fin.succ)
    (∫ x in K, f (H (Fin.cons (b 0) x)) *
      (Matrix.of fun j ↦ fderiv ℝ (fun y ↦ H (Fin.cons (b 0) y)) x (Pi.single j 1)).det) =
    ∫ x in K, f (H (Fin.cons (a 0) x)) *
      (Matrix.of fun j ↦ fderiv ℝ (fun y ↦ H (Fin.cons (a 0) y)) x (Pi.single j 1)).det := by
  by_cases htime : a 0 = b 0
  · simp [htime]
  by_cases hspatial : ∀ j : Fin n, a j.succ < b j.succ
  swap
  · push Not at hspatial
    obtain ⟨j, hj⟩ := hspatial
    have hzero : volume (Icc (a ∘ Fin.succ) (b ∘ Fin.succ)) = 0 := by
      rw [Real.volume_Icc_pi]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr hj))
    simp only [setIntegral_measure_zero _ hzero]
  have hstrict (i : Fin (n + 1)) : a i < b i :=
    Fin.cases (lt_of_le_of_ne h0 htime) hspatial i
  have hend (i : Fin (n + 1)) : ({a i, b i} : Set ℝ) ⊆ Icc (a i) (b i) :=
    pair_subset (left_mem_Icc.mpr (hstrict i).le) (right_mem_Icc.mpr (hstrict i).le)
  -- Pull the closed holomorphic top form back to the real homotopy box.
  let e := Pi.basisFun ℂ (Fin n)
  let eR : Fin (n + 1) → Fin (n + 1) → ℝ := fun i ↦ Pi.single i 1
  let η : (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin n]→L[ℂ] ℂ := fun z ↦ f z • e.continuousDet
  let ω := fun z ↦ (η z).restrictScalars ℝ
  let α := fun x ↦ (ω (H x)).compContinuousLinearMap (fderiv ℝ H x)
  let U := {z | AnalyticAt ℂ f z}
  have hU : IsOpen U := isOpen_analyticAt ℂ f
  have hη z (hz : AnalyticAt ℂ f z) : ContDiffAt ℂ 1 η z :=
    hz.contDiffAt.smul contDiffAt_const
  have hω : ContDiffOn ℝ 1 ω U := fun z hz ↦
    (contDiffAt_continuousAlternatingMap_restrictScalars ℝ (hη z hz)).contDiffWithinAt
  have hclosed z (hz : z ∈ U) : extDeriv ω z = 0 :=
    extDeriv_restrictScalars_eq_zero_of_finrank_le (by simp)
      ((hη z hz).differentiableAt one_ne_zero)
  -- The constant complex coordinate gives a zero Jacobian column on each lateral face.
  have hvan (j : Fin n) (c : ℝ) (hc : c ∈ ({a j.succ, b j.succ} : Set ℝ))
      (x : Fin n → ℝ) (hx : x ∈ Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove)) :
      α (j.succ.insertNth c x) (j.succ.removeNth eR) = 0 := by
    obtain ⟨z, hz⟩ := hside j c hc
    have hmem (y : Fin n → ℝ) (hy : y ∈ Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove)) :
        j.succ.insertNth c y ∈ Icc a b :=
      Fin.insertNth_mem_Icc.mpr ⟨hend j.succ hc, hy⟩
    have hh := (hH _ (hmem x hx)).differentiableAt (by simp)
    have hu : UniqueDiffWithinAt ℝ (Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove)) x := by
      rw [← Set.pi_univ_Icc] at hx ⊢
      exact UniqueDiffOn.univ_pi (fun i ↦ uniqueDiffOn_Icc (hstrict (j.succ.succAbove i))) x hx
    have hd := det_fderiv_eq_zero_of_eqOn_const
      (F := fun y ↦ H (j.succ.insertNth c y)) (k := j)
      hu hx (hh.comp x (hasFDerivAt_finInsertNth_const (𝕜 := ℝ) j.succ c x).differentiableAt)
      (fun y hy ↦ hz _ (hmem y hy) (Fin.insertNth_apply_same ..))
    simp only [α, ω, η, e, eR]
    simpa only [hd, mul_zero] using pullback_det_apply_face (f := f) j.succ c x hh
  have heq := integral_endFace_eq_of_boxBoundarySum_eq_zero_of_lateral
    (boxBoundarySum_pullback_eq_zero (fun i ↦ (hstrict i).le) hH hU hf hω hclosed) hvan
  have hface c (hc : c ∈ ({a 0, b 0} : Set ℝ)) :
      (∫ x in Icc (a ∘ Fin.succ) (b ∘ Fin.succ), α (Fin.cons c x) (Fin.tail eR)) =
      ∫ x in Icc (a ∘ Fin.succ) (b ∘ Fin.succ), f (H (Fin.cons c x)) *
        (Matrix.of fun j ↦ fderiv ℝ (fun y ↦ H (Fin.cons c y)) x (Pi.single j 1)).det := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    have hmem : (0 : Fin (n + 1)).insertNth c x ∈ Icc a b :=
      Fin.insertNth_mem_Icc.mpr ⟨hend 0 hc, hx⟩
    have hh := (hH _ hmem).differentiableAt (by simp)
    simp only [α, ω, η, e, eR]
    simpa only [Fin.insertNth_zero', Fin.removeNth_zero] using
      pullback_det_apply_face (f := f) 0 c x hh
  exact (hface (b 0) (by simp)).symm.trans (heq.trans (hface (a 0) (by simp)))

/-- An imaginary displacement with a `C¹` scalar time and a `C¹` field is `C¹`
when parametrized by a `C¹` map into the real coordinate space. -/
theorem contDiffAt_imaginaryDisplacement {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {v : (Fin n → ℝ) → Fin n → ℝ} {p : X → Fin n → ℝ} {τ : X → ℝ} {y : X}
    (hp : ContDiffAt ℝ 1 p y) (hτ : ContDiffAt ℝ 1 τ y) (hv : ContDiffAt ℝ 1 v (p y)) :
    ContDiffAt ℝ 1
      (fun z i ↦ (p z i : ℂ) + (τ z : ℂ) * (Complex.I * (v (p z) i : ℂ))) y := by
  have hV := hv.comp y hp
  refine contDiffAt_pi.mpr fun i ↦ ?_
  have hcast : ContDiff ℝ 1 (fun r : ℝ ↦ (r : ℂ)) := Complex.ofRealCLM.contDiff
  exact (hcast.contDiffAt.comp y (contDiffAt_pi.mp hp i)).add ((hcast.contDiffAt.comp y hτ).mul
    (contDiffAt_const.mul (hcast.contDiffAt.comp y (contDiffAt_pi.mp hV i))))

/-- An imaginary displacement of a real box along a field tangent to every face
preserves the contour integral of a density holomorphic along the whole sweep. The
displaced integral includes the full complex Jacobian determinant. -/
theorem integral_eq_integral_mul_det_fderiv_imaginary_displacement
    {a b : Fin n → ℝ} {v : (Fin n → ℝ) → Fin n → ℝ} {f : (Fin n → ℂ) → ℂ} {t : ℝ}
    (ht : 0 ≤ t)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 v x)
    (htangent : ∀ x ∈ Icc a b, ∀ j, x j = a j ∨ x j = b j → v x j = 0)
    (hf : ∀ s ∈ Icc 0 t, ∀ x ∈ Icc a b,
      AnalyticAt ℂ f (fun i ↦ (x i : ℂ) + (s : ℂ) * (Complex.I * (v x i : ℂ)))) :
    let γ : (Fin n → ℝ) → Fin n → ℂ :=
      fun x i ↦ (x i : ℂ) + (t : ℂ) * (Complex.I * (v x i : ℂ))
    (∫ x in Icc a b, f (fun i ↦ (x i : ℂ))) =
      ∫ x in Icc a b, f (γ x) *
        (Matrix.of fun j ↦ fderiv ℝ γ x (Pi.single j 1)).det := by
  let P : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj i.succ
  let H : (Fin (n + 1) → ℝ) → Fin n → ℂ :=
    fun y i ↦ (P y i : ℂ) + (y 0 : ℂ) * (Complex.I * (v (P y) i : ℂ))
  have hs (y : Fin (n + 1) → ℝ) (hy : y ∈ Icc (Fin.cons 0 a) (Fin.cons t b)) :
      y 0 ∈ Icc 0 t ∧ P y ∈ Icc a b :=
    ⟨⟨hy.1 0, hy.2 0⟩, ⟨fun i ↦ hy.1 i.succ, fun i ↦ hy.2 i.succ⟩⟩
  have h := integral_mul_det_fderiv_eq_of_box_homotopy (H := H) (f := f)
    (a := Fin.cons 0 a) (b := Fin.cons t b) ht
    (fun y hy ↦ contDiffAt_imaginaryDisplacement (p := P) (τ := fun z ↦ z 0)
      P.contDiff.contDiffAt (by fun_prop) (hv _ (hs y hy).2))
    (fun y hy ↦ hf _ (hs y hy).1 _ (hs y hy).2) ?_
  · have hcons (s : ℝ) : (fun x ↦ H (Fin.cons s x)) =
        fun x i ↦ (x i : ℂ) + (s : ℂ) * (Complex.I * (v x i : ℂ)) := by
      funext x i
      simp [H, P]
    have hflat : (fun x ↦ H (Fin.cons 0 x)) = fun x i ↦ (x i : ℂ) := by
      simpa using hcons 0
    let J (g : (Fin n → ℝ) → Fin n → ℂ) : ℂ :=
      ∫ x in Icc a b, f (g x) * (Matrix.of fun j ↦ fderiv ℝ g x (Pi.single j 1)).det
    -- Refold both integrals as applications of J so we can rewrite the face maps.
    change J (fun x ↦ H (Fin.cons t x)) = J (fun x ↦ H (Fin.cons 0 x)) at h
    rw [congrArg J (hcons t), congrArg J hflat] at h
    have hreal : J (fun x i ↦ (x i : ℂ)) = ∫ x in Icc a b, f (fun i ↦ (x i : ℂ)) := by
      simp only [J, det_fderiv_ofReal, mul_one]
    rw [hreal] at h
    exact h.symm
  · intro j c hc
    refine ⟨(c : ℂ), fun y hy hyc ↦ ?_⟩
    have hP : P y j = c := by
      simpa only [P, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply] using hyc
    have hj : P y j = a j ∨ P y j = b j := by
      simpa only [hP, Fin.cons_succ, mem_insert_iff, mem_singleton_iff] using hc
    simp only [H, htangent _ (hs y hy).2 j hj, Complex.ofReal_zero, mul_zero, add_zero, hP]

end EpsilonEridani.ContourDeformation
