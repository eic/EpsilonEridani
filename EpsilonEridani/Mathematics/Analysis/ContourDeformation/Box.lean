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
import EpsilonEridani.Mathematics.Analysis.Calculus.DifferentialForm.RestrictScalars
import EpsilonEridani.Mathematics.Analysis.Calculus.FDeriv.FinInsertNth
import EpsilonEridani.Mathematics.Analysis.Calculus.FDeriv.Jacobian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.DifferentialForm.Box
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Normed.Module.Alternating.TopDegree

/-!
# Contour deformation on real coordinate boxes

A holomorphic density on complex coordinate space defines a closed top-degree
holomorphic form. Its integrals on the two ends of a real box homotopy agree
when every lateral face remains in a complex coordinate hyperplane. This is
the situation for an imaginary displacement tangent to every face of the
original real box.

The proof applies `TauCeti.integral_extDeriv_Icc` to the pullback of the
holomorphic form to the box with the homotopy parameter as its first coordinate.
The complex Jacobian determinants on the two end faces are the pullback
coefficients of the form. See Eden, Landshoff, Olive and Polkinghorne,
*The Analytic S-Matrix* (1966), §2.1, for deformation in the analysis of singularities.
-/

public section

noncomputable section

open MeasureTheory Set ContinuousAlternatingMap

namespace EpsilonEridani.ContourDeformation

variable {n : ℕ}

private theorem faceJacobian_apply {H : (Fin (n + 1) → ℝ) → Fin n → ℂ}
    {i : Fin (n + 1)} {c : ℝ} {x : Fin n → ℝ}
    (hH : DifferentiableAt ℝ H (i.insertNth c x)) (j : Fin n) :
    fderiv ℝ (fun y ↦ H (i.insertNth (α := fun _ ↦ ℝ) c y)) x (Pi.single j 1) =
      fderiv ℝ H (i.insertNth c x) (Pi.single (i.succAbove j) 1) := by
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, fderiv_insertNth_apply_single]
    using congrArg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℂ) ↦ L (Pi.single j 1))
      (fderiv_comp x hH (hasFDerivAt_insertNth i c x).differentiableAt)

private theorem insertNth_endpoint_mem_Icc {a b : Fin (n + 1) → ℝ}
    (hab : ∀ i, a i ≤ b i) (i : Fin (n + 1)) (c : ℝ) (hc : c ∈ ({a i, b i} : Set ℝ))
    (x : Fin n → ℝ) (hx : x ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :
    i.insertNth c x ∈ Icc a b := by
  apply Fin.insertNth_mem_Icc.mpr
  refine ⟨?_, hx⟩
  rcases (by simpa only [mem_insert_iff, mem_singleton_iff] using hc : c = a i ∨ c = b i)
    with rfl | rfl
  · exact left_mem_Icc.mpr (hab i)
  · exact right_mem_Icc.mpr (hab i)

private theorem pullback_det_apply_face {H : (Fin (n + 1) → ℝ) → Fin n → ℂ}
    {f : (Fin n → ℂ) → ℂ} (i : Fin (n + 1)) (c : ℝ) (x : Fin n → ℝ)
    (hH : DifferentiableAt ℝ H (i.insertNth c x)) :
    let y := i.insertNth c x
    compContinuousLinearMap
        ((f (H y) • (Pi.basisFun ℂ (Fin n)).continuousDet).restrictScalars ℝ)
        (fderiv ℝ H y) (i.removeNth (α := fun _ ↦ Fin (n + 1) → ℝ) fun j ↦ Pi.single j 1) =
      f (H y) * (Matrix.of fun j ↦
        fderiv ℝ (fun y ↦ H (i.insertNth (α := fun _ ↦ ℝ) c y)) x (Pi.single j 1)).det := by
  simp only [compContinuousLinearMap_apply, coe_restrictScalars, smul_apply, smul_eq_mul,
    Module.Basis.continuousDet_apply, Pi.basisFun_det_apply, Function.comp_def,
    Fin.removeNth_apply, faceJacobian_apply hH]

private theorem extDeriv_pullback_topForm_eq_zero
    {H : (Fin (n + 1) → ℝ) → Fin n → ℂ} {x : Fin (n + 1) → ℝ}
    {η : (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin n]→L[ℂ] ℂ}
    (hη : DifferentiableAt ℂ η (H x)) (hH : ContDiffAt ℝ 2 H x) :
    extDeriv (fun y ↦ ((η (H y)).restrictScalars ℝ).compContinuousLinearMap (fderiv ℝ H y)) x =
      0 := by
  let ω := fun z ↦ (η z).restrictScalars ℝ
  let L :=
    (restrictScalarsLI (𝕜 := ℂ) (E := Fin n → ℂ) (F := ℂ) (ι := Fin n) ℝ).toContinuousLinearMap
  have hωdiff : DifferentiableAt ℝ ω (H x) :=
    L.differentiableAt.comp (H x) (hη.restrictScalars ℝ)
  have hω : extDeriv ω (H x) = 0 := by
    rw [extDeriv_restrictScalars hη, eq_zero_of_finrank_lt (extDeriv η (H x)) (by simp)]
    ext v
    simp
  rw [extDeriv_pullback hωdiff hH (by simp), hω]
  ext v
  simp

/-- Deforming a contour parametrised by a real coordinate box preserves its holomorphic
integral when each lateral face stays in a complex coordinate hyperplane. The first
coordinate of `H` is the homotopy parameter. The determinant uses the derivatives of
the remaining coordinates, with their columns written as rows before taking the determinant.

The hypothesis `hside` fixes the `j`-th complex coordinate on each of the two faces
normal to the `j`-th spatial coordinate. The two constants may differ. -/
theorem integral_mul_det_fderiv_eq_of_box_homotopy
    {a b : Fin (n + 1) → ℝ} {H : (Fin (n + 1) → ℝ) → Fin n → ℂ}
    {f : (Fin n → ℂ) → ℂ}
    (hab : ∀ i, a i < b i) (hH : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 H x)
    (hf : ∀ x ∈ Icc a b, AnalyticAt ℂ f (H x))
    (hside : ∀ j : Fin n, ∀ c ∈ ({a j.succ, b j.succ} : Set ℝ), ∃ z : ℂ,
      ∀ x ∈ Icc a b, x j.succ = c → H x j = z) :
    let K := Icc (a ∘ Fin.succ) (b ∘ Fin.succ)
    (∫ x in K, f (H (Fin.cons (b 0) x)) *
      (Matrix.of fun j ↦ fderiv ℝ (fun y ↦ H (Fin.cons (b 0) y)) x (Pi.single j 1)).det) =
    ∫ x in K, f (H (Fin.cons (a 0) x)) *
      (Matrix.of fun j ↦ fderiv ℝ (fun y ↦ H (Fin.cons (a 0) y)) x (Pi.single j 1)).det := by
  -- Pull the closed holomorphic top form back to the real homotopy box.
  let e := Pi.basisFun ℂ (Fin n)
  let eR : Fin (n + 1) → Fin (n + 1) → ℝ := fun i ↦ Pi.single i 1
  let η : (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin n]→L[ℂ] ℂ := fun z ↦ f z • e.continuousDet
  let ω := fun z ↦ (η z).restrictScalars ℝ
  let α := fun x ↦ (ω (H x)).compContinuousLinearMap (fderiv ℝ H x)
  have hη x (hx : x ∈ Icc a b) : ContDiffAt ℂ 1 η (H x) :=
    (hf x hx).contDiffAt.smul contDiffAt_const
  have hωdiff x (hx : x ∈ Icc a b) : ContDiffAt ℝ 1 ω (H x) :=
    ((hf x hx).restrictScalars (𝕜 := ℝ)).contDiffAt.smul
      (contDiffAt_const (c := e.continuousDet.restrictScalars ℝ))
  have hα x (hx : x ∈ Icc a b) : ContDiffAt ℝ 1 α x :=
    (hH x hx).differentialForm_pullback (hωdiff x hx)
  have hab_le i := (hab i).le
  -- The constant complex coordinate gives a zero Jacobian column on each lateral face.
  have hvan (j : Fin n) (c : ℝ) (hc : c ∈ ({a j.succ, b j.succ} : Set ℝ))
      (x : Fin n → ℝ) (hx : x ∈ Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove)) :
      α (j.succ.insertNth c x) (j.succ.removeNth eR) = 0 := by
    obtain ⟨z, hz⟩ := hside j c hc
    have hmem y hy := insertNth_endpoint_mem_Icc hab_le j.succ c hc y hy
    have hh := (hH _ (hmem x hx)).differentiableAt (by simp)
    have hd := det_fderiv_eq_zero_of_eqOn_const
      (F := fun y ↦ H (j.succ.insertNth c y)) (k := j)
      (fun i ↦ hab (j.succ.succAbove i)) hx
      (hh.comp x (hasFDerivAt_insertNth j.succ c x).differentiableAt)
      (fun y hy ↦ hz _ (hmem y hy) (Fin.insertNth_apply_same ..))
    simpa only [hd, mul_zero] using pullback_det_apply_face (f := f) j.succ c x hh
  have hint : (fun x ↦ extDeriv α x eR) =ᵐ[volume.restrict (Icc a b)]
      (fun _ ↦ (0 : ℂ)) :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun x hx ↦ by
      have hclosed : extDeriv α x = 0 :=
        extDeriv_pullback_topForm_eq_zero ((hη x hx).differentiableAt one_ne_zero) (hH x hx)
      simp [hclosed])
  -- Stokes leaves the two end faces after the lateral contributions vanish.
  have hstokes := TauCeti.integral_extDeriv_Icc hab_le
    (ω := α) (fun x hx ↦ (hα x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hα x ⟨fun i ↦ (hx i (mem_univ i)).1.le,
      fun i ↦ (hx i (mem_univ i)).2.le⟩).differentiableAt one_ne_zero)
    ((integrable_zero _ _ _).congr hint.symm)
  rw [integral_congr_ae hint, integral_zero] at hstokes
  let faceIntegral (i : Fin (n + 1)) (c : ℝ) : ℂ :=
    ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      (-1 : ℝ) ^ i.val • α (i.insertNth c x) (i.removeNth eR)
  have hlateral (j : Fin n) (c : ℝ) (hc : c ∈ ({a j.succ, b j.succ} : Set ℝ)) :
      faceIntegral j.succ c = 0 := by
    exact integral_eq_zero_of_ae (ae_restrict_of_forall_mem measurableSet_Icc
      fun x hx ↦ by simp only [hvan j c hc x hx, smul_zero, Pi.zero_apply])
  have hsum : (∑ j : Fin n, (faceIntegral j.succ (b j.succ) -
      faceIntegral j.succ (a j.succ))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hlateral _ _ (by simp), hlateral _ _ (by simp), sub_zero]
  have heq : faceIntegral 0 (b 0) = faceIntegral 0 (a 0) := by
    have hboundary : (∑ i, (faceIntegral i (b i) - faceIntegral i (a i))) = 0 := by
      simpa only [TauCeti.boxBoundarySum_def]
        using hstokes.symm
    rwa [Fin.sum_univ_succ, hsum, add_zero, sub_eq_zero] at hboundary
  have hface c (hc : c ∈ ({a 0, b 0} : Set ℝ)) :
      (∫ x in Icc (a ∘ Fin.succ) (b ∘ Fin.succ), α (Fin.cons c x) (Fin.tail eR)) =
      ∫ x in Icc (a ∘ Fin.succ) (b ∘ Fin.succ), f (H (Fin.cons c x)) *
        (Matrix.of fun j ↦ fderiv ℝ (fun y ↦ H (Fin.cons c y)) x (Pi.single j 1)).det := by
    refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    have hh := (hH _ (insertNth_endpoint_mem_Icc hab_le 0 c hc x hx)).differentiableAt (by simp)
    simpa only [Fin.insertNth_zero', Fin.removeNth_zero] using
      pullback_det_apply_face (f := f) 0 c x hh
  simp only [faceIntegral, Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero,
    Fin.insertNth_zero', Fin.removeNth_zero] at heq
  exact (hface (b 0) (by simp)).symm.trans (heq.trans (hface (a 0) (by simp)))

private theorem det_fderiv_ofReal (x : Fin n → ℝ) :
    (Matrix.of fun j ↦ fderiv ℝ (fun y : Fin n → ℝ ↦ fun i ↦ (y i : ℂ)) x
      (Pi.single j 1)).det = 1 := by
  have hd : HasFDerivAt (fun y : Fin n → ℝ ↦ fun i ↦ (y i : ℂ))
      (ContinuousLinearMap.pi fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)) x :=
    hasFDerivAt_pi.mpr fun i ↦ Complex.ofRealCLM.hasFDerivAt.comp x
      (hasFDerivAt_apply (𝕜 := ℝ) i x)
  rw [hd.fderiv]
  have hm : (Matrix.of fun j ↦ (ContinuousLinearMap.pi
      (fun i ↦ Complex.ofRealCLM.comp (ContinuousLinearMap.proj i))) (Pi.single j 1)) =
      (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [Pi.single_apply, hij, Ne.symm hij]
  rw [hm, Matrix.det_one]

private theorem contDiffAt_imaginaryDisplacement
    {v : (Fin n → ℝ) → Fin n → ℝ} {y : Fin (n + 1) → ℝ}
    (P : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ)) (hv : ContDiffAt ℝ 2 v (P y)) :
    ContDiffAt ℝ 2
      (fun z i ↦ (P z i : ℂ) + (z 0 : ℂ) * (Complex.I * (v (P z) i : ℂ))) y := by
  have hV := hv.comp y P.contDiff.contDiffAt
  refine contDiffAt_pi.mpr fun i ↦ ?_
  have hcast : ContDiff ℝ 2 (fun r : ℝ ↦ (r : ℂ)) := Complex.ofRealCLM.contDiff
  have hP : ContDiffAt ℝ 2 (fun z ↦ P z i) y := by fun_prop
  have h0 : ContDiffAt ℝ 2 (fun z : Fin (n + 1) → ℝ ↦ z 0) y := by fun_prop
  exact (hcast.contDiffAt.comp y hP).add ((hcast.contDiffAt.comp y h0).mul
    (contDiffAt_const.mul (hcast.contDiffAt.comp y (contDiffAt_pi.mp hV i))))

/-- An imaginary displacement of a real box along a field tangent to every face
preserves the contour integral of a density holomorphic along the whole sweep. The
displaced integral includes the full complex Jacobian determinant. -/
theorem integral_eq_integral_mul_det_fderiv_imaginary_displacement
    {a b : Fin n → ℝ} {v : (Fin n → ℝ) → Fin n → ℝ} {f : (Fin n → ℂ) → ℂ} {t : ℝ}
    (hab : ∀ j, a j < b j) (ht : 0 < t)
    (hv : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 v x)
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
    (a := Fin.cons 0 a) (b := Fin.cons t b)
    (Fin.cases ht fun i ↦ hab i)
    (fun y hy ↦ contDiffAt_imaginaryDisplacement P (hv _ (hs y hy).2))
    (fun y hy ↦ hf _ (hs y hy).1 _ (hs y hy).2) ?_
  · have hcons (s : ℝ) : (fun x ↦ H (Fin.cons s x)) =
        fun x i ↦ (x i : ℂ) + (s : ℂ) * (Complex.I * (v x i : ℂ)) := by
      funext x i
      simp [H, P]
    have hflat : (fun x ↦ H (Fin.cons 0 x)) = fun x i ↦ (x i : ℂ) := by
      simpa using hcons 0
    let J (g : (Fin n → ℝ) → Fin n → ℂ) : ℂ :=
      ∫ x in Icc a b, f (g x) * (Matrix.of fun j ↦ fderiv ℝ g x (Pi.single j 1)).det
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
