/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.SmallX.Dipole.Amplitude
public import EpsilonEridani.QFT.SmallX.Dipole.Operator
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import TauCeti.MeasureTheory.Integral.PosSemidef

/-!
# Positive definiteness of the dipole S-matrix

The normalised real trace of two fundamental Wilson lines is a Gram kernel for the
Frobenius inner product. The dipole S-matrix of an ensemble inherits positive semidefiniteness
from this kernel, by taking expectations. We use a probability space indexing the target
configurations, requiring measurability of the dipole observables on that probability space.

For nonzero colour dimension the averaged kernel has unit diagonal. Consequently the
averaged amplitude takes values in `[0, 2]`, and admissibility is equivalent to entrywise
non-negativity of the averaged kernel. The latter is a separate physical condition on the
ensemble (for the dipole convention see Kovchegov and Levin, *Quantum Chromodynamics at High
Energy*, CUP 2012, ch. 4).

The Kolmogorov construction of `TauCeti.Analysis.PositiveDefinite.Kernel.Kolmogorov` furthermore
identifies the dipole amplitude with half the squared distance between the canonical feature
vectors of its S-matrix.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.SmallX

open Matrix MeasureTheory
open scoped InnerProductSpace Matrix.Norms.Frobenius ComplexOrder

variable {Nc : ℕ}

/-- The dipole operator is the real part of the normalised Frobenius inner product of the
Wilson lines at its endpoints. -/
theorem dipoleS_eq_re_frobenius_inner (U : WilsonConfiguration Nc)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    dipoleS U x y = (Nc : ℝ)⁻¹ *
      (⟪(U x : Matrix (Fin Nc) (Fin Nc) ℂ), (U y : Matrix (Fin Nc) (Fin Nc) ℂ)⟫_ℂ).re := by
  rw [dipoleS_comm U x y, dipoleS_def, frobenius_inner_eq_trace_conjTranspose_mul,
    star_eq_conjTranspose, trace_mul_comm]

/-- For every Wilson-line configuration the real dipole S-matrix is positive semidefinite,
including when the transverse plane is used as the full index type. -/
theorem posSemidef_dipoleS (U : WilsonConfiguration Nc) : (Matrix.of (dipoleS U)).PosSemidef := by
  let v (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin Nc) (Fin Nc) ℂ := U x
  have h := (posSemidef_gram ℂ v).map_re.smul (a := (Nc : ℝ)⁻¹) (by positivity)
  convert h using 1
  ext x y
  simp [dipoleS_eq_re_frobenius_inner, v]

section Average

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {U : Ω → WilsonConfiguration Nc}

/-- Almost everywhere strongly measurable random Wilson lines at two endpoints give an
almost everywhere strongly measurable dipole observable. -/
theorem aestronglyMeasurable_dipoleS {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : AEStronglyMeasurable (fun ω => (U ω x : Matrix (Fin Nc) (Fin Nc) ℂ)) μ)
    (hy : AEStronglyMeasurable (fun ω => (U ω y : Matrix (Fin Nc) (Fin Nc) ℂ)) μ) :
    AEStronglyMeasurable (fun ω => dipoleS (U ω) x y) μ := by
  have hc : Continuous (fun p : Matrix (Fin Nc) (Fin Nc) ℂ × Matrix (Fin Nc) (Fin Nc) ℂ =>
      (Nc : ℝ)⁻¹ * (trace (p.1 * p.2ᴴ)).re) := by
    fun_prop
  simpa only [dipoleS_def, star_eq_conjTranspose, Function.comp_def] using
    (hc.comp_aestronglyMeasurable (hx.prodMk hy))

/-- An almost everywhere strongly measurable dipole observable is integrable for any finite
target measure, since its absolute value is bounded by one. -/
theorem integrable_dipoleS [IsFiniteMeasure μ] {x y : EuclideanSpace ℝ (Fin 2)}
    (h : AEStronglyMeasurable (fun ω => dipoleS (U ω) x y) μ) :
    Integrable (fun ω => dipoleS (U ω) x y) μ :=
  Integrable.of_bound h 1 (Filter.Eventually.of_forall fun ω => by
    simpa only [Real.norm_eq_abs] using abs_dipoleS_le_one (U ω) x y)

/-- The integral of the configuration-level dipole amplitude `1 - S` against an arbitrary
measure `μ` on the target configurations. When `μ` is a probability measure, this is the
ensemble-averaged forward scattering amplitude at fixed rapidity. -/
def averagedDipoleAmplitude (μ : Measure Ω) (U : Ω → WilsonConfiguration Nc)
    (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ ω, 1 - dipoleS (U ω) x y ∂μ

/-- The averaged amplitude as an integral of the configuration-level amplitude. -/
lemma averagedDipoleAmplitude_def (μ : Measure Ω) (U : Ω → WilsonConfiguration Nc)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    averagedDipoleAmplitude μ U x y = ∫ ω, 1 - dipoleS (U ω) x y ∂μ :=
  (rfl)

/-- Colour transparency survives averaging. -/
@[simp]
theorem averagedDipoleAmplitude_self [NeZero Nc] (μ : Measure Ω) (U : Ω → WilsonConfiguration Nc)
    (x : EuclideanSpace ℝ (Fin 2)) : averagedDipoleAmplitude μ U x x = 0 := by
  simp [averagedDipoleAmplitude_def]

/-- The averaged amplitude is symmetric under exchange of dipole endpoints. -/
theorem averagedDipoleAmplitude_comm (μ : Measure Ω) (U : Ω → WilsonConfiguration Nc)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    averagedDipoleAmplitude μ U x y = averagedDipoleAmplitude μ U y x := by
  simp only [averagedDipoleAmplitude_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
    congrArg (1 - ·) (dipoleS_comm (U ω) x y))

/-- The S-matrix of the averaged amplitude is the expectation of the configuration-level
S-matrix. Normalisation of the target probability law is essential here. -/
theorem dipoleSMatrix_averagedDipoleAmplitude_apply [IsProbabilityMeasure μ]
    {x y : EuclideanSpace ℝ (Fin 2)}
    (h : AEStronglyMeasurable (fun ω => dipoleS (U ω) x y) μ) :
    dipoleSMatrix (averagedDipoleAmplitude μ U) x y = ∫ ω, dipoleS (U ω) x y ∂μ := by
  rw [dipoleSMatrix_apply, averagedDipoleAmplitude_def,
    integral_sub (integrable_const _) (integrable_dipoleS h)]
  simp

/-- Averaging over a target preserves positive semidefiniteness of its dipole S-matrix.
Every finite principal submatrix is an entrywise integral of positive-semidefinite matrices. -/
theorem posSemidef_dipoleSMatrix_averagedDipoleAmplitude [IsProbabilityMeasure μ]
    (h : ∀ x y, AEStronglyMeasurable (fun ω => dipoleS (U ω) x y) μ) :
    (dipoleSMatrix (averagedDipoleAmplitude μ U)).PosSemidef := by
  apply posSemidef_iff_submatrix_finset.mpr
  intro s
  have hpos := TauCeti.posSemidef_integral
    (M := fun ω => (Matrix.of (dipoleS (U ω))).submatrix (Subtype.val : s → _) Subtype.val)
    (Filter.Eventually.of_forall fun ω => (posSemidef_dipoleS (U ω)).submatrix _)
    (fun i j => integrable_dipoleS (h i j))
  convert hpos using 1
  ext i j
  simpa only [submatrix_apply, of_apply] using
    dipoleSMatrix_averagedDipoleAmplitude_apply (h i j)

/-- The averaged amplitude lies in `[0, 2]`, by the bounds on the configuration-level
amplitude and normalisation of the target probability law. -/
theorem averagedDipoleAmplitude_mem_Icc (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → WilsonConfiguration Nc) (x y : EuclideanSpace ℝ (Fin 2)) :
    averagedDipoleAmplitude μ U x y ∈ Set.Icc 0 2 := by
  rw [averagedDipoleAmplitude_def]
  refine ⟨integral_nonneg fun ω => (one_sub_dipoleS_mem_Icc (U ω) x y).1, ?_⟩
  calc
    (∫ ω, 1 - dipoleS (U ω) x y ∂μ) ≤ ∫ _ : Ω, (2 : ℝ) ∂μ :=
      integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun ω => (one_sub_dipoleS_mem_Icc (U ω) x y).1)
        (integrable_const _) (Filter.Eventually.of_forall fun ω =>
          (one_sub_dipoleS_mem_Icc (U ω) x y).2)
    _ = 2 := by simp

/-- The only additional condition needed for admissibility of a probability-averaged dipole
amplitude is entrywise non-negativity of its averaged S-matrix. -/
theorem isAdmissible_averagedDipoleAmplitude_iff [NeZero Nc] [IsProbabilityMeasure μ]
    (h : ∀ x y, AEStronglyMeasurable (fun ω => dipoleS (U ω) x y) μ) :
    IsAdmissible (averagedDipoleAmplitude μ U) ↔ ∀ x y, 0 ≤ ∫ ω, dipoleS (U ω) x y ∂μ := by
  constructor
  · intro hN x y
    rw [← dipoleSMatrix_averagedDipoleAmplitude_apply (h x y), dipoleSMatrix_apply]
    exact sub_nonneg.mpr (hN.le_one x y)
  · intro hS
    refine ⟨averagedDipoleAmplitude_self μ U, posSemidef_dipoleSMatrix_averagedDipoleAmplitude h,
      fun x y => sub_nonneg.mp ?_⟩
    rw [← dipoleSMatrix_apply, dipoleSMatrix_averagedDipoleAmplitude_apply (h x y)]
    exact hS x y

end Average

/-- A dipole amplitude with positive-semidefinite S-matrix and colour transparency at two
endpoints is half the squared distance between their canonical Kolmogorov feature vectors. -/
theorem norm_kolmogorovFeature_sub_sq_dipoleSMatrix {α : Type*} {N : α → α → ℝ}
    (hS : (dipoleSMatrix N).PosSemidef) {x y : α} (hx : N x x = 0) (hy : N y y = 0) :
    ‖hS.kolmogorovFeature x - hS.kolmogorovFeature y‖ ^ 2 = 2 * N x y := by
  rw [hS.norm_kolmogorovFeature_sub_sq]
  simp [dipoleSMatrix_apply, hx, hy]
  ring

end EpsilonEridani.QFT.SmallX
