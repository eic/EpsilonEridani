/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Box

/-!
# End-face integrals of closed forms on boxes

A closed form with vanishing lateral pullbacks has the same integral on the two
faces normal to the first coordinate. This gives invariance across the box
when the first coordinate parametrizes a deformation. The result uses
`TauCeti.integral_extDeriv_Icc`.
-/

public section

open MeasureTheory Set

namespace EpsilonEridani

variable {n : ℕ}

/-- A closed `C¹` form on a coordinate box has equal integrals on the two faces
normal to coordinate zero if its pullback to every other face vanishes. -/
theorem integral_endFace_eq_of_extDeriv_eq_zero_of_lateral
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : Fin (n + 1) → ℝ}
    {α : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] F}
    (hab_le : a ≤ b) (hα : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 α x)
    (hclosed : ∀ x ∈ Icc a b, extDeriv α x = 0)
    (hvan : ∀ (j : Fin n) (c : ℝ), c ∈ ({a j.succ, b j.succ} : Set ℝ) →
      ∀ x ∈ Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove),
        α (j.succ.insertNth c x) (j.succ.removeNth fun i ↦ (Pi.single i 1 : Fin (n + 1) → ℝ)) = 0) :
    (∫ x in Icc (a ∘ Fin.succ) (b ∘ Fin.succ),
      α (Fin.cons (b 0) x) (Fin.tail fun i : Fin (n + 1) ↦ (Pi.single i 1 : Fin (n + 1) → ℝ))) =
    ∫ x in Icc (a ∘ Fin.succ) (b ∘ Fin.succ),
      α (Fin.cons (a 0) x) (Fin.tail fun i : Fin (n + 1) ↦ (Pi.single i 1 : Fin (n + 1) → ℝ)) := by
  let eR : Fin (n + 1) → Fin (n + 1) → ℝ := fun i ↦ Pi.single i 1
  have hint : (fun x ↦ extDeriv α x eR) =ᵐ[volume.restrict (Icc a b)] (fun _ ↦ (0 : F)) :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ by simp [hclosed x hx]
  have hstokes := TauCeti.integral_extDeriv_Icc hab_le
    (ω := α) (fun x hx ↦ (hα x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hα x ⟨fun i ↦ (hx i (mem_univ i)).1.le,
      fun i ↦ (hx i (mem_univ i)).2.le⟩).differentiableAt one_ne_zero)
    ((integrable_zero _ _ _).congr hint.symm)
  rw [integral_congr_ae hint, integral_zero] at hstokes
  let faceIntegral (i : Fin (n + 1)) (c : ℝ) : F :=
    ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      (-1 : ℝ) ^ i.val • α (i.insertNth c x) (i.removeNth eR)
  have hlateral (j : Fin n) (c : ℝ) (hc : c ∈ ({a j.succ, b j.succ} : Set ℝ)) :
      faceIntegral j.succ c = 0 := by
    refine integral_eq_zero_of_ae (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_)
    simp only [Pi.zero_apply, eR, hvan j c hc x hx, smul_zero]
  have hsum : (∑ j : Fin n, (faceIntegral j.succ (b j.succ) -
      faceIntegral j.succ (a j.succ))) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hlateral _ _ (by simp), hlateral _ _ (by simp), sub_zero]
  have heq : faceIntegral 0 (b 0) = faceIntegral 0 (a 0) := by
    have hboundary : (∑ i, (faceIntegral i (b i) - faceIntegral i (a i))) = 0 := by
      simpa only [TauCeti.boxBoundarySum_def, faceIntegral, eR] using hstokes.symm
    rwa [Fin.sum_univ_succ, hsum, add_zero, sub_eq_zero] at hboundary
  simpa only [faceIntegral, eR, Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero,
    Fin.insertNth_zero', Fin.removeNth_zero] using heq

end EpsilonEridani
