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
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Box
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
import TauCeti.Analysis.Calculus.ContDiff.IsOpen
import TauCeti.Analysis.Calculus.DifferentialForm.Box
import TauCeti.Analysis.Calculus.DifferentialForm.Coordinates
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.MeasureTheory.Constructions.Pi.Restriction
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# End-face integrals of closed forms on boxes

A closed form with vanishing lateral pullbacks has the same integral on the two
faces normal to the first coordinate. This gives invariance across the box
when the first coordinate parametrizes a deformation. The boundary sum also
vanishes for the pullback along a `C¹` map when the form is `C¹` and closed on
an open neighborhood of the image.

The boundary vanishing results use TauCeti's Stokes theorem on a coordinate box,
`TauCeti.integral_extDeriv_Icc`. The `C¹` pullback result also uses TauCeti's smooth
approximation theorem `ContDiffOn.exists_contDiff_norm_sub_lt_and_norm_fderiv_sub_lt`,
which approximates the map and its first derivative uniformly on the box.
-/

public section

open ContinuousAlternatingMap Filter MeasureTheory Set
open scoped Topology

namespace EpsilonEridani

variable {n : ℕ}

/-- A form continuous on the closed box and differentiable and closed in its interior
has zero oriented boundary integral. -/
theorem boxBoundarySum_eq_zero_of_extDeriv_eq_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : Fin (n + 1) → ℝ}
    {α : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] F}
    (hab : a ≤ b) (hc : ContinuousOn α (Icc a b))
    (hd : ∀ x ∈ pi univ (fun i ↦ Ioo (a i) (b i)), DifferentiableAt ℝ α x)
    (hclosed : ∀ x ∈ pi univ (fun i ↦ Ioo (a i) (b i)), extDeriv α x = 0) :
    TauCeti.boxBoundarySum a b (fun i x ↦
      (-1 : ℝ) ^ i.val • α x (i.removeNth fun j ↦ (Pi.single j 1 : Fin (n + 1) → ℝ))) = 0 := by
  let eR : Fin (n + 1) → Fin (n + 1) → ℝ := fun i ↦ Pi.single i 1
  have hint : (fun x ↦ extDeriv α x eR) =ᵐ[volume.restrict (Icc a b)] (fun _ ↦ (0 : F)) :=
    TauCeti.ae_restrict_Icc_mem_pi_Ioo.mono fun x hx ↦ by simp [hclosed x hx]
  have hstokes := TauCeti.integral_extDeriv_Icc hab hc hd ((integrable_zero _ _ _).congr hint.symm)
  rw [integral_congr_ae hint, integral_zero] at hstokes
  exact hstokes.symm

/-- If the oriented boundary integral vanishes and each lateral face contributes zero,
the integrals on the two faces normal to coordinate zero agree. -/
theorem integral_endFace_eq_of_boxBoundarySum_eq_zero_of_lateral
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : Fin (n + 1) → ℝ}
    {α : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] F}
    (hboundary : TauCeti.boxBoundarySum a b (fun i x ↦
      (-1 : ℝ) ^ i.val • α x (i.removeNth fun j ↦ (Pi.single j 1 : Fin (n + 1) → ℝ))) = 0)
    (hvan : ∀ (j : Fin n) (c : ℝ), c ∈ ({a j.succ, b j.succ} : Set ℝ) →
      ∀ x ∈ Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove),
        α (j.succ.insertNth c x) (j.succ.removeNth fun i ↦ (Pi.single i 1 : Fin (n + 1) → ℝ)) = 0) :
    (∫ x in Icc (a ∘ Fin.succ) (b ∘ Fin.succ),
      α (Fin.cons (b 0) x) (Fin.tail fun i : Fin (n + 1) ↦ (Pi.single i 1 : Fin (n + 1) → ℝ))) =
    ∫ x in Icc (a ∘ Fin.succ) (b ∘ Fin.succ),
      α (Fin.cons (a 0) x) (Fin.tail fun i : Fin (n + 1) ↦ (Pi.single i 1 : Fin (n + 1) → ℝ)) := by
  let eR : Fin (n + 1) → Fin (n + 1) → ℝ := fun i ↦ Pi.single i 1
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
      simpa only [TauCeti.boxBoundarySum_def, faceIntegral, eR] using hboundary
    rwa [Fin.sum_univ_succ, hsum, add_zero, sub_eq_zero] at hboundary
  simpa only [faceIntegral, eR, Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero,
    Fin.insertNth_zero', Fin.removeNth_zero] using heq

/-- Boundary integrals on coordinate boxes converge under uniform convergence of the forms
on the box, provided the approximating forms are eventually continuous there. -/
theorem tendsto_boxBoundarySum_of_tendstoUniformlyOn
    {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {l : Filter ι}
    {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    {α : ι → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] F}
    {β : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] F}
    (hc : ∀ᶠ k in l, ContinuousOn (α k) (Icc a b))
    (hlim : TendstoUniformlyOn α β l (Icc a b)) :
    Tendsto (fun k ↦ TauCeti.boxBoundarySum a b (fun i x ↦
      (-1 : ℝ) ^ i.val • α k x (i.removeNth fun j ↦ (Pi.single j 1 : Fin (n + 1) → ℝ)))) l
      (𝓝 (TauCeti.boxBoundarySum a b (fun i x ↦
        (-1 : ℝ) ^ i.val • β x (i.removeNth fun j ↦ (Pi.single j 1 : Fin (n + 1) → ℝ))))) := by
  have hface (i : Fin (n + 1)) (c : ℝ) (hc' : c ∈ Icc (a i) (b i)) :
      Tendsto (fun k ↦ ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        (-1 : ℝ) ^ i.val • α k (i.insertNth c x)
          (i.removeNth fun j ↦ (Pi.single j 1 : Fin (n + 1) → ℝ))) l
      (𝓝 (∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        (-1 : ℝ) ^ i.val • β (i.insertNth c x)
          (i.removeNth fun j ↦ (Pi.single j 1 : Fin (n + 1) → ℝ)))) := by
    let L := ContinuousLinearMap.proj i ∘L
      signedRemoveNth (𝕜 := ℝ) (F := F) (fun j ↦ (Pi.single j 1 : Fin (n + 1) → ℝ))
    have hm : MapsTo (fun x ↦ i.insertNth c x)
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) (Icc a b) :=
      fun x hx ↦ Fin.insertNth_mem_Icc.mpr ⟨hc', hx⟩
    have hu := L.uniformContinuous.comp_tendstoUniformlyOn
      ((hlim.comp (fun x ↦ i.insertNth c x)).mono hm)
    have hcont := hc.mono fun k hk ↦ L.continuous.comp_continuousOn
      (hk.comp (continuous_const.finInsertNth i continuous_id).continuousOn hm)
    simpa only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      signedRemoveNth_apply, Function.comp_apply, id_eq] using
      hu.tendsto_setIntegral_of_continuousOn (μ := volume) isCompact_Icc measurableSet_Icc hcont
  simp only [TauCeti.boxBoundarySum_def]
  exact tendsto_finsetSum _ fun i _ ↦
    (hface i (b i) (right_mem_Icc.mpr (hab i))).sub (hface i (a i) (left_mem_Icc.mpr (hab i)))

/-- The pullback of a closed `C¹` form along a `C¹` map has zero oriented boundary integral
on a coordinate box when the form is closed on an open neighborhood of the image. -/
theorem boxBoundarySum_pullback_eq_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    {H : (Fin (n + 1) → ℝ) → E} (hH : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 H x)
    {U : Set E} (hU : IsOpen U) (hHU : MapsTo H (Icc a b) U)
    {ω : E → E [⋀^Fin n]→L[ℝ] F} (hω : ContDiffOn ℝ 1 ω U)
    (hclosed : ∀ z ∈ U, extDeriv ω z = 0) :
    TauCeti.boxBoundarySum a b (fun i x ↦ (-1 : ℝ) ^ i.val •
      ((ω (H x)).compContinuousLinearMap (fderiv ℝ H x))
        (i.removeNth fun j ↦ (Pi.single j 1 : Fin (n + 1) → ℝ))) =
      0 := by
  -- Use TauCeti's smooth approximation theorem for the map and derivative on the box.
  obtain ⟨V, hV, hKV, hHV⟩ := TauCeti.exists_isOpen_superset_contDiffOn (by simp) hH
  choose G hG hclose using fun k : ℕ ↦
    hHV.exists_contDiff_norm_sub_lt_and_norm_fderiv_sub_lt hV isCompact_Icc hKV
      (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  have hunif : TendstoUniformlyOn (fun k x ↦ (G k x, fderiv ℝ (G k) x))
      (fun x ↦ (H x, fderiv ℝ H x)) atTop (Icc a b) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with k hk x hx
    rw [dist_comm, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨(hclose k x hx).1.trans hk, (hclose k x hx).2.trans hk⟩
  have hval : TendstoUniformlyOn G H atTop (Icc a b) :=
    uniformContinuous_fst.comp_tendstoUniformlyOn hunif
  have hc := hHV.continuousOn.mono hKV
  have hGmaps := hval.eventually_mapsTo_of_isOpen isCompact_Icc hc hU hHU
  -- Pullback depends continuously on the form value and the derivative of the map.
  let P (p : E × ((Fin (n + 1) → ℝ) →L[ℝ] E)) :=
    (ω p.1).compContinuousLinearMap p.2
  have hP (z : E × ((Fin (n + 1) → ℝ) →L[ℝ] E)) (hz : z.1 ∈ U) :
      ContinuousAt P z := by
    have hL := (contDiff_compContinuousLinearMapCLM (𝕜 := ℝ) (E := Fin (n + 1) → ℝ)
      (F := E) (G := F) (ι := Fin n) 0 (by simp)).continuous
    exact (hL.continuousAt.comp continuous_snd.continuousAt).clm_apply
      ((hω.continuousOn.continuousAt (hU.mem_nhds hz)).comp continuous_fst.continuousAt)
  have hpair := hc.prodMk ((hHV.continuousOn_fderiv_of_isOpen hV le_rfl).mono hKV)
  have hlim := (isCompact_Icc.image_of_continuousOn hpair).comp_tendstoUniformlyOn
    (g := P) (by rintro _ ⟨x, hx, rfl⟩; exact hP _ (hHU hx)) hunif
  -- Stokes applies to each smooth approximant whose image stays in the open set.
  have hinterior : (pi univ fun i ↦ Ioo (a i) (b i)) ⊆ Icc a b :=
    fun _ hx ↦ Ioo_subset_Icc_self (pi_univ_Ioo_subset a b hx)
  have hG₂ (k : ℕ) : ContDiff ℝ 2 (G k) := (hG k).of_le (by simp)
  have hreg (k : ℕ) (hk : MapsTo (G k) (Icc a b) U) (x : Fin (n + 1) → ℝ) (hx : x ∈ Icc a b) :
      ContDiffAt ℝ 1 (fun y ↦ P (G k y, fderiv ℝ (G k) y)) x :=
    (hG₂ k).contDiffAt.differentialForm_pullback
      (hω.contDiffAt (hU.mem_nhds (hk hx)))
  have hlimBoundary := tendsto_boxBoundarySum_of_tendstoUniformlyOn hab
    (hGmaps.mono fun k hk x hx ↦ (hreg k hk x hx).continuousAt.continuousWithinAt) hlim
  refine tendsto_nhds_unique_of_eventuallyEq hlimBoundary tendsto_const_nhds ?_
  filter_upwards [hGmaps] with k hk
  refine boxBoundarySum_eq_zero_of_extDeriv_eq_zero hab
    (fun x hx ↦ (hreg k hk x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hreg k hk x (hinterior hx)).differentiableAt one_ne_zero) ?_
  intro x hx
  have hmem := hk (hinterior hx)
  have hωx := hω.contDiffAt (hU.mem_nhds hmem)
  simp only [P]
  rw [extDeriv_pullback (hωx.differentiableAt one_ne_zero)
    (hG₂ k).contDiffAt (by simp), hclosed _ hmem, ← compContinuousLinearMapCLM_apply,
    _root_.map_zero]

end EpsilonEridani
