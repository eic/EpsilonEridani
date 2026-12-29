/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Kinematics
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Matrix

/-!
# Regularity of GTMD correlators

For fixed parton species, link path, renormalisation scale and rapidity, a GTMD correlator is a
function of `GTMD.Kinematics`. The analytic assumptions concern both transverse slices and the
joint physical domain. In particular, continuity at zero transverse transfer controls the forward
restriction, while local integrability alone gives no convergence of an integral over the entire
transverse plane.

For a helicity matrix with a self-adjoint insertion, `IsHermitianCorrelator` records longitudinal
support and the conjugate-transpose law under exchange of the hadrons. The separation of these
conditions from `Regularity` follows `VectorTmd.assumptions_iff`. The exchange law is the one in
Meissner, Metz and Schlegel, JHEP **08** (2009) 056, Eq. (2.23) (arXiv:0906.5323).
-/

public section

namespace EpsilonEridani.Particles.Parton.GTMD

open MeasureTheory
open scoped BigOperators ComplexConjugate Matrix Matrix.Norms.Elementwise

/-- Analytic assumptions on a GTMD correlator or one of its projections, at fixed external
parameters. Transverse slice conditions are required at every physical pair `(x, ξ)`. -/
structure Regularity {E : Type*} [NormedAddCommGroup E] (W : Kinematics → E) : Prop where
  /-- The parton-momentum slice is almost everywhere strongly measurable. -/
  aestronglyMeasurable_kT : ∀ x ξ ΔT, |x| ≤ 1 → |ξ| < 1 →
    AEStronglyMeasurable (fun kT : Transverse => W ⟨x, ξ, kT, ΔT⟩) volume
  /-- The momentum-transfer slice is almost everywhere strongly measurable. -/
  aestronglyMeasurable_deltaT : ∀ x ξ kT, |x| ≤ 1 → |ξ| < 1 →
    AEStronglyMeasurable (fun ΔT : Transverse => W ⟨x, ξ, kT, ΔT⟩) volume
  /-- Joint local integrability in `(x, ξ, kT, ΔT)` with product Lebesgue measure on the physical
  domain. -/
  locallyIntegrableOn : LocallyIntegrableOn
    (fun p : ℝ × ℝ × Transverse × Transverse => W ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩)
    {p | |p.1| ≤ 1 ∧ |p.2.1| < 1} volume
  /-- The transfer slice is continuous at `ΔT = 0`. -/
  continuousAt_deltaT_zero : ∀ x ξ kT, |x| ≤ 1 → |ξ| < 1 →
    ContinuousAt (fun ΔT : Transverse => W ⟨x, ξ, kT, ΔT⟩) 0

namespace Regularity

variable {E : Type*} [NormedAddCommGroup E] {W : Kinematics → E}

/-- Joint continuity on the physical domain implies GTMD regularity. Only continuity relative
to that domain is required, so this applies to families extended by zero outside it. -/
theorem of_continuousOn
    (h : ContinuousOn
      (fun p : ℝ × ℝ × Transverse × Transverse => W ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩)
      {p | |p.1| ≤ 1 ∧ |p.2.1| < 1}) : Regularity W := by
  have hdelta (x ξ : ℝ) (kT : Transverse) (hx : |x| ≤ 1) (hξ : |ξ| < 1) :
      Continuous (fun ΔT : Transverse => W ⟨x, ξ, kT, ΔT⟩) := by
    have hs : Continuous (fun ΔT : Transverse => (x, ξ, kT, ΔT)) := by fun_prop
    exact h.comp_continuous hs fun _ => ⟨hx, hξ⟩
  refine ⟨?_, fun x ξ kT hx hξ => (hdelta x ξ kT hx hξ).aestronglyMeasurable, ?_,
    fun x ξ kT hx hξ => (hdelta x ξ kT hx hξ).continuousAt⟩
  · intro x ξ ΔT hx hξ
    have hs : Continuous (fun kT : Transverse => (x, ξ, kT, ΔT)) := by fun_prop
    exact (h.comp_continuous hs fun _ => ⟨hx, hξ⟩).aestronglyMeasurable
  · have hx : Continuous (fun p : ℝ × ℝ × Transverse × Transverse => |p.1|) := by fun_prop
    have hξ : Continuous (fun p : ℝ × ℝ × Transverse × Transverse => |p.2.1|) := by fun_prop
    exact h.locallyIntegrableOn ((isClosed_le hx continuous_const).measurableSet.inter
      (isOpen_lt hξ continuous_const).measurableSet)

/-- The zero correlator is regular. -/
theorem zero : Regularity (0 : Kinematics → E) :=
  of_continuousOn continuousOn_const

/-- The sum of two regular correlators is regular. -/
theorem add {V : Kinematics → E} (hW : Regularity W) (hV : Regularity V) :
    Regularity (W + V) where
  aestronglyMeasurable_kT x ξ ΔT hx hξ :=
    (hW.aestronglyMeasurable_kT x ξ ΔT hx hξ).add (hV.aestronglyMeasurable_kT x ξ ΔT hx hξ)
  aestronglyMeasurable_deltaT x ξ kT hx hξ :=
    (hW.aestronglyMeasurable_deltaT x ξ kT hx hξ).add (hV.aestronglyMeasurable_deltaT x ξ kT hx hξ)
  locallyIntegrableOn := hW.locallyIntegrableOn.add hV.locallyIntegrableOn
  continuousAt_deltaT_zero x ξ kT hx hξ :=
    (hW.continuousAt_deltaT_zero x ξ kT hx hξ).add (hV.continuousAt_deltaT_zero x ξ kT hx hξ)

/-- A finite sum of regular correlators is regular. -/
theorem sum {α : Type*} (s : Finset α) {V : α → Kinematics → E}
    (hV : ∀ a ∈ s, Regularity (V a)) : Regularity (∑ a ∈ s, V a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero : Regularity (0 : Kinematics → E))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hV a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hV b (Finset.mem_insert_of_mem hb))

/-- Continuous linear projections preserve regularity, including the joint local integrability
required of a momentum-space correlator. -/
theorem continuousLinearMap_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (h : Regularity W) (L : E →L[𝕜] F) : Regularity (L ∘ W) where
  aestronglyMeasurable_kT x ξ ΔT hx hξ :=
    L.continuous.comp_aestronglyMeasurable (h.aestronglyMeasurable_kT x ξ ΔT hx hξ)
  aestronglyMeasurable_deltaT x ξ kT hx hξ :=
    L.continuous.comp_aestronglyMeasurable (h.aestronglyMeasurable_deltaT x ξ kT hx hξ)
  locallyIntegrableOn := L.locallyIntegrableOn_comp h.locallyIntegrableOn
  continuousAt_deltaT_zero x ξ kT hx hξ :=
    L.continuous.continuousAt.comp (h.continuousAt_deltaT_zero x ξ kT hx hξ)

/-- Every entry of a regular GTMD helicity matrix is regular. -/
theorem matrix_apply {ι κ : Type*} [Fintype ι] [Fintype κ] {W : Kinematics → Matrix ι κ ℂ}
    (h : Regularity W) (i : ι) (j : κ) : Regularity (fun K => W K i j) :=
  h.continuousLinearMap_comp (Matrix.entryContinuousLinearMap ℂ ℂ i j)

end Regularity

/-- A finite GTMD helicity matrix is regular exactly when all its entries are regular. -/
theorem regularity_matrix_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    {W : Kinematics → Matrix ι κ ℂ} : Regularity W ↔ ∀ i j, Regularity (fun K => W K i j) := by
  classical
  refine ⟨Regularity.matrix_apply, fun h => ?_⟩
  have hW : (∑ i, ∑ j, fun K => Matrix.single i j (W K i j)) = W := by
    ext K : 1
    simp only [Finset.sum_apply]
    exact Matrix.sum_sum_single (W K)
  rw [← hW]
  exact Regularity.sum _ fun i _ =>
    Regularity.sum _ fun j _ =>
      (h i j).continuousLinearMap_comp (Matrix.singleContinuousLinearMap ℂ i j)

/-- Longitudinal support and the exchange law are hypotheses on an abstract GTMD helicity-matrix
family `W`. For `GTMD.regularQuarkCorrelatorMatrix`, deriving support in `|x| ≤ 1` requires a
spectral condition on intermediate states beyond the data of the operator construction.

The operator-level counterpart of the exchange law is
`GTMD.regularQuarkCorrelatorMatrix_swap_ofMomenta`. To obtain the family-level law from it requires
the frame `transversePart (p + p') = 0`, a self-adjoint insertion `chiralAdjoint A = A`, and
hadron states indexed by momentum so that exchanging the states evaluates the same family at
the reversed kinematics. -/
structure IsHermitianCorrelator {ι : Type*} (W : Kinematics → Matrix ι ι ℂ) : Prop where
  /-- At physical skewness, the correlator vanishes outside the quark and antiquark range. -/
  supportX : ∀ K, |K.skewness| < 1 → 1 < |K.x| → W K = 0
  /-- Exchanging the incoming and outgoing states conjugate-transposes the helicity matrix. -/
  reverse_eq_conjTranspose : ∀ K, K.IsPhysical → W K.reverse = (W K)ᴴ

namespace IsHermitianCorrelator

variable {ι : Type*} {W : Kinematics → Matrix ι ι ℂ}

/-- The exchange law extends to all longitudinal fractions at physical skewness by support. -/
theorem reverse_eq_conjTranspose_of_abs_skewness_lt_one (h : IsHermitianCorrelator W)
    {K : Kinematics} (hξ : |K.skewness| < 1) : W K.reverse = (W K)ᴴ := by
  by_cases hx : |K.x| ≤ 1
  · exact h.reverse_eq_conjTranspose K ⟨hx, hξ⟩
  · have hx' : 1 < |K.x| := lt_of_not_ge hx
    rw [h.supportX K hξ hx', h.supportX K.reverse (by simpa using hξ) (by simpa using hx')]
    simp

/-- At physical skewness, exchange conjugates the entry with the helicity indices interchanged. -/
theorem reverse_apply_eq_conj (h : IsHermitianCorrelator W) {K : Kinematics}
    (hξ : |K.skewness| < 1) (i j : ι) : W K.reverse i j = conj (W K j i) := by
  rw [h.reverse_eq_conjTranspose_of_abs_skewness_lt_one hξ, Matrix.conjTranspose_apply,
    starRingEnd_apply]

/-- At physical skewness, exchanging the hadrons conjugates a helicity-diagonal entry. -/
theorem reverse_apply_self_eq_conj (h : IsHermitianCorrelator W) {K : Kinematics}
    (hξ : |K.skewness| < 1) (i : ι) : W K.reverse i i = conj (W K i i) :=
  h.reverse_apply_eq_conj hξ i i

/-- At zero skewness and zero transverse transfer the helicity matrix is Hermitian. -/
theorem isHermitian_forward (h : IsHermitianCorrelator W) {x : ℝ} (kT : Transverse) :
    (W ⟨x, 0, kT, 0⟩).IsHermitian := by
  have hr : (⟨x, 0, kT, 0⟩ : Kinematics).reverse = ⟨x, 0, kT, 0⟩ := by
    ext <;> simp
  rw [Matrix.IsHermitian,
    ← h.reverse_eq_conjTranspose_of_abs_skewness_lt_one (K := ⟨x, 0, kT, 0⟩) (by simp), hr]

end IsHermitianCorrelator

/-- The combined physical and analytic assumptions on a helicity-matrix GTMD correlator. -/
structure Assumptions {ι : Type*} [Fintype ι] (W : Kinematics → Matrix ι ι ℂ) : Prop extends
    IsHermitianCorrelator W, Regularity W

/-- The full GTMD assumption bundle is equivalent to its physical and analytic halves. -/
theorem assumptions_iff {ι : Type*} [Fintype ι] {W : Kinematics → Matrix ι ι ℂ} :
    Assumptions W ↔ IsHermitianCorrelator W ∧ Regularity W :=
  ⟨fun h => ⟨h.toIsHermitianCorrelator, h.toRegularity⟩, fun h => ⟨h.1, h.2⟩⟩

end EpsilonEridani.Particles.Parton.GTMD
