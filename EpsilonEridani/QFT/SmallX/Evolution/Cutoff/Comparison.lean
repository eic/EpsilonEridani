/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.SmallX.Evolution.Cutoff.Unitarity
import EpsilonEridani.Mathematics.Analysis.ODE.MinimumPrinciple

/-!
# The comparison principle for the cut-off Balitsky-Kovchegov equation

Evolution in rapidity with the Balitsky-Kovchegov equation preserves the order of dipole amplitudes:
if `N₀ x y ≤ M₀ x y` at every pair of endpoints, the solutions that start from `N₀` and `M₀` satisfy
the same inequality at all later rapidities. This file proves this comparison principle for the
dipole kernel with a relative cut-off `ε > 0` on the daughter dipoles, `SmallX.cutoffSmallXSystem`,
at every coupling `αbar ≥ 0` and for amplitudes that satisfy the unitarity bound `0 ≤ N x y ≤ 1`. It
also shows that the solution of the linear BFKL equation lies above that of the Balitsky-Kovchegov
equation: the non-linear term slows the growth of the amplitude.

The mechanism is that the difference `D = M - N` of two solutions satisfies a linear equation with
non-negative emission terms. The brackets under the integral differ by

`(1 - N z y) D x z + (1 - M x z) D z y - D x y`,

and the coefficients `1 - N z y` and `1 - M x z`, the S-matrix elements of the daughter dipoles, are
non-negative because the amplitudes are at most one; the lower half of the unitarity bound is not
needed for sub- and supersolutions. For the linear BFKL equation both coefficients are `1`, and its
comparison principle needs no unitarity bound. A non-negative solution of the Balitsky-Kovchegov
equation is a subsolution of the BFKL equation, `SmallX.bkRhs_cutoffSmallXSystem_le_bfklKernel`, so
it stays below the BFKL solution. Both comparison principles follow from the minimum principle
`nonneg_of_forall_neg_mul_le_deriv_add_mul`. The infimum of `D` over the pairs of endpoints need not
be attained, so there is in general no pair at which `D` first vanishes.

The order on the dipole space is the pointwise order of amplitudes,
`SmallX.toAmplitude_le_toAmplitude`. The comparison principle is stated for sub- and supersolutions,
which include amplitudes that do not depend on the rapidity.

See Kovchegov, *Phys. Rev.* **D60** (1999) 034008, for the equation, and Kovchegov and Levin,
*Quantum Chromodynamics at High Energy*, CUP 2012, ch. 4, for the comparison of its solutions with
those of the BFKL equation.

## Main results

- `SmallX.le_of_le_bkRhs_of_bkRhs_le`: a subsolution that starts below a supersolution stays below
  it.
- `SmallX.monotone_cutoffBKFlow`: **the comparison principle** for the semiflow of the equation.
- `SmallX.le_of_isIntegralCurveOn_bkRhs`: the comparison principle for solutions on an interval of
  rapidities.
- `SmallX.le_of_le_bfklKernel_of_bfklKernel_le`: the comparison principle for sub- and
  supersolutions of the linear BFKL equation.
- `SmallX.monotone_bfklEvolution`: at non-negative coupling, evolution with the BFKL equation
  towards larger rapidity preserves the pointwise order.
- `SmallX.cutoffBKFlow_le_bfklFlow`: the BFKL solution dominates the Balitsky-Kovchegov solution.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open MeasureTheory Set Factorization.Evolution
open scoped NNReal

variable {αbar ε : ℝ}

/-! ### The minimum principle on the dipole space -/

/-- The minimum principle for a curve `D` in the dipole space: if at each rapidity a lower bound
`D ≥ -m` implies `∂D/∂Y ≥ Γ (-k m - D)`, then `D` stays non-negative. The term `-k m` stands for
the two daughter dipoles and `-D` for the virtual term. -/
private theorem nonneg_of_deriv {D D' : ℝ → dipoleSpace} {a b Γ k : ℝ}
    (hDc : ContinuousOn D (Icc a b)) (hD : ∀ Y ∈ Ioo a b, HasDerivAt D (D' Y) Y)
    (h : ∀ Y ∈ Ioo a b, ∀ m, 0 ≤ m → (∀ x y, -m ≤ toAmplitude (D Y) x y) →
      ∀ x y, Γ * (-(k * m) - toAmplitude (D Y) x y) ≤ toAmplitude (D' Y) x y)
    (h₀ : 0 ≤ D a) {Y : ℝ} (hY : Y ∈ Icc a b) : 0 ≤ D Y := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hDc
  rw [dipoleSpace.nonneg_iff] at h₀ ⊢
  intro x y
  refine nonneg_of_forall_neg_mul_le_deriv_add_mul
    (u := fun (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) Y ↦
      toAmplitude (D Y) p.1 p.2) (u' := fun p Y ↦ toAmplitude (D' Y) p.1 p.2)
    (c := Γ) (k := k * Γ) (C := C) (fun p ↦ ?_) (fun p Y hY ↦ ?_) (fun p Y hY ↦ ?_)
    (fun Y hY m hm hj p ↦ ?_) (fun p ↦ h₀ p.1 p.2) (x, y) hY
  · exact (continuous_apply_apply p.1 p.2).comp_continuousOn
      (toAmplitude.continuous.comp_continuousOn hDc)
  · exact (hD Y hY).toAmplitude_apply p.1 p.2
  · exact neg_le_of_abs_le ((norm_toAmplitude_apply_le (D Y) p.1 p.2).trans (hC Y hY))
  · linarith [h Y hY m hm (fun x y ↦ hj (x, y)) p.1 p.2]

/-! ### Lower bounds for the right-hand sides -/

/-- Let `N` and `M` be at most one, with norms at most `C`. Where `M - N ≥ -m`, the right-hand sides
of the Balitsky-Kovchegov equation at `M` and `N` differ at `(x, y)` by at least
`Γ (-2 (1 + C) m - (M - N) x y)`, with `Γ` the emission rate of the parent dipole. -/
private theorem mul_le_toAmplitude_bkRhs_sub (hα : 0 ≤ αbar) (hε : 0 < ε) {N M : dipoleSpace}
    (hN : ∀ x y, toAmplitude N x y ≤ 1) (hM : ∀ x y, toAmplitude M x y ≤ 1) {C : ℝ}
    (hNC : ‖N‖ ≤ C) (hMC : ‖M‖ ≤ C) {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ x y, -m ≤ toAmplitude (M - N) x y) (x y : EuclideanSpace ℝ (Fin 2)) :
    αbar / (2 * Real.pi) * cutoffEmissionRate ε *
        (-(2 * (1 + C) * m) - toAmplitude (M - N) x y) ≤
      toAmplitude (bkRhs (cutoffSmallXSystem αbar hε) M - bkRhs (cutoffSmallXSystem αbar hε) N)
        x y := by
  have hC : 0 ≤ C := (norm_nonneg N).trans hNC
  have hMi := integrable_cutoffDipoleKernel_mul_bfklBracket_sub_mul hε M x y
  have hNi := integrable_cutoffDipoleKernel_mul_bfklBracket_sub_mul hε N x y
  have hsub := hMi.sub hNi
  simp only [Pi.sub_def, ← mul_sub] at hsub
  simp only [map_sub, Pi.sub_apply] at h ⊢
  simp only [toAmplitude_bkRhs_cutoffSmallXSystem]
  rw [← mul_sub, ← integral_sub hMi hNi, mul_assoc]
  simp only [← mul_sub]
  refine mul_le_mul_of_nonneg_left
    (mul_le_integral_cutoffDipoleKernel_mul hε hsub (fun z ↦ ?_) ?_) (by positivity)
  · simp only [bfklBracket_def]
    have hNl := neg_le_of_abs_le ((norm_toAmplitude_apply_le N z y).trans hNC)
    have hMl := neg_le_of_abs_le ((norm_toAmplitude_apply_le M x z).trans hMC)
    nlinarith [mul_nonneg (sub_nonneg.2 (hN z y)) (neg_le_iff_add_nonneg.1 (h x z)),
      mul_nonneg (sub_nonneg.2 (hM x z)) (neg_le_iff_add_nonneg.1 (h z y)),
      mul_nonneg hm (neg_le_iff_add_nonneg.1 hNl), mul_nonneg hm (neg_le_iff_add_nonneg.1 hMl)]
  · rintro rfl
    simpa using (by positivity : 0 ≤ 2 * (1 + C) * m)

/-- Where `D ≥ -m`, the BFKL operator applied to `D` is at least `Γ (-2 m - D x y)` at `(x, y)`,
with `Γ` the emission rate of the parent dipole. -/
private theorem mul_le_toAmplitude_bfklKernel (hα : 0 ≤ αbar) (hε : 0 < ε) {D : dipoleSpace}
    {m : ℝ} (hm : 0 ≤ m) (h : ∀ x y, -m ≤ toAmplitude D x y) (x y : EuclideanSpace ℝ (Fin 2)) :
    αbar / (2 * Real.pi) * cutoffEmissionRate ε * (-(2 * m) - toAmplitude D x y) ≤
      toAmplitude ((cutoffSmallXSystem αbar hε).bfklKernel D) x y := by
  rw [toAmplitude_cutoffSmallXSystem_bfklKernel, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_integral_cutoffDipoleKernel_mul hε
    (integrable_cutoffDipoleKernel_mul_bfklBracket hε D x y) (fun z ↦ ?_) ?_) (by positivity)
  · rw [bfklBracket_def]
    linarith [h x z, h z y]
  · rintro rfl
    simpa using hm

/-! ### The comparison principle -/

/-- **The comparison principle for sub- and supersolutions.** Let the amplitudes `N` and `M` be
at most one on an interval `[a, b]` of rapidities. If `N` is a subsolution of the cut-off
Balitsky-Kovchegov equation, `∂N/∂Y ≤ K N - B(N, N)`, and `M` is a supersolution,
`∂M/∂Y ≥ K M - B(M, M)`, and `N ≤ M` at `a`, then `N ≤ M` on `[a, b]`. The amplitudes may be
negative: of the unitarity bound only the upper half is needed. -/
theorem le_of_le_bkRhs_of_bkRhs_le (hα : 0 ≤ αbar) (hε : 0 < ε) {N M N' M' : ℝ → dipoleSpace}
    {a b : ℝ} (hNc : ContinuousOn N (Icc a b)) (hN : ∀ Y ∈ Ioo a b, HasDerivAt N (N' Y) Y)
    (hMc : ContinuousOn M (Icc a b)) (hM : ∀ Y ∈ Ioo a b, HasDerivAt M (M' Y) Y)
    (hN' : ∀ Y ∈ Ioo a b, N' Y ≤ bkRhs (cutoffSmallXSystem αbar hε) (N Y))
    (hM' : ∀ Y ∈ Ioo a b, bkRhs (cutoffSmallXSystem αbar hε) (M Y) ≤ M' Y)
    (hNu : ∀ Y ∈ Ioo a b, ∀ x y, toAmplitude (N Y) x y ≤ 1)
    (hMu : ∀ Y ∈ Ioo a b, ∀ x y, toAmplitude (M Y) x y ≤ 1)
    (h₀ : N a ≤ M a) {Y : ℝ} (hY : Y ∈ Icc a b) : N Y ≤ M Y := by
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hNc
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hMc
  refine sub_nonneg.1 (nonneg_of_deriv (D := fun Y ↦ M Y - N Y)
    (hMc.sub hNc) (fun Y hY ↦ (hM Y hY).sub (hN Y hY))
    (fun Y hY m hm h x y ↦
      (mul_le_toAmplitude_bkRhs_sub hα hε (hNu Y hY) (hMu Y hY)
        ((hC₁ Y (Ioo_subset_Icc_self hY)).trans (le_max_left C₁ C₂))
        ((hC₂ Y (Ioo_subset_Icc_self hY)).trans (le_max_right C₁ C₂)) hm h x y).trans ?_)
    (sub_nonneg.2 h₀) hY)
  have h₁ := toAmplitude_le_toAmplitude.2 (hN' Y hY) x y
  have h₂ := toAmplitude_le_toAmplitude.2 (hM' Y hY) x y
  simp only [map_sub, Pi.sub_apply]
  linarith

/-- **The comparison principle for solutions.** If two solutions of the cut-off Balitsky-Kovchegov
equation on an interval `s` of rapidities satisfy the unitarity bound and `N ≤ M` at one rapidity
`Y₀` of `s`, then `N ≤ M` at all later rapidities of `s`. -/
theorem le_of_isIntegralCurveOn_bkRhs (hα : 0 ≤ αbar) (hε : 0 < ε) {N M : ℝ → dipoleSpace}
    {s : Set ℝ}
    (hN : IsIntegralCurveOn N (fun _ ↦ bkRhs (cutoffSmallXSystem αbar hε)) s)
    (hM : IsIntegralCurveOn M (fun _ ↦ bkRhs (cutoffSmallXSystem αbar hε)) s)
    (hs : s.OrdConnected) {Y₀ Y : ℝ} (hY₀ : Y₀ ∈ s) (hNu : N Y₀ ∈ unitaritySet)
    (hMu : M Y₀ ∈ unitaritySet) (h₀ : N Y₀ ≤ M Y₀) (hY : Y ∈ s) (hle : Y₀ ≤ Y) : N Y ≤ M Y := by
  have hsub : Icc Y₀ Y ⊆ s := hs.out hY₀ hY
  have hmem {Z : ℝ} (hZ : Z ∈ Ioo Y₀ Y) : Z ∈ s := hsub (Ioo_subset_Icc_self hZ)
  have hnhds {Z : ℝ} (hZ : Z ∈ Ioo Y₀ Y) : s ∈ nhds Z :=
    Filter.mem_of_superset (Icc_mem_nhds hZ.1 hZ.2) hsub
  exact le_of_le_bkRhs_of_bkRhs_le hα hε (hN.continuousOn.mono hsub)
    (fun Z hZ ↦ (hN Z (hmem hZ)).hasDerivAt (hnhds hZ)) (hM.continuousOn.mono hsub)
    (fun Z hZ ↦ (hM Z (hmem hZ)).hasDerivAt (hnhds hZ)) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)
    (fun _ hZ x y ↦ (mem_unitaritySet_iff.1
      (mem_unitaritySet_of_isIntegralCurveOn hα hε hN hs hY₀ hNu (hmem hZ) hZ.1.le) x y).2)
    (fun _ hZ x y ↦ (mem_unitaritySet_iff.1
      (mem_unitaritySet_of_isIntegralCurveOn hα hε hM hs hY₀ hMu (hmem hZ) hZ.1.le) x y).2)
    h₀ (right_mem_Icc.2 hle)

/-- **The comparison principle for the semiflow.** Evolution over a rapidity `Y ≥ 0` with the
cut-off Balitsky-Kovchegov equation preserves the pointwise order of the amplitudes that satisfy the
unitarity bound. -/
theorem monotone_cutoffBKFlow (hα : 0 ≤ αbar) (hε : 0 < ε) (Y : ℝ≥0) :
    Monotone (cutoffBKFlow hα hε Y) := fun N₀ M₀ h₀ ↦ by
  have h := le_of_isIntegralCurveOn_bkRhs hα hε (isIntegralCurveOn_cutoffBKFlow hα hε N₀ 0)
    (isIntegralCurveOn_cutoffBKFlow hα hε M₀ 0) ordConnected_Ici self_mem_Ici (Subtype.property _)
    (Subtype.property _) (by simpa using h₀) (mem_Ici.2 Y.coe_nonneg) Y.coe_nonneg
  simpa using h

/-- **The comparison principle for the BFKL equation.** If `N` is a subsolution of the cut-off BFKL
equation on an interval `[a, b]` of rapidities, `∂N/∂Y ≤ K N`, and `M` is a supersolution,
`∂M/∂Y ≥ K M`, and `N ≤ M` at `a`, then `N ≤ M` on `[a, b]`. The equation is linear, and no
unitarity bound is needed. -/
theorem le_of_le_bfklKernel_of_bfklKernel_le (hα : 0 ≤ αbar) (hε : 0 < ε)
    {N M N' M' : ℝ → dipoleSpace} {a b : ℝ} (hNc : ContinuousOn N (Icc a b))
    (hN : ∀ Y ∈ Ioo a b, HasDerivAt N (N' Y) Y) (hMc : ContinuousOn M (Icc a b))
    (hM : ∀ Y ∈ Ioo a b, HasDerivAt M (M' Y) Y)
    (hN' : ∀ Y ∈ Ioo a b, N' Y ≤ (cutoffSmallXSystem αbar hε).bfklKernel (N Y))
    (hM' : ∀ Y ∈ Ioo a b, (cutoffSmallXSystem αbar hε).bfklKernel (M Y) ≤ M' Y)
    (h₀ : N a ≤ M a) {Y : ℝ} (hY : Y ∈ Icc a b) : N Y ≤ M Y := by
  refine sub_nonneg.1 (nonneg_of_deriv (D := fun Y ↦ M Y - N Y)
    (hMc.sub hNc) (fun Y hY ↦ (hM Y hY).sub (hN Y hY))
    (fun Y hY m hm h x y ↦ (mul_le_toAmplitude_bfklKernel hα hε hm h x y).trans ?_)
    (sub_nonneg.2 h₀) hY)
  rw [map_sub]
  exact toAmplitude_le_toAmplitude.2 (sub_le_sub (hM' Y hY) (hN' Y hY)) x y

/-- **Evolution with the BFKL equation preserves the order.** At coupling `αbar ≥ 0` the solution
operator of the cut-off BFKL equation from `Y₀` to a rapidity `Y ≥ Y₀` preserves the pointwise order
of the amplitudes. -/
theorem monotone_bfklEvolution (hα : 0 ≤ αbar) (hε : 0 < ε) {Y₀ Y : ℝ} (hY : Y₀ ≤ Y) :
    Monotone (bfklEvolution (cutoffSmallXSystem αbar hε) Y₀ Y) := fun N₀ M₀ h₀ ↦ by
  have hsol (N : dipoleSpace) := hasDerivAt_bfklFlow (cutoffSmallXSystem αbar hε) N Y₀
  rw [← bfklFlow_apply, ← bfklFlow_apply]
  exact le_of_le_bfklKernel_of_bfklKernel_le hα hε (HasDerivAt.continuousOn fun Z _ ↦ hsol N₀ Z)
    (fun Z _ ↦ hsol N₀ Z) (HasDerivAt.continuousOn fun Z _ ↦ hsol M₀ Z) (fun Z _ ↦ hsol M₀ Z)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (by simpa using h₀) (right_mem_Icc.2 hY)

/-- **The BFKL solution dominates the Balitsky-Kovchegov solution.** If `N₀` satisfies the unitarity
bound and `N₀ ≤ M₀`, then at all later rapidities the solution of the cut-off Balitsky-Kovchegov
equation that starts from `N₀` is at most the solution of the linear equation that starts from `M₀`,
in particular for `M₀ = N₀`. No upper bound on `M₀` or on the solution of the linear equation is
needed. -/
theorem cutoffBKFlow_le_bfklFlow (hα : 0 ≤ αbar) (hε : 0 < ε) {N₀ : unitaritySet}
    {M₀ : dipoleSpace} (h₀ : N₀ ≤ M₀) {Y₀ Y : ℝ} (hY : Y₀ ≤ Y) :
    (cutoffBKFlow hα hε (Y - Y₀).toNNReal N₀ : dipoleSpace) ≤
      bfklFlow (cutoffSmallXSystem αbar hε) M₀ Y₀ Y := by
  have hN := isIntegralCurveOn_cutoffBKFlow hα hε N₀ Y₀
  have hM := hasDerivAt_bfklFlow (cutoffSmallXSystem αbar hε) M₀ Y₀
  exact le_of_le_bfklKernel_of_bfklKernel_le hα hε (hN.continuousOn.mono Icc_subset_Ici_self)
    (fun Z hZ ↦ (hN Z hZ.1.le).hasDerivAt (Ici_mem_nhds hZ.1))
    (HasDerivAt.continuousOn fun Z _ ↦ hM Z) (fun Z _ ↦ hM Z)
    (fun Z _ ↦ bkRhs_cutoffSmallXSystem_le_bfklKernel hα hε (dipoleSpace.nonneg_iff.2 fun x y ↦
      (mem_unitaritySet_iff.1 (Subtype.property _) x y).1))
    (fun _ _ ↦ le_rfl) (by simpa using h₀) (right_mem_Icc.2 hY)

end SmallX
end QFT
end EpsilonEridani
