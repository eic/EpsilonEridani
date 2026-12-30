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
non-negative by the unitarity bound. For the difference of a BFKL and a Balitsky-Kovchegov solution
the coefficients are `1`, and the pairing of the non-negative amplitude `N` with itself adds a
non-negative source. The claim then follows from the minimum principle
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
`D ≥ -m` implies `∂D/∂Y ≥ Γ (-2 m - D)`, then `D` stays non-negative. The two terms `-m` stand for
the two daughter dipoles and `-D` for the virtual term. -/
private theorem nonneg_of_deriv {D D' : ℝ → dipoleSpace} {a b Γ : ℝ}
    (hD : ∀ Y ∈ Icc a b, HasDerivWithinAt D (D' Y) (Icc a b) Y)
    (h : ∀ Y ∈ Ioo a b, ∀ m, 0 ≤ m → (∀ x y, -m ≤ toAmplitude (D Y) x y) →
      ∀ x y, Γ * (-(2 * m) - toAmplitude (D Y) x y) ≤ toAmplitude (D' Y) x y)
    (h₀ : 0 ≤ D a) {Y : ℝ} (hY : Y ∈ Icc a b) : 0 ≤ D Y := by
  have hDc : ContinuousOn D (Icc a b) := fun Y hY ↦ (hD Y hY).continuousWithinAt
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hDc
  rw [← toAmplitude_le_toAmplitude, map_zero] at h₀ ⊢
  intro x y
  refine nonneg_of_forall_neg_mul_le_deriv_add_mul
    (u := fun (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) Y ↦
      toAmplitude (D Y) p.1 p.2) (u' := fun p Y ↦ toAmplitude (D' Y) p.1 p.2)
    (c := Γ) (k := 2 * Γ) (C := C) (fun p ↦ ?_) (fun p Y hY ↦ ?_) (fun p Y hY ↦ ?_)
    (fun Y hY m hm hj p ↦ ?_) (fun p ↦ h₀ p.1 p.2) (x, y) hY
  · exact (continuous_apply_apply p.1 p.2).comp_continuousOn
      (toAmplitude.continuous.comp_continuousOn hDc)
  · exact hasDerivAt_toAmplitude_apply
      ((hD Y (Ioo_subset_Icc_self hY)).hasDerivAt (Icc_mem_nhds hY.1 hY.2)) p.1 p.2
  · exact neg_le_of_abs_le ((norm_toAmplitude_apply_le (D Y) p.1 p.2).trans (hC Y hY))
  · linarith [h Y hY m hm (fun x y ↦ hj (x, y)) p.1 p.2]

/-! ### The difference of two right-hand sides -/

/-- An integral against the cut-off kernel is at least the emission rate times a constant lower
bound of the integrand. A dipole of zero size does not emit, and for it the bound must be
non-positive. -/
private theorem mul_le_integral_cutoffDipoleKernel_mul (hα : 0 ≤ αbar) (hε : 0 < ε)
    {x y : EuclideanSpace ℝ (Fin 2)} {g : EuclideanSpace ℝ (Fin 2) → ℝ} {c : ℝ}
    (hg : Integrable fun z ↦ cutoffDipoleKernel ε x y z * g z) (hc : ∀ z, c ≤ g z)
    (h₀ : x = y → c ≤ 0) :
    αbar / (2 * Real.pi) * cutoffEmissionRate ε * c ≤
      αbar / (2 * Real.pi) * ∫ z, cutoffDipoleKernel ε x y z * g z := by
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases eq_or_ne x y with rfl | hxy
  · simpa using mul_nonpos_of_nonneg_of_nonpos (cutoffEmissionRate_nonneg ε) (h₀ rfl)
  rw [← integral_cutoffDipoleKernel ε hxy, ← integral_mul_const]
  exact integral_mono ((integrable_cutoffDipoleKernel hε x y).mul_const _) hg fun z ↦
    mul_le_mul_of_nonneg_left (hc z) (cutoffDipoleKernel_nonneg ε x y z)

/-- Where `M - N ≥ -m`, the right-hand sides of the Balitsky-Kovchegov equation at `M` and `N`
differ at `(x, y)` by at least `Γ (-2 m - (M - N) x y)`, with `Γ` the emission rate of the parent
dipole. -/
private theorem mul_le_toAmplitude_bkRhs_sub (hα : 0 ≤ αbar) (hε : 0 < ε) {N M : dipoleSpace}
    (hN : N ∈ unitaritySet) (hM : M ∈ unitaritySet) {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ x y, -m ≤ toAmplitude (M - N) x y) (x y : EuclideanSpace ℝ (Fin 2)) :
    αbar / (2 * Real.pi) * cutoffEmissionRate ε * (-(2 * m) - toAmplitude (M - N) x y) ≤
      toAmplitude (bkRhs (cutoffSmallXSystem αbar hε) M - bkRhs (cutoffSmallXSystem αbar hε) N)
        x y := by
  rw [mem_unitaritySet_iff] at hN hM
  have hint (P : dipoleSpace) : Integrable fun z ↦ cutoffDipoleKernel ε x y z *
      (bfklBracket (toAmplitude P) x y z - toAmplitude P x z * toAmplitude P z y) := by
    simp only [mul_sub]
    exact (integrable_cutoffDipoleKernel_mul_bfklBracket hε P x y).sub
      (integrable_cutoffDipoleKernel_mul_toAmplitude_mul hε P P x y)
  have hsub := (hint M).sub (hint N)
  simp only [Pi.sub_def, ← mul_sub] at hsub
  simp only [map_sub, Pi.sub_apply] at h ⊢
  simp only [toAmplitude_bkRhs_cutoffSmallXSystem]
  rw [← mul_sub, ← integral_sub (hint M) (hint N)]
  simp only [← mul_sub]
  refine mul_le_integral_cutoffDipoleKernel_mul hα hε hsub (fun z ↦ ?_) ?_
  · simp only [bfklBracket_def]
    nlinarith [mul_nonneg (sub_nonneg.2 (hN z y).2) (neg_le_iff_add_nonneg.1 (h x z)),
      mul_nonneg (sub_nonneg.2 (hM x z).2) (neg_le_iff_add_nonneg.1 (h z y)),
      mul_nonneg hm (hN z y).1, mul_nonneg hm (hM x z).1]
  · rintro rfl
    simpa using hm

/-- Where `M - N ≥ -m` and `N ≥ 0`, the right-hand side of the BFKL equation at `M` exceeds that of
the Balitsky-Kovchegov equation at `N` by at least `Γ (-2 m - (M - N) x y)` at `(x, y)`, with `Γ`
the emission rate of the parent dipole. -/
private theorem mul_le_toAmplitude_bfklKernel_sub (hα : 0 ≤ αbar) (hε : 0 < ε) {N M : dipoleSpace}
    (hN : 0 ≤ N) {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ x y, -m ≤ toAmplitude (M - N) x y) (x y : EuclideanSpace ℝ (Fin 2)) :
    αbar / (2 * Real.pi) * cutoffEmissionRate ε * (-(2 * m) - toAmplitude (M - N) x y) ≤
      toAmplitude ((cutoffSmallXSystem αbar hε).bfklKernel M -
        bkRhs (cutoffSmallXSystem αbar hε) N) x y := by
  rw [← toAmplitude_le_toAmplitude, map_zero] at hN
  have hK := integrable_cutoffDipoleKernel_mul_bfklBracket hε (M - N) x y
  have hB := integrable_cutoffDipoleKernel_mul_toAmplitude_mul hε N N x y
  have hadd := hK.add hB
  simp only [Pi.add_def, ← mul_add] at hadd
  have heq : (cutoffSmallXSystem αbar hε).bfklKernel M - bkRhs (cutoffSmallXSystem αbar hε) N =
      (cutoffSmallXSystem αbar hε).bfklKernel (M - N) +
        (cutoffSmallXSystem αbar hε).dipolePairing N N := by
    rw [bkRhs, map_sub]
    abel
  rw [heq, map_add, Pi.add_apply, Pi.add_apply, toAmplitude_cutoffSmallXSystem_bfklKernel,
    toAmplitude_cutoffSmallXSystem_dipolePairing, ← mul_add, ← integral_add hK hB]
  simp only [← mul_add]
  refine mul_le_integral_cutoffDipoleKernel_mul hα hε hadd (fun z ↦ ?_) ?_
  · rw [bfklBracket_def]
    have hNN : 0 ≤ toAmplitude N x z * toAmplitude N z y := mul_nonneg (hN x z) (hN z y)
    linarith [h x z, h z y]
  · rintro rfl
    simpa using hm

/-! ### The comparison principle -/

/-- **The comparison principle for sub- and supersolutions.** Let `N` and `M` satisfy the unitarity
bound on an interval `[a, b]` of rapidities. If `N` is a subsolution of the cut-off
Balitsky-Kovchegov equation, `∂N/∂Y ≤ K N - B(N, N)`, and `M` is a supersolution,
`∂M/∂Y ≥ K M - B(M, M)`, and `N ≤ M` at `a`, then `N ≤ M` on `[a, b]`. -/
theorem le_of_le_bkRhs_of_bkRhs_le (hα : 0 ≤ αbar) (hε : 0 < ε) {N M N' M' : ℝ → dipoleSpace}
    {a b : ℝ} (hN : ∀ Y ∈ Icc a b, HasDerivWithinAt N (N' Y) (Icc a b) Y)
    (hM : ∀ Y ∈ Icc a b, HasDerivWithinAt M (M' Y) (Icc a b) Y)
    (hN' : ∀ Y ∈ Ioo a b, N' Y ≤ bkRhs (cutoffSmallXSystem αbar hε) (N Y))
    (hM' : ∀ Y ∈ Ioo a b, bkRhs (cutoffSmallXSystem αbar hε) (M Y) ≤ M' Y)
    (hNu : ∀ Y ∈ Ioo a b, N Y ∈ unitaritySet) (hMu : ∀ Y ∈ Ioo a b, M Y ∈ unitaritySet)
    (h₀ : N a ≤ M a) {Y : ℝ} (hY : Y ∈ Icc a b) : N Y ≤ M Y := by
  refine sub_nonneg.1 (nonneg_of_deriv (D := fun Y ↦ M Y - N Y)
    (fun Y hY ↦ (hM Y hY).sub (hN Y hY))
    (fun Y hY m hm h x y ↦
      (mul_le_toAmplitude_bkRhs_sub hα hε (hNu Y hY) (hMu Y hY) hm h x y).trans ?_)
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
  exact le_of_le_bkRhs_of_bkRhs_le hα hε (hN.mono hsub) (hM.mono hsub) (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ le_rfl)
    (fun _ hZ ↦ mem_unitaritySet_of_isIntegralCurveOn hα hε hN hs hY₀ hNu (hmem hZ) hZ.1.le)
    (fun _ hZ ↦ mem_unitaritySet_of_isIntegralCurveOn hα hε hM hs hY₀ hMu (hmem hZ) hZ.1.le)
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

/-- **The BFKL solution dominates the Balitsky-Kovchegov solution.** If `N₀` satisfies the unitarity
bound and `N₀ ≤ M₀`, then at all later rapidities the solution of the cut-off Balitsky-Kovchegov
equation that starts from `N₀` is at most the solution of the linear equation that starts from `M₀`,
in particular for `M₀ = N₀`. No upper bound on `M₀` or on the solution of the linear equation is
needed. -/
theorem cutoffBKFlow_le_bfklFlow (hα : 0 ≤ αbar) (hε : 0 < ε) {N₀ : unitaritySet}
    {M₀ : dipoleSpace} (h₀ : N₀ ≤ M₀) {Y₀ Y : ℝ} (hY : Y₀ ≤ Y) :
    (cutoffBKFlow hα hε (Y - Y₀).toNNReal N₀ : dipoleSpace) ≤
      bfklFlow (cutoffSmallXSystem αbar hε) M₀ Y₀ Y := by
  have hN := (isIntegralCurveOn_cutoffBKFlow hα hε N₀ Y₀).mono
    (Icc_subset_Ici_self : Icc Y₀ Y ⊆ Ici Y₀)
  have hN₀ (Z : ℝ≥0) : 0 ≤ (cutoffBKFlow hα hε Z N₀ : dipoleSpace) := by
    rw [← toAmplitude_le_toAmplitude, map_zero]
    exact fun x y ↦ (mem_unitaritySet_iff.1 (Subtype.property _) x y).1
  refine sub_nonneg.1 (nonneg_of_deriv (D := fun Y ↦
    bfklFlow (cutoffSmallXSystem αbar hε) M₀ Y₀ Y - cutoffBKFlow hα hε (Y - Y₀).toNNReal N₀)
    (fun Z hZ ↦ (hasDerivAt_bfklFlow _ M₀ Y₀ Z).hasDerivWithinAt.sub (hN Z hZ))
    (fun Z _ m hm h ↦ mul_le_toAmplitude_bfklKernel_sub hα hε (hN₀ _) hm h)
    (sub_nonneg.2 (by simpa using h₀)) (right_mem_Icc.2 hY))

end SmallX
end QFT
end EpsilonEridani
