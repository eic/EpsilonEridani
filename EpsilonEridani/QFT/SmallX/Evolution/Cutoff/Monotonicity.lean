/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.SmallX.Evolution.Cutoff.Comparison
import TauCeti.Analysis.Calculus.Deriv.Growth

/-!
# Monotonicity in rapidity and the approach to the black disc

This file studies how solutions of the Balitsky-Kovchegov equation behave as the rapidity grows,
for the dipole kernel with a relative cut-off `ε > 0` on the daughter dipoles,
`SmallX.cutoffSmallXSystem`, and amplitudes that satisfy the unitarity bound `0 ≤ N x y ≤ 1`.

The amplitude grows with rapidity at every pair of endpoints exactly when the initial amplitude `N₀`
is a subsolution, `K N₀ - B(N₀, N₀) ≥ 0`. Growth and the unitarity bound together make the amplitude
converge at every pair of endpoints. Whenever a solution converges in this sense, monotone or not,
its limit `L` is a fixed point: the integral

`∫ d²z K_ε(x, y, z) (L x z + L z y - L x y - L x z L z y)`

vanishes at all `x` and `y`. The convergence is pointwise and not in the supremum norm, so the limit
is a function of the endpoints that need not lie in the dipole space. The black disc
`SmallX.blackDisc`, which is discontinuous on the diagonal, is a fixed point of this kind.

In terms of the S-matrix `S = 1 - N`, a fixed point is an amplitude for which `S x y` is the average
of `S x z S z y` over the emission point `z`. An upper bound `S ≤ q` on all non-degenerate dipoles
thus improves to `S ≤ q ^ 2`, and if `q < 1` then `S = 0`. Among the measurable, colour transparent
amplitudes with `N ≤ 1`, the black disc is therefore the only fixed point that is bounded below by a
positive constant on the non-degenerate dipoles.
This does not show that every growing solution tends to the black disc: amplitudes in the dipole
space are small for small dipoles, and a lower bound on the limit is a hypothesis here.

An amplitude is a subsolution if `S x z S z y ≤ S x y` for all positions, that is, if `-log S`
satisfies the triangle inequality. An example is `N x y = 1 - exp (-κ ‖x - y‖)`. The
Golec-Biernat-Wüsthoff amplitude `N x y = 1 - exp (-Q_s² ‖x - y‖² / 4)` is not a subsolution, for
any saturation scale `Q_s ≠ 0`, as long as `ε < 1 / √2`: the squared sizes of the daughter dipoles
add up to less than that of the parent when the gluon is emitted into the disc that has the parent
as a diameter, and for large parents these emissions dominate and reduce the amplitude. The
condition on `ε` says that the cut-off does not exclude this whole disc.

See Kovchegov, *Phys. Rev.* **D60** (1999) 034008, for the equation, Golec-Biernat and Wüsthoff,
*Phys. Rev.* **D59** (1998) 014017, for their amplitude, and Kovchegov and Levin, *Quantum
Chromodynamics at High Energy*, CUP 2012, ch. 4, for the black-disc limit.

## Main results

- `SmallX.monotone_cutoffBKFlow_apply_iff`: the solution is non-decreasing in rapidity if and only
  if the initial amplitude is a subsolution.
- `SmallX.exists_tendsto_toAmplitude_cutoffBKFlow`: the solution that starts from a subsolution
  converges pointwise.
- `SmallX.integral_cutoffDipoleKernel_mul_eq_zero_of_tendsto`: **a pointwise limit at large rapidity
  is a fixed point**.
- `SmallX.integral_cutoffDipoleKernel_mul_blackDisc` and `SmallX.eq_blackDisc_of_forall_le`: the
  black disc is a fixed point, and the only one bounded below by a positive constant off the
  diagonal; `SmallX.eq_blackDisc_of_tendsto` applies this to limits of solutions.
- `SmallX.bkRhs_cutoffSmallXSystem_nonneg_of_mul_le`: a sufficient condition for a subsolution, with
  the example `SmallX.exists_mem_unitaritySet_bkRhs_nonneg`.
- `SmallX.not_bkRhs_golecBiernatWusthoffDipole_nonneg`: the Golec-Biernat-Wüsthoff amplitude is not
  a subsolution.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open MeasureTheory Set Filter Factorization.Evolution
open scoped NNReal Topology

variable {αbar ε : ℝ}

/-! ### Monotonicity in rapidity -/

/-- **Monotonicity in rapidity.** The solution of the cut-off Balitsky-Kovchegov equation that
starts from `N₀` is non-decreasing in rapidity at every pair of endpoints if and only if `N₀` is a
subsolution, `K N₀ - B(N₀, N₀) ≥ 0`. -/
theorem monotone_cutoffBKFlow_apply_iff (hα : 0 ≤ αbar) (hε : 0 < ε) {N₀ : unitaritySet} :
    Monotone (fun Y ↦ cutoffBKFlow hα hε Y N₀) ↔
      0 ≤ bkRhs (cutoffSmallXSystem αbar hε) N₀ := by
  have hsol := isIntegralCurveOn_cutoffBKFlow hα hε N₀ 0
  simp only [sub_zero] at hsol
  constructor
  · intro h
    rw [dipoleSpace.nonneg_iff]
    intro x y
    have hd := (.comp (.proj y) (.comp (.proj x) toAmplitude) :
      dipoleSpace →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 (hsol 0 self_mem_Ici)
    have hacc : AccPt (0 : ℝ) (𝓟 (Ici 0)) := by
      rw [accPt_principal_iff_nhdsWithin, Ici_sdiff_left]
      infer_instance
    simpa using hd.nonneg_of_monotoneOn hacc fun Y _ Z _ hYZ ↦
      toAmplitude_le_toAmplitude.2 (h (Real.toNNReal_le_toNNReal hYZ)) x y
  · -- `N₀`, as a curve constant in rapidity, stays below its evolution, and evolution preserves
    -- this order.
    intro h
    have hle (Y : ℝ≥0) : N₀ ≤ cutoffBKFlow hα hε Y N₀ := by
      have := le_of_le_bkRhs_of_bkRhs_le hα hε (N := fun _ ↦ (N₀ : dipoleSpace)) (N' := fun _ ↦ 0)
        (a := 0) (b := Y) continuousOn_const (fun _ _ ↦ hasDerivAt_const _ (N₀ : dipoleSpace))
        (hsol.continuousOn.mono Icc_subset_Ici_self)
        (fun Z hZ ↦ (hsol Z hZ.1.le).hasDerivAt (Ici_mem_nhds hZ.1)) (fun _ _ ↦ h)
        (fun _ _ ↦ le_rfl) (fun _ _ x y ↦ (mem_unitaritySet_iff.1 N₀.property x y).2)
        (fun _ _ x y ↦ (mem_unitaritySet_iff.1 (Subtype.property _) x y).2) (by simp)
        (right_mem_Icc.2 Y.coe_nonneg)
      simpa using this
    intro Y Z hYZ
    obtain ⟨W, rfl⟩ := exists_add_of_le hYZ
    simpa only [Flow.map_add] using monotone_cutoffBKFlow hα hε Y (hle W)

/-! ### The limit of large rapidity -/

/-- **Convergence at large rapidity.** The solution of the cut-off Balitsky-Kovchegov equation that
starts from a subsolution converges at every pair of endpoints as the rapidity tends to infinity,
and stays below its limit. The topology on amplitudes is that of pointwise convergence. -/
theorem exists_tendsto_toAmplitude_cutoffBKFlow (hα : 0 ≤ αbar) (hε : 0 < ε) {N₀ : unitaritySet}
    (h₀ : 0 ≤ bkRhs (cutoffSmallXSystem αbar hε) N₀) :
    ∃ L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ,
      Tendsto (fun Y ↦ toAmplitude (cutoffBKFlow hα hε Y N₀)) atTop (𝓝 L) ∧
        ∀ Y, toAmplitude (cutoffBKFlow hα hε Y N₀) ≤ L := by
  have hmono : Monotone fun Y ↦ toAmplitude (cutoffBKFlow hα hε Y N₀) := fun _ _ hYZ ↦
    toAmplitude_le_toAmplitude.2 ((monotone_cutoffBKFlow_apply_iff hα hε).2 h₀ hYZ)
  have hbdd : BddAbove (range fun Y ↦ toAmplitude (cutoffBKFlow hα hε Y N₀)) :=
    ⟨1, forall_mem_range.2 fun Y x y ↦ (mem_unitaritySet_iff.1 (Subtype.property _) x y).2⟩
  exact ⟨_, tendsto_atTop_ciSup hmono hbdd, le_ciSup hbdd⟩

/-- **A limit at large rapidity is a fixed point.** If a solution of the cut-off Balitsky-Kovchegov
equation converges to `L` at every pair of endpoints as the rapidity tends to infinity, the
integral on the right-hand side of the equation vanishes at `L`. The solution need not be monotone.
The coupling must be non-zero: for `αbar = 0` every amplitude is constant in rapidity. -/
theorem integral_cutoffDipoleKernel_mul_eq_zero_of_tendsto (hα : 0 < αbar) (hε : 0 < ε)
    {N₀ : unitaritySet} {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hL : Tendsto (fun Y ↦ toAmplitude (cutoffBKFlow hα.le hε Y N₀)) atTop (𝓝 L))
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ∫ z, cutoffDipoleKernel ε x y z * (bfklBracket L x y z - L x z * L z y) = 0 := by
  have hsol := isIntegralCurveOn_cutoffBKFlow hα.le hε N₀ 0
  simp only [sub_zero] at hsol
  set N : ℝ → dipoleSpace := fun Y ↦ cutoffBKFlow hα.le hε Y.toNNReal N₀
  have hN (a b : EuclideanSpace ℝ (Fin 2)) :
      Tendsto (fun Y ↦ toAmplitude (N Y) a b) atTop (𝓝 (L a b)) :=
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hL a) b).comp Real.tendsto_toNNReal_atTop
  have hlim : Tendsto (fun Y ↦ toAmplitude (bkRhs (cutoffSmallXSystem αbar hε) (N Y)) x y) atTop
      (𝓝 (αbar / (2 * Real.pi) *
        ∫ z, cutoffDipoleKernel ε x y z * (bfklBracket L x y z - L x z * L z y))) := by
    simp only [toAmplitude_bkRhs_cutoffSmallXSystem]
    refine (tendsto_integral_filter_of_dominated_convergence
      (fun z ↦ cutoffDipoleKernel ε x y z) (.of_forall fun Y ↦
        (integrable_cutoffDipoleKernel_mul_bfklBracket_sub_mul hε (N Y) x y).aestronglyMeasurable)
      (.of_forall fun Y ↦ .of_forall fun z ↦ ?_) (integrable_cutoffDipoleKernel hε x y)
      (.of_forall fun z ↦ ?_)).const_mul _
    · have hu (a b) := mem_unitaritySet_iff.1 (cutoffBKFlow hα.le hε Y.toNNReal N₀).property a b
      rw [norm_mul, Real.norm_of_nonneg (cutoffDipoleKernel_nonneg ε x y z)]
      refine mul_le_of_le_one_right (cutoffDipoleKernel_nonneg ε x y z) (abs_le.2 ?_)
      rw [bfklBracket_sub_mul]
      constructor <;> nlinarith [(hu x y).1, (hu x y).2, (hu x z).1, (hu x z).2, (hu z y).1,
        (hu z y).2]
    · simp only [bfklBracket_def]
      exact ((((hN x z).add (hN z y)).sub (hN x y)).sub ((hN x z).mul (hN z y))).const_mul _
  have h := TauCeti.eq_zero_of_tendsto_of_tendsto_deriv
    ((eventually_gt_atTop 0).mono fun Y hY ↦
      ((hsol Y hY.le).hasDerivAt (Ici_mem_nhds hY)).toAmplitude_apply x y) hlim (hN x y)
  exact (mul_eq_zero.1 h).resolve_left (by positivity)

/-! ### Fixed points -/

/-- **The black disc is a fixed point** of the cut-off Balitsky-Kovchegov equation: the integral on
the right-hand side of the equation vanishes at every pair of endpoints. -/
theorem integral_cutoffDipoleKernel_mul_blackDisc (ε : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    ∫ z, cutoffDipoleKernel ε x y z *
      (bfklBracket blackDisc x y z - blackDisc x z * blackDisc z y) = 0 := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  simp only [bfklBracket_sub_mul, blackDisc_of_ne hxy]
  refine integral_eq_zero_of_ae (.of_forall fun z ↦ ?_)
  rcases eq_or_ne x z with rfl | hxz
  · simp
  · simp [hxz]

/-- At a fixed point with values in `[0, 1]`, the S-matrix `1 - N` of a non-degenerate dipole is the
average over the emission point of the product of those of its daughters. -/
private theorem cutoffEmissionRate_mul_one_sub_eq (hε : 0 < ε)
    {N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hxy : x ≠ y) (hNx : Measurable (N x)) (hNy : Measurable fun z ↦ N z y)
    (hN : ∀ x y, N x y ∈ Icc (0 : ℝ) 1)
    (h : ∫ z, cutoffDipoleKernel ε x y z * (bfklBracket N x y z - N x z * N z y) = 0) :
    cutoffEmissionRate ε * (1 - N x y) =
      ∫ z, cutoffDipoleKernel ε x y z * ((1 - N x z) * (1 - N z y)) := by
  have hK := integrable_cutoffDipoleKernel hε x y
  have hi : Integrable fun z ↦ cutoffDipoleKernel ε x y z * ((1 - N x z) * (1 - N z y)) := by
    refine hK.mul_bdd (c := 1)
      ((measurable_const.sub hNx).mul (measurable_const.sub hNy)).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 (hN x z).2) (sub_nonneg.2 (hN z y).2))]
    nlinarith [(hN x z).1, (hN x z).2, (hN z y).1, (hN z y).2]
  simp only [bfklBracket_sub_mul, mul_sub (cutoffDipoleKernel ε x y _) (1 - N x y)] at h
  rwa [integral_sub (hK.mul_const _) hi, integral_mul_const, integral_cutoffDipoleKernel ε hxy,
    sub_eq_zero] at h

/-- **The black disc is the only fixed point bounded away from zero.** Let `N` be a measurable,
colour transparent amplitude with `N ≤ 1` that is a fixed point of the cut-off Balitsky-Kovchegov
equation. If all non-degenerate dipoles scatter with an amplitude of at least a constant `c > 0`,
then `N` is the black disc. -/
theorem eq_blackDisc_of_forall_le (hε : 0 < ε)
    {N : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hNx : ∀ x, Measurable (N x)) (hNy : ∀ y, Measurable fun x ↦ N x y) (h₀ : ∀ x, N x x = 0)
    (h₁ : ∀ x y, N x y ≤ 1)
    (hN : ∀ x y, ∫ z, cutoffDipoleKernel ε x y z *
      (bfklBracket N x y z - N x z * N z y) = 0)
    {c : ℝ} (hc : 0 < c) (hcN : ∀ x y, x ≠ y → c ≤ N x y) : N = blackDisc := by
  have hmem (x y) : N x y ∈ Icc (0 : ℝ) 1 := by
    rcases eq_or_ne x y with rfl | hxy
    exacts [⟨(h₀ x).ge, h₁ x x⟩, ⟨hc.le.trans (hcN x y hxy), h₁ x y⟩]
  -- A bound on the S-matrix off the diagonal improves by a factor `1 - c` when averaged.
  have key (n : ℕ) : ∀ x y, x ≠ y → 1 - N x y ≤ (1 - c) ^ (n + 1) := by
    induction n with
    | zero => exact fun x y hxy ↦ by simpa using sub_le_sub_left (hcN x y hxy) 1
    | succ n ih =>
      intro x y hxy
      have hq₀ : 0 ≤ 1 - c := by linarith [hcN x y hxy, h₁ x y]
      have hq₁ : 1 - c ≤ 1 := by linarith
      refine le_of_mul_le_mul_left ?_ (cutoffEmissionRate_pos hε)
      rw [cutoffEmissionRate_mul_one_sub_eq hε hxy (hNx x) (hNy y) hmem (hN x y),
        ← integral_cutoffDipoleKernel ε hxy, ← integral_mul_const]
      refine integral_mono_of_nonneg (.of_forall fun z ↦ mul_nonneg
        (cutoffDipoleKernel_nonneg ε x y z)
        (mul_nonneg (sub_nonneg.2 (h₁ x z)) (sub_nonneg.2 (h₁ z y))))
        ((integrable_cutoffDipoleKernel hε x y).mul_const _) (.of_forall fun z ↦ ?_)
      rcases eq_or_ne x z with rfl | hxz
      · simp
      rcases eq_or_ne z y with rfl | hzy
      · simp
      refine mul_le_mul_of_nonneg_left ?_ (cutoffDipoleKernel_nonneg ε x y z)
      calc (1 - N x z) * (1 - N z y) ≤ (1 - c) ^ (n + 1) * (1 - c) :=
            mul_le_mul (ih x z hxz) (by linarith [hcN z y hzy]) (sub_nonneg.2 (h₁ z y))
              (by positivity)
        _ = (1 - c) ^ (n + 1 + 1) := (pow_succ _ _).symm
  ext x y
  rcases eq_or_ne x y with rfl | hxy
  · simp [h₀]
  rw [blackDisc_of_ne hxy]
  refine (h₁ x y).antisymm (sub_nonpos.1 (ge_of_tendsto' ((tendsto_add_atTop_iff_nat 1).2
    (tendsto_pow_atTop_nhds_zero_of_lt_one ?_ ?_)) fun n ↦ key n x y hxy)) <;>
    linarith [hcN x y hxy, h₁ x y]

/-- **Approach to the black disc.** If a solution of the cut-off Balitsky-Kovchegov equation
converges at every pair of endpoints as the rapidity tends to infinity, and the limit is at least a
constant `c > 0` for all non-degenerate dipoles, then the limit is the black disc. -/
theorem eq_blackDisc_of_tendsto (hα : 0 < αbar) (hε : 0 < ε) {N₀ : unitaritySet}
    {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hL : Tendsto (fun Y ↦ toAmplitude (cutoffBKFlow hα.le hε Y N₀)) atTop (𝓝 L))
    {c : ℝ} (hc : 0 < c) (hcL : ∀ x y, x ≠ y → c ≤ L x y) : L = blackDisc := by
  have h (x y) := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hL x) y
  have hcont (Y : ℝ≥0) := (uniformContinuous_coe_dipoleSpace
    (cutoffBKFlow hα.le hε Y N₀ : dipoleSpace)).continuous
  refine eq_blackDisc_of_forall_le hε (fun x ↦ ?_) (fun y ↦ ?_) (fun x ↦ ?_) (fun x y ↦ ?_)
    (integral_cutoffDipoleKernel_mul_eq_zero_of_tendsto hα hε hL) hc hcL
  · refine measurable_of_tendsto_metrizable' atTop (fun Y ↦ ?_) (tendsto_pi_nhds.1 hL x)
    simpa only [Function.comp_def, ← toAmplitude_apply] using
      ((hcont Y).comp (Continuous.prodMk_right x)).measurable
  · refine measurable_of_tendsto_metrizable' atTop (fun Y ↦ ?_) (tendsto_pi_nhds.2 fun x ↦ h x y)
    simpa only [Function.comp_def, ← toAmplitude_apply] using
      ((hcont Y).comp (Continuous.prodMk_left y)).measurable
  · exact tendsto_nhds_unique (h x x) (by simp)
  · exact le_of_tendsto' (h x y) fun Y ↦ (mem_unitaritySet_iff.1 (Subtype.property _) x y).2

/-! ### Subsolutions -/

/-- **A sufficient condition for a subsolution.** If the S-matrix `S = 1 - N` satisfies
`S x z S z y ≤ S x y` for all positions, then `K N - B(N, N) ≥ 0`. -/
theorem bkRhs_cutoffSmallXSystem_nonneg_of_mul_le (hα : 0 ≤ αbar) (hε : 0 < ε) {N : dipoleSpace}
    (hN : ∀ x y z, (1 - toAmplitude N x z) * (1 - toAmplitude N z y) ≤ 1 - toAmplitude N x y) :
    0 ≤ bkRhs (cutoffSmallXSystem αbar hε) N := by
  refine dipoleSpace.nonneg_iff.2 fun x y ↦ ?_
  simp only [toAmplitude_bkRhs_cutoffSmallXSystem, bfklBracket_sub_mul]
  exact mul_nonneg (by positivity) (integral_nonneg fun z ↦
    mul_nonneg (cutoffDipoleKernel_nonneg ε x y z) (sub_nonneg.2 (hN x y z)))

/-- **An example of a subsolution**: the amplitude `N x y = 1 - exp (-κ ‖x - y‖)` with `κ ≥ 0`. It
lies in the dipole space, satisfies the unitarity bound, and is non-zero for `κ > 0`. By
`SmallX.monotone_cutoffBKFlow_apply_iff` its evolution is non-decreasing in rapidity. -/
theorem exists_mem_unitaritySet_bkRhs_nonneg (hα : 0 ≤ αbar) (hε : 0 < ε) {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ N ∈ unitaritySet, (∀ x y, toAmplitude N x y = 1 - Real.exp (-(κ * ‖x - y‖))) ∧
      0 ≤ bkRhs (cutoffSmallXSystem αbar hε) N := by
  have hmem (x y : EuclideanSpace ℝ (Fin 2)) :
      1 - Real.exp (-(κ * ‖x - y‖)) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))),
      sub_le_self _ (Real.exp_nonneg _)⟩
  have huc : UniformContinuous (Function.uncurry fun x y : EuclideanSpace ℝ (Fin 2) ↦
      1 - Real.exp (-(κ * ‖x - y‖))) := by
    rcases hκ.eq_or_lt with rfl | hκ
    · simpa [Function.uncurry_def] using uniformContinuous_const
    have hS : UniformContinuous fun r : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-(κ * ‖r‖)) :=
      Continuous.uniformContinuous_of_tendsto_cocompact (x := 0) (by fun_prop) <|
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_norm_cocompact_atTop.const_mul_atTop hκ)
    exact uniformContinuous_const.sub (hS.comp (uniformContinuous_fst.sub uniformContinuous_snd))
  refine ⟨ofAmplitude _ huc 1 (fun x y ↦ abs_le.2 ⟨?_, (hmem x y).2⟩) (by simp), ?_, ?_, ?_⟩
  · linarith [(hmem x y).1]
  · exact mem_unitaritySet_iff.2 fun x y ↦ by simpa using hmem x y
  · simp
  · refine bkRhs_cutoffSmallXSystem_nonneg_of_mul_le hα hε fun x y z ↦ ?_
    simp only [toAmplitude_ofAmplitude, sub_sub_cancel, ← Real.exp_add]
    gcongr
    nlinarith [norm_sub_le_norm_sub_add_norm_sub x z y]

/-- For a daughter dipole pair with relative coordinate `u`, the amount by which the sum of the
squared sizes falls short of the squared size of the parent, in units of the latter. It is positive
in the disc that has the parent dipole as a diameter. -/
private noncomputable def sizeDefect (u : ℂ) : ℝ := max (1 - ‖u‖ ^ 2 - ‖u - 1‖ ^ 2) 0

private theorem sizeDefect_nonneg (u : ℂ) : 0 ≤ sizeDefect u := le_max_right _ _

private theorem integrable_emissionProfile_mul_sizeDefect (hε : 0 < ε) :
    Integrable fun u ↦ emissionProfile ε u * sizeDefect u := by
  have hc : Continuous sizeDefect := by
    unfold sizeDefect
    fun_prop
  refine (integrable_emissionProfile hε).mul_bdd (c := 1) hc.aestronglyMeasurable
    (.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sizeDefect_nonneg u)]
  exact max_le (by linarith [sq_nonneg ‖u‖, sq_nonneg ‖u - 1‖]) zero_le_one

/-- Unless the cut-off removes the whole disc that has the parent dipole as a diameter, emission
into this disc has a positive rate. -/
private theorem integral_emissionProfile_mul_sizeDefect_pos (hε : 0 < ε) (hε' : 2 * ε ^ 2 < 1) :
    0 < ∫ u, emissionProfile ε u * sizeDefect u := by
  rw [integral_pos_iff_support_of_nonneg
    (fun u ↦ mul_nonneg (emissionProfile_nonneg ε u) (sizeDefect_nonneg u))
    (integrable_emissionProfile_mul_sizeDefect hε)]
  have ho : IsOpen {u : ℂ | (ε < ‖u‖ ∧ ε < ‖u - 1‖) ∧ ‖u‖ ^ 2 + ‖u - 1‖ ^ 2 < 1} :=
    ((isOpen_lt continuous_const (by fun_prop : Continuous fun u : ℂ ↦ ‖u‖)).inter
      (isOpen_lt continuous_const (by fun_prop : Continuous fun u : ℂ ↦ ‖u - 1‖))).inter
      (isOpen_lt (by fun_prop : Continuous fun u : ℂ ↦ ‖u‖ ^ 2 + ‖u - 1‖ ^ 2) continuous_const)
  refine (ho.measure_pos volume ?_).trans_le (measure_mono fun u hu ↦ ?_)
  · -- A point on the perpendicular bisector of the parent dipole.
    obtain ⟨s, hs, hs'⟩ := exists_between (max_lt (by linarith : ε ^ 2 - 1 / 4 < 1 / 4)
      (by norm_num : (0 : ℝ) < 1 / 4))
    obtain ⟨hs₁, hs₀⟩ := max_lt_iff.1 hs
    have h₀ : ‖(⟨1 / 2, √s⟩ : ℂ)‖ ^ 2 = 1 / 4 + s := by
      rw [Complex.sq_norm, Complex.normSq_mk, Real.mul_self_sqrt hs₀.le]
      ring
    have h₁ : ‖(⟨1 / 2, √s⟩ : ℂ) - 1‖ ^ 2 = 1 / 4 + s := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
      rw [Real.mul_self_sqrt hs₀.le]
      ring
    exact ⟨⟨1 / 2, √s⟩, ⟨lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith),
      lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)⟩,
      (congrArg₂ (· + ·) h₀ h₁).trans_lt (by linarith)⟩
  · have h₀ := hε.trans hu.1.1
    have h₁ := hε.trans hu.1.2
    have h₂ : 0 < sizeDefect u := lt_max_of_lt_left (by linarith [hu.2])
    rw [Function.mem_support, emissionProfile_of_le hu.1.1.le hu.1.2.le]
    positivity

/-- If the Golec-Biernat-Wüsthoff amplitude is a subsolution, the rate of emission weighted with
`sizeDefect` is at most `Γ / A` for every `A > 0`, as the parent dipole of squared size
`4 A / Q_s²` shows. -/
private theorem mul_integral_sizeDefect_le (hα : 0 < αbar) (hε : 0 < ε) {Qs : ℝ} (hQs : Qs ≠ 0)
    (h : 0 ≤ bkRhs (cutoffSmallXSystem αbar hε) (golecBiernatWusthoffDipole Qs)) {A : ℝ}
    (hA : 0 < A) : A * ∫ u, emissionProfile ε u * sizeDefect u ≤ cutoffEmissionRate ε := by
  obtain ⟨y, hy⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin 2)) (Real.sqrt_nonneg (4 * A / Qs ^ 2))
  have hy' : Qs ^ 2 / 4 * ‖0 - y‖ ^ 2 = A := by
    rw [zero_sub, norm_neg, hy, Real.sq_sqrt (by positivity)]
    field_simp
  have h₀ := dipoleSpace.nonneg_iff.1 h 0 y
  simp only [toAmplitude_bkRhs_cutoffSmallXSystem, toAmplitude_golecBiernatWusthoffDipole,
    bfklBracket_sub_mul, one_sub_golecBiernatWusthoff] at h₀
  replace h₀ := nonneg_of_mul_nonneg_right h₀ (by positivity)
  rw [integral_cutoffDipoleKernel_mul ε (by rintro rfl; simp)] at h₀
  simp only [norm_sub_emissionPoint, norm_emissionPoint_sub, mul_pow, ← mul_assoc, hy',
    ← Real.exp_add] at h₀
  have hb : Integrable fun u : ℂ ↦ emissionProfile ε u *
      (Real.exp (-A) - Real.exp (-(A * ‖u‖ ^ 2) + -(A * ‖u - 1‖ ^ 2))) := by
    refine (integrable_emissionProfile hε).mul_bdd (c := 1)
      (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun u ↦ ?_)
    have h₁ : 0 ≤ A * ‖u‖ ^ 2 := by positivity
    have h₂ : 0 ≤ A * ‖u - 1‖ ^ 2 := by positivity
    exact abs_sub_le_of_nonneg_of_le (Real.exp_nonneg _) (Real.exp_le_one_iff.2 (by linarith))
      (Real.exp_nonneg _) (Real.exp_le_one_iff.2 (by linarith))
  have hi := integrable_emissionProfile_mul_sizeDefect hε
  have h₁ : 0 ≤ ∫ u, Real.exp (-A) *
      (emissionProfile ε u - A * (emissionProfile ε u * sizeDefect u)) := by
    refine h₀.trans (integral_mono hb
      (((integrable_emissionProfile hε).sub (hi.const_mul A)).const_mul _) fun u ↦ ?_)
    have h₂ : A * sizeDefect u ≤ Real.exp (A * (1 - ‖u‖ ^ 2 - ‖u - 1‖ ^ 2)) := by
      rw [sizeDefect, mul_max_of_nonneg _ _ hA.le, mul_zero]
      exact max_le (by linarith [Real.add_one_le_exp (A * (1 - ‖u‖ ^ 2 - ‖u - 1‖ ^ 2))])
        (Real.exp_nonneg _)
    have h₃ : Real.exp (-(A * ‖u‖ ^ 2) + -(A * ‖u - 1‖ ^ 2)) =
        Real.exp (-A) * Real.exp (A * (1 - ‖u‖ ^ 2 - ‖u - 1‖ ^ 2)) := by
      rw [← Real.exp_add]
      ring_nf
    beta_reduce
    rw [h₃]
    linarith [mul_le_mul_of_nonneg_left h₂
      (mul_nonneg (Real.exp_nonneg (-A)) (emissionProfile_nonneg ε u))]
  rw [integral_const_mul, integral_sub (integrable_emissionProfile hε) (hi.const_mul A),
    integral_const_mul, ← cutoffEmissionRate_def] at h₁
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h₁ (Real.exp_pos _))

/-- **The Golec-Biernat-Wüsthoff amplitude is not a subsolution**, for any saturation scale
`Q_s ≠ 0`, as long as the cut-off `ε` is less than `1 / √2`. By
`SmallX.monotone_cutoffBKFlow_apply_iff` its evolution with the cut-off Balitsky-Kovchegov equation
is therefore not monotone in rapidity: the amplitude of some dipoles decreases at first. -/
theorem not_bkRhs_golecBiernatWusthoffDipole_nonneg (hα : 0 < αbar) (hε : 0 < ε)
    (hε' : 2 * ε ^ 2 < 1) {Qs : ℝ} (hQs : Qs ≠ 0) :
    ¬ 0 ≤ bkRhs (cutoffSmallXSystem αbar hε) (golecBiernatWusthoffDipole Qs) := fun h ↦ by
  have hpos := integral_emissionProfile_mul_sizeDefect_pos hε hε'
  have := mul_integral_sizeDefect_le hα hε hQs h
    (div_pos (add_pos (cutoffEmissionRate_pos hε) one_pos) hpos)
  rw [div_mul_cancel₀ _ hpos.ne'] at this
  linarith

end SmallX
end QFT
end EpsilonEridani
