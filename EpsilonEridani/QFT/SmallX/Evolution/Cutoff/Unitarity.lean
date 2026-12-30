/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.SmallX.Evolution.Cutoff.System
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Dynamics.Flow
import TauCeti.Analysis.ODE.ExistUnique
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.Gronwall

/-!
# Unitarity and global existence for the cut-off Balitsky-Kovchegov equation

The Balitsky-Kovchegov equation `∂N/∂Y = K N - B(N, N)` preserves the unitarity bound
`0 ≤ N x y ≤ 1` of the dipole amplitude, and this bound excludes the blow-up at finite rapidity
that a quadratic equation can have (`Factorization.Evolution.exists_no_global_bkSolution`). This
file proves both statements for the dipole kernel with a relative cut-off `ε > 0` on the daughter
dipoles, `SmallX.cutoffSmallXSystem`, at every coupling `αbar ≥ 0`: for initial data in
`SmallX.unitaritySet` the equation has a unique solution for all later rapidities, and the solution
stays in that set.

The mechanism is the factorisation of the bracket under the integral,

`N x z + N z y - N x y - N x z N z y = (1 - N x y) - (1 - N x z) (1 - N z y)`

(`SmallX.bfklBracket_sub_mul`). Where all amplitudes lie in `[0, 1]` it lies between `- N x y` and
`1 - N x y`. With `Γ = αbar / (2 π) * cutoffEmissionRate ε` the emission rate of the parent dipole,
the rapidity derivative of `N x y` therefore lies between `- Γ N x y` and `Γ (1 - N x y)`: it is
non-negative where `N x y = 0` and non-positive where `N x y = 1`.

Solutions are only followed towards larger rapidity, so they form a semiflow in `Y ≥ 0`,
`SmallX.cutoffBKFlow`, and not a flow of `ℝ`. Its semigroup law `Flow.map_add` says that evolution
through an intermediate rapidity does not depend on that rapidity, and it is continuous jointly in
the rapidity and the initial amplitude (`Flow.continuous`).

By `SmallX.admissibleSet_subset_unitaritySet` the results apply to admissible initial amplitudes.
That the S-matrix `1 - N` of the solution remains a positive-semidefinite kernel, the other
condition of admissibility, is not proved here.

See Balitsky, *Nucl. Phys.* **B463** (1996) 99, and Kovchegov, *Phys. Rev.* **D60** (1999) 034008,
for the equation, and Kovchegov and Levin, *Quantum Chromodynamics at High Energy*, CUP 2012, ch. 4,
for its unitarity.

## Main definitions

- `SmallX.cutoffBKFlow`: the evolution in rapidity as a semiflow on the unitarity set.

## Main results

- `SmallX.neg_mul_toAmplitude_le_toAmplitude_bkRhs` and
  `SmallX.toAmplitude_bkRhs_le_mul_one_sub`: the right-hand side points into the unitarity set.
- `SmallX.isIntegralCurveOn_cutoffBKFlow`: the semiflow solves the equation at all later
  rapidities.
- `SmallX.eq_cutoffBKFlow_of_isIntegralCurveOn`: every solution that satisfies the unitarity bound
  at one rapidity is given by the semiflow from there on.
- `SmallX.mem_unitaritySet_of_isIntegralCurveOn`: **the equation preserves unitarity**.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open MeasureTheory Set Factorization.Evolution
open scoped NNReal BoundedContinuousFunction

variable {αbar ε : ℝ}

/-! ### The right-hand side on the unitarity set -/

private theorem integrable_bkIntegrand (hε : 0 < ε) (N : dipoleSpace)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    Integrable fun z ↦ cutoffDipoleKernel ε x y z *
      (bfklBracket (toAmplitude N) x y z - toAmplitude N x z * toAmplitude N z y) := by
  simp only [mul_sub]
  exact (integrable_cutoffDipoleKernel_mul_bfklBracket hε N x y).sub
    (integrable_cutoffDipoleKernel_mul_toAmplitude_mul hε N N x y)

/-- **The right-hand side at the lower face.** On amplitudes with values in `[0, 1]` the
Balitsky-Kovchegov right-hand side is at least `-Γ N x y`, with `Γ` the emission rate of the
parent dipole. In particular it is non-negative where the amplitude vanishes. -/
theorem neg_mul_toAmplitude_le_toAmplitude_bkRhs (hα : 0 ≤ αbar) (hε : 0 < ε) {N : dipoleSpace}
    (hN : N ∈ unitaritySet) (x y : EuclideanSpace ℝ (Fin 2)) :
    -(αbar / (2 * Real.pi) * cutoffEmissionRate ε) * toAmplitude N x y ≤
      toAmplitude (bkRhs (cutoffSmallXSystem αbar hε) N) x y := by
  rw [mem_unitaritySet_iff] at hN
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rw [toAmplitude_bkRhs_cutoffSmallXSystem, neg_mul, mul_assoc, ← mul_neg, ← mul_neg,
    ← integral_cutoffDipoleKernel ε hxy, ← integral_mul_const]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono ((integrable_cutoffDipoleKernel hε x y).mul_const _)
    (integrable_bkIntegrand hε N x y) fun z ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (cutoffDipoleKernel_nonneg ε x y z)
  rw [bfklBracket_sub_mul]
  nlinarith [(hN x z).1, (hN x z).2, (hN z y).1, (hN z y).2]

/-- **The right-hand side at the upper face.** On amplitudes with values in `[0, 1]` the
Balitsky-Kovchegov right-hand side is at most `Γ (1 - N x y)`, with `Γ` the emission rate of the
parent dipole. In particular it is non-positive where the amplitude saturates the unitarity
bound. -/
theorem toAmplitude_bkRhs_le_mul_one_sub (hα : 0 ≤ αbar) (hε : 0 < ε) {N : dipoleSpace}
    (hN : N ∈ unitaritySet) (x y : EuclideanSpace ℝ (Fin 2)) :
    toAmplitude (bkRhs (cutoffSmallXSystem αbar hε) N) x y ≤
      αbar / (2 * Real.pi) * cutoffEmissionRate ε * (1 - toAmplitude N x y) := by
  rw [mem_unitaritySet_iff] at hN
  rcases eq_or_ne x y with rfl | hxy
  · simpa using mul_nonneg (by positivity) (cutoffEmissionRate_nonneg ε)
  rw [toAmplitude_bkRhs_cutoffSmallXSystem, mul_assoc,
    ← integral_cutoffDipoleKernel ε hxy, ← integral_mul_const]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono (integrable_bkIntegrand hε N x y)
    ((integrable_cutoffDipoleKernel hε x y).mul_const _) fun z ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (cutoffDipoleKernel_nonneg ε x y z)
  rw [bfklBracket_sub_mul]
  nlinarith [(hN x z).2, (hN z y).2]

/-! ### The truncated equation

The right-hand side is Lipschitz on the unitarity set but not on the whole dipole space. Composing
it with the truncation of amplitudes to `[0, 1]` gives a globally Lipschitz field, hence global
solutions. Those that start in the unitarity set stay in it at all later rapidities, and there the
truncation does nothing. -/

private theorem lipschitzWith_coe_projIcc :
    LipschitzWith 1 fun t : ℝ ↦ (projIcc (0 : ℝ) 1 zero_le_one t : ℝ) :=
  LipschitzWith.projIcc zero_le_one

/-- The truncation of an amplitude to the unit interval. -/
private def truncate (N : dipoleSpace) : dipoleSpace :=
  ⟨BoundedContinuousFunction.comp _ lipschitzWith_coe_projIcc N, mem_dipoleSpace_iff.2
    ⟨lipschitzWith_coe_projIcc.uniformContinuous.comp (uniformContinuous_coe_dipoleSpace N),
      fun x ↦ by simp⟩⟩

private theorem toAmplitude_truncate (N : dipoleSpace) (x y : EuclideanSpace ℝ (Fin 2)) :
    toAmplitude (truncate N) x y = projIcc (0 : ℝ) 1 zero_le_one (toAmplitude N x y) := by
  simp [truncate]

private theorem truncate_mem_unitaritySet (N : dipoleSpace) : truncate N ∈ unitaritySet :=
  mem_unitaritySet_iff.2 fun x y ↦ by
    rw [toAmplitude_truncate]
    exact Subtype.property _

private theorem truncate_of_mem {N : dipoleSpace} (hN : N ∈ unitaritySet) : truncate N = N := by
  ext x y
  rw [toAmplitude_truncate, projIcc_of_mem _ (mem_unitaritySet_iff.1 hN x y)]

private theorem lipschitzWith_truncate : LipschitzWith 1 truncate := fun N M ↦
  BoundedContinuousFunction.lipschitz_comp lipschitzWith_coe_projIcc
    (N : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ᵇ ℝ) M

/-- The right-hand side at the truncated amplitude, with a linear term that pulls the amplitude
back to its truncation. -/
private def truncatedRhs (αbar : ℝ) (hε : 0 < ε) (N : dipoleSpace) : dipoleSpace :=
  bkRhs (cutoffSmallXSystem αbar hε) (truncate N) +
    (αbar / (2 * Real.pi) * cutoffEmissionRate ε) • (truncate N - N)

private theorem truncatedRhs_of_mem (αbar : ℝ) (hε : 0 < ε) {N : dipoleSpace}
    (hN : N ∈ unitaritySet) :
    truncatedRhs αbar hε N = bkRhs (cutoffSmallXSystem αbar hε) N := by
  rw [truncatedRhs, truncate_of_mem hN, sub_self, smul_zero, add_zero]

private theorem exists_lipschitzWith_truncatedRhs (αbar : ℝ) (hε : 0 < ε) :
    ∃ L, LipschitzWith L (truncatedRhs αbar hε) := by
  have h := (bkRhs_lipschitzOnWith (cutoffSmallXSystem αbar hε) zero_le_one).comp
    (lipschitzWith_truncate.lipschitzOnWith (s := univ)) fun N _ ↦
      mem_closedBall_zero_iff.2 (norm_le_one_of_mem_unitaritySet (truncate_mem_unitaritySet N))
  exact ⟨_, (lipschitzOnWith_univ.1 h).add
    ((lipschitzWith_smul _).comp (lipschitzWith_truncate.sub LipschitzWith.id))⟩

/-- The global solution of the truncated equation. -/
private def truncatedSolution (αbar : ℝ) (hε : 0 < ε) (N : dipoleSpace) : ℝ → dipoleSpace :=
  ODE.globalSolution _ (exists_lipschitzWith_truncatedRhs αbar hε).choose_spec N

private theorem hasDerivAt_truncatedSolution (αbar : ℝ) (hε : 0 < ε) (N : dipoleSpace) (Y : ℝ) :
    HasDerivAt (truncatedSolution αbar hε N)
      (truncatedRhs αbar hε (truncatedSolution αbar hε N Y)) Y :=
  ODE.hasDerivAt_globalSolution _ _ N Y

private theorem hasDerivAt_toAmplitude_truncatedSolution (αbar : ℝ) (hε : 0 < ε) (N : dipoleSpace)
    (x y : EuclideanSpace ℝ (Fin 2)) (Y : ℝ) :
    HasDerivAt (fun Y ↦ toAmplitude (truncatedSolution αbar hε N Y) x y)
      (toAmplitude (truncatedRhs αbar hε (truncatedSolution αbar hε N Y)) x y) Y := by
  have h := (.comp (.proj y) (.comp (.proj x) toAmplitude) :
    dipoleSpace →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt Y (hasDerivAt_truncatedSolution αbar hε N Y)
  simpa [Function.comp_def] using h

private theorem truncatedSolution_mem (hα : 0 ≤ αbar) (hε : 0 < ε) {N : dipoleSpace}
    (hN : N ∈ unitaritySet) {Y : ℝ} (hY : 0 ≤ Y) :
    truncatedSolution αbar hε N Y ∈ unitaritySet := by
  -- Grönwall: a function with `u' ≥ -c u` that starts non-negative stays non-negative.
  have key {u u' : ℝ → ℝ} {c : ℝ} (h0 : 0 ≤ u 0) (hu : ∀ t, HasDerivAt u (u' t) t)
      (hle : ∀ t, -c * u t ≤ u' t) : 0 ≤ u Y := by
    have h := TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (g := -u) (g' := -u') (lam := c)
      (continuous_iff_continuousAt.2 fun s ↦ (hu s).continuousAt).neg.continuousOn
      (fun s _ ↦ (hu s).neg.hasDerivWithinAt) (fun s _ ↦ by simpa using neg_le_neg (hle s)) hY
    have h' : 0 ≤ u 0 * Real.exp (-(c * (Y - 0))) := by positivity
    simp only [Pi.neg_apply, neg_mul] at h
    linarith
  refine mem_unitaritySet_iff.2 fun x y ↦ ?_
  have h0 : truncatedSolution αbar hε N 0 = N := ODE.globalSolution_zero _ _ N
  have hN' := mem_unitaritySet_iff.1 hN x y
  have hu := hasDerivAt_toAmplitude_truncatedSolution αbar hε N x y
  have hmem (Y : ℝ) := truncate_mem_unitaritySet (truncatedSolution αbar hε N Y)
  constructor
  · refine key (c := αbar / (2 * Real.pi) * cutoffEmissionRate ε) (by rw [h0]; exact hN'.1) hu
      fun Y ↦ ?_
    have := neg_mul_toAmplitude_le_toAmplitude_bkRhs hα hε (hmem Y) x y
    simp only [truncatedRhs, map_add, map_smul, map_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    linarith
  · refine sub_nonneg.1 (key (c := αbar / (2 * Real.pi) * cutoffEmissionRate ε)
      (by rw [h0]; exact sub_nonneg.2 hN'.2) (fun Y ↦ (hu Y).const_sub 1) fun Y ↦ ?_)
    have := toAmplitude_bkRhs_le_mul_one_sub hα hε (hmem Y) x y
    simp only [truncatedRhs, map_add, map_smul, map_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul]
    linarith

/-! ### The semiflow -/

/-- **Evolution with the cut-off Balitsky-Kovchegov equation**, as a semiflow on the amplitudes
that satisfy the unitarity bound: `cutoffBKFlow hα hε Y N` is the amplitude a rapidity `Y ≥ 0` after
the amplitude `N`. It is the solution of the equation by `SmallX.isIntegralCurveOn_cutoffBKFlow` and
`SmallX.eq_cutoffBKFlow_of_isIntegralCurveOn`. -/
def cutoffBKFlow (hα : 0 ≤ αbar) (hε : 0 < ε) : Flow ℝ≥0 unitaritySet where
  toFun Y N := ⟨truncatedSolution αbar hε N Y, truncatedSolution_mem hα hε N.property Y.val_nonneg⟩
  cont' := by
    refine Continuous.subtype_mk ?_ _
    exact (ODE.continuous_globalSolution _ _).comp
      ((NNReal.continuous_coe.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd))
  map_add' Y₁ Y₂ N := Subtype.ext <| by
    rw [add_comm]
    exact ODE.globalSolution_add _ _ (N : dipoleSpace) Y₂ Y₁
  map_zero' N := Subtype.ext <| ODE.globalSolution_zero _ _ _

/-- **Global existence.** For every initial amplitude that satisfies the unitarity bound at rapidity
`Y₀`, the semiflow solves the cut-off Balitsky-Kovchegov equation at all rapidities `Y ≥ Y₀`. -/
theorem isIntegralCurveOn_cutoffBKFlow (hα : 0 ≤ αbar) (hε : 0 < ε) (N₀ : unitaritySet) (Y₀ : ℝ) :
    IsIntegralCurveOn (fun Y ↦ (cutoffBKFlow hα hε (Y - Y₀).toNNReal N₀ : dipoleSpace))
      (fun _ ↦ bkRhs (cutoffSmallXSystem αbar hε)) (Ici Y₀) := by
  have heq {Y : ℝ} (hY : Y ∈ Ici Y₀) : (cutoffBKFlow hα hε (Y - Y₀).toNNReal N₀ : dipoleSpace) =
      truncatedSolution αbar hε N₀ (Y - Y₀) :=
    congrArg (truncatedSolution αbar hε N₀) (Real.coe_toNNReal _ (sub_nonneg.2 hY))
  intro Y hY
  have h := (hasDerivAt_truncatedSolution αbar hε N₀ (Y - Y₀)).comp_sub_const Y Y₀
  rw [truncatedRhs_of_mem αbar hε
    (truncatedSolution_mem hα hε N₀.property (sub_nonneg.2 hY)), ← heq hY] at h
  exact h.hasDerivWithinAt.congr (fun _ ↦ heq) (heq hY)

/-- **Uniqueness.** A solution of the cut-off Balitsky-Kovchegov equation on an interval `s` of
rapidities that satisfies the unitarity bound at one rapidity `Y₀` of `s` is given by the semiflow
at all later rapidities of `s`. -/
theorem eq_cutoffBKFlow_of_isIntegralCurveOn (hα : 0 ≤ αbar) (hε : 0 < ε) {N : ℝ → dipoleSpace}
    {s : Set ℝ} (hN : IsIntegralCurveOn N (fun _ ↦ bkRhs (cutoffSmallXSystem αbar hε)) s)
    (hs : s.OrdConnected) {Y₀ Y : ℝ} (hY₀ : Y₀ ∈ s) (h₀ : N Y₀ ∈ unitaritySet) (hY : Y ∈ s)
    (hle : Y₀ ≤ Y) : N Y = cutoffBKFlow hα hε (Y - Y₀).toNNReal ⟨N Y₀, h₀⟩ :=
  (hN.mono (hs.out hY₀ hY)).eqOn_of_contDiffAt
    ((isIntegralCurveOn_cutoffBKFlow hα hε ⟨N Y₀, h₀⟩ Y₀).mono Icc_subset_Ici_self)
    isPreconnected_Icc (fun _ _ ↦ (contDiff_bkRhs _).contDiffAt) (left_mem_Icc.2 hle) (by simp)
    (right_mem_Icc.2 hle)

/-- **The Balitsky-Kovchegov equation preserves unitarity.** A solution of the cut-off equation on
an interval `s` of rapidities that satisfies `0 ≤ N x y ≤ 1` at one rapidity `Y₀` of `s` satisfies
it at all later rapidities of `s`. -/
theorem mem_unitaritySet_of_isIntegralCurveOn (hα : 0 ≤ αbar) (hε : 0 < ε) {N : ℝ → dipoleSpace}
    {s : Set ℝ} (hN : IsIntegralCurveOn N (fun _ ↦ bkRhs (cutoffSmallXSystem αbar hε)) s)
    (hs : s.OrdConnected) {Y₀ Y : ℝ} (hY₀ : Y₀ ∈ s) (h₀ : N Y₀ ∈ unitaritySet) (hY : Y ∈ s)
    (hle : Y₀ ≤ Y) : N Y ∈ unitaritySet := by
  rw [eq_cutoffBKFlow_of_isIntegralCurveOn hα hε hN hs hY₀ h₀ hY hle]
  exact Subtype.property _

end SmallX
end QFT
end EpsilonEridani
