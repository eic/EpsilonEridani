/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.SmallX.Evolution.Cutoff.Comparison
import EpsilonEridani.Mathematics.Analysis.Normed.Algebra.Exponential.Shift
import EpsilonEridani.Mathematics.Analysis.Normed.Operator.ExponentialExtensions
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.InvariantSubmodule

/-!
# Growth of the BFKL solution and violation of unitarity

The linear small-`x` evolution equation, `∂N/∂Y = K N`, does not preserve the unitarity bound
`0 ≤ N x y ≤ 1` of the dipole amplitude. This file proves this for the dipole kernel with a relative
cut-off `ε > 0` on the daughter dipoles, `SmallX.cutoffSmallXSystem`, at every coupling `αbar > 0`.
The initial amplitudes are the elements of the dipole space `SmallX.dipoleSpace`: they are bounded,
uniformly continuous and colour transparent, `N x x = 0`. This excludes, for instance, the black
disc, which is admissible but not continuous. If an initial amplitude in this space satisfies the
bound, the solution of the non-linear Balitsky-Kovchegov equation with the same kernel satisfies it
at all later rapidities (`SmallX.mem_unitaritySet_of_isIntegralCurveOn`).

The mechanism is the evolution of large dipoles. Write the emission point as `z = x + u (y - x)`,
with `u` a complex coordinate relative to the parent dipole (`SmallX.emissionPoint`). At a fixed
`u ≠ 0, 1` both daughters become large as the size of the parent tends to infinity. If `N x y` tends
to `c` for large dipoles, the bracket `N x z + N z y - N x y` at fixed `u ≠ 0, 1` tends to
`c + c - c = c`, and `K N` tends to `Γ c`
(`SmallX.tendsto_toAmplitude_bfklKernel_largeDipoles`), with
`Γ = αbar / (2 π) * cutoffEmissionRate ε` the emission rate of the parent dipole. The solution tends
to `c exp (Γ (Y - Y₀))`. Since evolution towards larger rapidity preserves the order of amplitudes,
a lower bound `c > 0` for large dipoles is enough for the solution to exceed one for large dipoles
at every `Y ≥ Y₀` with `Y - Y₀ > log (1 / c) / Γ`.

For an initial amplitude in the dipole space with a positive-semidefinite S-matrix, in particular an
element of `SmallX.admissibleSet`, that depends only on the size of the dipole, such a lower bound
holds as soon as the amplitude is non-zero
(`SmallX.apply_le_four_mul_apply_of_posSemidef_dipoleSMatrix`), so its evolution violates unitarity
at a finite rapidity. For an amplitude that depends on the impact parameter the lower bound is a
hypothesis.

For `αbar ≥ 0` the rate `Γ` is also the exact exponential growth rate of the evolution operator
towards larger rapidity in the supremum norm. It is not the intercept `4 αbar log 2`, the value at
`γ = 1/2` of the eigenvalue `αbar χ(γ)` of the uncut kernel on powers `‖x - y‖ ^ (2 γ)`
(`SmallX.bfklChi`). An amplitude that is constant for large dipoles corresponds to `γ = 0`, where
`χ` diverges, and `Γ` depends on the cut-off. The rapidities in this file are therefore those of the
equation at fixed `ε`. Growth at the rate `4 αbar log 2`, from the overlap of the initial amplitude
with the leading eigenfunction of the uncut kernel, is a different statement and is not proved here.

See Mueller, *Nucl. Phys.* **B415** (1994) 373, for the dipole kernel with an ultraviolet cut-off,
and Kovchegov and Levin, *Quantum Chromodynamics at High Energy*, CUP 2012, ch. 3 and 4, for the
growth of the BFKL solution and its conflict with unitarity.

## Main results

- `SmallX.tendsto_toAmplitude_bfklFlow_largeDipoles`: the limit of the solution for large dipoles
  grows like `exp (Γ (Y - Y₀))`.
- `SmallX.tendsto_toAmplitude_bfklFlow_golecBiernatWusthoffDipole_largeDipoles`: the example of a
  Golec-Biernat-Wüsthoff initial amplitude at a non-zero saturation scale.
- `SmallX.norm_bfklEvolution_cutoffSmallXSystem`: for `αbar ≥ 0` and `Y₀ ≤ Y` the norm of the
  evolution operator is `exp (Γ (Y - Y₀))`.
- `SmallX.eventually_one_lt_toAmplitude_bfklFlow_largeDipoles`: **the BFKL equation violates
  unitarity**, with an explicit bound on the rapidity.
- `SmallX.eventually_one_lt_toAmplitude_bfklFlow_largeDipoles_of_posSemidef_dipoleSMatrix` and
  `SmallX.eventually_bfklFlow_notMem_unitaritySet_atTop`: every non-zero element of the dipole space
  that has a positive-semidefinite S-matrix and depends only on the size of the dipole violates
  unitarity from a finite rapidity on.
- `SmallX.not_mapsTo_bfklEvolution_admissibleSet_unitaritySet`: evolution over any positive rapidity
  interval takes some admissible amplitude in the dipole space out of the unitarity set.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open MeasureTheory Set Filter Factorization.Evolution
open scoped Topology

variable {αbar ε : ℝ}

/-! ### The solution on large dipoles -/

/-- **Growth of the BFKL solution on large dipoles.** If the initial amplitude tends to `c` for
large dipoles, the solution of the cut-off BFKL equation at rapidity `Y` tends to
`exp (Γ (Y - Y₀)) c`, with `Γ` the emission rate of the parent dipole. -/
theorem tendsto_toAmplitude_bfklFlow_largeDipoles (αbar : ℝ) (hε : 0 < ε) {N₀ : dipoleSpace}
    {c : ℝ} (h₀ : Tendsto (fun p ↦ toAmplitude N₀ p.1 p.2) largeDipoles (𝓝 c)) (Y₀ Y : ℝ) :
    Tendsto (fun p ↦ toAmplitude (bfklFlow (cutoffSmallXSystem αbar hε) N₀ Y₀ Y) p.1 p.2)
      largeDipoles
      (𝓝 (Real.exp (αbar / (2 * Real.pi) * cutoffEmissionRate ε * (Y - Y₀)) * c)) := by
  have hK (N : dipoleSpace) (c : ℝ) := tendsto_toAmplitude_bfklKernel_largeDipoles αbar hε (N := N)
    (c := c)
  rw [bfklFlow_apply, bfklEvolution_def]
  generalize (cutoffSmallXSystem αbar hε).bfklKernel = K at hK ⊢
  generalize αbar / (2 * Real.pi) * cutoffEmissionRate ε = Γ at hK ⊢
  -- The amplitudes with a limit for large dipoles, paired with that limit, form a closed subspace.
  obtain ⟨S, hS⟩ : ∃ S : Submodule ℝ (dipoleSpace × ℝ), ∀ q, q ∈ S ↔
      Tendsto (fun p ↦ toAmplitude q.1 p.1 p.2) largeDipoles (𝓝 q.2) :=
    ⟨{ carrier := {q | Tendsto (fun p ↦ toAmplitude q.1 p.1 p.2) largeDipoles (𝓝 q.2)}
       add_mem' := fun hq hr ↦ by simpa using Tendsto.add hq hr
       zero_mem' := by simp
       smul_mem' := fun a q hq ↦ by simpa using Tendsto.const_mul a hq }, fun _ ↦ Iff.rfl⟩
  have hSc : IsClosed (S : Set (dipoleSpace × ℝ)) := by
    have hcarrier : (S : Set (dipoleSpace × ℝ)) =
        {q | Tendsto (fun p ↦ toAmplitude q.1 p.1 p.2) largeDipoles (𝓝 q.2)} := Set.ext hS
    rw [hcarrier]
    refine Equicontinuous.isClosed_setOfPred_tendsto
      (F := fun (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
        (q : dipoleSpace × ℝ) ↦ toAmplitude q.1 p.1 p.2)
      (LipschitzWith.uniformEquicontinuous _ 1 fun p ↦ ?_).equicontinuous continuous_snd
    simp only [toAmplitude_apply]
    exact ((BoundedContinuousFunction.lipschitz_eval_const p).comp
      ((LipschitzWith.subtypeVal _).comp LipschitzWith.prod_fst)).weaken (by simp)
  -- It is invariant under `(N, c) ↦ (K N, Γ c)`, hence under the exponentials of this operator.
  obtain ⟨A, hA⟩ : ∃ A, A = K.prodMap (Γ • (1 : ℝ →L[ℝ] ℝ)) := ⟨_, rfl⟩
  have hAS : S ∈ Module.End.invtSubmodule A.toLinearMap := by
    refine (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).2 fun q hq ↦ ?_
    simpa [hA, hS] using hK q.1 q.2 ((hS q).1 hq)
  have h := (ContinuousLinearMap.forall_exp_smul_mem_invtSubmodule_iff (𝕜 := ℝ)
    (X := dipoleSpace × ℝ) A hSc).2 hAS (Y - Y₀)
  have hexp : NormedSpace.exp ((Y - Y₀) • A) (N₀, c) =
      (NormedSpace.exp ((Y - Y₀) • K) N₀, Real.exp (Γ * (Y - Y₀)) * c) := by
    have hsmul : (Y - Y₀) • A = ((Y - Y₀) • K).prodMap ((Y - Y₀) • Γ • (1 : ℝ →L[ℝ] ℝ)) :=
      ContinuousLinearMap.coe_injective <| by
        simp only [hA, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_prodMap,
          LinearMap.prodMap_smul]
    have hc : NormedSpace.exp ((Y - Y₀) • Γ • (1 : ℝ →L[ℝ] ℝ)) c = Real.exp (Γ * (Y - Y₀)) * c := by
      rw [smul_smul, NormedSpace.exp_real_smul_one, smul_apply, one_apply_eq_self, smul_eq_mul,
        mul_comm Γ]
    rw [hsmul, ContinuousLinearMap.exp_prodMap (𝕜 := ℝ) (X := dipoleSpace),
      ContinuousLinearMap.coe_prodMap', Prod.map_apply, hc]
  have hmem : NormedSpace.exp ((Y - Y₀) • A) (N₀, c) ∈ S := by
    simpa only [ContinuousLinearMap.coe_coe] using
      (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).1 h _ ((hS _).2 h₀)
  rw [hexp] at hmem
  exact (hS _).1 hmem

/-- The solution of the cut-off BFKL equation that starts from a Golec-Biernat-Wüsthoff amplitude at
a non-zero saturation scale tends to `exp (Γ (Y - Y₀))` for large dipoles, with `Γ` the emission
rate of the parent dipole. For `αbar > 0` it exceeds one for large dipoles at every rapidity
`Y > Y₀`. -/
theorem tendsto_toAmplitude_bfklFlow_golecBiernatWusthoffDipole_largeDipoles (αbar : ℝ)
    (hε : 0 < ε) {Qs : ℝ} (hQs : Qs ≠ 0) (Y₀ Y : ℝ) :
    Tendsto (fun p ↦ toAmplitude (bfklFlow (cutoffSmallXSystem αbar hε)
        (golecBiernatWusthoffDipole Qs) Y₀ Y) p.1 p.2) largeDipoles
      (𝓝 (Real.exp (αbar / (2 * Real.pi) * cutoffEmissionRate ε * (Y - Y₀)))) := by
  simpa only [mul_one] using tendsto_toAmplitude_bfklFlow_largeDipoles αbar hε (c := 1)
    (by simpa only [toAmplitude_golecBiernatWusthoffDipole] using
      tendsto_golecBiernatWusthoff_largeDipoles hQs) Y₀ Y

/-! ### The growth rate -/

/-- **The growth rate of the cut-off BFKL evolution.** At coupling `αbar ≥ 0` the evolution operator
from `Y₀` to `Y ≥ Y₀` has norm exactly `exp (Γ (Y - Y₀))` in the supremum norm, with `Γ` the
emission rate of the parent dipole. -/
theorem norm_bfklEvolution_cutoffSmallXSystem (hα : 0 ≤ αbar) (hε : 0 < ε) {Y₀ Y : ℝ}
    (hY : Y₀ ≤ Y) :
    ‖bfklEvolution (cutoffSmallXSystem αbar hε) Y₀ Y‖ =
      Real.exp (αbar / (2 * Real.pi) * cutoffEmissionRate ε * (Y - Y₀)) := by
  have hA := norm_cutoffSmallXSystem_bfklKernel_add_smul_one_le αbar hε
  rw [abs_of_nonneg hα, mul_left_comm] at hA
  set K := (cutoffSmallXSystem αbar hε).bfklKernel
  set Γ := αbar / (2 * Real.pi) * cutoffEmissionRate ε
  have hY' : 0 ≤ Y - Y₀ := sub_nonneg.2 hY
  refine le_antisymm ?_ ?_
  · have h := NormedSpace.norm_exp_smul_sub_smul_one_le ContinuousLinearMap.norm_id_le
      (K + Γ • (1 : dipoleSpace →L[ℝ] dipoleSpace)) Γ hY'
    rw [add_sub_cancel_right] at h
    rw [bfklEvolution_def]
    refine h.trans (Real.exp_le_exp.2 ?_)
    rw [mul_comm]
    gcongr
    linarith
  · -- The Golec-Biernat-Wüsthoff amplitude has norm at most one and grows at this rate.
    refine le_of_tendsto' (tendsto_toAmplitude_bfklFlow_golecBiernatWusthoffDipole_largeDipoles
      αbar hε one_ne_zero Y₀ Y) fun p ↦ ?_
    rw [bfklFlow_apply]
    refine (le_abs_self _).trans ((norm_toAmplitude_apply_le _ _ _).trans ?_)
    exact ContinuousLinearMap.unit_le_opNorm _ _
      (norm_le_one_of_mem_admissibleSet (golecBiernatWusthoffDipole_mem_admissibleSet 1))

/-! ### Violation of unitarity -/

/-- **Lower bound for the BFKL solution.** Let the coupling be `αbar ≥ 0`. If the initial amplitude
is at least `c` for large dipoles, the solution of the cut-off BFKL equation at rapidity `Y ≥ Y₀`
exceeds every number below `exp (Γ (Y - Y₀)) c` for large dipoles, with `Γ` the emission rate of the
parent dipole. The initial amplitude may be negative for other dipoles. -/
theorem eventually_lt_toAmplitude_bfklFlow_largeDipoles (hα : 0 ≤ αbar) (hε : 0 < ε)
    {N₀ : dipoleSpace} {c : ℝ} (hc : ∀ᶠ p in largeDipoles, c ≤ toAmplitude N₀ p.1 p.2) {Y₀ Y : ℝ}
    (hY : Y₀ ≤ Y) {b : ℝ}
    (hb : b < Real.exp (αbar / (2 * Real.pi) * cutoffEmissionRate ε * (Y - Y₀)) * c) :
    ∀ᶠ p in largeDipoles,
      b < toAmplitude (bfklFlow (cutoffSmallXSystem αbar hε) N₀ Y₀ Y) p.1 p.2 := by
  -- The minimum `L` of `N₀` and `c` times a Golec-Biernat-Wüsthoff amplitude tends to `c`, and
  -- evolution preserves the order `L ≤ N₀`.
  set g := c • golecBiernatWusthoffDipole 1
  have hg : Tendsto (fun p ↦ toAmplitude g p.1 p.2) largeDipoles (𝓝 c) := by
    simpa only [g, map_smul, Pi.smul_apply, smul_eq_mul, toAmplitude_golecBiernatWusthoffDipole,
      mul_one] using (tendsto_golecBiernatWusthoff_largeDipoles one_ne_zero).const_mul c
  let L : dipoleSpace := ⟨N₀ ⊓ g, mem_dipoleSpace_iff.2
    ⟨lipschitzWith_min.uniformContinuous.comp
      ((uniformContinuous_coe_dipoleSpace N₀).prodMk (uniformContinuous_coe_dipoleSpace g)),
      fun x ↦ by simp only [BoundedContinuousFunction.coe_inf, Pi.inf_apply,
        coe_dipoleSpace_apply_self, min_self]⟩⟩
  have hLg (x y : EuclideanSpace ℝ (Fin 2)) :
      toAmplitude L x y = min (toAmplitude N₀ x y) (toAmplitude g x y) := by
    simp only [toAmplitude_apply, L, BoundedContinuousFunction.coe_inf, Pi.inf_apply]
  have hL₀ : L ≤ N₀ := toAmplitude_le_toAmplitude.1 fun x y ↦ (hLg x y).trans_le (min_le_left _ _)
  have hL : Tendsto (fun p ↦ toAmplitude L p.1 p.2) largeDipoles (𝓝 c) := by
    simp only [hLg]
    have hmin : Tendsto (fun p ↦ min c (toAmplitude g p.1 p.2)) largeDipoles (𝓝 c) := by
      simpa only [min_self] using (tendsto_const_nhds (x := c)).min hg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hg ?_
      (.of_forall fun p ↦ min_le_right _ _)
    filter_upwards [hc] with p hp using min_le_min_right _ hp
  filter_upwards [(tendsto_toAmplitude_bfklFlow_largeDipoles αbar hε hL Y₀ Y).eventually_const_lt
    hb] with p hp
  simp only [bfklFlow_apply] at hp ⊢
  exact hp.trans_le (toAmplitude_le_toAmplitude.2 (monotone_bfklEvolution hα hε hY hL₀) p.1 p.2)

/-- **The BFKL equation violates unitarity.** Let the coupling be `αbar > 0`. If the initial
amplitude is at least `c > 0` for large dipoles, the solution of the cut-off BFKL equation exceeds
one for large dipoles at every rapidity `Y ≥ Y₀` with `Y - Y₀ > log (1 / c) / Γ`, with `Γ` the
emission rate of the parent dipole. -/
theorem eventually_one_lt_toAmplitude_bfklFlow_largeDipoles (hα : 0 < αbar) (hε : 0 < ε)
    {N₀ : dipoleSpace} {c : ℝ} (hc₀ : 0 < c)
    (hc : ∀ᶠ p in largeDipoles, c ≤ toAmplitude N₀ p.1 p.2) {Y₀ Y : ℝ} (hle : Y₀ ≤ Y)
    (hY : Real.log c⁻¹ / (αbar / (2 * Real.pi) * cutoffEmissionRate ε) < Y - Y₀) :
    ∀ᶠ p in largeDipoles,
      1 < toAmplitude (bfklFlow (cutoffSmallXSystem αbar hε) N₀ Y₀ Y) p.1 p.2 := by
  have hΓ : 0 < αbar / (2 * Real.pi) * cutoffEmissionRate ε :=
    mul_pos (by positivity) (cutoffEmissionRate_pos hε)
  refine eventually_lt_toAmplitude_bfklFlow_largeDipoles hα.le hε hc hle ?_
  rw [div_lt_iff₀' hΓ, Real.log_lt_iff_lt_exp (inv_pos.2 hc₀)] at hY
  rwa [← inv_lt_iff_one_lt_mul₀ hc₀]

/-- **The admissible set is not invariant under BFKL evolution.** At coupling `αbar > 0`, over every
positive rapidity interval, the cut-off BFKL equation takes some admissible amplitude in
`SmallX.dipoleSpace` to one that violates the unitarity bound. An example is the
Golec-Biernat-Wüsthoff amplitude at a non-zero saturation scale, which tends to one for large
dipoles. -/
theorem not_mapsTo_bfklEvolution_admissibleSet_unitaritySet (hα : 0 < αbar) (hε : 0 < ε) {Y₀ Y : ℝ}
    (hY : Y₀ < Y) :
    ¬MapsTo (bfklEvolution (cutoffSmallXSystem αbar hε) Y₀ Y) admissibleSet unitaritySet := by
  intro h
  have hg := golecBiernatWusthoffDipole_mem_admissibleSet 1
  have hle := le_of_tendsto' (tendsto_toAmplitude_bfklFlow_golecBiernatWusthoffDipole_largeDipoles
    αbar hε one_ne_zero Y₀ Y) fun p ↦ by
      rw [bfklFlow_apply]
      exact (mem_unitaritySet_iff.1 (h hg) p.1 p.2).2
  rw [Real.exp_le_one_iff] at hle
  exact hle.not_gt (mul_pos (mul_pos (by positivity) (cutoffEmissionRate_pos hε)) (sub_pos.2 hY))

/-- **Violation of unitarity by isotropic amplitudes.** Let the coupling be `αbar > 0`, and let the
initial amplitude `N₀` be an element of `SmallX.dipoleSpace` that has a positive-semidefinite
S-matrix, as every element of `SmallX.admissibleSet` does, and depends only on the size of the
dipole. If some dipole `(x, y)` scatters, the solution of the cut-off BFKL equation exceeds one for
large dipoles at every rapidity `Y` with `Y - Y₀ > log (4 / N₀ x y) / Γ`, with `Γ` the emission rate
of the parent dipole. -/
theorem eventually_one_lt_toAmplitude_bfklFlow_largeDipoles_of_posSemidef_dipoleSMatrix
    (hα : 0 < αbar) (hε : 0 < ε) {N₀ : dipoleSpace}
    (hS : (dipoleSMatrix (toAmplitude N₀)).PosSemidef)
    (hiso : ∀ x y x' y', ‖x - y‖ = ‖x' - y'‖ → toAmplitude N₀ x y = toAmplitude N₀ x' y')
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : 0 < toAmplitude N₀ x y) {Y₀ Y : ℝ}
    (hY : Real.log (4 / toAmplitude N₀ x y) / (αbar / (2 * Real.pi) * cutoffEmissionRate ε) <
      Y - Y₀) :
    ∀ᶠ p in largeDipoles,
      1 < toAmplitude (bfklFlow (cutoffSmallXSystem αbar hε) N₀ Y₀ Y) p.1 p.2 := by
  have hdiag (x : EuclideanSpace ℝ (Fin 2)) : toAmplitude N₀ x x = 0 := by simp
  have hΓ : 0 < αbar / (2 * Real.pi) * cutoffEmissionRate ε :=
    mul_pos (by positivity) (cutoffEmissionRate_pos hε)
  -- The amplitude is at most two, so the threshold is not negative.
  have hle : 0 ≤ Real.log (4 / toAmplitude N₀ x y) := by
    refine Real.log_nonneg ((one_le_div₀ hxy).2 ?_)
    linarith [(mem_Icc_zero_two_of_posSemidef_dipoleSMatrix hS (hdiag x) (hdiag y)).2]
  refine eventually_one_lt_toAmplitude_bfklFlow_largeDipoles hα hε (c := toAmplitude N₀ x y / 4)
    (by positivity)
    (eventually_largeDipoles_iff.2 ⟨dist x y / 2, fun x' y' h ↦ ?_⟩)
    (sub_nonneg.1 ((div_nonneg hle hΓ.le).trans hY.le)) (by rwa [inv_div])
  rw [← dist_eq_norm] at h
  linarith [apply_le_four_mul_apply_of_posSemidef_dipoleSMatrix
    (by simp [← Module.finrank_eq_rank]) hS hdiag (by simpa only [dist_eq_norm] using hiso) h]

/-- **Loss of unitarity at a finite rapidity.** At coupling `αbar > 0` the solution of the cut-off
BFKL equation from a non-zero element of `SmallX.dipoleSpace` that has a positive-semidefinite
S-matrix, as every element of `SmallX.admissibleSet` does, and depends only on the size of the
dipole violates the unitarity bound at all sufficiently large rapidities. -/
theorem eventually_bfklFlow_notMem_unitaritySet_atTop (hα : 0 < αbar) (hε : 0 < ε)
    {N₀ : dipoleSpace} (hS : (dipoleSMatrix (toAmplitude N₀)).PosSemidef)
    (hiso : ∀ x y x' y', ‖x - y‖ = ‖x' - y'‖ → toAmplitude N₀ x y = toAmplitude N₀ x' y')
    (hne : N₀ ≠ 0) (Y₀ : ℝ) :
    ∀ᶠ Y in atTop, bfklFlow (cutoffSmallXSystem αbar hε) N₀ Y₀ Y ∉ unitaritySet := by
  obtain ⟨x, y, hxy⟩ : ∃ x y, toAmplitude N₀ x y ≠ 0 := by
    by_contra! h
    exact hne (dipoleSpace.ext fun x y ↦ by simpa using h x y)
  have hpos := (mem_Icc_zero_two_of_posSemidef_dipoleSMatrix hS (x := x) (y := y) (by simp)
    (by simp)).1.lt_of_ne' hxy
  filter_upwards [eventually_gt_atTop (Real.log (4 / toAmplitude N₀ x y) /
    (αbar / (2 * Real.pi) * cutoffEmissionRate ε) + Y₀)] with Y hY h
  obtain ⟨p, hp⟩ := (eventually_one_lt_toAmplitude_bfklFlow_largeDipoles_of_posSemidef_dipoleSMatrix
    hα hε hS hiso hpos (lt_sub_iff_add_lt.2 hY)).exists
  exact hp.not_ge (mem_unitaritySet_iff.1 h p.1 p.2).2

end SmallX
end QFT
end EpsilonEridani
