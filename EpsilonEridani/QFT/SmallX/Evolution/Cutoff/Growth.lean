/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.SmallX.Dipole.LargeDipoles
public import EpsilonEridani.QFT.SmallX.Evolution.Cutoff.Comparison
import EpsilonEridani.Mathematics.Analysis.Normed.Algebra.Exponential.Shift
import EpsilonEridani.Mathematics.Analysis.Normed.Operator.ExponentialExtensions
import TauCeti.Analysis.Normed.Operator.InvariantSubmodule

/-!
# Growth of the BFKL solution and violation of unitarity

The linear small-`x` evolution equation, `∂N/∂Y = K N`, does not preserve the unitarity bound
`0 ≤ N x y ≤ 1` of the dipole amplitude. This file proves this for the dipole kernel with a relative
cut-off `ε > 0` on the daughter dipoles, `SmallX.cutoffSmallXSystem`, at every coupling `αbar > 0`.
The non-linear Balitsky-Kovchegov equation with the same kernel does preserve the bound
(`SmallX.mem_unitaritySet_of_isIntegralCurveOn`).

The mechanism is the evolution of large dipoles. Both daughters of a large dipole are large, except
for emission points in a small part of the plane. If `N x y` tends to `c` for large dipoles, the
bracket `N x z + N z y - N x y` tends to `c + c - c = c`, and `K N` tends to `Γ c`, with
`Γ = αbar / (2 π) * cutoffEmissionRate ε` the emission rate of the parent dipole. The solution tends
to `c exp (Γ (Y - Y₀))`. Since evolution preserves the order of amplitudes, a lower bound `c > 0`
for large dipoles is enough for the solution to exceed one for large dipoles as soon as
`Y - Y₀ > log (1 / c) / Γ`.

For an initial amplitude with a positive-semidefinite S-matrix, in particular an admissible one,
that depends only on the size of the dipole, such a lower bound holds as soon as the amplitude is
non-zero (`SmallX.apply_le_four_mul_apply_of_posSemidef_dipoleSMatrix`), so its evolution violates
unitarity at a finite rapidity. For an amplitude that depends on the impact parameter the lower
bound is a hypothesis.

For `αbar ≥ 0` the rate `Γ` is also the exact exponential growth rate of the evolution operator
towards larger rapidity in the supremum norm. It is not the intercept `4 αbar log 2`, the value at
`γ = 1/2` of the eigenvalue `αbar χ(γ)` of the uncut kernel on powers `‖x - y‖ ^ (2 γ)`
(`SmallX.bfklChi`). An amplitude that is constant for large dipoles corresponds to `γ = 0`, where
`χ` diverges, and `Γ` depends on the cut-off. The rapidities in this file are therefore those of the
equation at fixed `ε`.

See Mueller, *Nucl. Phys.* **B415** (1994) 373, for the dipole kernel with an ultraviolet cut-off,
and Kovchegov and Levin, *Quantum Chromodynamics at High Energy*, CUP 2012, ch. 3 and 4, for the
growth of the BFKL solution and its conflict with unitarity.

## Main results

- `SmallX.tendsto_toAmplitude_bfklFlow_largeDipoles`: the limit of the solution for large dipoles
  grows like `exp (Γ (Y - Y₀))`.
- `SmallX.tendsto_toAmplitude_bfklFlow_golecBiernatWusthoffDipole`: the example of a
  Golec-Biernat-Wüsthoff initial amplitude at a non-zero saturation scale.
- `SmallX.norm_bfklEvolution_cutoffSmallXSystem`: for `αbar ≥ 0` and `Y₀ ≤ Y` the norm of the
  evolution operator is `exp (Γ (Y - Y₀))`.
- `SmallX.eventually_one_lt_toAmplitude_bfklFlow`: **the BFKL equation violates unitarity**, with an
  explicit bound on the rapidity.
- `SmallX.eventually_one_lt_toAmplitude_bfklFlow_of_posSemidef_dipoleSMatrix` and
  `SmallX.eventually_bfklFlow_notMem_unitaritySet`: every non-zero amplitude that has a
  positive-semidefinite S-matrix and depends only on the size of the dipole violates unitarity from
  a finite rapidity on.
- `SmallX.not_mapsTo_bfklEvolution_admissibleSet_unitaritySet`: evolution over any positive rapidity
  interval takes some admissible amplitude out of the unitarity set.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open MeasureTheory Set Filter Factorization.Evolution
open scoped Topology

variable {αbar ε : ℝ}

/-! ### The BFKL operator on large dipoles -/

/-- **The BFKL operator on large dipoles.** If the amplitude `N` tends to `c` for large dipoles, the
cut-off BFKL operator applied to `N` tends to `Γ c`, with `Γ` the emission rate of the parent
dipole. -/
theorem tendsto_toAmplitude_bfklKernel_largeDipoles (αbar : ℝ) (hε : 0 < ε) {N : dipoleSpace}
    {c : ℝ} (hN : Tendsto (fun p ↦ toAmplitude N p.1 p.2) largeDipoles (𝓝 c)) :
    Tendsto (fun p ↦ toAmplitude ((cutoffSmallXSystem αbar hε).bfklKernel N) p.1 p.2)
      largeDipoles (𝓝 (αbar / (2 * Real.pi) * cutoffEmissionRate ε * c)) := by
  have hcoord (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
      toAmplitude ((cutoffSmallXSystem αbar hε).bfklKernel N) p.1 p.2 = αbar / (2 * Real.pi) *
        ∫ u, emissionProfile ε u *
          bfklBracket (toAmplitude N) p.1 p.2 (emissionPoint p.1 p.2 u) := by
    simp only [toAmplitude_cutoffSmallXSystem_bfklKernel]
    rw [integral_cutoffDipoleKernel_mul]
    intro h
    simp [bfklBracket_def, ← h]
  simp only [hcoord, mul_assoc, cutoffEmissionRate_def, ← integral_mul_const]
  refine (tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ emissionProfile ε u * (3 * ‖N‖)) (.of_forall fun p ↦ ?_)
    (.of_forall fun p ↦ .of_forall fun u ↦ ?_) ((integrable_emissionProfile hε).mul_const _)
    ?_).const_mul _
  · exact (measurable_emissionProfile ε).aestronglyMeasurable.mul
      ((uniformContinuous_bfklBracket_toAmplitude N).continuous.comp
        ((Continuous.prodMk_right p).comp (continuous_emissionPoint p.1 p.2))).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (emissionProfile_nonneg ε u)]
    exact mul_le_mul_of_nonneg_left (norm_bfklBracket_toAmplitude_le N _ _ _)
      (emissionProfile_nonneg ε u)
  · have hsize : Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖p.1 - p.2‖) largeDipoles atTop := tendsto_largeDipoles_iff.1 tendsto_id
    filter_upwards [Measure.ae_ne volume (0 : ℂ), Measure.ae_ne volume (1 : ℂ)] with u h₀ h₁
    have hl : Tendsto (fun p ↦ (p.1, emissionPoint p.1 p.2 u)) largeDipoles largeDipoles :=
      tendsto_largeDipoles_iff.2 (tendsto_norm_sub_emissionPoint_atTop hsize h₀)
    have hr : Tendsto (fun p ↦ (emissionPoint p.1 p.2 u, p.2)) largeDipoles largeDipoles :=
      tendsto_largeDipoles_iff.2 (tendsto_norm_emissionPoint_sub_atTop hsize h₁)
    simpa [bfklBracket_def] using
      (((hN.comp hl).add (hN.comp hr)).sub hN).const_mul (emissionProfile ε u)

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
    rw [show (S : Set (dipoleSpace × ℝ)) = {q | Tendsto (fun p ↦ toAmplitude q.1 p.1 p.2)
      largeDipoles (𝓝 q.2)} from Set.ext hS]
    refine Equicontinuous.isClosed_setOfPred_tendsto
      (F := fun (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
        (q : dipoleSpace × ℝ) ↦ toAmplitude q.1 p.1 p.2)
      (LipschitzWith.uniformEquicontinuous _ 1 fun p ↦
        LipschitzWith.of_dist_le_mul fun q r ↦ ?_).equicontinuous continuous_snd
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← Pi.sub_apply, ← Pi.sub_apply,
      ← map_sub]
    exact (norm_toAmplitude_apply_le _ _ _).trans (norm_fst_le (q - r))
  -- It is invariant under `(N, c) ↦ (K N, Γ c)`, hence under the exponentials of this operator.
  obtain ⟨A, hA⟩ : ∃ A, A = K.prodMap (Γ • (1 : ℝ →L[ℝ] ℝ)) := ⟨_, rfl⟩
  have hAS : S ∈ Module.End.invtSubmodule A.toLinearMap := fun q hq ↦ by
    simpa [hA, hS] using hK q.1 q.2 ((hS q).1 hq)
  have h := (ContinuousLinearMap.forall_exp_smul_mem_invtSubmodule_iff (𝕜 := ℝ)
    (X := dipoleSpace × ℝ) A hSc).2 hAS (Y - Y₀)
  have hexp : NormedSpace.exp ((Y - Y₀) • A) (N₀, c) =
      (NormedSpace.exp ((Y - Y₀) • K) N₀, Real.exp (Γ * (Y - Y₀)) * c) := by
    have hsmul : (Y - Y₀) • A = ((Y - Y₀) • K).prodMap ((Y - Y₀) • Γ • (1 : ℝ →L[ℝ] ℝ)) := by
      rw [hA]
      rfl
    rw [hsmul, ContinuousLinearMap.exp_prodMap (𝕜 := ℝ) (X := dipoleSpace), Real.exp_eq_exp_ℝ]
    exact Prod.ext rfl (ContinuousLinearMap.exp_apply_of_apply_eq_smul (𝕜 := ℝ) _
      (by simp [mul_left_comm, mul_assoc]))
  have hmem : NormedSpace.exp ((Y - Y₀) • A) (N₀, c) ∈ S := h ((hS _).2 h₀)
  rw [hexp] at hmem
  exact (hS _).1 hmem

/-- The solution of the cut-off BFKL equation that starts from a Golec-Biernat-Wüsthoff amplitude at
a non-zero saturation scale tends to `exp (Γ (Y - Y₀))` for large dipoles, with `Γ` the emission
rate of the parent dipole. For `αbar > 0` it exceeds one for large dipoles at every rapidity
`Y > Y₀`. -/
theorem tendsto_toAmplitude_bfklFlow_golecBiernatWusthoffDipole (αbar : ℝ) (hε : 0 < ε) {Qs : ℝ}
    (hQs : Qs ≠ 0) (Y₀ Y : ℝ) :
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
    refine le_of_tendsto' (tendsto_toAmplitude_bfklFlow_golecBiernatWusthoffDipole αbar hε
      one_ne_zero Y₀ Y) fun p ↦ ?_
    rw [bfklFlow_apply]
    refine (le_abs_self _).trans ((norm_toAmplitude_apply_le _ _ _).trans ?_)
    exact ContinuousLinearMap.unit_le_opNorm _ _
      (norm_le_one_of_mem_admissibleSet (golecBiernatWusthoffDipole_mem_admissibleSet 1))

/-! ### Violation of unitarity -/

/-- **Lower bound for the BFKL solution.** Let the coupling be `αbar ≥ 0`. If the initial amplitude
is at least `c` for large dipoles, the solution of the cut-off BFKL equation at rapidity `Y ≥ Y₀`
exceeds every number below `exp (Γ (Y - Y₀)) c` for large dipoles, with `Γ` the emission rate of the
parent dipole. The initial amplitude may be negative for other dipoles. -/
theorem eventually_lt_toAmplitude_bfklFlow (hα : 0 ≤ αbar) (hε : 0 < ε) {N₀ : dipoleSpace}
    {c : ℝ} (hc : ∀ᶠ p in largeDipoles, c ≤ toAmplitude N₀ p.1 p.2) {Y₀ Y : ℝ}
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
  have huc (N : dipoleSpace) : UniformContinuous (Function.uncurry (toAmplitude N)) := by
    simpa only [Function.uncurry_def, toAmplitude_apply] using uniformContinuous_coe_dipoleSpace N
  let L : dipoleSpace := ofAmplitude (fun x y ↦ min (toAmplitude N₀ x y) (toAmplitude g x y))
    (lipschitzWith_min.uniformContinuous.comp ((huc N₀).prodMk (huc g))) (max ‖N₀‖ ‖g‖)
    (fun x y ↦ abs_min_le_max_abs_abs.trans
      (max_le_max (norm_toAmplitude_apply_le N₀ x y) (norm_toAmplitude_apply_le g x y))) (by simp)
  have hLg (x y : EuclideanSpace ℝ (Fin 2)) :
      toAmplitude L x y = min (toAmplitude N₀ x y) (toAmplitude g x y) :=
    congrFun₂ (toAmplitude_ofAmplitude ..) x y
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
theorem eventually_one_lt_toAmplitude_bfklFlow (hα : 0 < αbar) (hε : 0 < ε) {N₀ : dipoleSpace}
    {c : ℝ} (hc₀ : 0 < c) (hc : ∀ᶠ p in largeDipoles, c ≤ toAmplitude N₀ p.1 p.2) {Y₀ Y : ℝ}
    (hle : Y₀ ≤ Y)
    (hY : Real.log c⁻¹ / (αbar / (2 * Real.pi) * cutoffEmissionRate ε) < Y - Y₀) :
    ∀ᶠ p in largeDipoles,
      1 < toAmplitude (bfklFlow (cutoffSmallXSystem αbar hε) N₀ Y₀ Y) p.1 p.2 := by
  have hΓ : 0 < αbar / (2 * Real.pi) * cutoffEmissionRate ε :=
    mul_pos (by positivity) (cutoffEmissionRate_pos hε)
  refine eventually_lt_toAmplitude_bfklFlow hα.le hε hc hle ?_
  rw [div_lt_iff₀' hΓ, Real.log_lt_iff_lt_exp (inv_pos.2 hc₀)] at hY
  rwa [← inv_lt_iff_one_lt_mul₀ hc₀]

/-- **The admissible set is not invariant under BFKL evolution.** At coupling `αbar > 0`, over every
positive rapidity interval, the cut-off BFKL equation takes some admissible amplitude to one that
violates the unitarity bound. An example is the Golec-Biernat-Wüsthoff amplitude at a non-zero
saturation scale, which tends to one for large dipoles. -/
theorem not_mapsTo_bfklEvolution_admissibleSet_unitaritySet (hα : 0 < αbar) (hε : 0 < ε) {Y₀ Y : ℝ}
    (hY : Y₀ < Y) :
    ¬MapsTo (bfklEvolution (cutoffSmallXSystem αbar hε) Y₀ Y) admissibleSet unitaritySet := by
  intro h
  have hg := golecBiernatWusthoffDipole_mem_admissibleSet 1
  have hle := le_of_tendsto' (tendsto_toAmplitude_bfklFlow_golecBiernatWusthoffDipole αbar hε
    one_ne_zero Y₀ Y) fun p ↦ by
      rw [bfklFlow_apply]
      exact (mem_unitaritySet_iff.1 (h hg) p.1 p.2).2
  rw [Real.exp_le_one_iff] at hle
  exact hle.not_gt (mul_pos (mul_pos (by positivity) (cutoffEmissionRate_pos hε)) (sub_pos.2 hY))

/-- **Violation of unitarity by isotropic amplitudes.** Let the coupling be `αbar > 0`, and let the
initial amplitude `N₀` have a positive-semidefinite S-matrix, as every admissible amplitude does,
and depend only on the size of the dipole. If some dipole `(x, y)` scatters, the solution of the
cut-off BFKL equation exceeds one for large dipoles at every rapidity `Y` with `Y - Y₀ > log (4 / N₀
x y) / Γ`, with `Γ` the emission rate of the parent dipole. -/
theorem eventually_one_lt_toAmplitude_bfklFlow_of_posSemidef_dipoleSMatrix (hα : 0 < αbar)
    (hε : 0 < ε) {N₀ : dipoleSpace} (hS : (dipoleSMatrix (toAmplitude N₀)).PosSemidef)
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
  refine eventually_one_lt_toAmplitude_bfklFlow hα hε (c := toAmplitude N₀ x y / 4) (by positivity)
    (eventually_largeDipoles_iff.2 ⟨‖x - y‖ / 2, fun x' y' h ↦ ?_⟩)
    (sub_nonneg.1 ((div_nonneg hle hΓ.le).trans hY.le)) (by rwa [inv_div])
  linarith [apply_le_four_mul_apply_of_posSemidef_dipoleSMatrix hS hdiag hiso h]

/-- **Loss of unitarity at a finite rapidity.** At coupling `αbar > 0` the solution of the cut-off
BFKL equation from a non-zero amplitude that has a positive-semidefinite S-matrix, as every
admissible amplitude does, and depends only on the size of the dipole violates the unitarity bound
at all sufficiently large rapidities. -/
theorem eventually_bfklFlow_notMem_unitaritySet (hα : 0 < αbar) (hε : 0 < ε)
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
  obtain ⟨p, hp⟩ := (eventually_one_lt_toAmplitude_bfklFlow_of_posSemidef_dipoleSMatrix hα hε hS
    hiso hpos (lt_sub_iff_add_lt.2 hY)).exists
  exact hp.not_ge (mem_unitaritySet_iff.1 h p.1 p.2).2

end SmallX
end QFT
end EpsilonEridani
