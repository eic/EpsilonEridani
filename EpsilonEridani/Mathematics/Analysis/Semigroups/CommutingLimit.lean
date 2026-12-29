/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.Analysis.Semigroups.Defs
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.MeasureTheory.Integral.Bochner.Convergence
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Topology.UniformSpace.UniformConvergence.Complete
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Limits of commuting uniformly continuous semigroups

Let `G i` be bounded operators on a real Banach space `X`, indexed along a filter `l`, which
eventually commute pairwise, whose exponentials `exp (t G i)` are eventually bounded in norm,
uniformly for `t` in each compact interval `[0, T]`, and which converge pointwise on a dense set.
Then `exp (t G i) x` converges for every `x`, uniformly for `t` in compact intervals, and the limits
form a strongly continuous semigroup. It inherits a common growth bound `M exp (ω t)` of the
exponentials, and is a contraction semigroup if they are contractions. Wherever `G i x` converges,
its limit is the value of the generator at `x`.

From a regularisation of the generator this can construct a semigroup whose generator is
unbounded: only the convergence of the regularised generators on a dense set is needed, and not a
resolvent estimate for the limit. The Yosida approximation of a dissipative operator is the
regularisation used in the Lumer-Phillips theorem; a generator given by a singular integral has
the more direct regularisation in which the singularity is cut off.

## Main definitions

* `EpsilonEridani.commutingLimitSemigroup`: the limit semigroup.
* `EpsilonEridani.commutingLimitContractionSemigroup`: the limit semigroup of contraction
  semigroups, as a contraction semigroup.

## Main results

* `EpsilonEridani.tendsto_commutingLimitSemigroup`,
  `EpsilonEridani.tendstoUniformlyOn_commutingLimitSemigroup`: its orbits are the limits of the
  orbits `exp (t G i) x`, pointwise and uniformly for `t` in compact intervals.
* `EpsilonEridani.hasGrowthBound_commutingLimitSemigroup`: a common growth bound `(ω, M)` of the
  exponentials is a growth bound of the limit semigroup.
* `EpsilonEridani.mem_graph_generator_commutingLimitSemigroup`: if `G i x` converges to `y`, then
  the generator maps `x` to `y`.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*, Graduate
  Texts in Mathematics 194, Springer (2000), Section II.3, where the argument is carried out for
  the Yosida approximants.
* The construction generalises TauCeti's formalisation of that argument,
  `TauCeti.Semigroups.yosidaLimitSemigroupOfTendsto` and
  `TauCeti.Semigroups.IsMDissipative.exists_contractionSemigroup`
  (`TauCeti.Analysis.Semigroups.Generation.LimitSemigroup`), from Yosida approximants to commuting
  `G i`. The dense extension follows
  `TauCeti.Semigroups.exp_yosidaApproximation_uniformCauchySeqOn_compact`
  (`TauCeti.Analysis.Semigroups.Generation.Yosida.Basic`), and the identification of the generator
  follows `TauCeti.Semigroups.StronglyContinuousSemigroup.le_generator_of_yosidaApproximation`
  (`TauCeti.Analysis.Semigroups.Generation.Yosida.Generator`). The central estimate is the
  compact-time Cauchy theorem `TauCeti.Semigroups.uniformCauchySeqOn_exp_smul_apply_of_tendsto`.
-/

public section

noncomputable section

open Filter NormedSpace Set Topology
open scoped NNReal

namespace EpsilonEridani

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {l : Filter ι} [l.NeBot] {G : ι → X →L[ℝ] X} {D : Set X}

omit [l.NeBot] in
/-- The orbits `t ↦ exp (t G i) x` of eventually commuting semigroups, bounded on compact time
intervals, whose generators converge on a dense set are uniformly Cauchy on `[0, T]`, for every
`x`. -/
private theorem uniformCauchySeqOn_exp_smul_apply
    (hcomm : ∀ᶠ p in l ×ˢ l, Commute (G p.1) (G p.2))
    (hG : ∀ T : ℝ, ∃ M, ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ‖exp (t • G i)‖ ≤ M) (hD : Dense D)
    (hconv : ∀ x ∈ D, ∃ y, Tendsto (fun i => G i x) l (𝓝 y)) (T : ℝ) (x : X) :
    UniformCauchySeqOn (fun i (t : ℝ) => exp (t • G i) x) l (Icc 0 T) := by
  obtain ⟨M, hM⟩ := hG T
  refine ContinuousLinearMap.uniformCauchySeqOn_apply_of_dense hD (C := M)
    (f := fun i (t : ℝ) => exp (t • G i)) (s := Icc 0 T) hM ?_ x
  intro y hy
  obtain ⟨z, hz⟩ := hconv y hy
  exact TauCeti.Semigroups.uniformCauchySeqOn_exp_smul_apply_of_tendsto (𝕜 := ℝ)
    (S := Icc 0 T) (M := M) (R := T) hcomm hz
    (hM.mono fun i hi t ht s hs => hi (s * t)
      ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩)
    (fun t ht => (abs_of_nonneg ht.1).trans_le ht.2)

/-- The orbits `t ↦ exp (t G i) x` converge locally uniformly in `t ≥ 0`. -/
private theorem exists_tendstoUniformlyOn_exp_smul_apply
    (hcomm : ∀ᶠ p in l ×ˢ l, Commute (G p.1) (G p.2))
    (hG : ∀ T : ℝ, ∃ M, ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ‖exp (t • G i)‖ ≤ M) (hD : Dense D)
    (hconv : ∀ x ∈ D, ∃ y, Tendsto (fun i => G i x) l (𝓝 y)) (x : X) :
    ∃ u : ℝ → X, ∀ T, TendstoUniformlyOn (fun i (t : ℝ) => exp (t • G i) x) u l (Icc 0 T) := by
  obtain ⟨u, hu⟩ := TauCeti.exists_forall_tendstoUniformlyOn_of_uniformCauchySeqOn
    (𝔖 := range (Icc 0)) (forall_mem_range.2 fun T =>
      uniformCauchySeqOn_exp_smul_apply hcomm hG hD hconv T x)
  exact ⟨u, forall_mem_range.1 hu⟩

/-- Eventually commuting uniformly continuous semigroups, bounded on compact time intervals, whose
generators converge on a dense set converge to a strongly continuous semigroup, uniformly on
compact time intervals. -/
private theorem exists_stronglyContinuousSemigroup_of_tendsto
    (hcomm : ∀ᶠ p in l ×ˢ l, Commute (G p.1) (G p.2))
    (hG : ∀ T : ℝ, ∃ M, ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ‖exp (t • G i)‖ ≤ M) (hD : Dense D)
    (hconv : ∀ x ∈ D, ∃ y, Tendsto (fun i => G i x) l (𝓝 y)) :
    ∃ S : TauCeti.Semigroups.StronglyContinuousSemigroup X, ∀ (T : ℝ) (x : X),
      TendstoUniformlyOn (fun i (t : ℝ) => exp (t • G i) x) (fun t => S.realOperator t x) l
        (Icc 0 T) := by
  choose B hB using hG
  choose u hu using exists_tendstoUniformlyOn_exp_smul_apply hcomm (fun T => ⟨B T, hB T⟩) hD hconv
  have hlim (t : ℝ≥0) (x : X) : Tendsto (fun i => exp ((t : ℝ) • G i) x) l (𝓝 (u x t)) :=
    (hu x t).tendsto_at (right_mem_Icc.2 t.coe_nonneg)
  choose S hS using fun t : ℝ≥0 => ContinuousLinearMap.exists_tendsto_apply_of_dense hD (C := B t)
    ((hB t).mono fun i hi => hi t (right_mem_Icc.2 t.coe_nonneg)) fun y _ => ⟨u y t, hlim t y⟩
  have hSu (t : ℝ≥0) (x : X) : S t x = u x t := tendsto_nhds_unique (hS t x) (hlim t x)
  refine ⟨{ toFun := S, map_zero' := ?_, map_add' := fun s t => ?_, continuousAt_zero' := ?_ },
    fun T x => (hu x T).congr_right fun t ht => ?_⟩
  · ext x
    refine tendsto_nhds_unique (hS 0 x) ?_
    simp
  · ext x
    refine tendsto_nhds_unique (hS (s + t) x) ?_
    have h := ContinuousLinearMap.tendsto_apply_of_eventually_norm_le
      ((hB s).mono fun i hi => hi s (right_mem_Icc.2 s.coe_nonneg)) (hS s (S t x)) (hS t x)
    simpa only [NNReal.coe_add, ContinuousLinearMap.exp_add_smul_apply,
      ContinuousLinearMap.comp_apply] using h
  · intro x
    have hcont : ContinuousOn (u x) (Ici 0) := TauCeti.continuousOn_Ici_of_forall_Icc fun T _ =>
      (hu x T).continuousOn (Frequently.of_forall fun i =>
        ((differentiable_exp_smul_const ℝ (G i)).continuous.clm_apply
          continuous_const).continuousOn)
    simp only [hSu]
    exact (hcont.comp_continuous NNReal.continuous_coe fun t => t.coe_nonneg).continuousAt
  · rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
    exact (Real.coe_toNNReal t ht.1 ▸ hSu t.toNNReal x).symm

/-- **The limit of eventually commuting semigroups.** For bounded operators `G i` on a
Banach space which eventually commute pairwise, whose exponentials `exp (t G i)` are
eventually bounded in norm uniformly for `t` in each compact interval `[0, T]`, and which converge
pointwise on a dense set, the strongly continuous semigroup `S t x = lim exp (t G i) x`
(`tendsto_commutingLimitSemigroup`). -/
def commutingLimitSemigroup (hcomm : ∀ᶠ p in l ×ˢ l, Commute (G p.1) (G p.2))
    (hG : ∀ T : ℝ, ∃ M, ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ‖exp (t • G i)‖ ≤ M) (hD : Dense D)
    (hconv : ∀ x ∈ D, ∃ y, Tendsto (fun i => G i x) l (𝓝 y)) :
    TauCeti.Semigroups.StronglyContinuousSemigroup X :=
  (exists_stronglyContinuousSemigroup_of_tendsto hcomm hG hD hconv).choose

variable (hcomm : ∀ᶠ p in l ×ˢ l, Commute (G p.1) (G p.2))
  (hG : ∀ T : ℝ, ∃ M, ∀ᶠ i in l, ∀ t ∈ Icc 0 T, ‖exp (t • G i)‖ ≤ M) (hD : Dense D)
  (hconv : ∀ x ∈ D, ∃ y, Tendsto (fun i => G i x) l (𝓝 y))

/-- The orbits of `commutingLimitSemigroup` are the limits of the orbits `exp (t G i) x`, uniformly
for `t` in compact intervals. -/
theorem tendstoUniformlyOn_commutingLimitSemigroup (T : ℝ) (x : X) :
    TendstoUniformlyOn (fun i (t : ℝ) => exp (t • G i) x)
      (fun t => (commutingLimitSemigroup hcomm hG hD hconv).realOperator t x) l (Icc 0 T) :=
  (exists_stronglyContinuousSemigroup_of_tendsto hcomm hG hD hconv).choose_spec T x

/-- The orbits of `commutingLimitSemigroup` are the limits of the orbits `exp (t G i) x`. -/
theorem tendsto_commutingLimitSemigroup (t : ℝ≥0) (x : X) :
    Tendsto (fun i => exp ((t : ℝ) • G i) x) l
      (𝓝 (commutingLimitSemigroup hcomm hG hD hconv t x)) := by
  simpa only [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_coe] using
    (tendstoUniformlyOn_commutingLimitSemigroup hcomm hG hD hconv t x).tendsto_at
      (right_mem_Icc.2 t.coe_nonneg)

/-- If the exponentials `exp (t G i)`, `t ≥ 0`, are eventually bounded in norm by `M exp (ω t)`
with `1 ≤ M`, then the limit semigroup has growth bound `(ω, M)`. -/
theorem hasGrowthBound_commutingLimitSemigroup {ω M : ℝ} (hM : 1 ≤ M)
    (hb : ∀ᶠ i in l, ∀ t : ℝ, 0 ≤ t → ‖exp (t • G i)‖ ≤ M * Real.exp (ω * t)) :
    (commutingLimitSemigroup hcomm hG hD hconv).HasGrowthBound ω M := by
  refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound hM fun t ht => ?_
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  exact le_of_tendsto ((tendstoUniformlyOn_commutingLimitSemigroup hcomm hG hD hconv t x).tendsto_at
    (right_mem_Icc.2 ht)).norm (hb.mono fun i hi => (exp (t • G i)).le_of_opNorm_le (hi t ht) x)

/-- **The generator of the limit semigroup is the limit of the generators.** If `G i x` converges
to `y`, then `x` lies in the domain of the generator of `commutingLimitSemigroup`, which maps it to
`y`. -/
theorem mem_graph_generator_commutingLimitSemigroup {x y : X}
    (hxy : Tendsto (fun i => G i x) l (𝓝 y)) :
    (x, y) ∈ (commutingLimitSemigroup hcomm hG hD hconv).generator.graph := by
  set S := commutingLimitSemigroup hcomm hG hD hconv
  refine S.mem_graph_generator_iff_tendsto.2 ((S.tendsto_average_orbit_zero y).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  obtain ⟨M, hM⟩ := hG t
  -- The integrands of `exp (t G i) x - x = ∫₀ᵗ exp (u G i) (G i x) du` converge uniformly.
  have hu : TendstoUniformlyOn (fun i (u : ℝ) => exp (u • G i) (G i x))
      (fun u => S.realOperator u y) l (Icc 0 t) := by
    have h := tendstoUniformlyOn_commutingLimitSemigroup hcomm hG hD hconv t y
    have h0 : Tendsto (fun i => M * dist (G i x) y) l (𝓝 0) := by
      simpa using (tendsto_iff_dist_tendsto_zero.1 hxy).const_mul M
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h (ε / 2) (half_pos hε), h0.eventually_lt_const (half_pos hε), hM]
      with i hi hiy hGi u hu
    have hle : dist (exp (u • G i) y) (exp (u • G i) (G i x)) ≤ M * dist (G i x) y := by
      rw [dist_comm (G i x), dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (exp (u • G i)).le_of_opNorm_le (hGi u hu) (y - G i x)
    linarith [hi u hu, dist_triangle (S.realOperator u y) (exp (u • G i) y)
      (exp (u • G i) (G i x))]
  have hint := hu.tendsto_setIntegral_of_continuousOn (μ := MeasureTheory.volume) isCompact_Icc
    measurableSet_Icc (.of_forall fun i => ((differentiable_exp_smul_const ℝ
      (G i)).continuous.clm_apply continuous_const).continuousOn)
  simp only [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.le,
    ← ContinuousLinearMap.exp_smul_apply_sub_eq_intervalIntegral] at hint
  rw [← intervalIntegral.integral_of_le ht.le, tendsto_nhds_unique hint
    (((tendstoUniformlyOn_commutingLimitSemigroup hcomm hG hD hconv t x).tendsto_at
      (right_mem_Icc.2 ht.le)).sub_const x)]

/-! ### Contraction semigroups -/

/-- **The limit of eventually commuting contraction semigroups**: `commutingLimitSemigroup` for
exponentials `exp (t G i)`, `t ≥ 0`, which are eventually contractions, as a contraction
semigroup. -/
def commutingLimitContractionSemigroup (hcomm : ∀ᶠ p in l ×ˢ l, Commute (G p.1) (G p.2))
    (hG : ∀ᶠ i in l, ∀ t : ℝ, 0 ≤ t → ‖exp (t • G i)‖ ≤ 1) (hD : Dense D)
    (hconv : ∀ x ∈ D, ∃ y, Tendsto (fun i => G i x) l (𝓝 y)) :
    TauCeti.Semigroups.ContractionSemigroup X where
  toStronglyContinuousSemigroup := commutingLimitSemigroup hcomm
    (fun _ => ⟨1, hG.mono fun _ h t ht => h t ht.1⟩) hD hconv
  contracting t := by
    have h := (hasGrowthBound_commutingLimitSemigroup hcomm
      (fun _ => ⟨1, hG.mono fun _ h t ht => h t ht.1⟩) hD hconv (ω := 0) le_rfl
      (by simpa using hG)).bound t t.coe_nonneg
    rwa [zero_mul, Real.exp_zero, mul_one,
      TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_coe] at h

/-- The strongly continuous semigroup underlying `commutingLimitContractionSemigroup` is
`commutingLimitSemigroup`. -/
@[simp]
theorem commutingLimitContractionSemigroup_toStronglyContinuousSemigroup
    (hG : ∀ᶠ i in l, ∀ t : ℝ, 0 ≤ t → ‖exp (t • G i)‖ ≤ 1) :
    (commutingLimitContractionSemigroup hcomm hG hD hconv).toStronglyContinuousSemigroup =
      commutingLimitSemigroup hcomm (fun _ => ⟨1, hG.mono fun _ h t ht => h t ht.1⟩) hD hconv :=
  (rfl)

/-- The orbits of `commutingLimitContractionSemigroup` are the limits of the orbits
`exp (t G i) x`. -/
theorem tendsto_commutingLimitContractionSemigroup
    (hG : ∀ᶠ i in l, ∀ t : ℝ, 0 ≤ t → ‖exp (t • G i)‖ ≤ 1) (t : ℝ≥0) (x : X) :
    Tendsto (fun i => exp ((t : ℝ) • G i) x) l
      (𝓝 (commutingLimitContractionSemigroup hcomm hG hD hconv t x)) :=
  tendsto_commutingLimitSemigroup hcomm (fun _ => ⟨1, hG.mono fun _ h t ht => h t ht.1⟩) hD hconv
    t x

end EpsilonEridani
