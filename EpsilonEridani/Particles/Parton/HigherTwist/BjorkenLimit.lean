/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.HigherTwist.PowerCounting
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The leading-twist limit uniformly in the momentum fraction

This module models the operator product expansion at Bjorken fraction `x` and hard scale `Q`
by an `x`-indexed family of terms of twist at least two. Each term is a Wilson term of
`EpsilonEridani.Particles.Parton.HigherTwist.PowerCounting` whose dimensionless coefficient and
forward matrix element depend on `x`. Under the canonical mass and boost laws and a summable
majorant that is uniform in `x` on a set `K`, the family minus its twist-two part tends to zero
as `Q → ∞` uniformly for `x ∈ K`, at the rate `M / Q` up to logarithms. It also gives an
example, a coefficient `x⁻¹` under the canonical mass and boost laws, for which uniformity fails
on all of `(0, 1)` because of the singularity at `x = 0`.

The parameter `x` ranges over an arbitrary type `X`; for deep inelastic scattering it is the
Bjorken fraction in `Set.Ioo 0 1`. The uniform majorant is a hypothesis. It is the uniformity
in `x` that the operator product expansion has to supply on compact subsets of `(0, 1)`, and
it does not extend to all of `(0, 1)` in general. Under the canonical mass and boost laws, a
contribution of twist at least three with nonzero reference matrix element and coefficient
`x⁻¹`, singular at the endpoint `x = 0`, tends to zero locally uniformly on `(0, 1)` but not
uniformly on `(0, 1)`.

## Main results

* `isBigO_tsum_wilsonTerm_sub_twist`: removing the twist-`n` terms from an `x`-dependent family
  of twist at least `n` leaves a remainder of order `(M / Q) ^ (n - 1)` up to logarithms,
  uniformly for `x` in a set `K` carrying a uniform summable majorant.
* `tendstoUniformlyOn_tsum_wilsonTerm_sub_twist`: for `2 ≤ n`, the remainder tends to zero
  uniformly on `K` as `Q → ∞`.
* `tendstoLocallyUniformlyOn_tsum_wilsonTerm_sub_twist`: for `2 ≤ n`, if every compact subset
  of an open set `U` carries a uniform majorant, the remainder tends to zero locally uniformly
  on `U`.
* `tendstoLocallyUniformlyOn_wilsonTerm_inv_Ioo`: under the canonical mass and boost laws, a
  contribution of twist at least three with coefficient `x⁻¹` tends to zero locally uniformly on
  `(0, 1)`.
* `not_tendstoUniformlyOn_wilsonTerm_inv_Ioo`: under the canonical mass and boost laws, a
  contribution with coefficient `x⁻¹` and nonzero reference matrix element does not tend to zero
  uniformly on `(0, 1)`.

## References

* R. L. Jaffe, *Spin, twist and hadron structure in deep inelastic processes*, hep-ph/9602236.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011).
-/

public section

noncomputable section

open Filter Topology Asymptotics Real Set
open EpsilonEridani.QFT.Factorization

namespace EpsilonEridani.Particles.Parton.HigherTwist.FieldContent

variable {X ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Uniform

variable [CompleteSpace E]

/-- **The uniform rate.** Removing the terms of twist `n` from an `x`-dependent family of terms
of twist at least `n` leaves a remainder of order `(M / Q) ^ (n - 1)` up to the logarithmic
factor of the majorant, uniformly for `x ∈ K`. The canonical mass and boost laws hold at every
`x ∈ K`, and the summable majorant `w` bounds the dimensionless coefficients times their reference
matrix elements uniformly in `x ∈ K` above the hard-scale threshold `Q₀`. -/
theorem isBigO_tsum_wilsonTerm_sub_twist (O : ι → FieldContent) (C : ι → X → ℝ → ℝ)
    (A : ι → X → ℝ → ℝ → E) {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ) {n : ℕ}
    (hk : ∀ i, n ≤ (O i).twist) {K : Set X}
    (hMass : ∀ i, ∀ x ∈ K,
      A i x M (κ * M) = M ^ (((O i).massDimension : ℝ) - 2) • A i x 1 κ)
    (hBoost : ∀ i, ∀ x ∈ K, ∀ b, 0 < b →
      A i x M (b * (κ * M)) = b ^ ((O i).lightConeSpin : ℝ) • A i x M (κ * M))
    {w : ι → ℝ} (hw : Summable w) {m : ℕ} (Q₀ : ℝ)
    (hBound : ∀ Q ≥ Q₀, ∀ x ∈ K, ∀ i,
      ‖C i x Q • A i x 1 κ‖ ≤ w i * (1 + |log (Q / M)|) ^ m) :
    (fun q : ℝ × X => (∑' i, (O i).wilsonTerm (C i q.2) (A i q.2) M κ q.1) -
      ∑' i : ↑({i | (O i).twist = n} : Set ι), (O i).wilsonTerm (C i q.2) (A i q.2) M κ q.1)
      =O[atTop ×ˢ 𝓟 K] fun q => (M / q.1) ^ ((n : ℝ) - 1) * (1 + |log (q.1 / M)|) ^ m := by
  refine IsBigO.of_bound (∑' i, w i) ?_
  rw [eventually_prod_principal_iff]
  filter_upwards [eventually_ge_atTop (max Q₀ M)] with Q hQ x hx
  have hQ0 : 0 < Q := hM.trans_le (le_of_max_le_right hQ)
  rw [Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact norm_tsum_wilsonTerm_sub_twist_le O (fun i => C i x) (fun i => A i x) hM hκ hk
    (fun i => hMass i x hx) (fun i => hBoost i x hx) (le_of_max_le_right hQ) hw
    (fun i => hBound Q (le_of_max_le_left hQ) x hx i)

/-- **The leading-twist limit, uniformly.** For `2 ≤ n`, an `x`-dependent family of terms of twist
at least `n` converges to its twist-`n` part as `Q → ∞`, uniformly for `x ∈ K`, under the
canonical mass and boost laws and a summable majorant that is uniform in `x ∈ K`. For `n = 2`,
the twist-two part reproduces the full expansion up to a remainder that vanishes uniformly on
`K`. -/
theorem tendstoUniformlyOn_tsum_wilsonTerm_sub_twist (O : ι → FieldContent)
    (C : ι → X → ℝ → ℝ) (A : ι → X → ℝ → ℝ → E) {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ) {n : ℕ}
    (hn : 2 ≤ n) (hk : ∀ i, n ≤ (O i).twist) {K : Set X}
    (hMass : ∀ i, ∀ x ∈ K,
      A i x M (κ * M) = M ^ (((O i).massDimension : ℝ) - 2) • A i x 1 κ)
    (hBoost : ∀ i, ∀ x ∈ K, ∀ b, 0 < b →
      A i x M (b * (κ * M)) = b ^ ((O i).lightConeSpin : ℝ) • A i x M (κ * M))
    {w : ι → ℝ} (hw : Summable w) {m : ℕ} (Q₀ : ℝ)
    (hBound : ∀ Q ≥ Q₀, ∀ x ∈ K, ∀ i,
      ‖C i x Q • A i x 1 κ‖ ≤ w i * (1 + |log (Q / M)|) ^ m) :
    TendstoUniformlyOn (fun Q x => (∑' i, (O i).wilsonTerm (C i x) (A i x) M κ Q) -
      ∑' i : ↑({i | (O i).twist = n} : Set ι), (O i).wilsonTerm (C i x) (A i x) M κ Q)
      (fun _ => 0) atTop K := by
  rw [← tendsto_prod_principal_iff]
  have hn' : (0 : ℝ) < n - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hg : PowerSuppressed (fun Q => (M / Q) ^ ((n : ℝ) - 1) * (1 + |log (Q / M)|) ^ m)
      M ((n : ℝ) - 1) := by
    refine powerSuppressed_def.2 ⟨1, M, m, fun Q hQ => ?_⟩
    have hQ0 : 0 < Q := hM.trans_le hQ
    rw [Real.norm_of_nonneg (by positivity), one_mul]
  exact (isBigO_tsum_wilsonTerm_sub_twist O C A hM hκ hk hMass hBoost hw Q₀ hBound).trans_tendsto
    ((hg.tendsto_zero hM hn').comp tendsto_fst)

/-- **The leading-twist limit on compact subsets.** For `2 ≤ n`, if every compact subset of an
open set `U` carries a summable majorant that is uniform in `x` on it, an `x`-dependent family of
terms of twist at least `n` converges to its twist-`n` part locally uniformly on `U` as `Q → ∞`.
For the Bjorken fraction, `U` is `Set.Ioo 0 1`. -/
theorem tendstoLocallyUniformlyOn_tsum_wilsonTerm_sub_twist [TopologicalSpace X]
    [LocallyCompactSpace X] {U : Set X} (hU : IsOpen U) (O : ι → FieldContent)
    (C : ι → X → ℝ → ℝ) (A : ι → X → ℝ → ℝ → E) {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ) {n : ℕ}
    (hn : 2 ≤ n) (hk : ∀ i, n ≤ (O i).twist)
    (hMass : ∀ i, ∀ x ∈ U,
      A i x M (κ * M) = M ^ (((O i).massDimension : ℝ) - 2) • A i x 1 κ)
    (hBoost : ∀ i, ∀ x ∈ U, ∀ b, 0 < b →
      A i x M (b * (κ * M)) = b ^ ((O i).lightConeSpin : ℝ) • A i x M (κ * M))
    (hBound : ∀ K ⊆ U, IsCompact K → ∃ w : ι → ℝ, Summable w ∧ ∃ (m : ℕ) (Q₀ : ℝ),
      ∀ Q ≥ Q₀, ∀ x ∈ K, ∀ i, ‖C i x Q • A i x 1 κ‖ ≤ w i * (1 + |log (Q / M)|) ^ m) :
    TendstoLocallyUniformlyOn (fun Q x => (∑' i, (O i).wilsonTerm (C i x) (A i x) M κ Q) -
      ∑' i : ↑({i | (O i).twist = n} : Set ι), (O i).wilsonTerm (C i x) (A i x) M κ Q)
      (fun _ => 0) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  obtain ⟨w, hw, m, Q₀, hB⟩ := hBound K hKU hK
  exact tendstoUniformlyOn_tsum_wilsonTerm_sub_twist O C A hM hκ hn hk
    (fun i x hx => hMass i x (hKU hx)) (fun i x hx => hBoost i x (hKU hx)) hw Q₀ hB

end Uniform

section Endpoint

/-- **A coefficient singular at `x = 0` on compact subsets.** Under the canonical mass and
boost laws, a contribution of twist at least three whose dimensionless coefficient is `x⁻¹` tends
to zero locally uniformly on `(0, 1)` as `Q → ∞`. -/
theorem tendstoLocallyUniformlyOn_wilsonTerm_inv_Ioo [CompleteSpace E] (O : FieldContent)
    (A : ℝ → ℝ → E) {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ) (hO : 3 ≤ O.twist)
    (hMass : A M (κ * M) = M ^ ((O.massDimension : ℝ) - 2) • A 1 κ)
    (hBoost : ∀ b > 0, A M (b * (κ * M)) = b ^ (O.lightConeSpin : ℝ) • A M (κ * M)) :
    TendstoLocallyUniformlyOn (fun Q x => O.wilsonTerm (fun _ => x⁻¹) A M κ Q) (fun _ => 0)
      atTop (Ioo 0 1) := by
  have h := tendstoLocallyUniformlyOn_tsum_wilsonTerm_sub_twist
    (isOpen_Ioo (a := (0 : ℝ)) (b := 1)) (fun _ : Unit => O) (fun _ x _ => x⁻¹) (fun _ _ => A)
    hM hκ le_rfl (fun _ => by omega) (fun _ _ _ => hMass)
    (fun _ _ _ b hb => hBoost b hb) ?_
  · have hs : {_i : Unit | O.twist = 2} = ∅ := by
      ext
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      omega
    simpa only [hs, isEmpty_coe_sort, tsum_empty, tsum_fintype, Finset.univ_unique,
      Finset.sum_singleton, sub_zero] using h
  · intro K hKU hK
    obtain ⟨a, ha, haK⟩ := hK.exists_forall_le' continuousOn_id fun x hx => (hKU hx).1
    refine ⟨fun _ => a⁻¹ * ‖A 1 κ‖, Summable.of_finite, 0, 0, fun Q _ x hx _ => ?_⟩
    rw [pow_zero, mul_one, norm_smul, norm_inv, Real.norm_of_nonneg (hKU hx).1.le]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ ha (haK x hx)) (norm_nonneg _)

/-- **Failure of uniformity at the endpoint `x = 0`.** Under the canonical mass and
boost laws, a contribution with nonzero reference matrix element whose dimensionless coefficient
is `x⁻¹` does not tend to zero uniformly on `(0, 1)` as `Q → ∞`, whatever its twist: at each
`Q > 0` it is unbounded as `x → 0`. -/
theorem not_tendstoUniformlyOn_wilsonTerm_inv_Ioo (O : FieldContent) (A : ℝ → ℝ → E)
    {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ)
    (hMass : A M (κ * M) = M ^ ((O.massDimension : ℝ) - 2) • A 1 κ)
    (hBoost : ∀ b > 0, A M (b * (κ * M)) = b ^ (O.lightConeSpin : ℝ) • A M (κ * M))
    (hA : A 1 κ ≠ 0) :
    ¬ TendstoUniformlyOn (fun Q x => O.wilsonTerm (fun _ => x⁻¹) A M κ Q) (fun _ => 0)
      atTop (Ioo 0 1) := by
  intro h
  obtain ⟨Q, hQ1, hQ0⟩ :=
    ((Metric.tendstoUniformlyOn_iff.1 h 1 one_pos).and (eventually_gt_atTop 0)).exists
  have hA' := norm_pos_iff.2 hA
  -- at `(Q, x)` the contribution has norm `c / x` with `c = (M / Q) ^ (twist - 2) ‖A 1 κ‖`,
  -- which is at least one for `x ≤ c`
  have hc : 0 < (M / Q) ^ ((O.twist : ℝ) - 2) * ‖A 1 κ‖ := by positivity
  obtain ⟨x, hx0, hx1, hxc⟩ :
      ∃ x : ℝ, 0 < x ∧ x < 1 ∧ x ≤ (M / Q) ^ ((O.twist : ℝ) - 2) * ‖A 1 κ‖ :=
    ⟨min (1 / 2) _, lt_min (by norm_num) hc, (min_le_left _ _).trans_lt (by norm_num),
      min_le_right _ _⟩
  have hn : ‖O.wilsonTerm (fun _ => x⁻¹) A M κ Q‖ =
      (M / Q) ^ ((O.twist : ℝ) - 2) * ‖A 1 κ‖ / x := by
    rw [O.wilsonTerm_eq _ A hM hκ hQ0 hMass hBoost, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    ring
  have hlt := hQ1 x ⟨hx0, hx1⟩
  rw [dist_zero_left, hn, div_lt_one hx0] at hlt
  linarith

end Endpoint

end EpsilonEridani.Particles.Parton.HigherTwist.FieldContent
