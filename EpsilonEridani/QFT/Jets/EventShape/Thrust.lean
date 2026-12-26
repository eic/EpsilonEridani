/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Jets.Frame.Basic
public import EpsilonEridani.QFT.Jets.Observable.Basic

/-!
# Thrust and the thrust axis

The thrust of a final state relative to a frame measures how well its momenta line up along a
single axis:

  `T = max_n ∑ |p_s · n̂| / ∑ |p_s|`,

the maximum over spatial directions `n̂` of the summed absolute longitudinal momenta, divided by
the summed spatial momentum magnitudes. A maximising direction is a **thrust axis**. The
event-shape variable is `τ = 1 - T`, which vanishes on the two-jet configurations, where every
momentum is parallel or antiparallel to one axis.

Spatial quantities are those of `EpsilonEridani.QFT.Jets.Frame`: the spatial part `p_s` of a
momentum, the spatial pairing `-g a_s b_s` and the magnitude `|p_s| = √(-g p_s p_s)`. An axis is
any `n : V`, normalised by `|n_s|`, so the maximum is a supremum over all of `V` of
`∑ |g p_s n_s| / |n_s|`, with axes of no spatial extent contributing `0`.

## Main definitions

* `Frame.spatialNormSum F s`: the scalar momentum sum `∑ |p_s|`.
* `Frame.longitudinalSum F n s`: the sum `∑ |g p_s n_s|` of the absolute longitudinal momenta
  along `n`, unnormalised.
* `Frame.maxLongitudinalSum F s`: `⨆ n, ∑ |g p_s n_s| / |n_s|`, the numerator of the thrust.
* `Frame.thrust F s`: `maxLongitudinalSum / spatialNormSum`, and `Frame.thrustTau F s = 1 - T`.

## Main statements

The statements about the maximum over axes assume that `g` is symmetric and nonpositive on
spatial momenta, as a Minkowski form is; this gives the Cauchy–Schwarz inequality
`Frame.abs_apply_spatialPart_le`. Neither definiteness nor finite dimension is needed for the
maximisation, which is reduced to a finite one.

* `Frame.isGreatest_maxLongitudinalSum`: the maximum over axes equals the maximum over the
  splittings `s = t + u` of the final state into two parts of `|(∑ t - ∑ u)_s|`. Since there are
  finitely many splittings, this is a finite maximum.
* `Frame.exists_longitudinalSum_div_eq_maxLongitudinalSum`: a **thrust axis exists** for every
  final state, as soon as some momentum has nonzero spatial norm; it can be taken to be the
  maximising `∑ t - ∑ u`.
* `Frame.thrust_nonneg`, `Frame.thrust_le_one`: `0 ≤ T ≤ 1`, so `0 ≤ τ ≤ 1`
  (`Frame.thrustTau_nonneg`, `Frame.thrustTau_le_one`).
* `Frame.thrust_eq_one_iff`, `Frame.thrustTau_eq_zero_iff`: on a final state with nonzero scalar
  momentum sum, `τ = 0` exactly when there is an axis with which every momentum saturates the
  Cauchy–Schwarz inequality, `|g p_s n_s| = |p_s| |n_s|`, that is, every spatial momentum is
  parallel or antiparallel to it (or vanishes).
* `Frame.isIRCSafe_maxLongitudinalSum`: the thrust numerator is infrared and collinear safe, from
  `maxLongitudinalSum s ≤ maxLongitudinalSum (k ::ₘ s) ≤ maxLongitudinalSum s + |k_s|`.
* `Frame.isCollinearSafe_thrust`, `Frame.tendsto_thrust_cons`: the thrust is collinear safe, and
  infrared safe at every final state with nonzero scalar momentum sum.
* `Frame.not_isInfraredSafe_thrust`: the thrust is nevertheless not infrared safe in the sense of
  `IsInfraredSafe`, which asks for the limit at every final state: the empty final state has
  thrust `0`, while a single particle with nonzero spatial momentum has thrust `1`
  (`Frame.thrust_singleton`). The normalisation by `∑ |p_s|` is what fails, at the states where it
  vanishes.

## References

* S. Brandt, Ch. Peyrou, R. Sosnowski and A. Wroblewski, *The principal axis of jets — an attempt
  to analyse high-energy collisions as two-body processes*, Phys. Lett. 12 (1964) 57.
* E. Farhi, *Quantum Chromodynamics test for jets*, Phys. Rev. Lett. 39 (1977) 1587.
* S. Brandt and H. D. Dahmen, *Axes and scalar measures of two-jet and three-jet events*,
  Z. Phys. C 1 (1979) 61, for the maximum over splittings into two parts.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Jets

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open Filter Topology

variable {V : Type} [AddCommGroup V] [Module ℝ V]

namespace Frame

variable {g : Bilin V} (F : Frame g)

/-! ### The scalar momentum sum -/

/-- The scalar momentum sum `∑ |p_s|` of a final state relative to the frame. -/
def spatialNormSum (s : Multiset V) : ℝ :=
  (s.map F.spatialNorm).sum

theorem spatialNormSum_def (s : Multiset V) : F.spatialNormSum s = (s.map F.spatialNorm).sum :=
  (rfl)

@[simp]
theorem spatialNormSum_zero : F.spatialNormSum 0 = 0 := by
  simp [spatialNormSum_def]

@[simp]
theorem spatialNormSum_cons (p : V) (s : Multiset V) :
    F.spatialNormSum (p ::ₘ s) = F.spatialNorm p + F.spatialNormSum s := by
  simp [spatialNormSum_def]

@[simp]
theorem spatialNormSum_add (s t : Multiset V) :
    F.spatialNormSum (s + t) = F.spatialNormSum s + F.spatialNormSum t := by
  simp [spatialNormSum_def]

@[simp]
theorem spatialNormSum_singleton (p : V) : F.spatialNormSum {p} = F.spatialNorm p := by
  simp [spatialNormSum_def]

theorem spatialNormSum_nonneg (s : Multiset V) : 0 ≤ F.spatialNormSum s :=
  Multiset.sum_nonneg fun _ hx => by
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hx
    exact F.spatialNorm_nonneg p

/-- A final state with nonzero scalar momentum sum has a momentum with nonzero spatial norm. -/
theorem exists_spatialNorm_ne_zero_of_spatialNormSum_ne_zero {s : Multiset V}
    (hs : F.spatialNormSum s ≠ 0) : ∃ p ∈ s, F.spatialNorm p ≠ 0 := by
  by_contra! h
  exact hs (Multiset.sum_eq_zero fun _ hx => by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
    exact h p hp)

/-- The scalar momentum sum is collinear safe. -/
theorem isCollinearSafe_spatialNormSum : IsCollinearSafe F.spatialNormSum :=
  isCollinearSafe_multisetSum_map_of_map_smul fun c hc p => by
    rw [spatialNorm_smul, abs_of_nonneg hc, smul_eq_mul]

/-- On a finite-dimensional momentum space with its canonical topology, the scalar momentum sum is
infrared and collinear safe. -/
theorem isIRCSafe_spatialNormSum [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V] :
    IsIRCSafe F.spatialNormSum :=
  ⟨F.isCollinearSafe_spatialNormSum, isInfraredSafe_multisetSum_map_of_tendsto (by
    simpa using F.continuous_spatialNorm.tendsto 0)⟩

/-! ### Longitudinal momenta along an axis -/

/-- The sum `∑ |g p_s n_s|` over a final state of the absolute longitudinal momenta along the axis
`n`, unnormalised: for `|n_s| = 1` it is `∑ |p_s · n̂|`. -/
def longitudinalSum (n : V) (s : Multiset V) : ℝ :=
  (s.map fun p => |g (F.spatialPart p) (F.spatialPart n)|).sum

theorem longitudinalSum_def (n : V) (s : Multiset V) :
    F.longitudinalSum n s = (s.map fun p => |g (F.spatialPart p) (F.spatialPart n)|).sum :=
  (rfl)

@[simp]
theorem longitudinalSum_zero (n : V) : F.longitudinalSum n 0 = 0 := by
  simp [longitudinalSum_def]

@[simp]
theorem longitudinalSum_cons (n p : V) (s : Multiset V) :
    F.longitudinalSum n (p ::ₘ s) =
      |g (F.spatialPart p) (F.spatialPart n)| + F.longitudinalSum n s := by
  simp [longitudinalSum_def]

@[simp]
theorem longitudinalSum_add (n : V) (s t : Multiset V) :
    F.longitudinalSum n (s + t) = F.longitudinalSum n s + F.longitudinalSum n t := by
  simp [longitudinalSum_def]

@[simp]
theorem longitudinalSum_singleton (n p : V) :
    F.longitudinalSum n {p} = |g (F.spatialPart p) (F.spatialPart n)| := by
  simp [longitudinalSum_def]

theorem longitudinalSum_nonneg (n : V) (s : Multiset V) : 0 ≤ F.longitudinalSum n s :=
  Multiset.sum_nonneg fun _ hx => by
    obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hx
    exact abs_nonneg _

/-- The longitudinal momentum sum along an axis is collinear safe. -/
theorem isCollinearSafe_longitudinalSum (n : V) : IsCollinearSafe (F.longitudinalSum n) :=
  isCollinearSafe_multisetSum_map_of_map_smul fun c hc p => by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]

/-- On a finite-dimensional momentum space with its canonical topology, the longitudinal momentum
sum along an axis is infrared and collinear safe. -/
theorem isIRCSafe_longitudinalSum [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V]
    (n : V) : IsIRCSafe (F.longitudinalSum n) :=
  ⟨F.isCollinearSafe_longitudinalSum n, isInfraredSafe_multisetSum_map_of_tendsto (by
    simpa using ((F.continuous_apply_spatialPart.comp
      (continuous_id.prodMk continuous_const)).abs.tendsto 0 :
        Tendsto (fun p => |g (F.spatialPart p) (F.spatialPart n)|) _ _))⟩

section CauchySchwarz

variable (hg : g.IsSymm) (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0)
include hg hs

/-- The longitudinal momentum sum along `n` is at most `|n_s|` times the scalar momentum sum. -/
theorem longitudinalSum_le (n : V) (s : Multiset V) :
    F.longitudinalSum n s ≤ F.spatialNorm n * F.spatialNormSum s := by
  rw [longitudinalSum_def, spatialNormSum_def, ← Multiset.sum_map_mul_left]
  refine Multiset.sum_map_le_sum_map _ _ fun p _ => ?_
  rw [mul_comm]
  exact F.abs_apply_spatialPart_le hg hs p n

/-- The normalised longitudinal momentum sum along any axis is at most the scalar momentum sum. -/
theorem longitudinalSum_div_le (n : V) (s : Multiset V) :
    F.longitudinalSum n s / F.spatialNorm n ≤ F.spatialNormSum s := by
  rcases (F.spatialNorm_nonneg n).eq_or_lt with h | h
  · rw [← h, div_zero]
    exact F.spatialNormSum_nonneg s
  · rw [div_le_iff₀' h]
    exact F.longitudinalSum_le hg hs n s

end CauchySchwarz

/-! ### Splittings into two parts -/

/-- The pairing of a summed spatial momentum with a spatial axis is the sum of the pairings. -/
private theorem sum_map_apply_spatialPart (n : V) (t : Multiset V) :
    (t.map fun p => g (F.spatialPart p) (F.spatialPart n)).sum =
      g (F.spatialPart t.sum) (F.spatialPart n) :=
  Multiset.induction_on t (by simp) fun a t ih => by simp [ih]

/-- For every axis `n` there is a splitting `s = t + u` of the final state that dominates the
longitudinal momentum sum along `n`: `∑ |g p_s n_s| ≤ |n_s| |(∑ t - ∑ u)_s|`. The part `t` collects
the momenta with `-g p_s n_s ≥ 0`, so the absolute values become signs. -/
theorem exists_longitudinalSum_le (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (n : V) (s : Multiset V) :
    ∃ t u : Multiset V, t + u = s ∧
      F.longitudinalSum n s ≤ F.spatialNorm n * F.spatialNorm (t.sum - u.sum) := by
  classical
  set φ : V → ℝ := fun p => g (F.spatialPart p) (F.spatialPart n) with hφ
  set t := s.filter fun p => φ p ≤ 0
  set u := s.filter fun p => ¬φ p ≤ 0
  have hst : t + u = s := Multiset.filter_add_not _ s
  refine ⟨t, u, hst, ?_⟩
  have ht : F.longitudinalSum n t = -(t.map φ).sum := by
    rw [longitudinalSum_def, ← Multiset.sum_map_neg]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun p hp =>
      abs_of_nonpos (Multiset.mem_filter.1 hp).2)
  have hu : F.longitudinalSum n u = (u.map φ).sum := by
    rw [longitudinalSum_def]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun p hp =>
      abs_of_nonneg (le_of_not_ge (Multiset.mem_filter.1 hp).2))
  rw [hφ, F.sum_map_apply_spatialPart] at ht hu
  calc F.longitudinalSum n s = -g (F.spatialPart (t.sum - u.sum)) (F.spatialPart n) := by
        rw [← hst, longitudinalSum_add, ht, hu]
        simp only [map_sub, LinearMap.sub_apply]
        ring
    _ ≤ |g (F.spatialPart (t.sum - u.sum)) (F.spatialPart n)| := neg_le_abs _
    _ ≤ F.spatialNorm (t.sum - u.sum) * F.spatialNorm n := F.abs_apply_spatialPart_le hg hs _ _
    _ = F.spatialNorm n * F.spatialNorm (t.sum - u.sum) := mul_comm _ _

/-- Along the axis `P = ∑ t - ∑ u` of a splitting `s = t + u`, the longitudinal momentum sum is at
least `|P_s|²`: `∑ |g p_s P_s| ≥ -g P_s P_s`. -/
theorem sq_spatialNorm_le_longitudinalSum (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0)
    {s t u : Multiset V} (h : t + u = s) :
    F.spatialNorm (t.sum - u.sum) ^ 2 ≤ F.longitudinalSum (t.sum - u.sum) s := by
  set P := t.sum - u.sum with hPdef
  have ht : -(t.map fun p => g (F.spatialPart p) (F.spatialPart P)).sum ≤
      F.longitudinalSum P t := by
    rw [longitudinalSum_def, ← Multiset.sum_map_neg]
    exact Multiset.sum_map_le_sum_map _ _ fun _ _ => neg_le_abs _
  have hu : (u.map fun p => g (F.spatialPart p) (F.spatialPart P)).sum ≤
      F.longitudinalSum P u :=
    Multiset.sum_map_le_sum_map _ _ fun _ _ => le_abs_self _
  rw [F.sum_map_apply_spatialPart] at ht hu
  have hP : g (F.spatialPart P) (F.spatialPart P) =
      g (F.spatialPart t.sum) (F.spatialPart P) - g (F.spatialPart u.sum) (F.spatialPart P) := by
    simp only [hPdef, map_sub, LinearMap.sub_apply]
    ring
  rw [spatialNorm_def, Real.sq_sqrt (neg_nonneg.2 (hs P)), ← h, longitudinalSum_add]
  linarith

/-! ### The thrust numerator -/

/-- The thrust numerator `max_n ∑ |p_s · n̂|`, as the supremum over all axes `n` of
`∑ |g p_s n_s| / |n_s|`; an axis with `n_s = 0` contributes `0`. -/
def maxLongitudinalSum (s : Multiset V) : ℝ :=
  ⨆ n : V, F.longitudinalSum n s / F.spatialNorm n

theorem maxLongitudinalSum_def (s : Multiset V) :
    F.maxLongitudinalSum s = ⨆ n : V, F.longitudinalSum n s / F.spatialNorm n :=
  (rfl)

@[simp]
theorem maxLongitudinalSum_zero : F.maxLongitudinalSum 0 = 0 := by
  simp [maxLongitudinalSum_def]

theorem maxLongitudinalSum_nonneg (s : Multiset V) : 0 ≤ F.maxLongitudinalSum s :=
  Real.iSup_nonneg fun n => div_nonneg (F.longitudinalSum_nonneg n s) (F.spatialNorm_nonneg n)

/-- The thrust numerator is collinear safe: the longitudinal momentum sum along every axis is. -/
theorem isCollinearSafe_maxLongitudinalSum : IsCollinearSafe F.maxLongitudinalSum :=
  isCollinearSafe_def.2 fun s p z hz => by
    have h (n : V) := isCollinearSafe_def.1 (F.isCollinearSafe_longitudinalSum n) s p z hz
    simp only [maxLongitudinalSum_def, h]

section CauchySchwarz

variable (hg : g.IsSymm) (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0)
include hg hs

theorem bddAbove_range_longitudinalSum_div (s : Multiset V) :
    BddAbove (Set.range fun n => F.longitudinalSum n s / F.spatialNorm n) :=
  ⟨F.spatialNormSum s, Set.forall_mem_range.2 fun n => F.longitudinalSum_div_le hg hs n s⟩

theorem longitudinalSum_div_le_maxLongitudinalSum (n : V) (s : Multiset V) :
    F.longitudinalSum n s / F.spatialNorm n ≤ F.maxLongitudinalSum s :=
  le_ciSup (F.bddAbove_range_longitudinalSum_div hg hs s) n

/-- The thrust numerator is at most the scalar momentum sum. -/
theorem maxLongitudinalSum_le_spatialNormSum (s : Multiset V) :
    F.maxLongitudinalSum s ≤ F.spatialNormSum s :=
  ciSup_le fun n => F.longitudinalSum_div_le hg hs n s

/-- The thrust numerator is the largest spatial momentum magnitude `|(∑ t - ∑ u)_s|` over the
splittings `s = t + u` of the final state into two parts. In particular the supremum over axes
defining it is a maximum over the finitely many splittings. -/
theorem isGreatest_maxLongitudinalSum (s : Multiset V) :
    IsGreatest ((fun x : Multiset V × Multiset V => F.spatialNorm (x.1.sum - x.2.sum)) ''
      {x | x.1 + x.2 = s}) (F.maxLongitudinalSum s) := by
  -- every splitting is dominated by the axis it defines
  have hub : ∀ t u : Multiset V, t + u = s →
      F.spatialNorm (t.sum - u.sum) ≤ F.maxLongitudinalSum s := by
    intro t u h
    rcases (F.spatialNorm_nonneg (t.sum - u.sum)).eq_or_lt with hP | hP
    · rw [← hP]
      exact F.maxLongitudinalSum_nonneg s
    · refine le_trans ?_ (F.longitudinalSum_div_le_maxLongitudinalSum hg hs (t.sum - u.sum) s)
      rw [le_div_iff₀ hP, ← sq]
      exact F.sq_spatialNorm_le_longitudinalSum hs h
  -- a largest splitting dominates every axis
  obtain ⟨x, hx, hmax⟩ := Multiset.exists_max_image
    (fun x : Multiset V × Multiset V => F.spatialNorm (x.1.sum - x.2.sum))
    (s := s.antidiagonal) (Multiset.card_pos.1 (by simp))
  rw [Multiset.mem_antidiagonal] at hx
  refine ⟨⟨x, hx, le_antisymm (hub x.1 x.2 hx) (ciSup_le fun n => ?_)⟩, ?_⟩
  · obtain ⟨t, u, htu, hle⟩ := F.exists_longitudinalSum_le hg hs n s
    rcases (F.spatialNorm_nonneg n).eq_or_lt with hn | hn
    · rw [← hn, div_zero]
      exact F.spatialNorm_nonneg _
    · rw [div_le_iff₀' hn]
      exact hle.trans (mul_le_mul_of_nonneg_left
        (hmax (t, u) (Multiset.mem_antidiagonal.2 htu)) hn.le)
  · rintro _ ⟨y, hy, rfl⟩
    exact hub y.1 y.2 hy

/-- A **thrust axis exists**: as soon as some momentum has nonzero spatial norm, the supremum
defining the thrust numerator is attained at an axis of nonzero spatial norm. -/
theorem exists_longitudinalSum_div_eq_maxLongitudinalSum (hV : ∃ v, F.spatialNorm v ≠ 0)
    (s : Multiset V) : ∃ n, F.spatialNorm n ≠ 0 ∧
      F.longitudinalSum n s / F.spatialNorm n = F.maxLongitudinalSum s := by
  obtain ⟨⟨⟨t, u⟩, htu, hM⟩, -⟩ := F.isGreatest_maxLongitudinalSum hg hs s
  simp only at hM
  rcases (F.spatialNorm_nonneg (t.sum - u.sum)).eq_or_lt with hP | hP
  · -- every axis attains the value `0`
    obtain ⟨v, hv⟩ := hV
    refine ⟨v, hv, le_antisymm ?_ ?_⟩
    · exact F.longitudinalSum_div_le_maxLongitudinalSum hg hs v s
    · rw [← hM, ← hP]
      exact div_nonneg (F.longitudinalSum_nonneg v s) (F.spatialNorm_nonneg v)
  · refine ⟨t.sum - u.sum, hP.ne', le_antisymm
      (F.longitudinalSum_div_le_maxLongitudinalSum hg hs _ s) ?_⟩
    rw [← hM, le_div_iff₀ hP, ← sq]
    exact F.sq_spatialNorm_le_longitudinalSum hs htu

/-- Adding a momentum does not decrease the thrust numerator. -/
theorem maxLongitudinalSum_le_cons (k : V) (s : Multiset V) :
    F.maxLongitudinalSum s ≤ F.maxLongitudinalSum (k ::ₘ s) :=
  ciSup_mono (F.bddAbove_range_longitudinalSum_div hg hs _) fun n =>
    div_le_div_of_nonneg_right (by simp) (F.spatialNorm_nonneg n)

/-- Adding a momentum `k` raises the thrust numerator by at most `|k_s|`. -/
theorem maxLongitudinalSum_cons_le (k : V) (s : Multiset V) :
    F.maxLongitudinalSum (k ::ₘ s) ≤ F.maxLongitudinalSum s + F.spatialNorm k := by
  refine ciSup_le fun n => ?_
  rcases (F.spatialNorm_nonneg n).eq_or_lt with hn | hn
  · rw [← hn, div_zero]
    exact add_nonneg (F.maxLongitudinalSum_nonneg s) (F.spatialNorm_nonneg k)
  · rw [longitudinalSum_cons, add_div, add_comm]
    refine add_le_add (F.longitudinalSum_div_le_maxLongitudinalSum hg hs n s) ?_
    rw [div_le_iff₀ hn]
    exact F.abs_apply_spatialPart_le hg hs k n

/-- On a finite-dimensional momentum space with its canonical topology, the thrust numerator is
infrared and collinear safe. -/
theorem isIRCSafe_maxLongitudinalSum [TopologicalSpace V] [IsModuleTopology ℝ V]
    [Module.Finite ℝ V] : IsIRCSafe F.maxLongitudinalSum := by
  refine ⟨F.isCollinearSafe_maxLongitudinalSum, isInfraredSafe_def.2 fun s => ?_⟩
  have hk : Tendsto (fun k => F.maxLongitudinalSum s + F.spatialNorm k) (𝓝 0)
      (𝓝 (F.maxLongitudinalSum s)) := by
    simpa using (F.continuous_spatialNorm.tendsto 0).const_add (F.maxLongitudinalSum s)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hk
    (fun k => F.maxLongitudinalSum_le_cons hg hs k s)
    fun k => F.maxLongitudinalSum_cons_le hg hs k s

end CauchySchwarz

/-! ### The thrust -/

/-- The **thrust** `T = max_n ∑ |p_s · n̂| / ∑ |p_s|` of a final state relative to the frame. It is
`0` on a final state whose scalar momentum sum vanishes. -/
def thrust (s : Multiset V) : ℝ :=
  F.maxLongitudinalSum s / F.spatialNormSum s

theorem thrust_def (s : Multiset V) :
    F.thrust s = F.maxLongitudinalSum s / F.spatialNormSum s :=
  (rfl)

@[simp]
theorem thrust_zero : F.thrust 0 = 0 := by
  simp [thrust_def]

theorem thrust_nonneg (s : Multiset V) : 0 ≤ F.thrust s :=
  div_nonneg (F.maxLongitudinalSum_nonneg s) (F.spatialNormSum_nonneg s)

/-- The thrust is collinear safe. -/
theorem isCollinearSafe_thrust : IsCollinearSafe F.thrust :=
  F.isCollinearSafe_maxLongitudinalSum.map₂ (· / ·) F.isCollinearSafe_spatialNormSum

/-- The thrust-based event shape `τ = 1 - T`, which vanishes on the two-jet configurations. -/
def thrustTau (s : Multiset V) : ℝ :=
  1 - F.thrust s

theorem thrustTau_def (s : Multiset V) : F.thrustTau s = 1 - F.thrust s :=
  (rfl)

theorem thrustTau_le_one (s : Multiset V) : F.thrustTau s ≤ 1 :=
  sub_le_self 1 (F.thrust_nonneg s)

/-- The event shape `τ = 1 - T` is collinear safe. -/
theorem isCollinearSafe_thrustTau : IsCollinearSafe F.thrustTau :=
  F.isCollinearSafe_thrust.map (1 - ·)

section CauchySchwarz

variable (hg : g.IsSymm) (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0)
include hg hs

theorem thrust_le_one (s : Multiset V) : F.thrust s ≤ 1 :=
  div_le_one_of_le₀ (F.maxLongitudinalSum_le_spatialNormSum hg hs s) (F.spatialNormSum_nonneg s)

/-- On a final state with nonzero scalar momentum sum, the thrust is `1` exactly when some axis
`n` of nonzero spatial norm saturates the Cauchy–Schwarz inequality with every momentum,
`|g p_s n_s| = |p_s| |n_s|`: every spatial momentum is parallel or antiparallel to `n_s`, or
vanishes. -/
theorem thrust_eq_one_iff {s : Multiset V} (hD : F.spatialNormSum s ≠ 0) :
    F.thrust s = 1 ↔ ∃ n, F.spatialNorm n ≠ 0 ∧
      ∀ p ∈ s, |g (F.spatialPart p) (F.spatialPart n)| = F.spatialNorm p * F.spatialNorm n := by
  rw [thrust_def, div_eq_one_iff_eq hD]
  have hsum (n : V) : (s.map fun p => F.spatialNorm p * F.spatialNorm n).sum =
      F.spatialNormSum s * F.spatialNorm n := by
    rw [Multiset.sum_map_mul_right, spatialNormSum_def]
  constructor
  · intro hM
    obtain ⟨p, -, hp⟩ := F.exists_spatialNorm_ne_zero_of_spatialNormSum_ne_zero hD
    obtain ⟨n, hn, hLn⟩ := F.exists_longitudinalSum_div_eq_maxLongitudinalSum hg hs ⟨p, hp⟩ s
    refine ⟨n, hn, ?_⟩
    rw [hM, div_eq_iff hn, longitudinalSum_def, ← hsum] at hLn
    by_contra! hne
    obtain ⟨q, hq, hqne⟩ := hne
    refine (Multiset.sum_lt_sum (fun p _ => F.abs_apply_spatialPart_le hg hs p n)
      ⟨q, hq, lt_of_le_of_ne (F.abs_apply_spatialPart_le hg hs q n) hqne⟩).ne hLn
  · rintro ⟨n, hn, hpar⟩
    refine le_antisymm (F.maxLongitudinalSum_le_spatialNormSum hg hs s) ?_
    have hL : F.longitudinalSum n s = F.spatialNormSum s * F.spatialNorm n := by
      rw [longitudinalSum_def, ← hsum]
      exact congrArg Multiset.sum (Multiset.map_congr rfl hpar)
    calc F.spatialNormSum s = F.longitudinalSum n s / F.spatialNorm n := by
          rw [hL, mul_div_cancel_right₀ _ hn]
      _ ≤ F.maxLongitudinalSum s := F.longitudinalSum_div_le_maxLongitudinalSum hg hs n s

/-- A single particle with nonzero spatial momentum has thrust `1`. -/
theorem thrust_singleton {p : V} (hp : F.spatialNorm p ≠ 0) : F.thrust {p} = 1 := by
  refine (F.thrust_eq_one_iff hg hs (by rwa [spatialNormSum_singleton])).2 ⟨p, hp, fun q hq => ?_⟩
  rw [Multiset.mem_singleton.1 hq, ← sq, spatialNorm_def, Real.sq_sqrt (neg_nonneg.2 (hs p)),
    abs_of_nonpos (hs p)]

theorem thrustTau_nonneg (s : Multiset V) : 0 ≤ F.thrustTau s :=
  sub_nonneg.2 (F.thrust_le_one hg hs s)

/-- On a final state with nonzero scalar momentum sum, `τ = 0` exactly on the two-jet
configurations: those with an axis to which every spatial momentum is parallel or antiparallel, in
the sense of `Frame.thrust_eq_one_iff`. -/
theorem thrustTau_eq_zero_iff {s : Multiset V} (hD : F.spatialNormSum s ≠ 0) :
    F.thrustTau s = 0 ↔ ∃ n, F.spatialNorm n ≠ 0 ∧
      ∀ p ∈ s, |g (F.spatialPart p) (F.spatialPart n)| = F.spatialNorm p * F.spatialNorm n := by
  rw [thrustTau_def, sub_eq_zero, eq_comm]
  exact F.thrust_eq_one_iff hg hs hD

/-- On a finite-dimensional momentum space with its canonical topology, the thrust is infrared
safe at every final state with nonzero scalar momentum sum. -/
theorem tendsto_thrust_cons [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V]
    {s : Multiset V} (hD : F.spatialNormSum s ≠ 0) :
    Tendsto (fun k => F.thrust (k ::ₘ s)) (𝓝 0) (𝓝 (F.thrust s)) :=
  (isInfraredSafe_def.1 (F.isIRCSafe_maxLongitudinalSum hg hs).infrared s).div
    (isInfraredSafe_def.1 F.isIRCSafe_spatialNormSum.infrared s) hD

/-- On a finite-dimensional momentum space with its canonical topology, `τ = 1 - T` is infrared
safe at every final state with nonzero scalar momentum sum. -/
theorem tendsto_thrustTau_cons [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V]
    {s : Multiset V} (hD : F.spatialNormSum s ≠ 0) :
    Tendsto (fun k => F.thrustTau (k ::ₘ s)) (𝓝 0) (𝓝 (F.thrustTau s)) :=
  (F.tendsto_thrust_cons hg hs hD).const_sub 1

/-- The thrust is not infrared safe at the empty final state, as soon as some momentum has
nonzero spatial norm: the empty final state has thrust `0`, while adding a single soft momentum
with nonzero spatial part gives thrust `1`. -/
theorem not_isInfraredSafe_thrust [TopologicalSpace V] [ContinuousSMul ℝ V]
    (hV : ∃ v, F.spatialNorm v ≠ 0) : ¬IsInfraredSafe F.thrust := by
  intro h
  obtain ⟨v, hv⟩ := hV
  have hlim : Tendsto (fun c : ℝ => c • v) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous fun c : ℝ => c • v := continuous_id.smul continuous_const
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun c : ℝ => F.thrust {c • v}) (𝓝[≠] 0) (𝓝 0) := by
    simpa [Function.comp_def] using (isInfraredSafe_def.1 h 0).comp hlim
  have h1 : Tendsto (fun c : ℝ => F.thrust {c • v}) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun c hc =>
      (F.thrust_singleton hg hs (by simpa using ⟨hc, hv⟩)).symm)
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

end CauchySchwarz

end Frame

end Jets
end QFT
end EpsilonEridani
