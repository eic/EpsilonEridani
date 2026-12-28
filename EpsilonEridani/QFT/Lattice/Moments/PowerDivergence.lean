/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Power divergences in lattice moment mixing

In a basis written in lattice units, the dimensionless mixing coefficients multiply the
matrix elements made dimensionless using the lattice spacing. Returning a row to physical
units gives a factor `a ^ (dᵢ - d)` for a column of mass dimension `dᵢ` in a row of dimension
`d`.

* `tendsto_norm_atTop_of_latticeUnits` proves power divergence when, after rescaling the
  row by `a ^ (d - b)` for some `b < d`, the higher-dimensional terms vanish and the norm
  of the rescaled sum at the lowest dimension `d₀` stays bounded away from zero.
  `tendsto_norm_atTop_of_latticeUnits_of_tendsto_leading` applies when `d₀ < d`, the
  dimension-`d₀` sum converges to a nonzero limit, and the higher columns vanish after
  rescaling the row by `a ^ (d - d₀)`.
* Under the same hypotheses, `tendsto_norm_atTop_of_latticeUnits_of_tendsto_sub` shows
  that any counterterm giving a finite subtracted limit diverges in norm. If `d₀ < d`,
  the lowest-dimensional sum converges, and the higher contributions to the row
  vanish after rescaling by `a ^ (d - d₀)`, then
  `tendsto_rpow_smul_of_latticeUnits_of_tendsto_sub` identifies the limit of the rescaled
  counterterm.
* `tendsto_sub_sum_rpow_smul_of_latticeUnits` gives the finite limit after exact subtraction
  of all lower-dimensional terms, when the dimension-`d` sum converges and the scaled
  higher columns vanish.
* `le_of_latticeUnits_of_tendsto` bounds the spin of moments with finite unsubtracted limits
  when the divergence hypotheses hold for every row above the bound.

The row in lattice units is a hypothesis supplied by the discretization. In a symmetry-adapted
basis, the regulator determines the coefficients among the channels allowed by symmetry.
The hypercubic group can allow channels between different spins through a shared constituent.
For a matrix element the nonvanishing hypothesis is on the sum of coefficient times matrix
element at the lowest dimension. A nonzero mixing coefficient alone does not ensure that its
contribution in a particular state is nonzero.

## References

* M. Göckeler et al., *Lattice operators for moments of the structure functions and their
  transformation under the hypercubic group*, Phys. Rev. D 54 (1996) 5705–5714.
-/

public section

namespace EpsilonEridani.QFT.Lattice.Moments

open Filter Set
open scoped Topology

variable {E ι : Type*}

/-- Convert a mixing row from lattice units to physical units, at positive spacing `a`.
The entry `term i` includes the dimensionless coefficient times the matrix element in column
`i` before the conversion factors are applied. -/
theorem eq_sum_rpow_smul_of_latticeUnits [AddCommMonoid E] [Module ℝ E]
    {s : Finset ι} {dim : ι → ℝ} {a d : ℝ} (ha : 0 < a) {M : E} {term : ι → E}
    (h : a ^ d • M = ∑ i ∈ s, a ^ dim i • term i) :
    M = ∑ i ∈ s, a ^ (dim i - d) • term i := by
  calc
    M = a ^ (-d) • (a ^ d • M) := by
      rw [smul_smul, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_smul]
    _ = _ := by
      rw [h, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul, ← Real.rpow_add ha, neg_add_eq_sub]

variable {s : Finset ι} {dim : ι → ℝ} {d d₀ : ℝ}
  {M : ℝ → E} {term : ι → ℝ → E} {L : E}

private theorem eventuallyEq_rpow_smul_sum_of_latticeUnits [AddCommMonoid E] [Module ℝ E]
    (hrow : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ^ d • M a = ∑ i ∈ s, a ^ dim i • term i a) :
    (fun a ↦ a ^ (d - d₀) • M a) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun a ↦ ∑ i ∈ s, a ^ (dim i - d₀) • term i a) := by
  filter_upwards [hrow, self_mem_nhdsWithin] with a ha haPos
  rw [eq_sum_rpow_smul_of_latticeUnits (Set.mem_Ioi.mp haPos) ha, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul, ← Real.rpow_add (Set.mem_Ioi.mp haPos)]
  congr 2
  ring

private theorem sum_filter_rpow_smul_eq [AddCommMonoid E] [Module ℝ E] {a b : ℝ} :
    (∑ i ∈ s.filter (fun i ↦ dim i = d₀), a ^ (dim i - b) • term i a) =
      a ^ (d₀ - b) • ∑ i ∈ s.filter (fun i ↦ dim i = d₀), term i a := by
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]

private theorem tendsto_sum_higher_rpow_smul [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] {b : ℝ}
    (hdim : ∀ i ∈ s, d₀ ≤ dim i)
    (hhigh : ∀ i ∈ s, d₀ < dim i →
      Tendsto (fun a ↦ a ^ (dim i - b) • term i a) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun a ↦ ∑ i ∈ s.filter (fun i ↦ dim i ≠ d₀), a ^ (dim i - b) • term i a)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using
    tendsto_finsetSum (s.filter (fun i ↦ dim i ≠ d₀)) (fun i hi ↦
      hhigh i (Finset.mem_filter.mp hi).1
        ((hdim i (Finset.mem_filter.mp hi).1).lt_of_ne (Finset.mem_filter.mp hi).2.symm))

/-- If every column has mass dimension at least `d₀`, the dimension-`d₀` sum converges
to `L`, and the scaled higher columns vanish, the row scaled by `a ^ (d - d₀)` converges
to `L`. -/
theorem tendsto_rpow_smul_of_latticeUnits [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E]
    (hrow : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ^ d • M a = ∑ i ∈ s, a ^ dim i • term i a)
    (hdim : ∀ i ∈ s, d₀ ≤ dim i)
    (hlead : Tendsto (fun a ↦ ∑ i ∈ s.filter (fun i ↦ dim i = d₀), term i a)
      (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hhigh : ∀ i ∈ s, d₀ < dim i →
      Tendsto (fun a ↦ a ^ (dim i - d₀) • term i a) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun a ↦ a ^ (d - d₀) • M a) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  rw [← add_zero L]
  refine (hlead.add (tendsto_sum_higher_rpow_smul hdim hhigh)).congr' ?_
  filter_upwards [eventuallyEq_rpow_smul_sum_of_latticeUnits (d₀ := d₀) hrow] with a ha
  rw [ha, ← Finset.sum_filter_add_sum_filter_not s (fun i ↦ dim i = d₀),
    sum_filter_rpow_smul_eq, sub_self, Real.rpow_zero, one_smul]

/-- Suppose every column has dimension at least `d₀`. If for some `b < d` the rescaled
higher columns vanish and the norm of the dimension-`d₀` sum is eventually at least
`c * a ^ (b - d₀)` for `c > 0`, the norm of the row diverges as `a → 0⁺`. The lower bound
is on the norm of the sum because columns of the same dimension can cancel. -/
theorem tendsto_norm_atTop_of_latticeUnits [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b c : ℝ}
    (hrow : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ^ d • M a = ∑ i ∈ s, a ^ dim i • term i a)
    (hdim : ∀ i ∈ s, d₀ ≤ dim i) (hbd : b < d) (hc : 0 < c)
    (hhigh : ∀ i ∈ s, d₀ < dim i →
      Tendsto (fun a ↦ a ^ (dim i - b) • term i a) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hlead : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      c * a ^ (b - d₀) ≤ ‖∑ i ∈ s.filter (fun i ↦ dim i = d₀), term i a‖) :
    Tendsto (fun a ↦ ‖M a‖) (𝓝[>] (0 : ℝ)) atTop := by
  let higher := s.filter (fun i ↦ dim i ≠ d₀)
  have hsum := tendsto_sum_higher_rpow_smul hdim hhigh
  have hc' : 0 < c / 2 := div_pos hc (by norm_num)
  have hpow := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hbd)).const_mul_atTop hc'
  have hsmall := hsum.norm.eventually_lt_const (by simpa only [norm_zero] using hc')
  refine tendsto_atTop_mono' _ ?_ hpow
  filter_upwards [eventuallyEq_rpow_smul_sum_of_latticeUnits (d₀ := b) hrow,
    hlead, hsmall, self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
    with a hscale hlow hsmall ha
  have haPos : 0 < a := Set.mem_Ioi.mp ha
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ dim i = d₀),
    sum_filter_rpow_smul_eq] at hscale
  have hnorm : c ≤ ‖a ^ (d₀ - b) • ∑ i ∈ s.filter (fun i ↦ dim i = d₀), term i a‖ := by
    have h := mul_le_mul_of_nonneg_left hlow (Real.rpow_nonneg haPos.le (d₀ - b))
    rw [mul_left_comm, ← Real.rpow_add haPos, sub_add_sub_cancel, sub_self,
      Real.rpow_zero, mul_one] at h
    simpa only [norm_smul_of_nonneg (Real.rpow_nonneg haPos.le _)] using h
  have hhalf : c / 2 ≤ a ^ (d - b) * ‖M a‖ := by
    have htriangle := norm_sub_le (a ^ (d - b) • M a)
      (∑ i ∈ higher, a ^ (dim i - b) • term i a)
    have hsub := (eq_sub_of_add_eq hscale.symm).symm
    rw [hsub, norm_smul_of_nonneg (Real.rpow_nonneg haPos.le _) (M a)] at htriangle
    linarith only [htriangle, hnorm, hsmall]
  calc
    c / 2 * a ^ (b - d) ≤ (a ^ (d - b) * ‖M a‖) * a ^ (b - d) :=
      mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg haPos.le _)
    _ = ‖M a‖ := by
      rw [mul_right_comm, ← Real.rpow_add haPos, sub_add_sub_cancel, sub_self,
        Real.rpow_zero, one_mul]

/-- If the sum of the dimension-`d₀` columns converges to a nonzero limit, its norm
eventually has a positive lower bound. -/
theorem exists_pos_eventually_le_norm_sum_of_tendsto [NormedAddCommGroup E]
    (hlead : Tendsto (fun a ↦ ∑ i ∈ s.filter (fun i ↦ dim i = d₀), term i a)
      (𝓝[>] (0 : ℝ)) (𝓝 L)) (hne : L ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      c ≤ ‖∑ i ∈ s.filter (fun i ↦ dim i = d₀), term i a‖ := by
  have hpos := norm_pos_iff.mpr hne
  exact ⟨‖L‖ / 2, half_pos hpos, hlead.norm.eventually_const_le (half_lt_self hpos)⟩

/-- If the lowest dimension `d₀` is below the row dimension `d`, the dimension-`d₀` sum
converges to a nonzero limit, and the scaled higher columns vanish, then the norm of the
row diverges as `a → 0⁺`. -/
theorem tendsto_norm_atTop_of_latticeUnits_of_tendsto_leading
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hrow : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ^ d • M a = ∑ i ∈ s, a ^ dim i • term i a)
    (hdim : ∀ i ∈ s, d₀ ≤ dim i)
    (hlead : Tendsto (fun a ↦ ∑ i ∈ s.filter (fun i ↦ dim i = d₀), term i a)
      (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hhigh : ∀ i ∈ s, d₀ < dim i →
      Tendsto (fun a ↦ a ^ (dim i - d₀) • term i a) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hlt : d₀ < d) (hne : L ≠ 0) :
    Tendsto (fun a ↦ ‖M a‖) (𝓝[>] (0 : ℝ)) atTop := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_eventually_le_norm_sum_of_tendsto hlead hne
  exact tendsto_norm_atTop_of_latticeUnits hrow hdim hlt hc hhigh (by simpa using hbound)

/-- Suppose every column has dimension at least `d₀`, the dimension-`d₀` sum converges to `L`,
and the scaled higher columns vanish. If `d₀ < d` and subtracting a counterterm `C` gives a
finite continuum limit, then `a ^ (d - d₀) • C a` converges to `L`. -/
theorem tendsto_rpow_smul_of_latticeUnits_of_tendsto_sub [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {C : ℝ → E} {m : E}
    (hrow : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ^ d • M a = ∑ i ∈ s, a ^ dim i • term i a)
    (hdim : ∀ i ∈ s, d₀ ≤ dim i)
    (hlead : Tendsto (fun a ↦ ∑ i ∈ s.filter (fun i ↦ dim i = d₀), term i a)
      (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hhigh : ∀ i ∈ s, d₀ < dim i →
      Tendsto (fun a ↦ a ^ (dim i - d₀) • term i a) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hlt : d₀ < d) (hsub : Tendsto (fun a ↦ M a - C a) (𝓝[>] (0 : ℝ)) (𝓝 m)) :
    Tendsto (fun a ↦ a ^ (d - d₀) • C a) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  simpa only [smul_sub, sub_sub_cancel, zero_smul, sub_zero] using
    (tendsto_rpow_smul_of_latticeUnits hrow hdim hlead hhigh).sub
      ((TauCeti.tendsto_rpow_nhdsGT_zero (sub_pos.mpr hlt)).smul hsub)

/-- Under the power-divergence hypotheses, any counterterm yielding a finite subtracted
continuum limit must diverge in norm. -/
theorem tendsto_norm_atTop_of_latticeUnits_of_tendsto_sub [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ℝ → E} {m : E} {b c : ℝ}
    (hrow : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ^ d • M a = ∑ i ∈ s, a ^ dim i • term i a)
    (hdim : ∀ i ∈ s, d₀ ≤ dim i) (hbd : b < d) (hc : 0 < c)
    (hhigh : ∀ i ∈ s, d₀ < dim i →
      Tendsto (fun a ↦ a ^ (dim i - b) • term i a) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hlead : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      c * a ^ (b - d₀) ≤ ‖∑ i ∈ s.filter (fun i ↦ dim i = d₀), term i a‖)
    (hsub : Tendsto (fun a ↦ M a - C a) (𝓝[>] (0 : ℝ)) (𝓝 m)) :
    Tendsto (fun a ↦ ‖C a‖) (𝓝[>] (0 : ℝ)) atTop := by
  have hM := tendsto_norm_atTop_of_latticeUnits hrow hdim hbd hc hhigh hlead
  refine tendsto_atTop_mono' _ ?_ (hM.atTop_add hsub.norm.neg)
  filter_upwards with a
  simpa only [← sub_eq_add_neg, sub_le_iff_le_add, add_comm] using
    norm_le_insert' (M a) (C a)

/-- If the dimension-`d` sum converges to `L` and the rescaled higher columns vanish, subtracting
the lower-dimensional terms gives a row that converges to `L`. The lower-dimensional
terms enter the subtraction at the original lattice spacing and need no convergence. -/
theorem tendsto_sub_sum_rpow_smul_of_latticeUnits [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E]
    (hrow : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ^ d • M a = ∑ i ∈ s, a ^ dim i • term i a)
    (hlead : Tendsto (fun a ↦ ∑ i ∈ s.filter (fun i ↦ dim i = d), term i a)
      (𝓝[>] (0 : ℝ)) (𝓝 L))
    (hhigh : ∀ i ∈ s, d < dim i →
      Tendsto (fun a ↦ a ^ (dim i - d) • term i a) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun a ↦ M a - ∑ i ∈ s.filter (fun i ↦ dim i < d),
      a ^ (dim i - d) • term i a) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  let retained := s.filter (fun i ↦ d ≤ dim i)
  have heq : retained.filter (fun i ↦ dim i = d) = s.filter (fun i ↦ dim i = d) := by
    ext i
    simp only [retained, Finset.mem_filter]
    grind
  have hretained : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      a ^ d • (M a - ∑ i ∈ s.filter (fun i ↦ dim i < d),
        a ^ (dim i - d) • term i a) = ∑ i ∈ retained, a ^ dim i • term i a := by
    filter_upwards [hrow, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with a ha haPos
    have hsplit := Finset.sum_filter_add_sum_filter_not s (fun i ↦ dim i < d)
      (fun i ↦ a ^ dim i • term i a)
    rw [smul_sub, ha, ← hsplit, Finset.smul_sum]
    simp only [smul_smul, ← Real.rpow_add (Set.mem_Ioi.mp haPos), add_sub_cancel,
      add_sub_cancel_left, not_lt, retained]
  simpa only [sub_self, Real.rpow_zero, one_smul] using
    (tendsto_rpow_smul_of_latticeUnits (d₀ := d) hretained
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (by simpa only [heq] using hlead)
      (fun i hi ↦ hhigh i (Finset.mem_filter.mp hi).1))

/-- If a mixing row satisfies the power-divergence hypotheses, it has no finite
unsubtracted continuum limit. -/
theorem not_tendsto_of_latticeUnits [NormedAddCommGroup E] [NormedSpace ℝ E] {m : E}
    {b c : ℝ}
    (hrow : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ^ d • M a = ∑ i ∈ s, a ^ dim i • term i a)
    (hdim : ∀ i ∈ s, d₀ ≤ dim i) (hbd : b < d) (hc : 0 < c)
    (hhigh : ∀ i ∈ s, d₀ < dim i →
      Tendsto (fun a ↦ a ^ (dim i - b) • term i a) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hlead : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      c * a ^ (b - d₀) ≤ ‖∑ i ∈ s.filter (fun i ↦ dim i = d₀), term i a‖) :
    ¬ Tendsto M (𝓝[>] (0 : ℝ)) (𝓝 m) :=
  fun hfinite ↦ not_tendsto_atTop_of_tendsto_nhds hfinite.norm
    (tendsto_norm_atTop_of_latticeUnits hrow hdim hbd hc hhigh hlead)

/-- If every spin above `N` satisfies the power-divergence hypotheses for its mixing row,
then every unsubtracted local moment with a finite continuum limit has spin at most `N`. -/
theorem le_of_latticeUnits_of_tendsto [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {M : ℕ → ℝ → E} {s : ℕ → Finset ι} {d : ℕ → ℝ}
    {dim : ℕ → ι → ℝ} {term : ℕ → ι → ℝ → E}
    (hrow : ∀ n > N, ∀ᶠ a in 𝓝[>] (0 : ℝ),
      a ^ d n • M n a = ∑ i ∈ s n, a ^ dim n i • term n i a)
    (hmixing : ∀ n > N, ∃ d₀ b c : ℝ, b < d n ∧ 0 < c ∧
      (∀ i ∈ s n, d₀ ≤ dim n i) ∧
      (∀ i ∈ s n, d₀ < dim n i →
        Tendsto (fun a ↦ a ^ (dim n i - b) • term n i a) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
      (∀ᶠ a in 𝓝[>] (0 : ℝ),
        c * a ^ (b - d₀) ≤ ‖∑ i ∈ (s n).filter (fun i ↦ dim n i = d₀), term n i a‖)) :
    ∀ n m, Tendsto (M n) (𝓝[>] (0 : ℝ)) (𝓝 m) → n ≤ N := by
  intro n m hfinite
  by_contra! h
  obtain ⟨_, _, _, hbd, hc, hdim, hhigh, hlead⟩ := hmixing n h
  exact not_tendsto_of_latticeUnits (hrow n h) hdim hbd hc hhigh hlead hfinite

end EpsilonEridani.QFT.Lattice.Moments
