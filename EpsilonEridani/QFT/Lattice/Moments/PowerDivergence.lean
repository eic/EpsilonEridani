/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Power divergences in lattice moment mixing

In a basis written in lattice units, the dimensionless mixing coefficients multiply the
matrix elements made dimensionless using the lattice spacing. Returning a row to physical
units gives a factor `a ^ (dᵢ - d)` for a column of mass dimension `dᵢ` in a row of dimension
`d`. The finite row theorem allows multiple columns of the same dimension. Their limiting
contributions must be added before testing for a power divergence.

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
  {M : ℝ → E} {term : ι → ℝ → E} {limit : ι → E}

/-- Scaling a mixing row by `a ^ (d - d₀)` keeps precisely the limiting contributions
of mass dimension `d₀`, provided all contributing dimensions are at least `d₀`. -/
theorem tendsto_rpow_smul_of_latticeUnits [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (hrow : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ^ d • M a = ∑ i ∈ s, a ^ dim i • term i a)
    (hdim : ∀ i ∈ s, d₀ ≤ dim i)
    (hlimit : ∀ i ∈ s, Tendsto (term i) (𝓝[>] (0 : ℝ)) (𝓝 (limit i))) :
    Tendsto (fun a ↦ a ^ (d - d₀) • M a) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ i ∈ s.filter (fun i ↦ dim i = d₀), limit i)) := by
  rw [Finset.sum_filter]
  have hsum : Tendsto (fun a : ℝ ↦ ∑ i ∈ s, a ^ (dim i - d₀) • term i a)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ i ∈ s, if dim i = d₀ then limit i else 0)) := by
    refine tendsto_finsetSum s fun i hi ↦ ?_
    rcases (hdim i hi).eq_or_lt with heq | hlt
    · simpa [heq] using hlimit i hi
    · have hpow : Tendsto (fun a : ℝ ↦ a ^ (dim i - d₀)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        Tendsto.rpow_const_nhds_zero (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
          (sub_pos.mpr hlt)
      simpa only [hlt.ne', ite_false, zero_smul] using hpow.smul (hlimit i hi)
  apply hsum.congr'
  filter_upwards [hrow, self_mem_nhdsWithin] with a ha haPos
  rw [eq_sum_rpow_smul_of_latticeUnits (Set.mem_Ioi.mp haPos) ha, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul, ← Real.rpow_add (Set.mem_Ioi.mp haPos)]
  congr 2
  ring

/-- A nonzero sum of the limiting contributions at the lowest mass dimension `d₀ < d`
forces the norm of the uncorrected matrix element to diverge as the lattice spacing tends
to zero. Columns at the same dimension can cancel, so the hypothesis is on their sum. -/
theorem tendsto_norm_atTop_of_latticeUnits [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hrow : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ^ d • M a = ∑ i ∈ s, a ^ dim i • term i a)
    (hdim : ∀ i ∈ s, d₀ ≤ dim i)
    (hlimit : ∀ i ∈ s, Tendsto (term i) (𝓝[>] (0 : ℝ)) (𝓝 (limit i)))
    (hlt : d₀ < d) (hne : (∑ i ∈ s.filter (fun i ↦ dim i = d₀), limit i) ≠ 0) :
    Tendsto (fun a ↦ ‖M a‖) (𝓝[>] (0 : ℝ)) atTop := by
  have hpow := tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hlt)
  have hnorm := (tendsto_rpow_smul_of_latticeUnits hrow hdim hlimit).norm
  refine (hpow.atTop_mul_pos (norm_pos_iff.mpr hne) hnorm).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with a ha
  have haPos : 0 < a := Set.mem_Ioi.mp ha
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg haPos.le _),
    ← mul_assoc, ← Real.rpow_add haPos, sub_add_sub_cancel, sub_self, Real.rpow_zero, one_mul]

/-- If subtracting a counterterm `C` gives a finite continuum limit, the counterterm must
carry the full leading coefficient of the lowest-dimensional contribution. -/
theorem tendsto_rpow_smul_subtraction_of_latticeUnits [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {C : ℝ → E} {m : E}
    (hrow : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ^ d • M a = ∑ i ∈ s, a ^ dim i • term i a)
    (hdim : ∀ i ∈ s, d₀ ≤ dim i)
    (hlimit : ∀ i ∈ s, Tendsto (term i) (𝓝[>] (0 : ℝ)) (𝓝 (limit i)))
    (hlt : d₀ < d) (hsub : Tendsto (fun a ↦ M a - C a) (𝓝[>] (0 : ℝ)) (𝓝 m)) :
    Tendsto (fun a ↦ a ^ (d - d₀) • C a) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ i ∈ s.filter (fun i ↦ dim i = d₀), limit i)) := by
  have hpow : Tendsto (fun a : ℝ ↦ a ^ (d - d₀)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    Tendsto.rpow_const_nhds_zero (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      (sub_pos.mpr hlt)
  simpa only [smul_sub, sub_sub_cancel, zero_smul, sub_zero] using
    (tendsto_rpow_smul_of_latticeUnits hrow hdim hlimit).sub (hpow.smul hsub)

/-- Subtracting all terms of strictly lower mass dimension gives a finite continuum
limit equal to the sum of the same-dimension contributions. The subtraction uses the
lower-dimensional matrix elements at the same lattice spacing as the original row. -/
theorem tendsto_sub_sum_rpow_smul_of_latticeUnits [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    (hrow : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ^ d • M a = ∑ i ∈ s, a ^ dim i • term i a)
    (hlimit : ∀ i ∈ s, d ≤ dim i → Tendsto (term i) (𝓝[>] (0 : ℝ)) (𝓝 (limit i))) :
    Tendsto (fun a ↦ M a - ∑ i ∈ s.filter (fun i ↦ dim i < d),
      a ^ (dim i - d) • term i a) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ i ∈ s.filter (fun i ↦ dim i = d), limit i)) := by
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
  simpa only [sub_self, Real.rpow_zero, one_smul, heq] using
    (tendsto_rpow_smul_of_latticeUnits (d₀ := d) hretained
      (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun i hi ↦ hlimit i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2))

/-- If every spin above `N` has a nonzero limiting mixing contribution at its lowest
dimension and that dimension is below the row's dimension, any unsubtracted local moment
with a finite continuum limit has spin at most `N`. The hypotheses can be supplied separately
for each row of the discretization. -/
theorem le_of_tendsto_unsubtractedMoment [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N n : ℕ} {m : E}
    (hrow : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ^ d • M a = ∑ i ∈ s, a ^ dim i • term i a)
    (hlimit : ∀ i ∈ s, Tendsto (term i) (𝓝[>] (0 : ℝ)) (𝓝 (limit i)))
    (hmixing : N < n → ∃ d₀ < d, (∀ i ∈ s, d₀ ≤ dim i) ∧
      (∑ i ∈ s.filter (fun i ↦ dim i = d₀), limit i) ≠ 0)
    (hfinite : Tendsto M (𝓝[>] (0 : ℝ)) (𝓝 m)) :
    n ≤ N := by
  by_contra! h
  obtain ⟨_, hlt, hdim, hne⟩ := hmixing h
  exact not_tendsto_atTop_of_tendsto_nhds hfinite.norm
    (tendsto_norm_atTop_of_latticeUnits hrow hdim hlimit hlt hne)

end EpsilonEridani.QFT.Lattice.Moments
