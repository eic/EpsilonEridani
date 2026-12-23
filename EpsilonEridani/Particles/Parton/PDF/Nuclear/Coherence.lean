/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Nuclei.Radius

/-!
# The nuclear coherence estimate

In the nuclear rest frame, with natural units, the interaction length at per-nucleon momentum
fraction `x` is estimated by `ℓ = 1 / (2 M_N x)`, where `M_N` is a fixed positive reference
nucleon mass. Comparing this length with a positive nuclear radius `R` gives a geometric
scale estimate. The estimated coherence region is exactly `(0, x_c]`, with
`x_c = 1 / (2 M_N R)` and equality of the lengths at its upper endpoint. Strictly exceeding the
radius corresponds to `x < x_c`.

Under `Nuclei.RadiusCubeRootScaling` the endpoint is
`x_c(A) = (1 / (2 M_N r₀)) A^{-1/3}`. In particular the estimated region shrinks as the mass
number increases. The per-nucleon nuclear kinematic support is `(0, A]`. The length comparison
is a scale estimate, independent of any inequality on a parton-density ratio. The geometric
coherence region alone supplies no dynamical conclusion about shadowing.

## Main definitions

* `coherenceLengthEstimate`: the estimated interaction length `1 / (2 M_N x)`.
* `CoherenceEstimate`: the comparison of this length with a positive nuclear radius.
* `coherenceEndpoint`: the supremum of momentum fractions satisfying the estimate.

## Main statements

* `coherenceEstimate_iff_mem_Ioc`: the coherence region is the interval `(0, x_c]`.
* `coherenceEndpoint_eq`: the endpoint is `1 / (2 M_N R)`.
* `coherenceEndpoint_eq_zero`: the endpoint is zero if either scale is nonpositive.
* `coherenceEndpoint_le_coherenceEndpoint_iff`: the endpoint decreases with increasing radius.
* `CoherenceEstimate.of_le`: the estimate holds at every smaller positive radius.
* `coherenceEndpoint_eq_of_radiusCubeRootScaling`: the endpoint scales as `A^{-1/3}`.
* `coherenceEndpoint_le_coherenceEndpoint_iff_massNumber_le`: endpoint ordering reverses
  mass-number ordering under cube-root radius scaling.
* `CoherenceEstimate.of_massNumber_le`: under that scaling, the estimate for a heavier nucleus
  implies the estimate for a lighter one.

## References

* N. Armesto, *Nuclear shadowing*, J. Phys. G **32** (2006) R367.
* L. Frankfurt, V. Guzey and M. Strikman, *Leading twist nuclear shadowing phenomena in hard
  processes with nuclei*, Phys. Rept. **512** (2012) 255, for the longitudinal coherence scale
  in the multiple-scattering description.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.PDF

open Nuclei Set

/-- The rest-frame interaction-length estimate `ℓ = 1 / (2 M_N x)` for a reference nucleon mass
`m = M_N` and per-nucleon momentum fraction `x`, in natural units. -/
def coherenceLengthEstimate (m x : ℝ) : ℝ := 1 / (2 * m * x)

lemma coherenceLengthEstimate_def (m x : ℝ) :
    coherenceLengthEstimate m x = 1 / (2 * m * x) := (rfl)

/-- The estimated interaction length is at least the nuclear radius. Both scales and the
momentum fraction are positive. -/
def CoherenceEstimate (m R x : ℝ) : Prop :=
  0 < m ∧ 0 < R ∧ 0 < x ∧ R ≤ coherenceLengthEstimate m x

lemma coherenceEstimate_def (m R x : ℝ) :
    CoherenceEstimate m R x ↔ 0 < m ∧ 0 < R ∧ 0 < x ∧ R ≤ coherenceLengthEstimate m x :=
  Iff.rfl

/-- For positive mass `m` and radius `R`, the upper momentum fraction for which the estimated
interaction length reaches the nuclear radius, defined as the supremum of fractions satisfying
the coherence estimate. The endpoint is zero if either scale is nonpositive. -/
def coherenceEndpoint (m R : ℝ) : ℝ := sSup {x | CoherenceEstimate m R x}

lemma coherenceEndpoint_def (m R : ℝ) :
    coherenceEndpoint m R = sSup {x | CoherenceEstimate m R x} := (rfl)

variable {m R R' x : ℝ}

@[grind →]
lemma CoherenceEstimate.mass_pos (h : CoherenceEstimate m R x) : 0 < m := h.1

@[grind →]
lemma CoherenceEstimate.radius_pos (h : CoherenceEstimate m R x) : 0 < R := h.2.1

@[grind →]
lemma CoherenceEstimate.momentumFraction_pos (h : CoherenceEstimate m R x) : 0 < x := h.2.2.1

@[grind →]
lemma CoherenceEstimate.le_coherenceLengthEstimate (h : CoherenceEstimate m R x) :
    R ≤ coherenceLengthEstimate m x := h.2.2.2

/-- The coherence estimate at a positive radius implies the estimate at any smaller positive
radius for the same mass and momentum fraction. -/
@[grind →]
theorem CoherenceEstimate.of_le (hR : 0 < R) (hRR' : R ≤ R')
    (hc : CoherenceEstimate m R' x) : CoherenceEstimate m R x :=
  ⟨hc.mass_pos, hR, hc.momentumFraction_pos, hRR'.trans hc.le_coherenceLengthEstimate⟩

/-- For positive radius and momentum fraction, the estimated interaction length is at least
the radius precisely when the fraction is at most `1 / (2 M_N R)`. -/
private theorem le_coherenceLengthEstimate_iff_le_div (hR : 0 < R) (hx : 0 < x) :
    R ≤ coherenceLengthEstimate m x ↔ x ≤ 1 / (2 * m * R) := by
  simpa only [coherenceLengthEstimate_def, div_mul_eq_div_div] using
    (le_div_comm₀ (b := 1 / (2 * m)) hR hx)

/-- For positive radius and momentum fraction, the estimated interaction length exceeds the
radius precisely when the fraction is below `1 / (2 M_N R)`. -/
private theorem lt_coherenceLengthEstimate_iff_lt_div (hR : 0 < R) (hx : 0 < x) :
    R < coherenceLengthEstimate m x ↔ x < 1 / (2 * m * R) := by
  simpa only [coherenceLengthEstimate_def, div_mul_eq_div_div] using
    (lt_div_comm₀ (b := 1 / (2 * m)) hR hx)

/-- For positive mass and radius, the coherence estimate holds exactly when `0 < x` and the
dimensionless product `2 M_N R x` is at most one. -/
theorem coherenceEstimate_iff_mul_le_one (hm : 0 < m) (hR : 0 < R) :
    CoherenceEstimate m R x ↔ 0 < x ∧ 2 * m * R * x ≤ 1 := by
  simp only [coherenceEstimate_def, hm, hR, true_and]
  refine and_congr_right fun hx => ?_
  rw [le_coherenceLengthEstimate_iff_le_div hR hx,
    le_div_iff₀' (by positivity : 0 < 2 * m * R)]

/-- The set of momentum fractions satisfying the coherence estimate is exactly the interval
`(0, 1 / (2 M_N R)]`. -/
theorem setOf_coherenceEstimate_eq_Ioc (hm : 0 < m) (hR : 0 < R) :
    {x | CoherenceEstimate m R x} = Ioc 0 (1 / (2 * m * R)) := by
  ext y
  simp only [mem_ofPred_eq, mem_Ioc, coherenceEstimate_def, hm, hR, true_and]
  exact and_congr_right fun hy => le_coherenceLengthEstimate_iff_le_div hR hy

/-- The largest momentum fraction satisfying the coherence estimate is `1 / (2 M_N R)`. -/
theorem isGreatest_coherenceEstimate (hm : 0 < m) (hR : 0 < R) :
    IsGreatest {x | CoherenceEstimate m R x} (1 / (2 * m * R)) := by
  rw [setOf_coherenceEstimate_eq_Ioc hm hR]
  exact isGreatest_Ioc (by positivity)

/-- The coherence endpoint has the exact form `1 / (2 M_N R)` in the length estimate. -/
theorem coherenceEndpoint_eq (hm : 0 < m) (hR : 0 < R) :
    coherenceEndpoint m R = 1 / (2 * m * R) := by
  rw [coherenceEndpoint_def, (isGreatest_coherenceEstimate hm hR).csSup_eq]

/-- The coherence endpoint is zero if the mass or radius is nonpositive. -/
theorem coherenceEndpoint_eq_zero (h : ¬ (0 < m ∧ 0 < R)) :
    coherenceEndpoint m R = 0 := by
  have hemp : {x | CoherenceEstimate m R x} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hc => h ⟨hc.mass_pos, hc.radius_pos⟩
  rw [coherenceEndpoint_def, hemp, Real.sSup_empty]

@[grind .]
lemma coherenceEndpoint_pos (hm : 0 < m) (hR : 0 < R) : 0 < coherenceEndpoint m R := by
  rw [coherenceEndpoint_eq hm hR]
  positivity

/-- At fixed positive reference mass, the coherence endpoint reverses the order of positive
radii. -/
@[simp]
theorem coherenceEndpoint_le_coherenceEndpoint_iff (hm : 0 < m) (hR : 0 < R) (hR' : 0 < R') :
    coherenceEndpoint m R' ≤ coherenceEndpoint m R ↔ R ≤ R' := by
  rw [coherenceEndpoint_eq hm hR', coherenceEndpoint_eq hm hR,
    one_div_le_one_div (by positivity) (by positivity),
    mul_le_mul_iff_right₀ (by positivity : 0 < 2 * m)]

/-- The coherence estimate holds precisely on the interval from zero (excluded) to the
coherence endpoint (included). This interval is empty if either scale is nonpositive. -/
@[simp]
theorem coherenceEstimate_iff_mem_Ioc :
    CoherenceEstimate m R x ↔ x ∈ Ioc 0 (coherenceEndpoint m R) := by
  by_cases h : 0 < m ∧ 0 < R
  · rw [coherenceEndpoint_eq h.1 h.2]
    simpa only [mem_ofPred_eq] using Set.ext_iff.mp (setOf_coherenceEstimate_eq_Ioc h.1 h.2) x
  · rw [coherenceEndpoint_eq_zero h]
    exact iff_of_false (fun hc => h ⟨hc.mass_pos, hc.radius_pos⟩)
      (fun hx => (not_lt_of_ge hx.2) hx.1)

/-- For positive radius and momentum fraction, the estimated interaction length is at least
the radius precisely at or below the coherence endpoint. -/
theorem le_coherenceLengthEstimate_iff (hR : 0 < R) (hx : 0 < x) :
    R ≤ coherenceLengthEstimate m x ↔ x ≤ coherenceEndpoint m R := by
  by_cases hm : 0 < m
  · rw [coherenceEndpoint_eq hm hR, le_coherenceLengthEstimate_iff_le_div hR hx]
  · have hlen : coherenceLengthEstimate m x ≤ 0 := by
      rw [coherenceLengthEstimate_def, one_div_nonpos]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt hm)) hx.le
    rw [coherenceEndpoint_eq_zero (fun h => hm h.1)]
    exact iff_of_false (not_le_of_gt (hlen.trans_lt hR)) (not_le_of_gt hx)

/-- For positive radius and momentum fraction, the estimated interaction length strictly
exceeds the radius precisely below the coherence endpoint. -/
theorem lt_coherenceLengthEstimate_iff (hR : 0 < R) (hx : 0 < x) :
    R < coherenceLengthEstimate m x ↔ x < coherenceEndpoint m R := by
  by_cases hm : 0 < m
  · rw [coherenceEndpoint_eq hm hR, lt_coherenceLengthEstimate_iff_lt_div hR hx]
  · have hzero : coherenceEndpoint m R = 0 := coherenceEndpoint_eq_zero fun h => hm h.1
    have hle : ¬ R ≤ coherenceLengthEstimate m x := by
      rw [le_coherenceLengthEstimate_iff hR hx, hzero]
      exact not_le_of_gt hx
    rw [hzero]
    exact iff_of_false (fun hlt => hle hlt.le) (not_lt_of_ge hx.le)

/-- At the coherence endpoint the estimated interaction length equals the radius. -/
@[simp]
theorem coherenceLengthEstimate_coherenceEndpoint (hm : 0 < m) (hR : 0 < R) :
    coherenceLengthEstimate m (coherenceEndpoint m R) = R := by
  rw [coherenceLengthEstimate_def, coherenceEndpoint_eq hm hR]
  field_simp

variable {radius : Nucleus → ℝ} {r₀ : ℝ}

/-- The estimated coherence endpoint scales as `A^{-1/3}` under cube-root radius scaling. -/
theorem coherenceEndpoint_eq_of_radiusCubeRootScaling (h : RadiusCubeRootScaling radius r₀)
    (hm : 0 < m) (hr₀ : 0 < r₀) (nuc : Nucleus) :
    coherenceEndpoint m (radius nuc) =
      (1 / (2 * m * r₀)) * (nuc.massNumber : ℝ) ^ (-1 / 3 : ℝ) := by
  rw [coherenceEndpoint_eq hm (h.pos hr₀ nuc), h.eq nuc, neg_div,
    Real.rpow_neg (Nat.cast_nonneg _)]
  ring

/-- At fixed reference nucleon mass and positive radius coefficient, the ordering of coherence
endpoints is exactly the reverse of the ordering of nuclear mass numbers. -/
theorem coherenceEndpoint_le_coherenceEndpoint_iff_massNumber_le
    (h : RadiusCubeRootScaling radius r₀) (hm : 0 < m) (hr₀ : 0 < r₀) (nuc nuc' : Nucleus) :
    coherenceEndpoint m (radius nuc') ≤ coherenceEndpoint m (radius nuc) ↔
      nuc.massNumber ≤ nuc'.massNumber := by
  rw [coherenceEndpoint_le_coherenceEndpoint_iff hm (h.pos hr₀ nuc) (h.pos hr₀ nuc'),
    h.le_iff_massNumber_le hr₀]

/-- Every momentum fraction satisfying the coherence estimate for a heavier nucleus satisfies it
for a lighter nucleus with the same radius scaling and reference nucleon mass. -/
@[grind →]
theorem CoherenceEstimate.of_massNumber_le (h : RadiusCubeRootScaling radius r₀)
    {nuc nuc' : Nucleus} (hA : nuc.massNumber ≤ nuc'.massNumber)
    (hc : CoherenceEstimate m (radius nuc') x) : CoherenceEstimate m (radius nuc) x := by
  have hr₀ := h.coeff_pos_of_radius_pos nuc' hc.radius_pos
  exact hc.of_le (h.pos hr₀ nuc) ((h.le_iff_massNumber_le hr₀ nuc nuc').2 hA)

end EpsilonEridani.Particles.Parton.PDF
