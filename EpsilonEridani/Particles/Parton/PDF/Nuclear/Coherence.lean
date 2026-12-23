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
criterion for coherence. The estimated coherence region is exactly `(0, x_c]`, with
`x_c = 1 / (2 M_N R)` and equality of the lengths at its upper endpoint. Strictly exceeding the
radius corresponds to `x < x_c`.

Under `Nuclei.RadiusCubeRootScaling` the endpoint is
`x_c(A) = (1 / (2 M_N r₀)) A^{-1/3}`. In particular the estimated region shrinks as the mass
number increases. When discussing modification ratios one intersects this region with the
free-nucleon kinematic interval `(0, 1]`. The length comparison is a scale estimate, independent
of any inequality on a parton-density ratio. The geometric coherence region alone supplies no
dynamical conclusion about shadowing.

## Main definitions

* `coherenceLengthEstimate`: the estimated interaction length `1 / (2 M_N x)`.
* `IsCoherent`: the comparison of this length with a positive nuclear radius.
* `coherenceEndpoint`: the supremum of momentum fractions satisfying the estimate.

## Main statements

* `isCoherent_iff_mem_Ioc`: the coherence region is the interval `(0, x_c]`.
* `coherenceEndpoint_eq`: the endpoint is `1 / (2 M_N R)`.
* `coherenceEndpoint_le_coherenceEndpoint_iff`: the endpoint decreases with increasing radius.
* `IsCoherent.of_le`: the estimate holds at every smaller positive radius.
* `coherenceEndpoint_eq_of_radiusCubeRootScaling`: the endpoint scales as `A^{-1/3}`.
* `coherenceEndpoint_le_coherenceEndpoint_iff_massNumber_le`: endpoint ordering reverses
  mass-number ordering under cube-root radius scaling.
* `IsCoherent.of_massNumber_le`: under that scaling, the estimate for a heavier nucleus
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
def IsCoherent (m R x : ℝ) : Prop :=
  0 < m ∧ 0 < R ∧ 0 < x ∧ R ≤ coherenceLengthEstimate m x

lemma isCoherent_def (m R x : ℝ) :
    IsCoherent m R x ↔ 0 < m ∧ 0 < R ∧ 0 < x ∧ R ≤ coherenceLengthEstimate m x :=
  Iff.rfl

/-- For positive mass `m` and radius `R`, the upper momentum fraction for which the estimated
interaction length reaches the nuclear radius, defined as the supremum of fractions satisfying
the coherence estimate. -/
def coherenceEndpoint (m R : ℝ) : ℝ := sSup {x | IsCoherent m R x}

lemma coherenceEndpoint_def (m R : ℝ) :
    coherenceEndpoint m R = sSup {x | IsCoherent m R x} := (rfl)

variable {m R R' x : ℝ}

@[grind →]
lemma IsCoherent.mass_pos (h : IsCoherent m R x) : 0 < m := h.1

@[grind →]
lemma IsCoherent.radius_pos (h : IsCoherent m R x) : 0 < R := h.2.1

@[grind →]
lemma IsCoherent.momentumFraction_pos (h : IsCoherent m R x) : 0 < x := h.2.2.1

@[grind →]
lemma IsCoherent.le_coherenceLengthEstimate (h : IsCoherent m R x) :
    R ≤ coherenceLengthEstimate m x := h.2.2.2

/-- The coherence estimate at a positive radius implies the estimate at any smaller positive
radius for the same mass and momentum fraction. -/
@[grind →]
theorem IsCoherent.of_le (hR : 0 < R) (hRR' : R ≤ R')
    (hc : IsCoherent m R' x) : IsCoherent m R x :=
  ⟨hc.mass_pos, hR, hc.momentumFraction_pos, hRR'.trans hc.le_coherenceLengthEstimate⟩

/-- For positive radius and momentum fraction, the estimated interaction length is at least
the radius precisely when the fraction is at most `1 / (2 M_N R)`. -/
theorem le_coherenceLengthEstimate_iff (hR : 0 < R) (hx : 0 < x) :
    R ≤ coherenceLengthEstimate m x ↔ x ≤ 1 / (2 * m * R) := by
  rw [coherenceLengthEstimate_def, div_mul_eq_div_div 1 (2 * m) x,
    le_div_comm₀ hR hx, ← div_mul_eq_div_div]

/-- For positive momentum fraction, the coherence estimate bounds the dimensionless product
of the radius and the inverse estimated length `2 M_N x` by one. -/
theorem isCoherent_iff_mul_le_one (hm : 0 < m) (hR : 0 < R) :
    IsCoherent m R x ↔ 0 < x ∧ 2 * m * R * x ≤ 1 := by
  simp only [isCoherent_def, hm, hR, true_and]
  refine and_congr_right fun hx => ?_
  rw [le_coherenceLengthEstimate_iff hR hx, le_div_iff₀' (by positivity : 0 < 2 * m * R)]

/-- The set of momentum fractions satisfying the coherence estimate is exactly the interval
`(0, 1 / (2 M_N R)]`. -/
theorem setOf_isCoherent_eq_Ioc (hm : 0 < m) (hR : 0 < R) :
    {x | IsCoherent m R x} = Ioc 0 (1 / (2 * m * R)) := by
  ext y
  simp only [mem_ofPred_eq, mem_Ioc, isCoherent_def, hm, hR, true_and]
  exact and_congr_right fun hy => le_coherenceLengthEstimate_iff hR hy

/-- The largest momentum fraction satisfying the coherence estimate is `1 / (2 M_N R)`. -/
theorem isGreatest_isCoherent (hm : 0 < m) (hR : 0 < R) :
    IsGreatest {x | IsCoherent m R x} (1 / (2 * m * R)) := by
  rw [setOf_isCoherent_eq_Ioc hm hR]
  exact isGreatest_Ioc (by positivity)

/-- The coherence endpoint has the exact form `1 / (2 M_N R)` in the length estimate. -/
theorem coherenceEndpoint_eq (hm : 0 < m) (hR : 0 < R) :
    coherenceEndpoint m R = 1 / (2 * m * R) := by
  rw [coherenceEndpoint_def, (isGreatest_isCoherent hm hR).csSup_eq]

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

/-- The coherence estimate holds precisely on the interval `(0, 1 / (2 M_N R)]`. -/
@[simp]
theorem isCoherent_iff_mem_Ioc (hm : 0 < m) (hR : 0 < R) :
    IsCoherent m R x ↔ x ∈ Ioc 0 (coherenceEndpoint m R) := by
  rw [coherenceEndpoint_eq hm hR]
  simpa only [mem_ofPred_eq] using Set.ext_iff.mp (setOf_isCoherent_eq_Ioc hm hR) x

/-- For a positive momentum fraction, the estimated interaction length strictly exceeds the
radius precisely below the coherence endpoint. -/
theorem lt_coherenceLengthEstimate_iff (hm : 0 < m) (hR : 0 < R) (hx : 0 < x) :
    R < coherenceLengthEstimate m x ↔ x < coherenceEndpoint m R := by
  rw [coherenceLengthEstimate_def, coherenceEndpoint_eq hm hR,
    div_mul_eq_div_div 1 (2 * m) x, lt_div_comm₀ hR hx, ← div_mul_eq_div_div]

/-- At the coherence endpoint the estimated interaction length equals the radius. -/
@[simp]
theorem coherenceLengthEstimate_coherenceEndpoint (hm : 0 < m) (hR : 0 < R) :
    coherenceLengthEstimate m (coherenceEndpoint m R) = R := by
  rw [coherenceLengthEstimate_def, coherenceEndpoint_eq hm hR]
  field_simp

/-- For modification ratios the estimated region is restricted to the free-nucleon kinematic
interval by taking the minimum with unit momentum fraction. -/
theorem isCoherent_and_mem_Ioc_one_iff (hm : 0 < m) (hR : 0 < R) :
    IsCoherent m R x ∧ x ∈ Ioc (0 : ℝ) 1 ↔
      x ∈ Ioc 0 (min (coherenceEndpoint m R) 1) := by
  simp only [isCoherent_iff_mem_Ioc hm hR, mem_Ioc, le_min_iff]
  tauto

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
theorem IsCoherent.of_massNumber_le (h : RadiusCubeRootScaling radius r₀)
    {nuc nuc' : Nucleus} (hA : nuc.massNumber ≤ nuc'.massNumber)
    (hc : IsCoherent m (radius nuc') x) : IsCoherent m (radius nuc) x := by
  have hr := hc.radius_pos
  rw [h.eq nuc'] at hr
  have hr₀ := pos_of_mul_pos_left hr (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  exact hc.of_le (h.pos hr₀ nuc) ((h.le_iff_massNumber_le hr₀ nuc nuc').2 hA)

end EpsilonEridani.Particles.Parton.PDF
