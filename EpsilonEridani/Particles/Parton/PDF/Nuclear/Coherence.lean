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
the coherence estimate. -/
def coherenceEndpoint (m R : ℝ) : ℝ := sSup {x | CoherenceEstimate m R x}

lemma coherenceEndpoint_def (m R : ℝ) :
    coherenceEndpoint m R = sSup {x | CoherenceEstimate m R x} := (rfl)

variable {m R x : ℝ}

/-- The coherence estimate bounds the dimensionless product of the estimated longitudinal
momentum transfer `2 M_N x` and the radius by one. -/
theorem coherenceEstimate_iff_mul_le_one (hm : 0 < m) (hR : 0 < R) :
    CoherenceEstimate m R x ↔ 0 < x ∧ 2 * m * R * x ≤ 1 := by
  simp only [coherenceEstimate_def, hm, hR, true_and]
  refine and_congr_right fun hx => ?_
  rw [coherenceLengthEstimate_def, le_div_iff₀ (by positivity : 0 < 2 * m * x)]
  rw [show R * (2 * m * x) = 2 * m * R * x by ring]

/-- The set of momentum fractions satisfying the coherence estimate is exactly the interval
`(0, 1 / (2 M_N R)]`. -/
theorem setOf_coherenceEstimate_eq_Ioc (hm : 0 < m) (hR : 0 < R) :
    {x | CoherenceEstimate m R x} = Ioc 0 (1 / (2 * m * R)) := by
  ext y
  rw [mem_ofPred_eq, coherenceEstimate_iff_mul_le_one hm hR, mem_Ioc,
    le_div_iff₀ (by positivity : 0 < 2 * m * R), mul_comm y]

/-- The largest momentum fraction satisfying the coherence estimate is `1 / (2 M_N R)`. -/
theorem isGreatest_coherenceEstimate (hm : 0 < m) (hR : 0 < R) :
    IsGreatest {x | CoherenceEstimate m R x} (1 / (2 * m * R)) := by
  rw [setOf_coherenceEstimate_eq_Ioc hm hR]
  exact isGreatest_Ioc (by positivity)

/-- The coherence endpoint has the exact form `1 / (2 M_N R)` in the length estimate. -/
theorem coherenceEndpoint_eq (hm : 0 < m) (hR : 0 < R) :
    coherenceEndpoint m R = 1 / (2 * m * R) := by
  rw [coherenceEndpoint_def, (isGreatest_coherenceEstimate hm hR).csSup_eq]

lemma coherenceEndpoint_pos (hm : 0 < m) (hR : 0 < R) : 0 < coherenceEndpoint m R := by
  rw [coherenceEndpoint_eq hm hR]
  positivity

/-- The coherence estimate holds precisely on the interval `(0, 1 / (2 M_N R)]`. -/
theorem coherenceEstimate_iff_mem_Ioc (hm : 0 < m) (hR : 0 < R) :
    CoherenceEstimate m R x ↔ x ∈ Ioc 0 (coherenceEndpoint m R) := by
  rw [coherenceEndpoint_eq hm hR]
  exact Set.ext_iff.mp (setOf_coherenceEstimate_eq_Ioc hm hR) x

/-- For a positive momentum fraction, the estimated interaction length strictly exceeds the
radius precisely below the coherence endpoint. -/
theorem lt_coherenceLengthEstimate_iff (hm : 0 < m) (hR : 0 < R) (hx : 0 < x) :
    R < coherenceLengthEstimate m x ↔ x < coherenceEndpoint m R := by
  rw [coherenceLengthEstimate_def, coherenceEndpoint_eq hm hR,
    lt_div_iff₀ (by positivity : 0 < 2 * m * x),
    lt_div_iff₀ (by positivity : 0 < 2 * m * R)]
  rw [show R * (2 * m * x) = x * (2 * m * R) by ring]

/-- At the coherence endpoint the estimated interaction length equals the radius. -/
@[simp]
theorem coherenceLengthEstimate_coherenceEndpoint (hm : 0 < m) (hR : 0 < R) :
    coherenceLengthEstimate m (coherenceEndpoint m R) = R := by
  rw [coherenceLengthEstimate_def, coherenceEndpoint_eq hm hR]
  field_simp

/-- For modification ratios the estimated region is restricted to the free-nucleon kinematic
interval by taking the minimum with unit momentum fraction. -/
theorem coherenceEstimate_and_mem_Ioc_one_iff (hm : 0 < m) (hR : 0 < R) :
    CoherenceEstimate m R x ∧ x ∈ Ioc (0 : ℝ) 1 ↔
      x ∈ Ioc 0 (min (coherenceEndpoint m R) 1) := by
  simp only [coherenceEstimate_iff_mem_Ioc hm hR, mem_Ioc, le_min_iff]
  tauto

variable {radius : Nucleus → ℝ} {r₀ : ℝ}

/-- The estimated coherence endpoint scales as `A^{-1/3}` under cube-root radius scaling. -/
theorem coherenceEndpoint_eq_of_radiusCubeRootScaling (h : RadiusCubeRootScaling radius r₀)
    (hm : 0 < m) (hr₀ : 0 < r₀) (nuc : Nucleus) :
    coherenceEndpoint m (radius nuc) =
      (1 / (2 * m * r₀)) * (nuc.massNumber : ℝ) ^ (-1 / 3 : ℝ) := by
  rw [coherenceEndpoint_eq hm (h.pos hr₀ nuc), h.eq nuc,
    show (-1 / 3 : ℝ) = -(1 / 3) by ring,
    Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv, div_div]
  ring_nf

/-- Under cube-root radius scaling the coherence estimate holds precisely on the interval whose
upper endpoint is `(1 / (2 M_N r₀)) A^{-1/3}`. -/
theorem coherenceEstimate_iff_of_radiusCubeRootScaling (h : RadiusCubeRootScaling radius r₀)
    (hm : 0 < m) (hr₀ : 0 < r₀) (nuc : Nucleus) :
    CoherenceEstimate m (radius nuc) x ↔
      x ∈ Ioc 0 ((1 / (2 * m * r₀)) * (nuc.massNumber : ℝ) ^ (-1 / 3 : ℝ)) := by
  rw [coherenceEstimate_iff_mem_Ioc hm (h.pos hr₀ nuc),
    coherenceEndpoint_eq_of_radiusCubeRootScaling h hm hr₀]

/-- At fixed reference nucleon mass and positive radius coefficient, the ordering of coherence
endpoints is exactly the reverse of the ordering of nuclear mass numbers. -/
theorem coherenceEndpoint_le_iff_massNumber_le (h : RadiusCubeRootScaling radius r₀)
    (hm : 0 < m) (hr₀ : 0 < r₀) (nuc nuc' : Nucleus) :
    coherenceEndpoint m (radius nuc') ≤ coherenceEndpoint m (radius nuc) ↔
      nuc.massNumber ≤ nuc'.massNumber := by
  rw [coherenceEndpoint_eq_of_radiusCubeRootScaling h hm hr₀,
    coherenceEndpoint_eq_of_radiusCubeRootScaling h hm hr₀,
    mul_le_mul_iff_right₀ (by positivity : 0 < 1 / (2 * m * r₀)),
    Real.rpow_le_rpow_iff_of_neg nuc'.cast_massNumber_pos nuc.cast_massNumber_pos (by norm_num)]
  exact Nat.cast_le

/-- Every momentum fraction satisfying the coherence estimate for a heavier nucleus satisfies it
for a lighter nucleus with the same radius scaling and reference nucleon mass. -/
theorem CoherenceEstimate.of_massNumber_le (h : RadiusCubeRootScaling radius r₀)
    (hm : 0 < m) (hr₀ : 0 < r₀) {nuc nuc' : Nucleus} (hA : nuc.massNumber ≤ nuc'.massNumber)
    (hc : CoherenceEstimate m (radius nuc') x) : CoherenceEstimate m (radius nuc) x := by
  rw [coherenceEstimate_iff_mem_Ioc hm (h.pos hr₀ nuc')] at hc
  rw [coherenceEstimate_iff_mem_Ioc hm (h.pos hr₀ nuc)]
  exact ⟨hc.1, hc.2.trans ((coherenceEndpoint_le_iff_massNumber_le h hm hr₀ nuc nuc').2 hA)⟩

end EpsilonEridani.Particles.Parton.PDF
