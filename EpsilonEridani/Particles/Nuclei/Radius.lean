/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Nuclei.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cube-root scaling of the nuclear radius

A nuclear radius is often modelled as `R_A = r₀ A^{1/3}`, with a fixed length `r₀`. The rule
expresses a nuclear interior density that does not depend on the mass number. It is a geometric
hypothesis, not a law, so this file states it as the named predicate `RadiusCubeRootScaling`
on a radius assignment `radius : Nucleus → ℝ`. Every `A^{1/3}` (or other power of `A`) derived
from it takes the predicate as an explicit hypothesis.

## Main definitions

* `RadiusCubeRootScaling radius r₀`: the hypothesis that the nuclear radius assignment `radius`
  is `r₀ A^{1/3}` for every nucleus.

## Main statements

* `RadiusCubeRootScaling.eq`: under the hypothesis, `radius nuc = r₀ A^{1/3}`.
* `RadiusCubeRootScaling.pos`: under the hypothesis with `0 < r₀`, every radius is positive.
* `RadiusCubeRootScaling.coeff_pos_of_radius_pos`: a positive radius implies a positive coefficient.
* `RadiusCubeRootScaling.le_iff_massNumber_le`: for a positive coefficient, radius ordering
  agrees with mass-number ordering.

## References

* EIC Yellow Report, `arXiv:2103.05419`, Vol. II, §7.3.3.
-/

public section

namespace EpsilonEridani
namespace Particles
namespace Nuclei

/-- The hypothesis that a nuclear radius assignment scales as the cube root of the mass number,
`R_A = r₀ A^{1/3}` for every nucleus, with a fixed length `r₀`. It is a geometric hypothesis on
`radius`, expressing a mass-number-independent interior density, not a law; every `A^{1/3}`
derived from it carries it. -/
def RadiusCubeRootScaling (radius : Nucleus → ℝ) (r₀ : ℝ) : Prop :=
  ∀ nuc : Nucleus, radius nuc = r₀ * (nuc.massNumber : ℝ) ^ (1 / 3 : ℝ)

lemma radiusCubeRootScaling_def (radius : Nucleus → ℝ) (r₀ : ℝ) :
    RadiusCubeRootScaling radius r₀ ↔
      ∀ nuc : Nucleus, radius nuc = r₀ * (nuc.massNumber : ℝ) ^ (1 / 3 : ℝ) :=
  Iff.rfl

namespace RadiusCubeRootScaling

variable {radius : Nucleus → ℝ} {r₀ : ℝ}

/-- Under cube-root scaling, the radius of each nucleus is `r₀ A^{1/3}`. -/
theorem eq (h : RadiusCubeRootScaling radius r₀) (nuc : Nucleus) :
    radius nuc = r₀ * (nuc.massNumber : ℝ) ^ (1 / 3 : ℝ) :=
  h nuc

/-- Under cube-root scaling with a positive length `r₀`, every nuclear radius is positive. -/
theorem pos (h : RadiusCubeRootScaling radius r₀) (hr₀ : 0 < r₀) (nuc : Nucleus) :
    0 < radius nuc := by
  rw [h.eq nuc]
  exact mul_pos hr₀ (Real.rpow_pos_of_pos nuc.cast_massNumber_pos _)

/-- Under cube-root scaling, the coefficient is positive if a nuclear radius is positive. -/
theorem coeff_pos_of_radius_pos (h : RadiusCubeRootScaling radius r₀) (nuc : Nucleus)
    (hr : 0 < radius nuc) : 0 < r₀ := by
  rw [h.eq nuc] at hr
  exact pos_of_mul_pos_left hr (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- Under cube-root scaling with a positive coefficient, nuclear radii are ordered exactly as
their mass numbers. -/
theorem le_iff_massNumber_le (h : RadiusCubeRootScaling radius r₀) (hr₀ : 0 < r₀)
    (nuc nuc' : Nucleus) : radius nuc ≤ radius nuc' ↔ nuc.massNumber ≤ nuc'.massNumber := by
  rw [h.eq nuc, h.eq nuc', mul_le_mul_iff_right₀ hr₀,
    Real.rpow_le_rpow_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by norm_num)]
  exact Nat.cast_le

end RadiusCubeRootScaling

end Nuclei
end Particles
end EpsilonEridani
