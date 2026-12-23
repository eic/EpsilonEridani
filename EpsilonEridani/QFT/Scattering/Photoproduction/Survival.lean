/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Nuclei.Density.Overlap

/-!
# The hadronic survival factor of an ultra-peripheral collision

Two nuclei `A` and `B` passing each other at transverse separation `bSep` interact hadronically
unless no nucleon of one collides inelastically with a nucleon of the other. In the optical
limit of Glauber theory the number of inelastic nucleon–nucleon collisions is Poisson
distributed with mean `σ_NN T_AB(bSep)`, where `σ_NN` is the inelastic nucleon–nucleon cross
section and `T_AB` the nuclear overlap function (`Nucleus.DensityProfile.overlap`), so the
probability that the nuclei survive is

  `P_surv(bSep) = exp(-σ_NN T_AB(bSep))`.

This factor multiplies the photon flux inside the impact-parameter integral of an
ultra-peripheral cross section; it is what makes "ultra-peripheral" a property of the collision
geometry rather than a sharp cut.

This file defines it as `survivalFactor`, shows that it is a probability, that its deficit from
one is at most the mean number of collisions, and that it tends to one at large separation for
nuclei of bounded thickness vanishing at infinity. For two radially decreasing densities the
survival factor increases with separation, because the nuclear overlap decreases. It also defines
the *black-disk* approximation `blackDiskSurvival R`, the indicator of the separations
`R < ‖bSep‖`, as a
separate object: at separations beyond `R` the two differ by at most `σ_NN T_AB(bSep)`, and for
two hard spheres of radii `R_A` and `R_B` the survival factor is exactly one beyond `R_A + R_B`,
so that there the black disk of radius `R_A + R_B` differs from it only on the disc
`‖bSep‖ ≤ R_A + R_B`, where it discards the surviving fraction `P_surv(bSep)`.

## Main definitions

* `survivalFactor σNN ρA ρB bSep`: the probability `exp(-σ_NN T_AB(bSep))` of no inelastic
  nucleon–nucleon collision.
* `blackDiskSurvival R bSep`: the black-disk approximation, `1` for `R < ‖bSep‖` and `0`
  otherwise.

## Main statements

* `survivalFactor_pos`, `survivalFactor_le_one`: the survival factor lies in `(0, 1]`.
* `survivalFactor_le_of_norm_le`: the survival factor increases with separation for radially
  decreasing densities, including Woods–Saxon profiles.
* `blackDiskSurvival_nonneg`, `blackDiskSurvival_le_one`: the black-disk approximation lies in
  `[0, 1]`.
* `one_sub_survivalFactor_le`: `1 - P_surv(bSep) ≤ σ_NN T_AB(bSep)`.
* `tendsto_survivalFactor_cocompact`: the survival factor tends to one at large separation.
* `abs_survivalFactor_sub_blackDiskSurvival_le`: beyond the black-disk radius the two
  definitions differ by at most `σ_NN T_AB(bSep)`.
* `hardSphere_survivalFactor_sub_blackDiskSurvival`: for two hard spheres the difference is
  supported on the disc of radius `R_A + R_B`, where it is the survival factor itself.

## References

* A. J. Baltz et al., *The physics of ultraperipheral collisions at the LHC*, Phys. Rep. **458**
  (2008) 1, section 2.
* S. R. Klein and J. Nystrand, *Exclusive vector meson production in relativistic heavy ion
  collisions*, Phys. Rev. C **60** (1999) 014903.
* M. L. Miller, K. Reygers, S. J. Sanders and P. Steinberg, *Glauber modeling in high-energy
  nuclear collisions*, Ann. Rev. Nucl. Part. Sci. **57** (2007) 205.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace Photoproduction

open Real Set Filter Topology Metric
open Particles.Nuclei Particles.Nuclei.Nucleus

variable {nucA nucB : Nucleus} {σNN : ℝ}

/-- The hadronic survival factor `P_surv(bSep) = exp(-σ_NN T_AB(bSep))` of two nuclei with
density profiles `ρA` and `ρB` at transverse separation `bSep`, for the inelastic
nucleon–nucleon cross section `σNN`: the optical-limit Glauber probability that no inelastic
nucleon–nucleon collision occurs. -/
def survivalFactor (σNN : ℝ) (ρA : DensityProfile nucA) (ρB : DensityProfile nucB)
    (bSep : Space 2) : ℝ :=
  exp (-(σNN * ρA.overlap ρB bSep))

theorem survivalFactor_def (σNN : ℝ) (ρA : DensityProfile nucA) (ρB : DensityProfile nucB)
    (bSep : Space 2) : survivalFactor σNN ρA ρB bSep = exp (-(σNN * ρA.overlap ρB bSep)) :=
  (rfl)

variable (ρA : DensityProfile nucA) (ρB : DensityProfile nucB)

/-- The survival factor is positive. -/
theorem survivalFactor_pos (bSep : Space 2) : 0 < survivalFactor σNN ρA ρB bSep :=
  exp_pos _

/-- The survival factor is at most one, for a non-negative cross section. -/
theorem survivalFactor_le_one (hσ : 0 ≤ σNN) (bSep : Space 2) :
    survivalFactor σNN ρA ρB bSep ≤ 1 :=
  exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hσ (ρA.overlap_nonneg ρB bSep)))

/-- For radially decreasing densities and a non-negative inelastic cross section, the survival
probability is non-decreasing with the separation of the two nuclear centres. -/
theorem survivalFactor_le_of_norm_le (hσ : 0 ≤ σNN)
    (hA : ∀ ⦃x y : Space⦄, ‖x‖ ≤ ‖y‖ → ρA.density y ≤ ρA.density x)
    (hB : ∀ ⦃x y : Space⦄, ‖x‖ ≤ ‖y‖ → ρB.density y ≤ ρB.density x)
    {b b' : Space 2} (hb : ‖b‖ ≤ ‖b'‖) :
    survivalFactor σNN ρA ρB b ≤ survivalFactor σNN ρA ρB b' := by
  simp only [survivalFactor_def, exp_le_exp, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (ρA.overlap_le_of_norm_le ρB hA hB hb) hσ

/-- Exchanging the two nuclei reverses the separation. -/
theorem survivalFactor_swap_neg (bSep : Space 2) :
    survivalFactor σNN ρB ρA (-bSep) = survivalFactor σNN ρA ρB bSep := by
  rw [survivalFactor_def, survivalFactor_def, ρA.overlap_swap_neg ρB]

/-- The probability of a hadronic interaction is at most the mean number
`σ_NN T_AB(bSep)` of inelastic nucleon–nucleon collisions. -/
theorem one_sub_survivalFactor_le (bSep : Space 2) :
    1 - survivalFactor σNN ρA ρB bSep ≤ σNN * ρA.overlap ρB bSep := by
  linarith [add_one_le_exp (-(σNN * ρA.overlap ρB bSep)), survivalFactor_def σNN ρA ρB bSep]

/-- If the thickness function of `B` is bounded and vanishes at infinity in the transverse
plane, then the survival factor tends to one at large separation. -/
theorem tendsto_survivalFactor_cocompact (hbdd : BddAbove (range ρB.thickness))
    (hlim : Tendsto ρB.thickness (cocompact (Space 2)) (𝓝 0)) :
    Tendsto (survivalFactor σNN ρA ρB) (cocompact (Space 2)) (𝓝 1) := by
  have h := ((ρA.tendsto_overlap_cocompact ρB hbdd hlim).const_mul σNN).neg.rexp
  rw [mul_zero, neg_zero, exp_zero] at h
  rwa [show survivalFactor σNN ρA ρB = _ from funext (survivalFactor_def σNN ρA ρB)]

/-- Two hard spheres of radii `R_A` and `R_B` survive with certainty at separations
`R_A + R_B ≤ ‖bSep‖`. -/
theorem hardSphere_survivalFactor_eq_one_of_add_le {RA RB : ℝ} (hRA : 0 < RA) (hRB : 0 < RB)
    {bSep : Space 2} (h : RA + RB ≤ ‖bSep‖) :
    survivalFactor σNN (DensityProfile.hardSphere nucA RA hRA)
      (DensityProfile.hardSphere nucB RB hRB) bSep = 1 := by
  rw [survivalFactor_def, DensityProfile.hardSphere_overlap_eq_zero_of_add_le hRA hRB h]
  simp

/-! ### The black-disk approximation -/

/-- The black-disk approximation to the survival factor: the nuclei survive with certainty at
separations `R < ‖bSep‖` and never otherwise. Here `R` is the black-disk radius, the sum of the
two nuclear radii in the usual choice. -/
def blackDiskSurvival (R : ℝ) (bSep : Space 2) : ℝ :=
  {b : Space 2 | R < ‖b‖}.indicator 1 bSep

theorem blackDiskSurvival_def (R : ℝ) :
    blackDiskSurvival R = {b : Space 2 | R < ‖b‖}.indicator 1 :=
  (rfl)

/-- The black-disk approximation is non-negative. -/
theorem blackDiskSurvival_nonneg {R : ℝ} {bSep : Space 2} : 0 ≤ blackDiskSurvival R bSep :=
  indicator_nonneg (fun _ _ => zero_le_one) bSep

/-- The black-disk approximation is at most one. -/
theorem blackDiskSurvival_le_one {R : ℝ} {bSep : Space 2} : blackDiskSurvival R bSep ≤ 1 :=
  indicator_le_self' (fun _ _ => zero_le_one) bSep

/-- Beyond the black-disk radius the black-disk approximation is one. -/
@[simp]
theorem blackDiskSurvival_of_lt {R : ℝ} {bSep : Space 2} (h : R < ‖bSep‖) :
    blackDiskSurvival R bSep = 1 := by
  simp [blackDiskSurvival_def, h]

/-- Within the black-disk radius the black-disk approximation is zero. -/
@[simp]
theorem blackDiskSurvival_of_le {R : ℝ} {bSep : Space 2} (h : ‖bSep‖ ≤ R) :
    blackDiskSurvival R bSep = 0 := by
  simp [blackDiskSurvival_def, not_lt.2 h]

/-- Beyond the black-disk radius, the black-disk approximation differs from the survival factor
by at most the mean number `σ_NN T_AB(bSep)` of inelastic nucleon–nucleon collisions. -/
theorem abs_survivalFactor_sub_blackDiskSurvival_le (hσ : 0 ≤ σNN) {R : ℝ} {bSep : Space 2}
    (h : R < ‖bSep‖) :
    |survivalFactor σNN ρA ρB bSep - blackDiskSurvival R bSep| ≤ σNN * ρA.overlap ρB bSep := by
  rw [blackDiskSurvival_of_lt h, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.2 (survivalFactor_le_one ρA ρB hσ bSep))]
  exact one_sub_survivalFactor_le ρA ρB bSep

/-- For two hard spheres of radii `R_A` and `R_B`, the survival factor and the black-disk
approximation of radius `R_A + R_B` agree outside the disc `‖bSep‖ ≤ R_A + R_B`; on the disc,
the black disk discards the whole surviving fraction. -/
theorem hardSphere_survivalFactor_sub_blackDiskSurvival {RA RB : ℝ} (hRA : 0 < RA)
    (hRB : 0 < RB) (bSep : Space 2) :
    survivalFactor σNN (DensityProfile.hardSphere nucA RA hRA)
        (DensityProfile.hardSphere nucB RB hRB) bSep - blackDiskSurvival (RA + RB) bSep =
      (closedBall 0 (RA + RB)).indicator
        (survivalFactor σNN (DensityProfile.hardSphere nucA RA hRA)
          (DensityProfile.hardSphere nucB RB hRB)) bSep := by
  rcases le_or_gt ‖bSep‖ (RA + RB) with h | h
  · rw [blackDiskSurvival_of_le h, sub_zero, indicator_of_mem (by simpa using h)]
  · rw [blackDiskSurvival_of_lt h, hardSphere_survivalFactor_eq_one_of_add_le hRA hRB h.le,
      sub_self, indicator_of_notMem (by simpa using h)]

end Photoproduction
end Scattering
end QFT
end EpsilonEridani
