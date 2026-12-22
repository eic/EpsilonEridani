/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Kinematics.Basic
public import EpsilonEridani.Relativity.Fermions.Dirac.MassShell

/-!
# Dirac structures at minimum transfer

The collinearity of the hadron momenta and normalized light-cone direction at minimum
transfer relates their slashes between mass-shell factors. This relation controls
the degeneracy of the vector and axial GPD decompositions.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GPD.OffForwardKinematics

open Lorentz Lorentz.Vector Matrix Complex spaceTime Fermion.Dirac.Slash
open OnShellPair

variable {M : ℝ} (K : OffForwardKinematics 3 M)

/-- At minimum transfer, between the outgoing numerator and an incoming slash eigenmatrix
of eigenvalue `z`, the normalized light-cone slash is related to the scalar structure. -/
theorem smul_diracMassShellNumerator_mul_eq_of_tMom_eq_tZero
    (ht : K.tMom = tZero M K.skewness)
    {B : Matrix (Fin 4) (Fin 4) ℂ} {z : ℂ} (hp : slash K.p * B = z • B) :
    ((1 + (K.skewness : ℂ)) * (M : ℂ) - (1 - (K.skewness : ℂ)) * z) •
        (diracMassShellNumerator K.pPrime M * B) =
      (2 * (K.skewness : ℂ) * ((M : ℂ) ^ 2 - (K.tMom : ℂ) / 4)) •
        (diracMassShellNumerator K.pPrime M * slash K.normalizedLightConeDirection * B) := by
  have hs := congrArg (fun v => diracMassShellNumerator K.pPrime M * slashLinear v * B)
    (K.one_add_skewness_smul_pPrime_sub_one_sub_skewness_smul_p_of_tMom_eq_tZero ht)
  simp only [map_sub, map_smul, slashLinear_apply, ← Complex.coe_smul, mul_sub, sub_mul,
    mul_smul_comm, smul_mul_assoc, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow,
    Complex.ofReal_div] at hs
  rw [diracMassShellNumerator_mul_diracSlash K.minkowskiProduct_pPrime_self] at hs
  simp only [mul_assoc, hp, smul_mul_assoc, mul_smul_comm, smul_smul] at hs
  simp only [← mul_assoc] at hs
  convert hs using 1 <;> module

/-- At minimum transfer and nonzero mass, the scalar and normalized light-cone slash
structures between mass-shell factors satisfy a relation with slash coefficient `ξ`. -/
theorem smul_diracMassShellNumerator_mul_eq_skewness_smul_of_tMom_eq_tZero
    (hm : M ≠ 0) (ht : K.tMom = tZero M K.skewness)
    {B : Matrix (Fin 4) (Fin 4) ℂ} {z : ℂ} (hp : slash K.p * B = z • B) :
    ((1 - (K.skewness : ℂ) ^ 2) *
      ((1 + (K.skewness : ℂ)) * (M : ℂ) - (1 - (K.skewness : ℂ)) * z) /
        (2 * (M : ℂ) ^ 2)) • (diracMassShellNumerator K.pPrime M * B) =
      (K.skewness : ℂ) •
        (diracMassShellNumerator K.pPrime M * slash K.normalizedLightConeDirection * B) := by
  have hmC := Complex.ofReal_ne_zero.mpr hm
  have hne := K.one_sub_ofReal_skewness_sq_ne_zero
  have hP : (M : ℂ) ^ 2 - (K.tMom : ℂ) / 4 = (M : ℂ) ^ 2 / (1 - (K.skewness : ℂ) ^ 2) := by
    exact_mod_cast K.mass_sq_sub_tMom_div_four_of_tMom_eq_tZero ht
  have hs := congrArg (fun A => ((1 - (K.skewness : ℂ) ^ 2) / (2 * (M : ℂ) ^ 2)) • A)
    (K.smul_diracMassShellNumerator_mul_eq_of_tMom_eq_tZero ht hp)
  have hr : (1 - (K.skewness : ℂ) ^ 2) / (2 * (M : ℂ) ^ 2) *
      (2 * (K.skewness : ℂ) * ((M : ℂ) ^ 2 - (K.tMom : ℂ) / 4)) = (K.skewness : ℂ) := by
    rw [hP]
    field_simp
  rw [smul_smul, smul_smul, hr, div_mul_eq_mul_div] at hs
  exact hs

end EpsilonEridani.Particles.Parton.GPD.OffForwardKinematics
