/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Kinematics.Basic
public import EpsilonEridani.Relativity.Fermions.Dirac.MassShell

/-!
# Dirac structures at minimum and strict transfer

The collinearity of the hadron momenta and normalized light-cone direction at minimum
transfer relates their slashes between mass-shell factors. This relation controls
the degeneracy of the vector and axial GPD decompositions.
At strict transfer the normalized light-cone slash and scalar structures between
opposite-mass Dirac numerators are independent. This independence gives coefficient
uniqueness in the axial and tensor GPD decompositions.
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

/-- The normalized slash and scalar structures between opposite-mass Dirac numerators
are independent at strict transfer. This also applies to the pseudoscalar and axial
structures after removing a chirality insertion on the right. -/
theorem diracMassShellNumerator_mul_slash_add_mul_neg_eq_zero_iff
    (ht : K.tMom < tZero M K.skewness) (a b : ℂ) :
    diracMassShellNumerator K.pPrime M *
        (a • slash K.normalizedLightConeDirection + b • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
        diracMassShellNumerator K.p (-M) = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h => ?_, fun ⟨ha, hb⟩ => by simp [ha, hb]⟩
  let N := slash K.normalizedLightConeDirection
  let S := diracMassShellNumerator K.pPrime M
  let T := diracMassShellNumerator K.p (-M)
  have htrace (A : Matrix (Fin 4) (Fin 4) ℂ) :
      a * trace (A * (S * N * T)) + b * trace (A * (S * 1 * T)) = 0 := by
    have he := congrArg (fun B => trace (A * B)) h
    simpa only [N, S, T, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
      trace_add, trace_smul, smul_eq_mul, mul_zero, trace_zero] using he
  have h1 := htrace 1
  have h2 := htrace N
  simp only [N, S, T, one_mul, mul_one,
    trace_diracMassShellNumerator_mul_diracSlash_mul_diracMassShellNumerator,
    trace_diracMassShellNumerator_mul_diracMassShellNumerator,
    trace_diracSlash_mul_diracMassShellNumerator_mul_diracSlash_mul_diracMassShellNumerator,
    trace_diracSlash_mul_diracMassShellNumerator_mul_diracMassShellNumerator] at h1 h2
  have h1' : 8 * (M : ℂ) * (K.skewness : ℂ) * a - 2 * (K.tMom : ℂ) * b = 0 := by
    convert h1 using 1
    simp [minkowskiProduct_symm K.pPrime, K.minkowskiProduct_p_pPrime_eq]
    ring
  have h2' : 8 * (1 - (K.skewness : ℂ) ^ 2) * a + 8 * (M : ℂ) * (K.skewness : ℂ) * b = 0 := by
    convert h2 using 1
    simp [minkowskiProduct_symm K.pPrime]
    ring
  have hd : (1 - (K.skewness : ℂ) ^ 2) * (K.tMom : ℂ) +
      4 * (K.skewness : ℂ) ^ 2 * (M : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast ((lt_tZero_iff M K.abs_skewness_lt_one K.tMom).mp ht).ne
  have ha : ((1 - (K.skewness : ℂ) ^ 2) * (K.tMom : ℂ) +
      4 * (K.skewness : ℂ) ^ 2 * (M : ℂ) ^ 2) * a = 0 := by
    linear_combination (M : ℂ) * (K.skewness : ℂ) / 2 * h1' + (K.tMom : ℂ) / 8 * h2'
  have hb : ((1 - (K.skewness : ℂ) ^ 2) * (K.tMom : ℂ) +
      4 * (K.skewness : ℂ) ^ 2 * (M : ℂ) ^ 2) * b = 0 := by
    linear_combination -(1 - (K.skewness : ℂ) ^ 2) / 2 * h1' +
      (M : ℂ) * (K.skewness : ℂ) / 2 * h2'
  exact ⟨(mul_eq_zero.mp ha).resolve_left hd, (mul_eq_zero.mp hb).resolve_left hd⟩

end EpsilonEridani.Particles.Parton.GPD.OffForwardKinematics
