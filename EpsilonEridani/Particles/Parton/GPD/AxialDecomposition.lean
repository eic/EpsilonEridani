/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Kinematics.Basic
public import EpsilonEridani.Relativity.Fermions.Dirac.MassShell

/-!
# Axial-vector and pseudoscalar structures of the GPD

For a massive spin-half target the axial light-cone decomposition is
`(1/2) ubar(p') [/n̂ γ⁵ Htilde + (n̂ · Δ)/(2M) γ⁵ Etilde] u(p)`, with `n̂ · P = 1`.
In the symmetric convention the pseudoscalar coefficient is multiplied by `-ξ/M`.

The two structures are independent on the mass shell precisely at nonzero skewness
and transfer strictly below the minimum-transfer boundary. At zero skewness the
pseudoscalar structure vanishes, even for nonzero transverse transfer. At minimum
transfer, the kernel is the line spanned by `(ξ², 1 - ξ²)`.

The equivalence onto the range extracts coefficients of correlators admitting the
axial decomposition. A general correlator's membership in this range requires a
separate covariance and symmetry argument.

## Reference

* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41,
  [arXiv:hep-ph/0307382](https://arxiv.org/abs/hep-ph/0307382), §3.2.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GPD

open Lorentz Lorentz.Vector Matrix Complex spaceTime Fermion.Dirac.Slash
open OnShellPair

variable {M : ℝ} (K : OffForwardKinematics 3 M)

local notation "N" => slash K.normalizedLightConeDirection
local notation "S₁" => diracMassShellNumerator K.pPrime M
local notation "S₂" => diracMassShellNumerator K.p M
local notation "S₋" => ((M : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) - slash K.p)

/-- The axial vertex for the coefficient pair `(Htilde, Etilde)`. Its Dirac bilinear divided
by two gives the axial light-cone decomposition at nonzero mass. -/
def axialGpdVertex : ℂ × ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  (LinearMap.fst ℂ ℂ ℂ).smulRight (N * γ5) +
    (LinearMap.snd ℂ ℂ ℂ).smulRight ((-(K.skewness : ℂ) / (M : ℂ)) • γ5)

@[simp]
theorem axialGpdVertex_apply (c : ℂ × ℂ) :
    axialGpdVertex K c = c.1 • (N * γ5) +
      c.2 • ((-(K.skewness : ℂ) / (M : ℂ)) • γ5) := (rfl)

/-- At zero skewness the axial vertex is independent of the pseudoscalar coefficient. -/
theorem axialGpdVertex_of_skewness_eq_zero (hξ : K.skewness = 0) (c : ℂ × ℂ) :
    axialGpdVertex K c = c.1 • (N * γ5) := by
  simp [axialGpdVertex_apply, hξ]

/-- The axial vertex between the outgoing and incoming Dirac numerators. -/
def axialGpdSandwich : ℂ × ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  (LinearMap.mulRight ℂ S₂).comp ((LinearMap.mulLeft ℂ S₁).comp (axialGpdVertex K))

@[simp]
theorem axialGpdSandwich_apply (c : ℂ × ℂ) :
    axialGpdSandwich K c = S₁ * axialGpdVertex K c * S₂ := (rfl)

/-- Multiplying the sandwiched axial vertex on the right by chirality removes the
chirality insertion and reverses the sign of the incoming slash. -/
theorem axialGpdSandwich_mul_gamma5 (c : ℂ × ℂ) :
    axialGpdSandwich K c * γ5 =
      c.1 • (S₁ * N * S₋) - (c.2 * (K.skewness : ℂ) / (M : ℂ)) • (S₁ * S₋) := by
  have h : γ5 * S₂ * γ5 = S₋ := by
    simp only [diracMassShellNumerator_def, mul_add, add_mul, gamma5_mul_diracSlash,
      mul_smul_comm, smul_mul_assoc, mul_one, neg_mul, mul_assoc, γ5_mul_self]
    abel
  simp only [axialGpdSandwich_apply, axialGpdVertex_apply, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc, mul_assoc, h, smul_smul,
    mul_neg, neg_div, sub_eq_add_neg]
  rw [_root_.neg_smul, mul_div_assoc]

/-- The trace against chirality evaluates the first linear probe of the axial coefficients. -/
theorem trace_axialGpdSandwich_mul_gamma5 (c : ℂ × ℂ) :
    trace (axialGpdSandwich K c * γ5) =
      -8 * (M : ℂ) * (K.skewness : ℂ) * c.1 -
        2 * (K.tMom : ℂ) * (c.2 * (K.skewness : ℂ) / (M : ℂ)) := by
  rw [axialGpdSandwich_mul_gamma5]
  simp only [diracMassShellNumerator_def, add_mul, mul_add, mul_sub,
    mul_smul_comm, smul_mul_assoc, one_mul, mul_one, trace_sub, trace_add, trace_smul,
    trace_diracSlash_mul_diracSlash_mul_diracSlash, trace_diracSlash_mul_diracSlash,
    trace_diracSlash, trace_one, Fintype.card_fin, minkowskiProduct_symm K.pPrime,
    K.minkowskiProduct_normalizedLightConeDirection_p_eq,
    K.minkowskiProduct_normalizedLightConeDirection_pPrime_eq,
    K.minkowskiProduct_p_pPrime_eq, smul_eq_mul]
  push_cast
  ring

/-- The trace with chirality and the normalized light-cone slash gives the second
linear probe of the axial coefficients. -/
theorem trace_slash_mul_axialGpdSandwich_mul_gamma5 (c : ℂ × ℂ) :
    trace (N * (axialGpdSandwich K c * γ5)) =
      -8 * (1 - (K.skewness : ℂ) ^ 2) * c.1 +
        8 * (M : ℂ) * (K.skewness : ℂ) * (c.2 * (K.skewness : ℂ) / (M : ℂ)) := by
  rw [axialGpdSandwich_mul_gamma5]
  simp only [diracMassShellNumerator_def, add_mul, mul_add, sub_mul, mul_sub,
    mul_smul_comm, smul_mul_assoc, one_mul, mul_one, trace_sub, trace_add, trace_smul,
    ← mul_assoc, trace_diracSlash_mul_diracSlash_mul_diracSlash_mul_diracSlash,
    trace_diracSlash_mul_diracSlash_mul_diracSlash, trace_diracSlash_mul_diracSlash,
    trace_diracSlash, minkowskiProduct_symm K.pPrime,
    K.minkowskiProduct_normalizedLightConeDirection_self,
    K.minkowskiProduct_normalizedLightConeDirection_p_eq,
    K.minkowskiProduct_normalizedLightConeDirection_pPrime_eq, smul_eq_mul]
  push_cast
  ring

/-- Away from zero skewness and minimum transfer, the axial and pseudoscalar
structures are independent on shell. -/
theorem axialGpdSandwich_injective (hm : M ≠ 0) (hξ : K.skewness ≠ 0)
    (ht : K.tMom < tZero M K.skewness) :
    Function.Injective (axialGpdSandwich K) := by
  apply (injective_iff_map_eq_zero (axialGpdSandwich K)).2
  intro c hc
  have h1 := congrArg (fun A => trace (A * γ5)) hc
  have h2 := congrArg (fun A => trace (N * (A * γ5))) hc
  rw [trace_axialGpdSandwich_mul_gamma5, zero_mul, trace_zero] at h1
  rw [trace_slash_mul_axialGpdSandwich_mul_gamma5, zero_mul, mul_zero, trace_zero] at h2
  have hpos := one_sub_sq_pos K.abs_skewness_lt_one
  have hd : (1 - K.skewness ^ 2) * K.tMom + 4 * K.skewness ^ 2 * M ^ 2 < 0 := by
    rw [tZero_def, lt_div_iff₀ hpos] at ht
    linarith
  have hdC : (1 - (K.skewness : ℂ) ^ 2) * (K.tMom : ℂ) +
      4 * (K.skewness : ℂ) ^ 2 * (M : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast hd.ne
  have he : ((1 - (K.skewness : ℂ) ^ 2) * (K.tMom : ℂ) +
      4 * (K.skewness : ℂ) ^ 2 * (M : ℂ) ^ 2) *
        (c.2 * (K.skewness : ℂ) / (M : ℂ)) = 0 := by
    linear_combination -(1 - (K.skewness : ℂ) ^ 2) / 2 * h1 +
      (M : ℂ) * (K.skewness : ℂ) / 2 * h2
  have hc₂ : c.2 = 0 := by
    have hz := (mul_eq_zero.mp he).resolve_left hdC
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right
      (Complex.ofReal_ne_zero.mpr hm))).resolve_right (Complex.ofReal_ne_zero.mpr hξ)
  have hc₁ : -8 * (M : ℂ) * (K.skewness : ℂ) * c.1 = 0 := by
    simpa [hc₂] using h1
  exact Prod.ext ((mul_eq_zero.mp hc₁).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hm))
      (Complex.ofReal_ne_zero.mpr hξ))) hc₂

/-- Equality of the axial matrix elements for all pairs of on-shell spinors
determines both coefficients in the nondegenerate region. -/
theorem axialGpdVertex_coeff_eq (hm : M ≠ 0) (hξ : K.skewness ≠ 0)
    (ht : K.tMom < tZero M K.skewness) {c c' : ℂ × ℂ}
    (h : ∀ (v u : Fin 4 → ℂ), slash K.pPrime *ᵥ v = (M : ℂ) • v →
      slash K.p *ᵥ u = (M : ℂ) • u →
      diracBilinear v (axialGpdVertex K c) u = diracBilinear v (axialGpdVertex K c') u) :
    c = c' := by
  apply axialGpdSandwich_injective K hm hξ ht
  rw [axialGpdSandwich_apply, axialGpdSandwich_apply]
  exact diracMassShellNumerator_mul_eq_of_forall_diracBilinear_eq
    K.minkowskiProduct_p_self K.minkowskiProduct_pPrime_self h

/-- The nondegenerate axial coefficient pair is linearly equivalent to the range
of its mass-shell decomposition. The inverse extracts the two invariant coefficients. -/
def axialGpdDecomposition (hm : M ≠ 0) (hξ : K.skewness ≠ 0)
    (ht : K.tMom < tZero M K.skewness) :
    (ℂ × ℂ) ≃ₗ[ℂ] LinearMap.range (axialGpdSandwich K) :=
  LinearEquiv.ofInjective _ (axialGpdSandwich_injective K hm hξ ht)

/-- The decomposition equivalence synthesizes the sandwiched axial matrix. -/
@[simp]
theorem coe_axialGpdDecomposition_apply (hm : M ≠ 0) (hξ : K.skewness ≠ 0)
    (ht : K.tMom < tZero M K.skewness) (c : ℂ × ℂ) :
    (axialGpdDecomposition K hm hξ ht c : Matrix (Fin 4) (Fin 4) ℂ) =
      axialGpdSandwich K c := by
  rw [axialGpdDecomposition, LinearEquiv.ofInjective_apply]

/-- At zero skewness equality of sandwiched axial matrices is equivalent to equality
of the first coefficient. -/
theorem axialGpdSandwich_eq_iff_of_skewness_eq_zero (hξ : K.skewness = 0) (c c' : ℂ × ℂ) :
    axialGpdSandwich K c = axialGpdSandwich K c' ↔ c.1 = c'.1 := by
  constructor
  · intro h
    have he := congrArg (fun A => trace (N * (A * γ5))) h
    rw [trace_slash_mul_axialGpdSandwich_mul_gamma5,
      trace_slash_mul_axialGpdSandwich_mul_gamma5, hξ] at he
    simpa using he
  · intro h
    simp only [axialGpdSandwich_apply, axialGpdVertex_of_skewness_eq_zero K hξ, h]

/-- At minimum transfer the pair `(ξ², 1 - ξ²)` gives zero on the mass shell. -/
theorem axialGpdSandwich_eq_zero_of_tMom_eq_tZero (hm : M ≠ 0)
    (ht : K.tMom = tZero M K.skewness) :
    axialGpdSandwich K ((K.skewness : ℂ) ^ 2, 1 - (K.skewness : ℂ) ^ 2) = 0 := by
  -- Collinearity at minimum transfer relates the normalized direction to both hadron momenta.
  have hw := K.deltaOrthN_eq_smul_normalizedLightConeDirection_of_tMom_eq_tZero ht
  have he : (1 + K.skewness) • K.pPrime - (1 - K.skewness) • K.p =
      (2 * K.skewness * (M ^ 2 - K.tMom / 4)) • K.normalizedLightConeDirection := by
    rw [← hw, K.deltaOrthN_def, K.delta_def, K.avgMomentum_def]
    module
  let B := S₋
  have hp : slash K.p * B = -(M : ℂ) • B := by
    dsimp only [B]
    simp only [mul_sub, mul_smul_comm, mul_one, diracSlash_mul_self,
      K.minkowskiProduct_p_self, Complex.ofReal_pow]
    module
  have hs := congrArg (fun v => S₁ * slashLinear v * B) he
  simp only [map_sub, map_smul, slashLinear_apply, ← Complex.coe_smul, mul_sub, sub_mul,
    mul_smul_comm, smul_mul_assoc, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow,
    Complex.ofReal_div] at hs
  rw [diracMassShellNumerator_mul_diracSlash K.minkowskiProduct_pPrime_self] at hs
  simp only [mul_assoc, hp, smul_mul_assoc, mul_smul_comm, smul_smul] at hs
  have hs' : (2 * (M : ℂ)) • (S₁ * B) =
      (2 * (K.skewness : ℂ) * ((M : ℂ) ^ 2 - (K.tMom : ℂ) / 4)) • (S₁ * (N * B)) := by
    convert hs using 1 <;> module
  -- Rescale the mass-shell relation by the transfer-dependent scalar to exhibit a kernel pair.
  have hmC := Complex.ofReal_ne_zero.mpr hm
  have hne : 1 - (K.skewness : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (one_sub_sq_pos K.abs_skewness_lt_one).ne'
  have hP : (M : ℂ) ^ 2 - (K.tMom : ℂ) / 4 = (M : ℂ) ^ 2 / (1 - (K.skewness : ℂ) ^ 2) := by
    rw [ht, tZero_def]
    push_cast
    field_simp [hne]
    ring
  have hrel := congrArg (fun A =>
    ((1 - (K.skewness : ℂ) ^ 2) * (K.skewness : ℂ) / (2 * (M : ℂ) ^ 2)) • A) hs'
  have hl : (1 - (K.skewness : ℂ) ^ 2) * (K.skewness : ℂ) / (2 * (M : ℂ) ^ 2) *
      (2 * (M : ℂ)) = (1 - (K.skewness : ℂ) ^ 2) * (K.skewness : ℂ) / (M : ℂ) := by
    field_simp
  have hr : (1 - (K.skewness : ℂ) ^ 2) * (K.skewness : ℂ) / (2 * (M : ℂ) ^ 2) *
      (2 * (K.skewness : ℂ) * ((M : ℂ) ^ 2 - (K.tMom : ℂ) / 4)) =
        (K.skewness : ℂ) ^ 2 := by
    rw [hP]
    field_simp
  simp only [smul_smul, hl, hr] at hrel
  have hz : axialGpdSandwich K ((K.skewness : ℂ) ^ 2, 1 - (K.skewness : ℂ) ^ 2) * γ5 = 0 := by
    rw [axialGpdSandwich_mul_gamma5]
    exact sub_eq_zero.mpr (by simpa only [B, mul_assoc] using hrel.symm)
  simpa only [mul_assoc, γ5_mul_self, mul_one, zero_mul] using congrArg (· * γ5) hz

/-- At minimum transfer the sole observable coefficient combination is
`(1 - ξ²) Htilde - ξ² Etilde`. The kernel is exactly the line spanned by `(ξ², 1 - ξ²)`. -/
theorem axialGpdSandwich_eq_zero_iff_of_tMom_eq_tZero (hm : M ≠ 0)
    (ht : K.tMom = tZero M K.skewness) (c : ℂ × ℂ) :
    axialGpdSandwich K c = 0 ↔
      (1 - (K.skewness : ℂ) ^ 2) * c.1 = (K.skewness : ℂ) ^ 2 * c.2 := by
  have hmC := Complex.ofReal_ne_zero.mpr hm
  have hne : 1 - (K.skewness : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (one_sub_sq_pos K.abs_skewness_lt_one).ne'
  constructor
  · intro hc
    have h := congrArg (fun A => trace (N * (A * γ5))) hc
    rw [trace_slash_mul_axialGpdSandwich_mul_gamma5, zero_mul, mul_zero, trace_zero] at h
    field_simp [hmC] at h
    linear_combination -h / 8
  · intro hc
    have he : c = (c.2 / (1 - (K.skewness : ℂ) ^ 2)) •
        ((K.skewness : ℂ) ^ 2, 1 - (K.skewness : ℂ) ^ 2) := by
      apply Prod.ext
      · simp only [Prod.smul_fst, smul_eq_mul]
        field_simp [hne]
        linear_combination hc
      · simp [div_mul_cancel₀ _ hne]
    rw [he, map_smul, axialGpdSandwich_eq_zero_of_tMom_eq_tZero K hm ht, _root_.smul_zero]

/-- The coefficients are independently recoverable on shell exactly at nonzero
skewness and strict transfer. -/
theorem axialGpdSandwich_injective_iff (hm : M ≠ 0) :
    Function.Injective (axialGpdSandwich K) ↔ K.skewness ≠ 0 ∧ K.tMom < tZero M K.skewness := by
  refine ⟨?_, fun h => axialGpdSandwich_injective K hm h.1 h.2⟩
  intro hi
  refine ⟨?_, ?_⟩
  · intro hξ
    have hc := hi ((axialGpdSandwich_eq_iff_of_skewness_eq_zero K hξ (0, 0) (0, 1)).2 rfl)
    exact zero_ne_one (congrArg Prod.snd hc)
  rcases K.tMom_le_tZero.lt_or_eq with ht | ht
  · exact ht
  · have hc := hi ((axialGpdSandwich_eq_zero_of_tMom_eq_tZero K hm ht).trans (map_zero _).symm)
    have he := congrArg (fun c : ℂ × ℂ => c.1 + c.2) hc
    simp at he

end EpsilonEridani.Particles.Parton.GPD
