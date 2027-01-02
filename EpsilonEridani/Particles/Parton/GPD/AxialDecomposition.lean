/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Kinematics.Dirac

/-!
# Axial-vector and pseudoscalar structures of the GPD

For a massive spin-half target the axial light-cone decomposition is
`(1/2) ubar(p') [/n̂ γ⁵ Htilde + (n̂ · Δ)/(2M) γ⁵ Etilde] u(p)`, with `n̂ · P = 1`.
In the symmetric convention the pseudoscalar coefficient is multiplied by `-ξ/M`.

The two structures are independent on the mass shell precisely at nonzero skewness
and transfer strictly below the minimum-transfer boundary. At zero skewness the
pseudoscalar structure vanishes, even for nonzero transverse transfer. At minimum
transfer, the kernel is the line spanned by `(ξ², 1 - ξ²)`.
The Dirac bar maps the vertex to the vertex at exchanged hadron momenta with conjugated
coefficients. Thus for matrix elements admitting this decomposition, at nonzero mass and
skewness and `t < t₀(ξ)`, hermiticity makes the coefficients at `-ξ` the complex conjugates of
those at `ξ`.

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

/-- The axial and pseudoscalar structures, with the pseudoscalar coefficient left unscaled so it
can also be used at zero skewness. -/
def unscaledAxialGpdVertex : (ℂ × ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  (LinearMap.fst ℂ ℂ ℂ).smulRight (N * γ5) + (LinearMap.snd ℂ ℂ ℂ).smulRight γ5

@[simp]
theorem unscaledAxialGpdVertex_apply (c : ℂ × ℂ) :
    unscaledAxialGpdVertex K c = c.1 • (N * γ5) + c.2 • γ5 := (rfl)

/-- The axial and unscaled pseudoscalar structures between the on-shell numerators. -/
def unscaledAxialGpdSandwich : (ℂ × ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  diracMassShellSandwich K.p K.pPrime M (unscaledAxialGpdVertex K)

@[simp]
theorem unscaledAxialGpdSandwich_apply (c : ℂ × ℂ) :
    unscaledAxialGpdSandwich K c = S₁ * unscaledAxialGpdVertex K c * S₂ := by
  rw [unscaledAxialGpdSandwich, diracMassShellSandwich_apply]

/-- At strict transfer the unscaled axial and pseudoscalar structures are independent
on the mass shell. -/
theorem unscaledAxialGpdSandwich_injective (ht : K.tMom < tZero M K.skewness) :
    Function.Injective (unscaledAxialGpdSandwich K) := by
  apply (injective_iff_map_eq_zero (unscaledAxialGpdSandwich K)).2
  intro c hc
  have h := congrArg (· * γ5) hc
  have hV : unscaledAxialGpdVertex K c =
      (c.1 • N + c.2 • (1 : Matrix (Fin 4) (Fin 4) ℂ)) * γ5 := by simp [add_mul]
  rw [unscaledAxialGpdSandwich_apply, hV] at h
  simp only [mul_assoc, gamma5_mul_diracMassShellNumerator_mul_gamma5, mul_neg,
    neg_eq_zero, zero_mul] at h
  rw [← mul_assoc] at h
  obtain ⟨h₁, h₂⟩ := (K.diracMassShellNumerator_mul_slash_add_mul_neg_eq_zero_iff ht c.1 c.2).mp h
  exact Prod.ext h₁ h₂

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
  diracMassShellSandwich K.p K.pPrime M (axialGpdVertex K)

@[simp]
theorem axialGpdSandwich_apply (c : ℂ × ℂ) :
    axialGpdSandwich K c = S₁ * axialGpdVertex K c * S₂ := by
  rw [axialGpdSandwich, diracMassShellSandwich_apply]

/-- The physical axial vertex rescales the pseudoscalar coefficient by the skewness and mass
factor `-ξ/M`. -/
theorem axialGpdVertex_eq_unscaledAxialGpdVertex (c : ℂ × ℂ) :
    axialGpdVertex K c =
      unscaledAxialGpdVertex K (c.1, c.2 * (-(K.skewness : ℂ) / (M : ℂ))) := by
  simp [smul_smul]

/-- The physical axial sandwich rescales the pseudoscalar coefficient by the
skewness and mass factor `-ξ/M`. -/
theorem axialGpdSandwich_eq_unscaledAxialGpdSandwich (c : ℂ × ℂ) :
    axialGpdSandwich K c =
      unscaledAxialGpdSandwich K (c.1, c.2 * (-(K.skewness : ℂ) / (M : ℂ))) := by
  rw [axialGpdSandwich_apply, axialGpdVertex_eq_unscaledAxialGpdVertex,
    unscaledAxialGpdSandwich_apply]

/-- The factor `-ξ/M` of the pseudoscalar structure is nonzero at nonzero mass and skewness. -/
theorem neg_skewness_div_mass_ne_zero (hm : M ≠ 0) (hξ : K.skewness ≠ 0) :
    -(K.skewness : ℂ) / (M : ℂ) ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr hξ)) (ofReal_ne_zero.mpr hm)

private def axialGpdCoefficientRescale (hm : M ≠ 0) (hξ : K.skewness ≠ 0) :
    (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) :=
  let k := Units.mk0 (-(K.skewness : ℂ) / (M : ℂ)) (neg_skewness_div_mass_ne_zero K hm hξ)
  (LinearEquiv.refl ℂ ℂ).prodCongr (k.mulRightLinearEquiv ℂ)

private theorem axialGpdCoefficientRescale_apply (hm : M ≠ 0) (hξ : K.skewness ≠ 0)
    (c : ℂ × ℂ) :
    axialGpdCoefficientRescale K hm hξ c = (c.1, c.2 * (-(K.skewness : ℂ) / (M : ℂ))) := by
  simp [axialGpdCoefficientRescale]

private theorem axialGpdSandwich_eq_comp_rescale (hm : M ≠ 0) (hξ : K.skewness ≠ 0) :
    axialGpdSandwich K =
      (unscaledAxialGpdSandwich K).comp (axialGpdCoefficientRescale K hm hξ).toLinearMap := by
  apply LinearMap.ext
  intro c
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, axialGpdCoefficientRescale_apply]
  exact axialGpdSandwich_eq_unscaledAxialGpdSandwich K c

/-- At nonzero mass and skewness, the scaled and unscaled axial sandwiches have the same range. -/
theorem range_axialGpdSandwich_eq_range_unscaledAxialGpdSandwich (hm : M ≠ 0)
    (hξ : K.skewness ≠ 0) :
    LinearMap.range (axialGpdSandwich K) = LinearMap.range (unscaledAxialGpdSandwich K) := by
  rw [axialGpdSandwich_eq_comp_rescale K hm hξ,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]

/-- At the exchanged kinematics the axial vertex is sandwiched between the numerators of the
original momenta, with the roles of `p` and `p'` exchanged. -/
theorem axialGpdSandwich_swap :
    axialGpdSandwich K.swap = diracMassShellSandwich K.pPrime K.p M (axialGpdVertex K.swap) := by
  rw [axialGpdSandwich, K.toOnShellPair_swap, OnShellPair.p_swap, OnShellPair.pPrime_swap]

/-- Multiplying the sandwiched axial vertex on the right by chirality removes the
chirality insertion and reverses the sign of the incoming slash. -/
theorem axialGpdSandwich_mul_gamma5 (c : ℂ × ℂ) :
    axialGpdSandwich K c * γ5 =
      c.1 • (S₁ * N * (-diracMassShellNumerator K.p (-M))) -
        (c.2 * (K.skewness : ℂ) / (M : ℂ)) • (S₁ * (-diracMassShellNumerator K.p (-M))) := by
  simp only [axialGpdSandwich_apply, axialGpdVertex_apply, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc, mul_assoc, gamma5_mul_diracMassShellNumerator_mul_gamma5,
    smul_smul, mul_neg, neg_div, sub_eq_add_neg]
  module

-- Insert the identity as the middle matrix of the scalar term so both terms
-- match the shared trace expansion for a vertex between two Dirac numerators.
private theorem trace_mul_axialGpdSandwich_mul_gamma5_eq
    (A : Matrix (Fin 4) (Fin 4) ℂ) (c : ℂ × ℂ) :
    trace (A * (axialGpdSandwich K c * γ5)) =
      -c.1 * trace (A * (S₁ * N * diracMassShellNumerator K.p (-M))) +
        (c.2 * (K.skewness : ℂ) / (M : ℂ)) *
          trace (A * (S₁ * 1 * diracMassShellNumerator K.p (-M))) := by
  rw [axialGpdSandwich_mul_gamma5]
  simp only [mul_sub, mul_smul_comm, mul_neg, trace_sub, trace_smul, trace_neg,
    smul_eq_mul, mul_one]
  ring

/-- The trace against chirality evaluates the first linear probe of the axial coefficients. -/
theorem trace_axialGpdSandwich_mul_gamma5 (c : ℂ × ℂ) :
    trace (axialGpdSandwich K c * γ5) =
      -8 * (M : ℂ) * (K.skewness : ℂ) * c.1 -
        2 * (K.tMom : ℂ) * (c.2 * (K.skewness : ℂ) / (M : ℂ)) := by
  -- The identity is the left trace probe for this specialization of the shared expansion.
  rw [← one_mul (axialGpdSandwich K c * γ5), trace_mul_axialGpdSandwich_mul_gamma5_eq]
  simp [trace_diracMassShellNumerator_mul_diracSlash_mul_diracMassShellNumerator,
    trace_diracMassShellNumerator_mul_diracMassShellNumerator, minkowskiProduct_symm K.pPrime,
    K.minkowskiProduct_p_pPrime_eq]
  ring

/-- The trace with chirality and the normalized light-cone slash gives the second
linear probe of the axial coefficients. -/
theorem trace_slash_mul_axialGpdSandwich_mul_gamma5 (c : ℂ × ℂ) :
    trace (N * (axialGpdSandwich K c * γ5)) =
      -8 * (1 - (K.skewness : ℂ) ^ 2) * c.1 +
        8 * (M : ℂ) * (K.skewness : ℂ) * (c.2 * (K.skewness : ℂ) / (M : ℂ)) := by
  rw [trace_mul_axialGpdSandwich_mul_gamma5_eq, mul_one,
    trace_diracSlash_mul_diracMassShellNumerator_mul_diracSlash_mul_diracMassShellNumerator,
    trace_diracSlash_mul_diracMassShellNumerator_mul_diracMassShellNumerator]
  simp [minkowskiProduct_symm K.pPrime]
  ring

/-- Away from zero skewness and minimum transfer, the axial and pseudoscalar
structures are independent on shell. -/
theorem axialGpdSandwich_injective (hm : M ≠ 0) (hξ : K.skewness ≠ 0)
    (ht : K.tMom < tZero M K.skewness) :
    Function.Injective (axialGpdSandwich K) := by
  rw [axialGpdSandwich_eq_comp_rescale K hm hξ]
  exact (unscaledAxialGpdSandwich_injective K ht).comp
    (axialGpdCoefficientRescale K hm hξ).injective

/-- Equality of the axial matrix elements for all pairs of on-shell spinors
determines both coefficients in the nondegenerate region. -/
theorem axialGpdVertex_coeff_eq (hm : M ≠ 0) (hξ : K.skewness ≠ 0)
    (ht : K.tMom < tZero M K.skewness) {c c' : ℂ × ℂ}
    (h : ∀ (v u : Fin 4 → ℂ), slash K.pPrime *ᵥ v = (M : ℂ) • v →
      slash K.p *ᵥ u = (M : ℂ) • u →
      diracBilinear v (axialGpdVertex K c) u = diracBilinear v (axialGpdVertex K c') u) :
    c = c' := by
  exact diracMassShellSandwich_coeff_eq K.minkowskiProduct_p_self K.minkowskiProduct_pPrime_self
    (axialGpdSandwich_injective K hm hξ ht) h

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
  have hp := diracSlash_mul_diracMassShellNumerator (m := -M)
    (by simpa only [neg_sq] using K.minkowskiProduct_p_self)
  have hp' : slash K.p * (-diracMassShellNumerator K.p (-M)) =
      -(M : ℂ) • (-diracMassShellNumerator K.p (-M)) := by
    rw [mul_neg, hp, Complex.ofReal_neg, _root_.smul_neg]
  have hs := K.smul_diracMassShellNumerator_mul_eq_skewness_smul_of_tMom_eq_tZero hm ht hp'
  have hmC := Complex.ofReal_ne_zero.mpr hm
  have hrel : ((1 - (K.skewness : ℂ) ^ 2) * (K.skewness : ℂ) / (M : ℂ)) •
      (S₁ * (-diracMassShellNumerator K.p (-M))) =
      (K.skewness : ℂ) ^ 2 • (S₁ * N * (-diracMassShellNumerator K.p (-M))) := by
    have hs' := congrArg (fun A => (K.skewness : ℂ) • A) hs
    simp only [smul_smul] at hs'
    convert hs' using 2
    · field_simp
      ring
    · ring
  have hz : axialGpdSandwich K ((K.skewness : ℂ) ^ 2, 1 - (K.skewness : ℂ) ^ 2) * γ5 = 0 := by
    rw [axialGpdSandwich_mul_gamma5]
    exact sub_eq_zero.mpr hrel.symm
  simpa only [mul_assoc, γ5_mul_self, mul_one, zero_mul] using congrArg (· * γ5) hz

/-- The nonzero boundary coefficient pair gives zero for every pair of physical spinors. -/
theorem diracBilinear_axialGpdVertex_eq_zero_of_tMom_eq_tZero
    (hm : M ≠ 0) (ht : K.tMom = tZero M K.skewness) {v u : Fin 4 → ℂ}
    (hv : slash K.pPrime *ᵥ v = (M : ℂ) • v) (hu : slash K.p *ᵥ u = (M : ℂ) • u) :
    diracBilinear v (axialGpdVertex K ((K.skewness : ℂ) ^ 2, 1 - (K.skewness : ℂ) ^ 2)) u = 0 := by
  have h := axialGpdSandwich_eq_zero_of_tMom_eq_tZero K hm ht
  rw [axialGpdSandwich_apply] at h
  exact diracBilinear_eq_zero_of_diracMassShellNumerator_mul_eq_zero
    K.minkowskiProduct_p_self K.minkowskiProduct_pPrime_self hm h hv hu

/-- At minimum transfer the sole observable coefficient combination is
`(1 - ξ²) Htilde - ξ² Etilde`. The kernel is exactly the line spanned by `(ξ², 1 - ξ²)`. -/
theorem axialGpdSandwich_eq_zero_iff_of_tMom_eq_tZero (hm : M ≠ 0)
    (ht : K.tMom = tZero M K.skewness) (c : ℂ × ℂ) :
    axialGpdSandwich K c = 0 ↔
      (1 - (K.skewness : ℂ) ^ 2) * c.1 = (K.skewness : ℂ) ^ 2 * c.2 := by
  have hmC := Complex.ofReal_ne_zero.mpr hm
  have hne := K.one_sub_ofReal_skewness_sq_ne_zero
  constructor
  · intro hc
    have h := congrArg (fun A => trace (N * (A * γ5))) hc
    rw [trace_slash_mul_axialGpdSandwich_mul_gamma5, zero_mul, mul_zero, trace_zero] at h
    have hmul : (M : ℂ) * (c.2 * (K.skewness : ℂ) / (M : ℂ)) = (K.skewness : ℂ) * c.2 := by
      field_simp
    linear_combination -h / 8 + (K.skewness : ℂ) * hmul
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

/-! ### Hermiticity -/

/-- The Dirac bar of the axial vertex is the vertex at the exchanged kinematics with conjugated
coefficients. The axial structure `/n̂ γ⁵` is self-adjoint in the Dirac sense, while `γ⁵` is
anti-self-adjoint and its factor `-ξ / M` changes sign with the skewness. -/
theorem diracBar_axialGpdVertex (c : ℂ × ℂ) :
    diracBar (axialGpdVertex K c) = axialGpdVertex K.swap (star c) := by
  -- The bar reverses `/n̂ γ⁵` to `-γ⁵ /n̂ = /n̂ γ⁵`, and the sign of `γ⁵` cancels against
  -- `-ξ ↦ ξ` in the pseudoscalar coefficient.
  simp only [axialGpdVertex_apply, diracBar_add, diracBar_smul, diracBar_mul, diracBar_γ5,
    diracBar_diracSlash, gamma5_mul_diracSlash, K.normalizedLightConeDirection_swap,
    K.skewness_swap, Prod.fst_star, Prod.snd_star, star_div₀, Complex.star_def, map_neg,
    Complex.conj_ofReal, Complex.ofReal_neg, neg_mul, neg_neg]
  module

/-- Hermiticity fixes the axial coefficients at the exchanged kinematics. Suppose the on-shell
matrix elements with coefficients `c'` at the exchanged kinematics are the complex conjugates of
those with coefficients `c`. Then `c' = c*` at nonzero skewness strictly below the
minimum-transfer boundary. This is the vertex-level form of
`(Htilde, Etilde)(x, -ξ, t) = (Htilde, Etilde)(x, ξ, t)*` for matrix elements admitting the
decomposition. -/
theorem axialGpdVertex_swap_coeff_eq_star (hm : M ≠ 0) (hξ : K.skewness ≠ 0)
    (ht : K.tMom < tZero M K.skewness) {c c' : ℂ × ℂ}
    (h : ∀ (v u : Fin 4 → ℂ), slash K.pPrime *ᵥ v = (M : ℂ) • v →
      slash K.p *ᵥ u = (M : ℂ) • u →
      diracBilinear u (axialGpdVertex K.swap c') v =
        star (diracBilinear v (axialGpdVertex K c) u)) :
    c' = star c := by
  have hi := axialGpdSandwich_injective K.swap hm (by simpa using hξ) (by simpa using ht)
  rw [axialGpdSandwich_swap] at hi
  exact diracMassShellSandwich_coeff_eq_star K.minkowskiProduct_p_self
    K.minkowskiProduct_pPrime_self (diracBar_axialGpdVertex K) hi h

end EpsilonEridani.Particles.Parton.GPD
