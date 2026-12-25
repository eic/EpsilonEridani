/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Kinematics.Dirac
import EpsilonEridani.Particles.Parton.GPD.VectorDecomposition
import Physlib.Relativity.Causality.TimeLike

/-!
# Tensor structures of the quark GPD

For the projection of the tensor correlator with the normalized null direction `n̂`
and a real vector `a`, the standard four structures are

* `i σ^{n̂ a}`,
* `( /n̂ (Δ · a) - /a (Δ · n̂)) / (2 M)`,
* `(Δ · a - (P · a) (Δ · n̂)) / M²` times the identity,
* `( /n̂ (P · a) - /a) / M`.

Their coefficients, in this order, are `H_T`, `E_T`, `Htilde_T`, `Etilde_T`. The
bilinear of the vertex divided by two gives the tensor decomposition. The
vector `a` ranges over the vectors orthogonal to `n̂`, which allows both
transverse projections. For a nonzero target mass and strict transfer the two projections
together fix all four coefficients on the physical spinor spaces. The inverse of the
decomposition extracts coefficients from correlators in the range of these structures.

## Reference

* M. Diehl, *Generalized parton distributions*, Phys. Rept. **388** (2003) 41,
  [arXiv:hep-ph/0307382](https://arxiv.org/abs/hep-ph/0307382), §3.2.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GPD

open Lorentz Lorentz.Vector Matrix Complex spaceTime Fermion.Dirac Fermion.Dirac.Slash
open OnShellPair

variable {M : ℝ} (K : OffForwardKinematics 3 M)

local notation "n̂" => K.normalizedLightConeDirection
local notation "N" => slash K.normalizedLightConeDirection
local notation "S₁" => diracMassShellNumerator K.pPrime M
local notation "S₂" => diracMassShellNumerator K.p M

/-- The normalized tensor vertex, with coefficients `(H_T, E_T, Htilde_T, Etilde_T)`
indexed in that order. The second projection vector is `a`. -/
def tensorGpdVertex (a : Vector 3) : (Fin 4 → ℂ) →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 0).smulRight
      (I • endEquivMatrix (sigmaMatrix n̂ a)) +
    (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 1).smulRight
      ((1 / (2 * (M : ℂ))) • ((⟪K.delta, a⟫ₘ : ℂ) • N - (⟪K.delta, n̂⟫ₘ : ℂ) • slash a)) +
    (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 2).smulRight
      ((((⟪K.delta, a⟫ₘ : ℂ) - (⟪K.avgMomentum, a⟫ₘ : ℂ) * (⟪K.delta, n̂⟫ₘ : ℂ)) /
        (M : ℂ) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) +
    (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 3).smulRight
      ((1 / (M : ℂ)) • ((⟪K.avgMomentum, a⟫ₘ : ℂ) • N - slash a))

/-- The explicit coefficient expansion. The projection linearity and vanishing lemmas below
provide the simplifier rules. -/
theorem tensorGpdVertex_apply (a : Vector 3) (c : Fin 4 → ℂ) :
    tensorGpdVertex K a c = c 0 • (I • endEquivMatrix (sigmaMatrix n̂ a)) +
      c 1 • ((1 / (2 * (M : ℂ))) • ((⟪K.delta, a⟫ₘ : ℂ) • N - (⟪K.delta, n̂⟫ₘ : ℂ) • slash a)) +
      c 2 • ((((⟪K.delta, a⟫ₘ : ℂ) - (⟪K.avgMomentum, a⟫ₘ : ℂ) * (⟪K.delta, n̂⟫ₘ : ℂ)) /
        (M : ℂ) ^ 2) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) +
      c 3 • ((1 / (M : ℂ)) • ((⟪K.avgMomentum, a⟫ₘ : ℂ) • N - slash a)) := (rfl)

/-- The tensor vertex is additive in its second projection vector. -/
@[simp]
theorem tensorGpdVertex_add (a b : Vector 3) (c : Fin 4 → ℂ) :
    tensorGpdVertex K (a + b) c = tensorGpdVertex K a c + tensorGpdVertex K b c := by
  simp only [tensorGpdVertex_apply, map_add, ← slashLinear_apply, add_mul,
    smul_smul, Complex.ofReal_add]
  module

/-- The tensor vertex is homogeneous in its second projection vector. -/
@[simp]
theorem tensorGpdVertex_smul (r : ℝ) (a : Vector 3) (c : Fin 4 → ℂ) :
    tensorGpdVertex K (r • a) c = (r : ℂ) • tensorGpdVertex K a c := by
  simp only [tensorGpdVertex_apply, ← slashLinear_apply, map_smul, smul_eq_mul, Complex.ofReal_mul,
    ← Complex.coe_smul, smul_smul]
  module

/-- The longitudinal tensor projection vanishes when the two projection vectors coincide. -/
@[simp]
theorem tensorGpdVertex_normalizedLightConeDirection (c : Fin 4 → ℂ) :
    tensorGpdVertex K n̂ c = 0 := by
  simp [tensorGpdVertex_apply]

/-- The tensor projection depends only on the transverse class modulo the null direction. -/
theorem tensorGpdVertex_add_smul_normalizedLightConeDirection (a : Vector 3) (r : ℝ)
    (c : Fin 4 → ℂ) : tensorGpdVertex K (a + r • n̂) c = tensorGpdVertex K a c := by
  simp

/-- The mass-shell restriction of the tensor vertex, for all vectors orthogonal to
`n̂`. The second projection is a free index of the correlator. -/
def tensorGpdSandwich : (Fin 4 → ℂ) →ₗ[ℂ]
    ({a : Vector 3 // ⟪n̂, a⟫ₘ = 0} → Matrix (Fin 4) (Fin 4) ℂ) :=
  LinearMap.pi fun a => diracMassShellSandwich K.p K.pPrime M (tensorGpdVertex K a)

@[simp]
theorem tensorGpdSandwich_apply (c : Fin 4 → ℂ) (a : {a : Vector 3 // ⟪n̂, a⟫ₘ = 0}) :
    tensorGpdSandwich K c a = S₁ * tensorGpdVertex K a c * S₂ := by
  rw [tensorGpdSandwich, LinearMap.pi_apply, diracMassShellSandwich_apply]

-- The first projection is taken along a common orthogonal to the two momenta and n̂.
-- Clifford multiplication by that spacelike vector turns the tensor structures
-- into normalized slash and scalar structures between opposite-mass numerators.
private theorem tensorGpd_coeff_zero_of_orthogonal (hm : M ≠ 0)
    (ht : K.tMom < tZero M K.skewness) (c : Fin 4 → ℂ)
    (hc : tensorGpdSandwich K c = 0) : c 0 = 0 ∧ c 3 = (K.skewness : ℂ) * c 1 := by
  obtain ⟨e, he, horth⟩ := exists_ne_zero_forall_minkowskiProduct_eq_zero
    (d := 3) (ι := Fin 3) (by decide) ![n̂, K.p, K.pPrime]
  have hn : ⟪n̂, e⟫ₘ = 0 := horth 0
  have hp : ⟪K.p, e⟫ₘ = 0 := horth 1
  have hp' : ⟪K.pPrime, e⟫ₘ = 0 := horth 2
  have hP : ⟪K.avgMomentum, e⟫ₘ = 0 := by simp [K.avgMomentum_def, hp, hp']
  have hΔ : ⟪K.delta, e⟫ₘ = 0 := by simp [K.delta_def, hp, hp']
  have hs : ⟪e, e⟫ₘ < 0 := minkowskiProduct_self_neg_of_timeLike_orthogonal
    ((timeLike_iff_norm_sq_pos _).2 (by rw [K.minkowskiProduct_p_self]; positivity)) he hp
  have hmC := Complex.ofReal_ne_zero.mpr hm
  have hσ : I • endEquivMatrix (sigmaMatrix n̂ e) = -(N * slash e) := by
    rw [sigmaMatrix_eq_I_smul_gammaMatrix_mul_of_minkowskiProduct_eq_zero hn, map_smul,
      map_mul, smul_smul, I_mul_I, neg_one_smul]
    rfl
  have hV : tensorGpdVertex K e c =
      ((-c 0) • N + (((K.skewness : ℂ) * c 1 - c 3) / (M : ℂ)) • 1) * slash e := by
    rw [tensorGpdVertex_apply, hσ, K.minkowskiProduct_delta_normalizedLightConeDirection_eq, hP, hΔ]
    simp [add_mul, smul_smul]
    module
  have hcomm : slash e * slash K.p = -(slash K.p * slash e) := by
    have h := diracSlash_anticomm e K.p
    rw [minkowskiProduct_symm e K.p, hp, Complex.ofReal_zero, mul_zero, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hmove : slash e * S₂ = -diracMassShellNumerator K.p (-M) * slash e := by
    simp only [diracMassShellNumerator_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      hcomm, mul_one, one_mul, Complex.ofReal_neg, neg_add, neg_mul, _root_.neg_smul]
    simp
  have hz := congrFun hc (⟨e, hn⟩ : {a : Vector 3 // ⟪n̂, a⟫ₘ = 0})
  simp only [tensorGpdSandwich_apply, Pi.zero_apply, hV, mul_assoc, hmove] at hz
  have hz' := congrArg (· * slash e) hz
  simp only [zero_mul, mul_assoc, diracSlash_mul_self, mul_smul_comm, mul_one, mul_neg] at hz'
  have hzero : S₁ * ((-c 0) • N + (((K.skewness : ℂ) * c 1 - c 3) / (M : ℂ)) • 1) *
      diracMassShellNumerator K.p (-M) = 0 := by
    have hne := Complex.ofReal_ne_zero.mpr hs.ne
    simpa only [smul_eq_zero, hne, false_or, neg_eq_zero, ← mul_assoc] using hz'
  have hcoeff := (K.diracMassShellNumerator_mul_slash_add_mul_neg_eq_zero_iff ht _ _).1 hzero
  exact ⟨neg_eq_zero.mp hcoeff.1,
    (sub_eq_zero.mp ((div_eq_zero_iff.mp hcoeff.2).resolve_right hmC)).symm⟩

/-- The four tensor coefficients are determined by the two transverse projections
on the mass shell at nonzero target mass and strict transfer. No nonzero-skewness
hypothesis is needed. -/
theorem tensorGpdSandwich_injective (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness) :
    Function.Injective (tensorGpdSandwich K) := by
  apply (injective_iff_map_eq_zero (tensorGpdSandwich K)).2
  intro c hc
  obtain ⟨h0, h3⟩ := tensorGpd_coeff_zero_of_orthogonal K hm ht c hc
  let w := K.deltaOrthN
  let D : ℝ := (1 - K.skewness ^ 2) * K.tMom + 4 * K.skewness ^ 2 * M ^ 2
  have hD : D ≠ 0 := ((lt_tZero_iff M K.abs_skewness_lt_one K.tMom).mp ht).ne
  have hDn : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  have hmC := Complex.ofReal_ne_zero.mpr hm
  have hn : ⟪n̂, w⟫ₘ = 0 := by
    simp [w, K.normalizedLightConeDirection_def, K.minkowskiProduct_n_deltaOrthN_eq_zero]
  -- The second projection is the orthogonalized transfer. With H_T = 0 and
  -- Etilde_T = ξ E_T, only a vector and a scalar structure remain.
  have hV : tensorGpdVertex K w c =
      (c 1 * (D : ℂ) / (2 * (M : ℂ))) • N + (c 2 * (D : ℂ) / (M : ℂ) ^ 2) • 1 := by
    rw [tensorGpdVertex_apply, h0, h3, K.minkowskiProduct_delta_normalizedLightConeDirection_eq]
    simp only [w, K.minkowskiProduct_delta_deltaOrthN_eq,
      K.minkowskiProduct_avgMomentum_deltaOrthN_eq, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat, smul_smul]
    push_cast
    dsimp [D]
    module
  let a := c 1 * (D : ℂ) / (2 * (M : ℂ))
  let b := c 2 * (D : ℂ) / (M : ℂ) ^ 2
  have hz := congrFun hc (⟨w, hn⟩ : {v : Vector 3 // ⟪n̂, v⟫ₘ = 0})
  simp only [tensorGpdSandwich_apply, Pi.zero_apply, hV, mul_add, add_mul,
    smul_mul_assoc, mul_smul_comm, mul_one] at hz
  have hv : vectorGpdSandwich K (a + (M : ℂ) * b, -(M : ℂ) * b) = 0 := by
    rw [vectorGpdSandwich_eq_gordon K hm]
    have he : a + (M : ℂ) * b + -(M : ℂ) * b = a := by ring
    have he' : (-(M : ℂ) * b) / (M : ℂ) = -b := by field_simp
    rw [he, he', _root_.neg_smul, sub_neg_eq_add]
    exact hz
  have hpair := (injective_iff_map_eq_zero (vectorGpdSandwich K)).1
    (vectorGpdSandwich_injective K hm ht) _ hv
  have hb : b = 0 := (mul_eq_zero.mp (congrArg Prod.snd hpair)).resolve_left (neg_ne_zero.mpr hmC)
  have ha : a = 0 := by simpa [hb] using congrArg Prod.fst hpair
  have h1 : c 1 = 0 := (mul_eq_zero.mp ((div_eq_zero_iff.mp ha).resolve_right
    (mul_ne_zero two_ne_zero hmC))).resolve_right hDn
  have h2 : c 2 = 0 := (mul_eq_zero.mp ((div_eq_zero_iff.mp hb).resolve_right
    (pow_ne_zero _ hmC))).resolve_right hDn
  ext i
  fin_cases i <;> simp [h0, h1, h2, h3]

/-- At minimum transfer the scalar tensor structure vanishes on all transverse
projections. Even before restricting to on-shell spinors its coefficient is invisible. -/
theorem tensorGpdVertex_single_two_eq_zero_of_tMom_eq_tZero
    (ht : K.tMom = tZero M K.skewness) (a : Vector 3) (ha : ⟪n̂, a⟫ₘ = 0) :
    tensorGpdVertex K a (Pi.single (2 : Fin 4) (1 : ℂ)) = 0 := by
  have hw := congrArg (fun v => ⟪v, a⟫ₘ)
    (K.deltaOrthN_eq_smul_normalizedLightConeDirection_of_tMom_eq_tZero ht)
  have he : ⟪K.delta, a⟫ₘ + 2 * K.skewness * ⟪K.avgMomentum, a⟫ₘ = 0 := by
    simpa [K.deltaOrthN_def, ha, smul_eq_mul] using hw
  have hC : (⟪K.delta, a⟫ₘ : ℂ) + 2 * (K.skewness : ℂ) * (⟪K.avgMomentum, a⟫ₘ : ℂ) = 0 := by
    exact_mod_cast he
  have hC' : (⟪K.delta, a⟫ₘ : ℂ) + (⟪K.avgMomentum, a⟫ₘ : ℂ) * (2 * K.skewness) = 0 := by
    linear_combination hC
  simp [tensorGpdVertex_apply, K.minkowskiProduct_delta_normalizedLightConeDirection_eq, hC']

/-- The tensor decomposition is injective precisely away from the kinematic
minimum-transfer boundary for a massive target. -/
theorem tensorGpdSandwich_injective_iff (hm : M ≠ 0) :
    Function.Injective (tensorGpdSandwich K) ↔ K.tMom < tZero M K.skewness := by
  refine ⟨fun hi => lt_of_le_of_ne K.tMom_le_tZero (fun ht => ?_), tensorGpdSandwich_injective K hm⟩
  have hz : tensorGpdSandwich K (Pi.single (2 : Fin 4) (1 : ℂ)) = 0 := by
    funext a
    simp [tensorGpdVertex_single_two_eq_zero_of_tMom_eq_tZero K ht a a.property]
  have he := (injective_iff_map_eq_zero (tensorGpdSandwich K)).1 hi _ hz
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun he 2)

/-- Equality of the tensor bilinears at every transverse projection and on-shell
spinor pair determines the four coefficients. -/
theorem tensorGpdVertex_coeff_eq (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness)
    {c c' : Fin 4 → ℂ}
    (h : ∀ (a : Vector 3), ⟪n̂, a⟫ₘ = 0 →
      ∀ (v u : Fin 4 → ℂ), slash K.pPrime *ᵥ v = (M : ℂ) • v →
        slash K.p *ᵥ u = (M : ℂ) • u →
        diracBilinear v (tensorGpdVertex K a c) u = diracBilinear v (tensorGpdVertex K a c') u) :
    c = c' := by
  apply tensorGpdSandwich_injective K hm ht
  funext a
  simp only [tensorGpdSandwich_apply]
  exact diracMassShellNumerator_mul_eq_of_forall_diracBilinear_eq K.minkowskiProduct_p_self
    K.minkowskiProduct_pPrime_self (h a a.property)

/-- The linear equivalence between the four tensor coefficients and the range of
the tensor mass-shell restriction. Its inverse extracts the coefficients of a
correlator represented by these structures. -/
def tensorGpdDecomposition (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness) :
    (Fin 4 → ℂ) ≃ₗ[ℂ] LinearMap.range (tensorGpdSandwich K) :=
  LinearEquiv.ofInjective _ (tensorGpdSandwich_injective K hm ht)

@[simp]
theorem coe_tensorGpdDecomposition_apply (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness)
    (c : Fin 4 → ℂ) : (tensorGpdDecomposition K hm ht c :
      {a : Vector 3 // ⟪n̂, a⟫ₘ = 0} → Matrix (Fin 4) (Fin 4) ℂ) = tensorGpdSandwich K c := by
  rw [tensorGpdDecomposition, LinearEquiv.ofInjective_apply]

end EpsilonEridani.Particles.Parton.GPD
