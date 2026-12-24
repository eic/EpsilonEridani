/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Kinematics.Dirac

/-!
# Dirac and Pauli structures of the vector GPD

The standard vector light-cone decomposition for a massive spin-half target is
`(1/2) ubar(p') [/n̂ H + i σ^{n̂ Δ} E/(2M)] u(p)`, with `n̂ · P = 1`,
where `ubar(p')` denotes the Dirac adjoint.
Here the two complex coefficients are the values at a fixed flavour, momentum fraction,
skewness, transfer and scale. The matrix in brackets is `vectorGpdVertex`.

The Gordon identity reduces the Pauli structure on shell to a combination of the vector
and scalar bilinears. Two traces of the sandwiched matrix determine the two coefficients
when `t < t₀(ξ)`. This establishes uniqueness on the actual mass-shell spinor spaces.
At `t = t₀(ξ)` the nonzero coefficient pair `(ξ², 1 - ξ²)` gives zero on shell.
At forward kinematics the Pauli structure vanishes, so the vector correlator cannot fix `E` there.
The Dirac bar maps the vertex to the vertex at exchanged hadron momenta with conjugated
coefficients. Thus for matrix elements admitting this decomposition, hermiticity makes the
coefficients at `-ξ` the complex conjugates of those at `ξ`; this is a statement about the
vertex, and existence of the decomposition for the quark correlator is not proved here.

The linear equivalence onto the range of the two structures is the coefficient extraction
for correlators admitting this decomposition. Lorentz and discrete-symmetry restrictions
on a general quark correlator are separate physical input to the decomposition.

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

/-- The linear combination `/n̂ H + i σ^{n̂ Δ} E/(2M)` of vector and Pauli structures,
with the coefficient pair `(H,E)`. For nonzero target mass, its Dirac bilinear, divided by two,
gives the vector light-cone decomposition in the symmetric convention. -/
def vectorGpdVertex : ℂ × ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  (LinearMap.fst ℂ ℂ ℂ).smulRight (slash K.normalizedLightConeDirection) +
    (LinearMap.snd ℂ ℂ ℂ).smulRight
      ((I / (2 * (M : ℂ))) • endEquivMatrix (sigmaMatrix K.normalizedLightConeDirection K.delta))

@[simp]
theorem vectorGpdVertex_apply (c : ℂ × ℂ) :
    vectorGpdVertex K c = c.1 • slash K.normalizedLightConeDirection +
      c.2 • ((I / (2 * (M : ℂ))) •
        endEquivMatrix (sigmaMatrix K.normalizedLightConeDirection K.delta)) := (rfl)

/-- The vector GPD vertex expressed through the Clifford commutator. -/
theorem vectorGpdVertex_eq_commutator (c : ℂ × ℂ) :
    vectorGpdVertex K c = c.1 • slash K.normalizedLightConeDirection +
      (c.2 / (4 * (M : ℂ))) •
        (slash K.delta * slash K.normalizedLightConeDirection -
          slash K.normalizedLightConeDirection * slash K.delta) := by
  simp only [vectorGpdVertex_apply, sigmaMatrix_def, map_smul, map_sub, map_mul,
    Fermion.Dirac.Slash.slash, smul_smul]
  rw [← neg_sub, _root_.smul_neg, ← _root_.neg_smul]
  congr 2
  rw [div_mul_div_comm, I_mul_I]
  ring

/-- The vector vertex between the outgoing and incoming Dirac numerators, as a linear
map of its coefficient pair. The sandwiched matrix encodes the restriction to on-shell
spinors at nonzero target mass. -/
def vectorGpdSandwich : ℂ × ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ :=
  diracMassShellSandwich K.p K.pPrime M (vectorGpdVertex K)

@[simp]
theorem vectorGpdSandwich_apply (c : ℂ × ℂ) :
    vectorGpdSandwich K c = diracMassShellNumerator K.pPrime M * vectorGpdVertex K c *
      diracMassShellNumerator K.p M := by
  rw [vectorGpdSandwich, diracMassShellSandwich_apply]

/-- At the exchanged kinematics the vector vertex is sandwiched between the numerators of the
original momenta, with the roles of `p` and `p'` exchanged. -/
theorem vectorGpdSandwich_swap :
    vectorGpdSandwich K.swap = diracMassShellSandwich K.pPrime K.p M (vectorGpdVertex K.swap) := by
  rw [vectorGpdSandwich, K.p_swap, K.pPrime_swap]

local notation "N" => slash K.normalizedLightConeDirection
local notation "S₁" => diracMassShellNumerator K.pPrime M
local notation "S₂" => diracMassShellNumerator K.p M

/-- The contracted Gordon identity on shell, with `n̂ · P = 1`.
The sandwiched vector vertex becomes `(H+E) /n̂ - E/M` between the same numerators. -/
theorem vectorGpdSandwich_eq_gordon (hm : M ≠ 0) (c : ℂ × ℂ) :
    vectorGpdSandwich K c = (c.1 + c.2) • (S₁ * N * S₂) -
      (c.2 / (M : ℂ)) • (S₁ * S₂) := by
  have hmC := Complex.ofReal_ne_zero.mpr hm
  have hp := diracSlash_mul_diracMassShellNumerator K.minkowskiProduct_p_self
  have hp' := diracMassShellNumerator_mul_diracSlash K.minkowskiProduct_pPrime_self
  have hnp := K.minkowskiProduct_normalizedLightConeDirection_p_eq
  have hnp' := K.minkowskiProduct_normalizedLightConeDirection_pPrime_eq
  have hcomm := diracSlash_anticomm K.p K.normalizedLightConeDirection
  have hcomm' := diracSlash_anticomm K.normalizedLightConeDirection K.pPrime
  rw [minkowskiProduct_symm K.p, hnp] at hcomm
  rw [hnp'] at hcomm'
  have hΔ : slash K.delta = slash K.pPrime - slash K.p := by
    rw [K.delta_def, ← slashLinear_apply, map_sub, slashLinear_apply, slashLinear_apply]
  have hG : S₁ * (slash K.delta * N - N * slash K.delta) * S₂ =
      (4 * (M : ℂ)) • (S₁ * N * S₂) - (4 : ℂ) • (S₁ * S₂) := by
    rw [hΔ]
    have he : (slash K.pPrime - slash K.p) * N - N * (slash K.pPrime - slash K.p) =
        (slash K.pPrime * N + N * slash K.p) + (slash K.pPrime * N + N * slash K.p) -
          (4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      rw [sub_mul, mul_sub, eq_sub_of_add_eq hcomm, eq_sub_of_add_eq hcomm']
      push_cast
      module
    rw [he]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      ← mul_assoc, hp']
    simp only [mul_assoc, hp, mul_smul_comm]
    module
  rw [vectorGpdSandwich_apply, vectorGpdVertex_eq_commutator]
  have hmul : c.2 / (4 * (M : ℂ)) * (4 * (M : ℂ)) = c.2 :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hmC)
  have hmul' : c.2 / (4 * (M : ℂ)) * 4 = c.2 / (M : ℂ) := by
    field_simp
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hG]
  simp only [_root_.smul_sub, smul_smul, hmul, hmul', add_smul, add_sub_assoc]

private theorem trace_vector : trace (S₁ * N * S₂) = 8 * (M : ℂ) := by
  have hnp := K.minkowskiProduct_normalizedLightConeDirection_p_eq
  have hnp' := K.minkowskiProduct_normalizedLightConeDirection_pPrime_eq
  simp only [diracMassShellNumerator_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, trace_add, trace_smul, trace_diracSlash_mul_diracSlash_mul_diracSlash,
    trace_diracSlash_mul_diracSlash, trace_diracSlash, minkowskiProduct_symm K.pPrime, hnp, hnp']
  push_cast
  ring

private theorem trace_scalar : trace (S₁ * S₂) = 8 * (M : ℂ) ^ 2 - 2 * (K.tMom : ℂ) := by
  simp only [diracMassShellNumerator_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, trace_add, trace_smul, trace_diracSlash_mul_diracSlash, trace_diracSlash,
    trace_one, Fintype.card_fin, minkowskiProduct_symm K.pPrime, K.minkowskiProduct_p_pPrime_eq]
  push_cast
  ring

private theorem trace_slash_vector :
    trace (N * (S₁ * N * S₂)) = 8 * (1 - (K.skewness : ℂ) ^ 2) := by
  have hnp := K.minkowskiProduct_normalizedLightConeDirection_p_eq
  have hnp' := K.minkowskiProduct_normalizedLightConeDirection_pPrime_eq
  simp only [diracMassShellNumerator_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, trace_add, trace_smul, ← mul_assoc,
    trace_diracSlash_mul_diracSlash_mul_diracSlash_mul_diracSlash,
    trace_diracSlash_mul_diracSlash_mul_diracSlash, trace_diracSlash_mul_diracSlash,
    K.minkowskiProduct_normalizedLightConeDirection_self, minkowskiProduct_symm K.pPrime,
    hnp, hnp']
  push_cast
  ring

private theorem trace_slash_scalar : trace (N * (S₁ * S₂)) = 8 * (M : ℂ) := by
  have hnp := K.minkowskiProduct_normalizedLightConeDirection_p_eq
  have hnp' := K.minkowskiProduct_normalizedLightConeDirection_pPrime_eq
  simp only [diracMassShellNumerator_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, trace_add, trace_smul, ← mul_assoc,
    trace_diracSlash_mul_diracSlash_mul_diracSlash, trace_diracSlash_mul_diracSlash,
    trace_diracSlash, hnp, hnp']
  push_cast
  ring

/-- The trace of the vector sandwiched matrix is the first linear probe of `H` and `E`. -/
theorem trace_vectorGpdSandwich (hm : M ≠ 0) (c : ℂ × ℂ) :
    trace (vectorGpdSandwich K c) = (c.1 + c.2) * (8 * (M : ℂ)) -
      c.2 / (M : ℂ) * (8 * (M : ℂ) ^ 2 - 2 * (K.tMom : ℂ)) := by
  simp only [vectorGpdSandwich_eq_gordon K hm, trace_sub, trace_smul, trace_vector,
    trace_scalar, smul_eq_mul]

/-- The trace against `/n̂` is the second linear probe of the coefficients. -/
theorem trace_slash_mul_vectorGpdSandwich (hm : M ≠ 0) (c : ℂ × ℂ) :
    trace (N * vectorGpdSandwich K c) = (c.1 + c.2) * (8 * (1 - (K.skewness : ℂ) ^ 2)) -
      c.2 / (M : ℂ) * (8 * (M : ℂ)) := by
  simp only [vectorGpdSandwich_eq_gordon K hm, mul_sub, mul_smul_comm, trace_sub, trace_smul,
    trace_slash_vector, trace_slash_scalar, smul_eq_mul]

/-- Away from the minimum-transfer boundary the two vector structures are independent
on the mass shell. The trace system has nonzero determinant proportional to
`(1 - ξ²)t + 4ξ²M²`. -/
theorem vectorGpdSandwich_injective (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness) :
    Function.Injective (vectorGpdSandwich K) := by
  apply (injective_iff_map_eq_zero (vectorGpdSandwich K)).2
  intro c hc
  have h1 := congrArg Matrix.trace hc
  have h2 := congrArg (fun A => Matrix.trace (N * A)) hc
  rw [trace_vectorGpdSandwich K hm, trace_zero] at h1
  rw [trace_slash_mul_vectorGpdSandwich K hm, mul_zero, trace_zero] at h2
  have hd := (lt_tZero_iff M K.abs_skewness_lt_one K.tMom).mp ht
  have hdC : 4 * (K.skewness : ℂ) ^ 2 * (M : ℂ) ^ 2 +
      (1 - (K.skewness : ℂ) ^ 2) * (K.tMom : ℂ) ≠ 0 := by
    rw [add_comm]
    exact_mod_cast hd.ne
  have he : (4 * (K.skewness : ℂ) ^ 2 * (M : ℂ) ^ 2 +
      (1 - (K.skewness : ℂ) ^ 2) * (K.tMom : ℂ)) * (c.2 / (M : ℂ)) = 0 := by
    linear_combination (1 - (K.skewness : ℂ) ^ 2) / 2 * h1 - (M : ℂ) / 2 * h2
  have hc₂ : c.2 = 0 := by
    exact (div_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hdC)).resolve_right
      (Complex.ofReal_ne_zero.mpr hm)
  have hc₁ : c.1 * (8 * (M : ℂ)) = 0 := by
    simpa only [hc₂, add_zero, zero_div, zero_mul, sub_zero] using h1
  exact Prod.ext ((mul_eq_zero.mp hc₁).resolve_right
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hm))) hc₂

/-- At transfer strictly below `t₀(ξ)` the coefficients are unique when the two decompositions
agree for every pair of incoming and outgoing on-shell spinors. -/
theorem vectorGpdVertex_coeff_eq (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness)
    {c c' : ℂ × ℂ}
    (h : ∀ (v u : Fin 4 → ℂ), slash K.pPrime *ᵥ v = (M : ℂ) • v →
      slash K.p *ᵥ u = (M : ℂ) • u →
      diracBilinear v (vectorGpdVertex K c) u = diracBilinear v (vectorGpdVertex K c') u) :
    c = c' := by
  exact diracMassShellSandwich_coeff_eq K.minkowskiProduct_p_self K.minkowskiProduct_pPrime_self
    (vectorGpdSandwich_injective K hm ht) h

/-- Coefficients and sandwiched matrices in the vector decomposition are in linear
bijection at nonzero mass and strict transfer. The inverse extracts `(H,E)` for any
correlator represented in the span of the two vector structures. -/
def vectorGpdDecomposition (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness) :
    (ℂ × ℂ) ≃ₗ[ℂ] LinearMap.range (vectorGpdSandwich K) :=
  LinearEquiv.ofInjective _ (vectorGpdSandwich_injective K hm ht)

/-- The decomposition equivalence synthesizes the sandwiched vector matrix. -/
@[simp]
theorem coe_vectorGpdDecomposition_apply (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness)
    (c : ℂ × ℂ) : (vectorGpdDecomposition K hm ht c : Matrix (Fin 4) (Fin 4) ℂ) =
    vectorGpdSandwich K c := by
  rw [vectorGpdDecomposition, LinearEquiv.ofInjective_apply]

/-- At a forward transition the Pauli term vanishes, regardless of its coefficient. -/
theorem vectorGpdVertex_of_delta_eq_zero (hΔ : K.delta = 0) (c : ℂ × ℂ) :
    vectorGpdVertex K c = c.1 • slash K.normalizedLightConeDirection := by
  simp [vectorGpdVertex_apply, hΔ]

/-- Forward matrix elements cannot distinguish all pairs `(H,E)`, even on the full
mass-shell spinor spaces. -/
theorem vectorGpdSandwich_not_injective_of_delta_eq_zero (hΔ : K.delta = 0) :
    ¬ Function.Injective (vectorGpdSandwich K) := by
  intro h
  have he : vectorGpdSandwich K (0, 0) = vectorGpdSandwich K (0, 1) := by
    simp only [vectorGpdSandwich_apply, vectorGpdVertex_of_delta_eq_zero K hΔ]
  exact zero_ne_one (congrArg Prod.snd (h he))

/-- At the minimum-transfer boundary the pair `(ξ², 1 - ξ²)` gives a vanishing
sandwiched matrix. Thus the two vector structures are dependent there. -/
theorem vectorGpdSandwich_eq_zero_of_tMom_eq_tZero (hm : M ≠ 0) (ht : K.tMom = tZero M K.skewness) :
    vectorGpdSandwich K ((K.skewness : ℂ) ^ 2, 1 - (K.skewness : ℂ) ^ 2) = 0 := by
  have hw := K.deltaOrthN_eq_smul_normalizedLightConeDirection_of_tMom_eq_tZero ht
  by_cases hξ : K.skewness = 0
  · have hΔ : K.delta = 0 := by
      simpa only [K.deltaOrthN_def, hξ, mul_zero, zero_mul, zero_smul, add_zero] using hw
    simp only [vectorGpdSandwich_apply, vectorGpdVertex_of_delta_eq_zero K hΔ, hξ,
      Complex.ofReal_zero, zero_pow two_ne_zero, zero_smul, mul_zero, zero_mul]
  -- At nonzero skewness, the collinearity of the orthogonalized transfer relates the
  -- scalar and vector matrices after applying the two mass-shell equations.
  have hs := K.smul_diracMassShellNumerator_mul_eq_skewness_smul_of_tMom_eq_tZero hm ht
    (diracSlash_mul_diracMassShellNumerator K.minkowskiProduct_p_self)
  have hmC := Complex.ofReal_ne_zero.mpr hm
  have hrel : ((1 - (K.skewness : ℂ) ^ 2) / (M : ℂ)) • (S₁ * S₂) = S₁ * N * S₂ := by
    apply smul_right_injective _ (Complex.ofReal_ne_zero.mpr hξ)
    simp only [smul_smul]
    convert hs using 2
    field_simp
    ring
  rw [vectorGpdSandwich_eq_gordon K hm]
  simp only [hrel, add_sub_cancel, one_smul, sub_self]

/-- At zero transfer and nonzero mass, equality of sandwiched vector matrices is equivalent to
equality of the first coefficient: the forward matrix elements fix `H` but not `E`. -/
theorem vectorGpdSandwich_eq_iff_of_tMom_eq_zero (hm : M ≠ 0) (ht : K.tMom = 0) (c c' : ℂ × ℂ) :
    vectorGpdSandwich K c = vectorGpdSandwich K c' ↔ c.1 = c'.1 := by
  have hmC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  constructor
  · intro h
    have he := congrArg trace h
    have htr (x : ℂ × ℂ) : trace (vectorGpdSandwich K x) = x.1 * (8 * (M : ℂ)) := by
      rw [trace_vectorGpdSandwich K hm, ht, Complex.ofReal_zero]
      field_simp
      ring
    rw [htr, htr] at he
    exact mul_right_cancel₀ (mul_ne_zero (by norm_num) hmC) he
  · intro h
    have hξ : K.skewness = 0 := by
      by_contra hξ
      exact (K.tMom_neg hm hξ).ne ht
    have h0 : vectorGpdSandwich K ((0 : ℂ), (1 : ℂ)) = 0 := by
      simpa only [hξ, Complex.ofReal_zero, sq, mul_zero, sub_zero] using
        vectorGpdSandwich_eq_zero_of_tMom_eq_tZero K hm (by rw [ht, hξ, tZero_zero_right])
    have hc : c = c' + (c.2 - c'.2) • ((0 : ℂ), (1 : ℂ)) := Prod.ext (by simp [h]) (by simp)
    rw [hc, map_add, map_smul, h0, _root_.smul_zero, add_zero]

/-- The nonzero boundary coefficient pair gives zero for every pair of physical spinors. -/
theorem diracBilinear_vectorGpdVertex_eq_zero_of_tMom_eq_tZero
    (hm : M ≠ 0) (ht : K.tMom = tZero M K.skewness) {v u : Fin 4 → ℂ}
    (hv : slash K.pPrime *ᵥ v = (M : ℂ) • v) (hu : slash K.p *ᵥ u = (M : ℂ) • u) :
    diracBilinear v (vectorGpdVertex K ((K.skewness : ℂ) ^ 2, 1 - (K.skewness : ℂ) ^ 2)) u = 0 := by
  have h := vectorGpdSandwich_eq_zero_of_tMom_eq_tZero K hm ht
  rw [vectorGpdSandwich_apply] at h
  exact diracBilinear_eq_zero_of_diracMassShellNumerator_mul_eq_zero
    K.minkowskiProduct_p_self K.minkowskiProduct_pPrime_self hm h hv hu

/-- The two vector coefficients are independently recoverable precisely at transfer
strictly below the minimum-transfer boundary. -/
theorem vectorGpdSandwich_injective_iff (hm : M ≠ 0) :
    Function.Injective (vectorGpdSandwich K) ↔ K.tMom < tZero M K.skewness := by
  refine ⟨?_, vectorGpdSandwich_injective K hm⟩
  intro hi
  rcases K.tMom_le_tZero.lt_or_eq with ht | ht
  · exact ht
  · have hc := hi ((vectorGpdSandwich_eq_zero_of_tMom_eq_tZero K hm ht).trans (map_zero _).symm)
    have he := congrArg (fun c : ℂ × ℂ => c.1 + c.2) hc
    simp at he

/-! ### Hermiticity -/

/-- The Dirac bar of the vector vertex is the vertex at the exchanged kinematics with conjugated
coefficients. Both structures are self-adjoint in the Dirac sense, the `i` of the Pauli
structure is conjugated, and exchanging the hadrons reverses `Δ`. -/
theorem diracBar_vectorGpdVertex (c : ℂ × ℂ) :
    diracBar (vectorGpdVertex K c) = vectorGpdVertex K.swap (star c) := by
  have hΔ : slash K.swap.delta = -slash K.delta := by
    rw [K.delta_swap, ← slashLinear_apply, map_neg, slashLinear_apply]
  rw [vectorGpdVertex_eq_commutator, vectorGpdVertex_eq_commutator, hΔ,
    K.normalizedLightConeDirection_swap]
  simp only [diracBar_add, diracBar_smul, diracBar_sub, diracBar_mul, diracBar_diracSlash,
    Prod.fst_star, Prod.snd_star, star_div₀, star_mul', Complex.star_def, Complex.conj_ofReal,
    map_ofNat, neg_mul, mul_neg]
  module

/-- Hermiticity fixes the vector coefficients at the exchanged kinematics. Suppose the
on-shell matrix elements with coefficients `c'` at the exchanged kinematics are the complex
conjugates of those with coefficients `c`. Then `c' = c*` strictly below the minimum-transfer
boundary. Since exchanging the hadrons reverses the skewness and keeps `t`, this is the
vertex-level form of `(H, E)(x, -ξ, t) = (H, E)(x, ξ, t)*` for matrix elements admitting the
decomposition. -/
theorem vectorGpdVertex_swap_coeff_eq_star (hm : M ≠ 0) (ht : K.tMom < tZero M K.skewness)
    {c c' : ℂ × ℂ}
    (h : ∀ (v u : Fin 4 → ℂ), slash K.pPrime *ᵥ v = (M : ℂ) • v →
      slash K.p *ᵥ u = (M : ℂ) • u →
      diracBilinear u (vectorGpdVertex K.swap c') v =
        star (diracBilinear v (vectorGpdVertex K c) u)) :
    c' = star c := by
  have hi := vectorGpdSandwich_injective K.swap hm (by simpa using ht)
  rw [vectorGpdSandwich_swap] at hi
  exact diracMassShellSandwich_coeff_eq_star K.minkowskiProduct_p_self
    K.minkowskiProduct_pPrime_self (diracBar_vectorGpdVertex K) hi h

/-- At zero transfer, hermiticity fixes the vector coefficient `H` at nonzero mass: the
coefficient at the exchanged kinematics is the complex conjugate. The Pauli coefficient does
not enter the forward matrix elements. -/
theorem vectorGpdVertex_swap_fst_eq_star_of_tMom_eq_zero (hm : M ≠ 0) (ht : K.tMom = 0)
    {c c' : ℂ × ℂ}
    (h : ∀ (v u : Fin 4 → ℂ), slash K.pPrime *ᵥ v = (M : ℂ) • v →
      slash K.p *ᵥ u = (M : ℂ) • u →
      diracBilinear u (vectorGpdVertex K.swap c') v =
        star (diracBilinear v (vectorGpdVertex K c) u)) :
    c'.1 = star c.1 := by
  have hs := diracMassShellSandwich_eq_apply_star K.minkowskiProduct_p_self
    K.minkowskiProduct_pPrime_self (diracBar_vectorGpdVertex K) h
  rw [← vectorGpdSandwich_swap] at hs
  simpa using (vectorGpdSandwich_eq_iff_of_tMom_eq_zero K.swap hm (by simpa using ht) c'
    (star c)).1 hs

end EpsilonEridani.Particles.Parton.GPD
