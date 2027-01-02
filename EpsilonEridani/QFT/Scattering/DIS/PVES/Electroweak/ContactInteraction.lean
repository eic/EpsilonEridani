/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak.LowEnergyCouplings
public import EpsilonEridani.Relativity.CliffordAlgebraExtensions
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# The four-fermion contact interaction from `Z` exchange

A lepton `ℓ` and a fermion `f` exchange a `Z` boson. Each couples to it through the vertex
`γ^μ (g_V - g_A γ⁵)` (`FermionNeutralCurrentCouplings.zVertexMatrix` is the matrix after the
`γ^μ`), with strength `g_Z / 2` where `g_Z² = g² + g'²`. At spacelike momentum transfer
`q² = -Q²` the `Z` propagator `1 / (q² - M_Z²)` has magnitude `1 / (Q² + M_Z²)`, so the exchange
couples the two neutral currents through the kernel

`(g² + g'²) / (4 (Q² + M_Z²)) · Σ_μ (ψ̄ γ^μ (g_V^ℓ - g_A^ℓ γ⁵) χ)(ψ̄' γ_μ (g_V^f - g_A^f γ⁵) χ')`

(`zExchange`). Only the `g_{μν}` part of the propagator is kept; its longitudinal part
`q_μ q_ν / M_Z²` is not part of this kernel. The overall sign and phase relating the kernel to an
amplitude or to an effective Lagrangian are conventions and are not fixed here.

As `Q² / M_Z² → 0` the kernel contracts to the four-fermion contact interaction
`√2 G_F J_ℓ · J_f` (`contactInteraction`), with the tree-level Fermi constant
`G_F / √2 = g² / (8 M_W²)` (`fermiConstant`). The two agree at `Q² = 0` because the tree-level
relations `sin²θ_W (g² + g'²) = g'²` and `M_W² = M_Z² cos²θ_W` of `Electroweak.Parameters` give
`g_Z² / (4 M_Z²) = √2 G_F` (`zExchangeFactor_zero`). Away from `Q² = 0` the exchange is the contact
interaction times `1 / (1 + Q² / M_Z²)` exactly (`zExchange_eq_div`), and truncating the geometric
series of that factor after `n` terms leaves an error at most `(Q² / M_Z²)ⁿ` times the contact
interaction (`norm_zExchange_sub_geom_sum_mul_contactInteraction_le`). In particular the contact
interaction approximates `Z` exchange with relative error at most `Q² / M_Z²`
(`norm_zExchange_sub_contactInteraction_le`).

In the basis of the current-current products `V·V`, `V·A`, `A·V`, `A·A`, with
`V = ψ̄ γ^μ χ` and `A = ψ̄ γ^μ γ⁵ χ`, the contact interaction is
`(G_F / √2) [2 g_V^ℓ g_V^f V·V - C₂ V·A - C₁ A·V + 2 g_A^ℓ g_A^f A·A]`
(`contactInteraction_eq`). Its parity-violating products `A·V` and `V·A` therefore carry exactly
the couplings `C₁ = 2 g_A^ℓ g_V^f` and `C₂ = 2 g_V^ℓ g_A^f` of `Electroweak.LowEnergyCouplings`,
with a minus sign in the vertex convention `γ^μ (g_V - g_A γ⁵)` used here.

## Main definitions

* `FermionNeutralCurrentCouplings.zVertexMatrix`: the matrix `g_V - g_A γ⁵` of the `Z` vertex.
* `fermiConstant`: the tree-level Fermi constant `G_F = √2 g² / (8 M_W²)`.
* `zExchangeFactor`: the coupling-and-propagator factor `(g² + g'²) / (4 (Q² + M_Z²))`.
* `zExchange`: the `Z`-exchange current-current kernel at momentum transfer `Q²`.
* `contactInteraction`: the four-fermion contact interaction `√2 G_F J_ℓ · J_f`.

## Main results

* `FermionNeutralCurrentCouplings.zVertexMatrix_mul_leftChiralProjector`,
  `FermionNeutralCurrentCouplings.zVertexMatrix_mul_rightChiralProjector`: on left- and
  right-handed spinors the vertex matrix acts as `2 g_L` and `2 g_R`.
* `FermionNeutralCurrentCouplings.currentContraction_zVertexMatrix`: the contraction of two `Z`
  currents in the basis `V·V`, `V·A`, `A·V`, `A·A`.
* `zExchangeFactor_zero`, `zExchange_zero`: at `Q² = 0` the exchange is the contact interaction.
* `zExchange_eq_div`: the exchange is the contact interaction divided by `1 + Q² / M_Z²`.
* `norm_zExchange_sub_geom_sum_mul_contactInteraction_le`,
  `norm_zExchange_sub_contactInteraction_le`: the error of the order-`n` expansion in
  `Q² / M_Z²` is bounded by `(Q² / M_Z²)ⁿ` times the contact interaction.
* `contactInteraction_eq`: the contact interaction with the couplings `C₁` and `C₂` as its
  parity-violating coefficients.

## References

* Particle Data Group, *Electroweak model and constraints on new physics*, for the low-energy
  neutral-current interaction and the normalisation of `C_{1q}`, `C_{2q}`.
* J. Erler and S. Su, *The weak neutral current*, Prog. Part. Nucl. Phys. 71 (2013) 119.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak

open Finset spaceTime

namespace FermionNeutralCurrentCouplings

variable (c : FermionNeutralCurrentCouplings)

/-- The matrix `g_V - g_A γ⁵` of the `Z` vertex `γ^μ (g_V - g_A γ⁵)` of a fermion with
neutral-current couplings `c`: the factor after `γ^μ`. -/
def zVertexMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  (c.gV : ℂ) • 1 - (c.gA : ℂ) • γ5

/-- The `Z` vertex matrix unfolded. -/
theorem zVertexMatrix_def : c.zVertexMatrix = (c.gV : ℂ) • 1 - (c.gA : ℂ) • γ5 :=
  (rfl)

/-- On left-handed spinors the `Z` vertex matrix acts as the left-handed coupling `2 g_L`. -/
theorem zVertexMatrix_mul_leftChiralProjector :
    c.zVertexMatrix * leftChiralProjector = (2 * c.gL : ℂ) • leftChiralProjector := by
  rw [zVertexMatrix_def, leftChiralProjector_eq, gL_def]
  simp only [Matrix.sub_mul, smul_mul_assoc, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_sub,
    Matrix.mul_one, γ5_mul_self]
  push_cast
  module

/-- On right-handed spinors the `Z` vertex matrix acts as the right-handed coupling `2 g_R`. -/
theorem zVertexMatrix_mul_rightChiralProjector :
    c.zVertexMatrix * rightChiralProjector = (2 * c.gR : ℂ) • rightChiralProjector := by
  rw [zVertexMatrix_def, rightChiralProjector_eq, gR_def]
  simp only [Matrix.sub_mul, smul_mul_assoc, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_add,
    Matrix.mul_one, γ5_mul_self]
  push_cast
  module

/-- **The contraction of two `Z` currents** in the basis of current-current products: with
`V = ψ̄ γ^μ χ` and `A = ψ̄ γ^μ γ⁵ χ`, the product of the currents
`ψ̄ γ^μ (g_V^ℓ - g_A^ℓ γ⁵) χ` and `ψ̄' γ_μ (g_V^f - g_A^f γ⁵) χ'` is
`g_V^ℓ g_V^f V·V - g_V^ℓ g_A^f V·A - g_A^ℓ g_V^f A·V + g_A^ℓ g_A^f A·A`. -/
theorem currentContraction_zVertexMatrix (ℓ f : FermionNeutralCurrentCouplings)
    (ψ χ ψ' χ' : Fin 4 → ℂ) :
    currentContraction ψ ℓ.zVertexMatrix χ ψ' f.zVertexMatrix χ' =
      (ℓ.gV * f.gV : ℂ) * currentContraction ψ 1 χ ψ' 1 χ'
        - (ℓ.gV * f.gA : ℂ) * currentContraction ψ 1 χ ψ' γ5 χ'
        - (ℓ.gA * f.gV : ℂ) * currentContraction ψ γ5 χ ψ' 1 χ'
        + (ℓ.gA * f.gA : ℂ) * currentContraction ψ γ5 χ ψ' γ5 χ' := by
  simp only [zVertexMatrix_def, currentContraction_sub_vertex_left,
    currentContraction_sub_vertex_right, currentContraction_smul_vertex_left,
    currentContraction_smul_vertex_right]
  ring

end FermionNeutralCurrentCouplings

/-! ### The Fermi constant and the `Z`-exchange factor -/

/-- The Fermi constant of a tree-level parameter set, `G_F = √2 g² / (8 M_W²)`: the tree-level
value fixed by muon decay, `G_F / √2 = g² / (8 M_W²)`. -/
def fermiConstant (P : Parameters) : ℝ :=
  √2 * P.gSU2 ^ 2 / (8 * P.mW ^ 2)

/-- The Fermi constant unfolded. -/
theorem fermiConstant_def (P : Parameters) : fermiConstant P = √2 * P.gSU2 ^ 2 / (8 * P.mW ^ 2) :=
  (rfl)

/-- The coupling-and-propagator factor `(g² + g'²) / (4 (Q² + M_Z²))` of `Z` exchange at spacelike
momentum transfer `q² = -Q²`: the squared vertex strength `(g_Z / 2)²`, with `g_Z² = g² + g'²`,
times the magnitude `1 / (Q² + M_Z²)` of the `Z` propagator. -/
def zExchangeFactor (P : Parameters) (Q2 : ℝ) : ℝ :=
  (P.gSU2 ^ 2 + P.gU1 ^ 2) / (4 * (Q2 + P.mZ ^ 2))

/-- The `Z`-exchange factor unfolded. -/
theorem zExchangeFactor_def (P : Parameters) (Q2 : ℝ) :
    zExchangeFactor P Q2 = (P.gSU2 ^ 2 + P.gU1 ^ 2) / (4 * (Q2 + P.mZ ^ 2)) :=
  (rfl)

/-- **The Fermi constant from `Z` exchange at zero momentum transfer.** Under the tree-level
relations `sin²θ_W (g² + g'²) = g'²` and `M_W² = M_Z² cos²θ_W`, the `Z`-exchange factor at
`Q² = 0` is `g_Z² / (4 M_Z²) = √2 G_F`, the same as the `W`-exchange value `g² / (4 M_W²)`. -/
theorem zExchangeFactor_zero {P : Parameters} (hmix : weakMixingConsistency P)
    (hmass : weakMassRatioConsistency P) (hW : P.mW ≠ 0) :
    zExchangeFactor P 0 = √2 * fermiConstant P := by
  have hZ := mZ_ne_zero_of_weakMassRatioConsistency hmass hW
  have hmix' : P.sin2ThetaW * (P.gSU2 ^ 2 + P.gU1 ^ 2) = P.gU1 ^ 2 := hmix
  have hmass' : P.mW ^ 2 = P.mZ ^ 2 * (1 - P.sin2ThetaW) := hmass
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [zExchangeFactor_def, fermiConstant_def, ← mul_div_assoc, ← mul_assoc, h2, zero_add,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (8 * (P.gSU2 ^ 2 + P.gU1 ^ 2)) * hmass' - 8 * P.mZ ^ 2 * hmix'

/-- The `Z`-exchange factor at momentum transfer `Q²` is its value at `Q² = 0` divided by
`1 + Q² / M_Z²`. -/
theorem zExchangeFactor_eq_div {P : Parameters} {Q2 : ℝ} (hZ : P.mZ ≠ 0)
    (hQ : Q2 + P.mZ ^ 2 ≠ 0) :
    zExchangeFactor P Q2 = zExchangeFactor P 0 / (1 + Q2 / P.mZ ^ 2) := by
  have hQ' : P.mZ ^ 2 + Q2 ≠ 0 := by rwa [add_comm]
  rw [zExchangeFactor_def, zExchangeFactor_def, zero_add]
  field_simp
  ring

/-- **The geometric expansion of the `Z`-exchange factor in `Q² / M_Z²`.** Truncating the series
`1 / (1 + r) = Σ_k (-r)^k`, with `r = Q² / M_Z²`, after `n` terms leaves the remainder
`(-r)ⁿ / (1 + r)` times the value at `Q² = 0`. -/
theorem zExchangeFactor_sub_geom_sum_mul {P : Parameters} {Q2 : ℝ} (hZ : P.mZ ≠ 0)
    (hQ : Q2 + P.mZ ^ 2 ≠ 0) (n : ℕ) :
    zExchangeFactor P Q2 - (∑ k ∈ range n, (-(Q2 / P.mZ ^ 2)) ^ k) * zExchangeFactor P 0 =
      (-(Q2 / P.mZ ^ 2)) ^ n * zExchangeFactor P 0 / (1 + Q2 / P.mZ ^ 2) := by
  have hr : 1 + Q2 / P.mZ ^ 2 ≠ 0 := by
    rw [one_add_div (by positivity)]
    exact div_ne_zero (by rwa [add_comm]) (by positivity)
  have hgeom := geom_sum_mul_neg (-(Q2 / P.mZ ^ 2)) n
  rw [zExchangeFactor_eq_div hZ hQ, eq_div_iff hr, sub_mul, div_mul_cancel₀ _ hr]
  linear_combination -zExchangeFactor P 0 * hgeom

/-- **The error of the order-`n` expansion of the `Z`-exchange factor.** For `Q² ≥ 0`, the
truncation of the geometric series in `r = Q² / M_Z²` after `n` terms is off by at most `rⁿ` times
the value at `Q² = 0`. -/
theorem abs_zExchangeFactor_sub_geom_sum_mul_le {P : Parameters} {Q2 : ℝ} (hZ : P.mZ ≠ 0)
    (hQ : 0 ≤ Q2) (n : ℕ) :
    |zExchangeFactor P Q2 - (∑ k ∈ range n, (-(Q2 / P.mZ ^ 2)) ^ k) * zExchangeFactor P 0| ≤
      (Q2 / P.mZ ^ 2) ^ n * |zExchangeFactor P 0| := by
  have hr : 0 ≤ Q2 / P.mZ ^ 2 := by positivity
  rw [zExchangeFactor_sub_geom_sum_mul hZ (by positivity) n, abs_div, abs_mul, abs_pow, abs_neg,
    abs_of_nonneg hr, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + Q2 / P.mZ ^ 2)]
  exact div_le_self (by positivity) (le_add_of_nonneg_right hr)

/-! ### The `Z`-exchange kernel and the contact interaction -/

section Kernel

variable (P : Parameters) (Q2 : ℝ) (ℓ f : FermionNeutralCurrentCouplings) (ψ χ ψ' χ' : Fin 4 → ℂ)

/-- The `Z`-exchange kernel between a lepton current `ψ̄ γ^μ (g_V^ℓ - g_A^ℓ γ⁵) χ` and a fermion
current `ψ̄' γ_μ (g_V^f - g_A^f γ⁵) χ'` at spacelike momentum transfer `q² = -Q²`: their contraction
times the coupling-and-propagator factor `(g² + g'²) / (4 (Q² + M_Z²))`. Only the `g_{μν}` part of
the propagator enters. -/
def zExchange : ℂ :=
  zExchangeFactor P Q2 * currentContraction ψ ℓ.zVertexMatrix χ ψ' f.zVertexMatrix χ'

/-- The `Z`-exchange kernel unfolded. -/
theorem zExchange_def :
    zExchange P Q2 ℓ f ψ χ ψ' χ' =
      zExchangeFactor P Q2 * currentContraction ψ ℓ.zVertexMatrix χ ψ' f.zVertexMatrix χ' :=
  (rfl)

/-- The four-fermion contact interaction `√2 G_F J_ℓ · J_f` between a lepton current
`J_ℓ = ψ̄ γ^μ (g_V^ℓ - g_A^ℓ γ⁵) χ` and a fermion current `J_f = ψ̄' γ_μ (g_V^f - g_A^f γ⁵) χ'`,
into which `Z` exchange contracts at momentum transfer small compared with the `Z` mass. -/
def contactInteraction : ℂ :=
  (√2 * fermiConstant P : ℝ) * currentContraction ψ ℓ.zVertexMatrix χ ψ' f.zVertexMatrix χ'

/-- The contact interaction unfolded. -/
theorem contactInteraction_def :
    contactInteraction P ℓ f ψ χ ψ' χ' =
      (√2 * fermiConstant P : ℝ) * currentContraction ψ ℓ.zVertexMatrix χ ψ' f.zVertexMatrix χ' :=
  (rfl)

/-- **The contact interaction in the basis of current-current products.** With `V = ψ̄ γ^μ χ` and
`A = ψ̄ γ^μ γ⁵ χ`, the contact interaction is
`(G_F / √2) [2 g_V^ℓ g_V^f V·V - C₂ V·A - C₁ A·V + 2 g_A^ℓ g_A^f A·A]`: its parity-violating
products `A·V` and `V·A` carry the couplings `C₁ = 2 g_A^ℓ g_V^f` and `C₂ = 2 g_V^ℓ g_A^f`. -/
theorem contactInteraction_eq :
    contactInteraction P ℓ f ψ χ ψ' χ' =
      (fermiConstant P / √2 : ℝ) *
        ((2 * ℓ.gV * f.gV : ℝ) * currentContraction ψ 1 χ ψ' 1 χ'
          - (ℓ.c2 f : ℝ) * currentContraction ψ 1 χ ψ' γ5 χ'
          - (ℓ.c1 f : ℝ) * currentContraction ψ γ5 χ ψ' 1 χ'
          + (2 * ℓ.gA * f.gA : ℝ) * currentContraction ψ γ5 χ ψ' γ5 χ') := by
  have h : √2 * fermiConstant P = fermiConstant P / √2 * 2 := by
    field_simp
    rw [Real.sq_sqrt zero_le_two]
    ring
  rw [contactInteraction_def, h, FermionNeutralCurrentCouplings.currentContraction_zVertexMatrix,
    FermionNeutralCurrentCouplings.c1_def, FermionNeutralCurrentCouplings.c2_def]
  push_cast
  ring

variable {P}

/-- **`Z` exchange at zero momentum transfer is the contact interaction**, under the tree-level
relations `sin²θ_W (g² + g'²) = g'²` and `M_W² = M_Z² cos²θ_W`. -/
theorem zExchange_zero (hmix : weakMixingConsistency P) (hmass : weakMassRatioConsistency P)
    (hW : P.mW ≠ 0) :
    zExchange P 0 ℓ f ψ χ ψ' χ' = contactInteraction P ℓ f ψ χ ψ' χ' := by
  rw [zExchange_def, contactInteraction_def, zExchangeFactor_zero hmix hmass hW]

variable {Q2}

/-- **`Z` exchange as the contact interaction times the propagator fall-off.** Under the
tree-level relations, `Z` exchange at momentum transfer `Q²` is the contact interaction divided by
`1 + Q² / M_Z²`. -/
theorem zExchange_eq_div (hmix : weakMixingConsistency P) (hmass : weakMassRatioConsistency P)
    (hW : P.mW ≠ 0) (hQ : Q2 + P.mZ ^ 2 ≠ 0) :
    zExchange P Q2 ℓ f ψ χ ψ' χ' =
      contactInteraction P ℓ f ψ χ ψ' χ' / (1 + Q2 / P.mZ ^ 2 : ℝ) := by
  rw [← zExchange_zero ℓ f ψ χ ψ' χ' hmix hmass hW, zExchange_def, zExchange_def,
    zExchangeFactor_eq_div (mZ_ne_zero_of_weakMassRatioConsistency hmass hW) hQ]
  push_cast
  ring

/-- **The error term of the contact interaction to order `n` in `Q² / M_Z²`.** For `Q² ≥ 0` and
`r = Q² / M_Z²`, `Z` exchange differs from the contact interaction times the truncated geometric
series `Σ_{k < n} (-r)^k` by at most `rⁿ` times the contact interaction. -/
theorem norm_zExchange_sub_geom_sum_mul_contactInteraction_le
    (hmix : weakMixingConsistency P) (hmass : weakMassRatioConsistency P) (hW : P.mW ≠ 0)
    (hQ : 0 ≤ Q2) (n : ℕ) :
    ‖zExchange P Q2 ℓ f ψ χ ψ' χ'
        - (∑ k ∈ range n, (-(Q2 / P.mZ ^ 2)) ^ k : ℝ) * contactInteraction P ℓ f ψ χ ψ' χ'‖ ≤
      (Q2 / P.mZ ^ 2) ^ n * ‖contactInteraction P ℓ f ψ χ ψ' χ'‖ := by
  rw [← zExchange_zero ℓ f ψ χ ψ' χ' hmix hmass hW, zExchange_def, zExchange_def, ← mul_assoc,
    ← sub_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (abs_zExchangeFactor_sub_geom_sum_mul_le
      (mZ_ne_zero_of_weakMassRatioConsistency hmass hW) hQ n) (norm_nonneg _)

/-- **The contact interaction approximates `Z` exchange to first order in `Q² / M_Z²`.** For
`Q² ≥ 0`, the two differ by at most `Q² / M_Z²` times the contact interaction. -/
theorem norm_zExchange_sub_contactInteraction_le
    (hmix : weakMixingConsistency P) (hmass : weakMassRatioConsistency P) (hW : P.mW ≠ 0)
    (hQ : 0 ≤ Q2) :
    ‖zExchange P Q2 ℓ f ψ χ ψ' χ' - contactInteraction P ℓ f ψ χ ψ' χ'‖ ≤
      Q2 / P.mZ ^ 2 * ‖contactInteraction P ℓ f ψ χ ψ' χ'‖ := by
  simpa using norm_zExchange_sub_geom_sum_mul_contactInteraction_le ℓ f ψ χ ψ' χ' hmix hmass hW
    hQ 1

end Kernel

end EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak
