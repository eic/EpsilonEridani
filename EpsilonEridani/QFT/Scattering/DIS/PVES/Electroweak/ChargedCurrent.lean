/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak.Parameters
public import EpsilonEridani.Relativity.CliffordAlgebraExtensions
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus

/-!
# The charged weak current and its rephasing invariance

The `W` boson couples the up-type quarks `u_i` to the down-type quarks `d_j` through the charged
weak current. In the conventions of the Particle Data Group the charged-current interaction is

`L_CC = -(g / √2) (W⁺_μ J^μ + W⁻_μ J^μ†)`, with `J^μ = Σᵢⱼ ū_i γ^μ P_L V_ij d_j`,

where `P_L = (1 - γ⁵) / 2` is the left chiral projector and `V` is the quark mixing matrix. This
file defines the current `J^μ` (`chargedCurrent`) for spinors in the Dirac representation of
`spaceTime.γ`, with up- and down-type flavours indexed by arbitrary finite types, so that `V` may be
rectangular. The spinors are `c`-numbers, as in a tree-level amplitude `ū(p') γ^μ P_L u(p)`.

The current is the instance `Γ = γ^μ P_L` of the flavour-summed bilinear `Σᵢⱼ ū_i Γ V_ij d_j`
(`flavorBilinear`). Its behaviour under rephasing and Hermitian conjugation does not depend on
the vertex `Γ`, and is proved for `flavorBilinear`, as is its chirality for vertices ending in
`P_L` or starting with `P_R`.

## Main definitions

* `flavorBilinear V u d Γ`: the flavour-summed Dirac bilinear `Σᵢⱼ ū_i Γ V_ij d_j`.
* `chargedCurrent V u d μ`: the charged weak current `J^μ = Σᵢⱼ ū_i γ^μ P_L V_ij d_j`.

## Main results

* Rephasing. Multiplying the quark spinors by scalars changes the flavour-summed bilinear exactly
  as multiplying `V` by diagonal matrices on both sides does (`flavorBilinear_smul_up_smul_down`,
  `chargedCurrent_smul_up_smul_down`). So a rephasing of the quark spinors combined with the
  compensating change `V ↦ diag(a) V diag(b)⁻¹` of the mixing matrix leaves it invariant
  (`flavorBilinear_rephase`, `chargedCurrent_rephase`). For a unitary `V` the compensating matrix
  is the action of TauCeti's diagonal torus `TauCeti.unitaryTorusHom` on `U(n)`, so it is again
  unitary
  (`flavorBilinear_unitaryTorusHom_mul_mul_inv`, `chargedCurrent_unitaryTorusHom_mul_mul_inv`).
* Linearity. The flavour-summed bilinear and the current are linear in `V`
  (`flavorBilinear_add_mixing`, `flavorBilinear_smul_mixing`, ...), linear in the down-type and
  conjugate-linear in the up-type spinors (`flavorBilinear_add_down`, `flavorBilinear_smul_up`,
  ...), and a single entry `V_ij` couples only `u_i` to `d_j` (`flavorBilinear_single`,
  `chargedCurrent_single`).
* Chirality. A vertex `Γ P_L` sees only the left-handed parts of the down-type spinors, and a
  vertex `P_R Γ` only those of the up-type spinors
  (`flavorBilinear_mul_leftChiralProjector_leftChiralProjector_mulVec_down`,
  `flavorBilinear_leftChiralProjector_mulVec_up_rightChiralProjector_mul` and their `_eq_zero`
  companions). Since `γ^μ P_L = P_R γ^μ`, only left-handed components contribute to the current:
  projecting the up- or down-type spinors onto their left-handed parts leaves it unchanged
  (`chargedCurrent_leftChiralProjector_mulVec_up`,
  `chargedCurrent_leftChiralProjector_mulVec_down`), and right-handed spinors give zero
  (`chargedCurrent_rightChiralProjector_mulVec_up_eq_zero`,
  `chargedCurrent_rightChiralProjector_mulVec_down_eq_zero`).
* Hermitian conjugation. The complex conjugate of the flavour-summed bilinear exchanges the spinors,
  replaces `V` by `Vᴴ` and `Γ` by its Dirac bar (`star_flavorBilinear`). So the complex
  conjugate of the current, to which the `W⁻` couples, is the current of the down-type into the
  up-type spinors with mixing matrix `Vᴴ` (`star_chargedCurrent`), because the vertex `γ^μ P_L` is
  its own Dirac bar (`spaceTime.diracBar_γ_mul_leftChiralProjector`).
* The lepton vertex. The charged-current vertex of an incoming lepton is the coupling pair
  `(1, 1)` (`leptonChargedCurrentCouplings`), with vertex `1 - γ⁵ = 2 P_L`
  (`leptonChargedCurrentCouplings_va_eq_two_smul_leftChiralProjector`), and that of an incoming
  antilepton is its charge conjugate `(-1, 1)` (`antileptonChargedCurrentCouplings`), with vertex
  `-1 - γ⁵ = -2 P_R`. Both are instances of the chiral decomposition `g_V - g_A γ⁵ =
  2 g_L P_L + 2 g_R P_R` of an arbitrary vector/axial vertex
  (`va_eq_smul_leftChiralProjector_add_smul_rightChiralProjector`).

## References

* Particle Data Group, *The CKM quark-mixing matrix* and *Electroweak model and constraints on new
  physics*, §10.1.
* N. Cabibbo, *Unitary symmetry and leptonic decays*, Phys. Rev. Lett. 10 (1963) 531.
* M. Kobayashi and T. Maskawa, *CP-violation in the renormalizable theory of weak interaction*,
  Prog. Theor. Phys. 49 (1973) 652.
-/

public section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak

open Matrix spaceTime

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Flavour-summed Dirac bilinears -/

/-- The flavour-summed Dirac bilinear `Σᵢⱼ ū_i Γ V_ij d_j` of up-type spinors `u`, down-type
spinors `d`, a mixing matrix `V` and a vertex `Γ`, in the Dirac representation. -/
noncomputable def flavorBilinear (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) : ℂ :=
  ∑ i, ∑ j, V i j * diracBilinear (u i) Γ (d j)

/-- Unfolding lemma for `flavorBilinear`. -/
lemma flavorBilinear_def (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V u d Γ = ∑ i, ∑ j, V i j * diracBilinear (u i) Γ (d j) := (rfl)

/-- The flavor-summed bilinear is additive in the vertex. -/
@[simp]
lemma flavorBilinear_add_vertex (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (Γ Γ' : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V u d (Γ + Γ') = flavorBilinear V u d Γ + flavorBilinear V u d Γ' := by
  simp only [flavorBilinear_def, diracBilinear_add, mul_add, Finset.sum_add_distrib]

/-- The flavor-summed bilinear is linear in the vertex. -/
@[simp]
lemma flavorBilinear_smul_vertex (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (c : ℂ) (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V u d (c • Γ) = c * flavorBilinear V u d Γ := by
  simp only [flavorBilinear_def, diracBilinear_smul, Finset.mul_sum, mul_left_comm]

/-- The flavor-summed bilinear with the zero vertex vanishes. -/
@[simp]
lemma flavorBilinear_zero_vertex (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ) :
    flavorBilinear V u d 0 = 0 := by
  simp only [flavorBilinear_def, diracBilinear_zero, mul_zero, Finset.sum_const_zero]

/-- The flavour-summed bilinear commutes with negation of the vertex. -/
@[simp]
lemma flavorBilinear_neg_vertex (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V u d (-Γ) = -flavorBilinear V u d Γ := by
  simp only [flavorBilinear_def, diracBilinear_neg, mul_neg, Finset.sum_neg_distrib]

/-- The flavour-summed bilinear commutes with subtraction in the vertex. -/
@[simp]
lemma flavorBilinear_sub_vertex (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (Γ Γ' : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V u d (Γ - Γ') = flavorBilinear V u d Γ - flavorBilinear V u d Γ' := by
  simp [sub_eq_add_neg]

/-- A matrix acting on the down-type spinors moves into the vertex:
`Σᵢⱼ ū_i Γ V_ij (M d_j) = Σᵢⱼ ū_i (Γ M) V_ij d_j`. -/
@[simp]
lemma flavorBilinear_mulVec_down (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (Γ M : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V u (fun j => M *ᵥ d j) Γ = flavorBilinear V u d (Γ * M) := by
  simp only [flavorBilinear_def, diracBilinear_mulVec_right]

/-- A matrix acting on the up-type spinors moves into the vertex through its Dirac bar:
`Σᵢⱼ \overline{M u_i} Γ V_ij d_j = Σᵢⱼ ū_i (\bar{M} Γ) V_ij d_j`. -/
@[simp]
lemma flavorBilinear_mulVec_up (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (Γ M : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V (fun i => M *ᵥ u i) d Γ = flavorBilinear V u d (diracBar M * Γ) := by
  simp only [flavorBilinear_def, diracBilinear_mulVec_left]

/-- The flavour-summed bilinear is additive in the up-type spinors. -/
@[simp]
lemma flavorBilinear_add_up (V : Matrix ι κ ℂ) (u u' : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V (u + u') d Γ = flavorBilinear V u d Γ + flavorBilinear V u' d Γ := by
  simp only [flavorBilinear_def, Pi.add_apply, diracBilinear_add_left, mul_add,
    Finset.sum_add_distrib]

/-- The flavour-summed bilinear is additive in the down-type spinors. -/
@[simp]
lemma flavorBilinear_add_down (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d d' : κ → Fin 4 → ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V u (d + d') Γ = flavorBilinear V u d Γ + flavorBilinear V u d' Γ := by
  simp only [flavorBilinear_def, Pi.add_apply, diracBilinear_add_right, mul_add,
    Finset.sum_add_distrib]

/-- The flavour-summed bilinear is conjugate-linear in the up-type spinors. -/
@[simp]
lemma flavorBilinear_smul_up (V : Matrix ι κ ℂ) (c : ℂ) (u : ι → Fin 4 → ℂ)
    (d : κ → Fin 4 → ℂ) (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V (c • u) d Γ = star c * flavorBilinear V u d Γ := by
  simp only [flavorBilinear_def, Pi.smul_apply, diracBilinear_smul_left, Finset.mul_sum,
    mul_left_comm]

/-- The flavour-summed bilinear is linear in the down-type spinors. -/
@[simp]
lemma flavorBilinear_smul_down (V : Matrix ι κ ℂ) (c : ℂ) (u : ι → Fin 4 → ℂ)
    (d : κ → Fin 4 → ℂ) (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V u (c • d) Γ = c * flavorBilinear V u d Γ := by
  simp only [flavorBilinear_def, Pi.smul_apply, diracBilinear_smul_right, Finset.mul_sum,
    mul_left_comm]

/-- The flavour-summed bilinear of zero up-type spinors vanishes. -/
@[simp]
lemma flavorBilinear_zero_up (V : Matrix ι κ ℂ) (d : κ → Fin 4 → ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V (0 : ι → Fin 4 → ℂ) d Γ = 0 := by
  simp only [flavorBilinear_def, Pi.zero_apply, diracBilinear_zero_left, mul_zero,
    Finset.sum_const_zero]

/-- The flavour-summed bilinear of zero down-type spinors vanishes. -/
@[simp]
lemma flavorBilinear_zero_down (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V u (0 : κ → Fin 4 → ℂ) Γ = 0 := by
  simp only [flavorBilinear_def, Pi.zero_apply, diracBilinear_zero_right, mul_zero,
    Finset.sum_const_zero]

/-- The flavour-summed bilinear commutes with negation of the up-type spinors. -/
@[simp]
lemma flavorBilinear_neg_up (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V (-u) d Γ = -flavorBilinear V u d Γ := by
  simp only [flavorBilinear_def, Pi.neg_apply, diracBilinear_neg_left, mul_neg,
    Finset.sum_neg_distrib]

/-- The flavour-summed bilinear commutes with negation of the down-type spinors. -/
@[simp]
lemma flavorBilinear_neg_down (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V u (-d) Γ = -flavorBilinear V u d Γ := by
  simp only [flavorBilinear_def, Pi.neg_apply, diracBilinear_neg_right, mul_neg,
    Finset.sum_neg_distrib]

/-- The flavour-summed bilinear commutes with subtraction in the up-type spinors. -/
@[simp]
lemma flavorBilinear_sub_up (V : Matrix ι κ ℂ) (u u' : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V (u - u') d Γ = flavorBilinear V u d Γ - flavorBilinear V u' d Γ := by
  simp [sub_eq_add_neg]

/-- The flavour-summed bilinear commutes with subtraction in the down-type spinors. -/
@[simp]
lemma flavorBilinear_sub_down (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d d' : κ → Fin 4 → ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V u (d - d') Γ = flavorBilinear V u d Γ - flavorBilinear V u d' Γ := by
  simp [sub_eq_add_neg]

/-- The flavour-summed bilinear commutes with negation of the mixing matrix. -/
@[simp]
lemma flavorBilinear_neg_mixing (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear (-V) u d Γ = -flavorBilinear V u d Γ := by
  simp only [flavorBilinear_def, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- The flavour-summed bilinear commutes with subtraction in the mixing matrix. -/
@[simp]
lemma flavorBilinear_sub_mixing (V W : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear (V - W) u d Γ = flavorBilinear V u d Γ - flavorBilinear W u d Γ := by
  simp only [flavorBilinear_def, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- The flavour-summed bilinear with the zero mixing matrix vanishes. -/
@[simp]
lemma flavorBilinear_zero_mixing (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear (0 : Matrix ι κ ℂ) u d Γ = 0 := by
  simp only [flavorBilinear_def, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]

/-- The flavour-summed bilinear is additive in the mixing matrix. -/
@[simp]
lemma flavorBilinear_add_mixing (V W : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear (V + W) u d Γ = flavorBilinear V u d Γ + flavorBilinear W u d Γ := by
  simp only [flavorBilinear_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- The flavour-summed bilinear is linear in the mixing matrix. -/
@[simp]
lemma flavorBilinear_smul_mixing (c : ℂ) (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ)
    (d : κ → Fin 4 → ℂ) (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear (c • V) u d Γ = c * flavorBilinear V u d Γ := by
  simp only [flavorBilinear_def, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- A mixing matrix with the single entry `V_ij = c` couples only `u_i` to `d_j`:
the flavour-summed bilinear is `c ū_i Γ d_j`. -/
@[simp]
lemma flavorBilinear_single [DecidableEq ι] [DecidableEq κ] (i : ι) (j : κ) (c : ℂ)
    (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ) (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear (single i j c) u d Γ = c * diracBilinear (u i) Γ (d j) := by
  simp [flavorBilinear_def, single_apply, ite_and, Finset.sum_ite_eq]

/-- A vertex ending in `P_L` sees only the left-handed parts of the down-type spinors:
`Σᵢⱼ ū_i Γ P_L V_ij (P_L d_j) = Σᵢⱼ ū_i Γ P_L V_ij d_j`. -/
lemma flavorBilinear_mul_leftChiralProjector_leftChiralProjector_mulVec_down (V : Matrix ι κ ℂ)
    (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ) (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V u (fun j => leftChiralProjector *ᵥ d j) (Γ * leftChiralProjector) =
      flavorBilinear V u d (Γ * leftChiralProjector) := by
  simp only [flavorBilinear_def, diracBilinear_mul_leftChiralProjector_leftChiralProjector_mulVec]

/-- A vertex ending in `P_L` annihilates right-handed down-type spinors:
`Σᵢⱼ ū_i Γ P_L V_ij (P_R d_j) = 0`. -/
lemma flavorBilinear_mul_leftChiralProjector_rightChiralProjector_mulVec_down_eq_zero
    (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ) (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V u (fun j => rightChiralProjector *ᵥ d j) (Γ * leftChiralProjector) = 0 := by
  simp only [flavorBilinear_def,
    diracBilinear_mul_leftChiralProjector_rightChiralProjector_mulVec_eq_zero, mul_zero,
    Finset.sum_const_zero]

/-- A vertex starting with `P_R` sees only the left-handed parts of the up-type spinors:
`Σᵢⱼ \overline{P_L u_i} P_R Γ V_ij d_j = Σᵢⱼ ū_i P_R Γ V_ij d_j`. -/
lemma flavorBilinear_leftChiralProjector_mulVec_up_rightChiralProjector_mul (V : Matrix ι κ ℂ)
    (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ) (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V (fun i => leftChiralProjector *ᵥ u i) d (rightChiralProjector * Γ) =
      flavorBilinear V u d (rightChiralProjector * Γ) := by
  simp only [flavorBilinear_def, diracBilinear_leftChiralProjector_mulVec_rightChiralProjector_mul]

/-- A vertex starting with `P_R` annihilates right-handed up-type spinors:
`Σᵢⱼ \overline{P_R u_i} P_R Γ V_ij d_j = 0`. -/
lemma flavorBilinear_rightChiralProjector_mulVec_up_rightChiralProjector_mul_eq_zero
    (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ) (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V (fun i => rightChiralProjector *ᵥ u i) d (rightChiralProjector * Γ) = 0 := by
  simp only [flavorBilinear_def,
    diracBilinear_rightChiralProjector_mulVec_rightChiralProjector_mul_eq_zero, mul_zero,
    Finset.sum_const_zero]

/-- Rescaling the spinors, `u_i ↦ a_i u_i` and `d_j ↦ b_j d_j`, changes the flavour-summed
bilinear as the change `V ↦ diag(a*) V diag(b)` of the mixing matrix does. -/
theorem flavorBilinear_smul_up_smul_down [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℂ)
    (a : ι → ℂ) (b : κ → ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ) (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear V (fun i => a i • u i) (fun j => b j • d j) Γ =
      flavorBilinear (diagonal (star a) * V * diagonal b) u d Γ := by
  simp only [flavorBilinear_def, diracBilinear_smul_left, diracBilinear_smul_right, mul_diagonal,
    diagonal_mul, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Rephasing invariance of the flavour-summed bilinear: rephasing the spinors,
`u_i ↦ a_i u_i` and `d_j ↦ b_j d_j` with `|a_i| = |b_j| = 1`, together with the compensating change
`V ↦ diag(a) V diag(b)⁻¹` of the mixing matrix leaves it unchanged. -/
theorem flavorBilinear_rephase [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℂ)
    (a : ι → Circle) (b : κ → Circle) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear (diagonal (fun i => (a i : ℂ)) * V * diagonal (fun j => ((b j)⁻¹ : ℂ)))
        (fun i => (a i : ℂ) • u i) (fun j => (b j : ℂ) • d j) Γ =
      flavorBilinear V u d Γ := by
  have hstar (z : Circle) : star (z : ℂ) * z = 1 :=
    Unitary.mem_iff_star_mul_self.mp z.coe_mem_unitary
  have hinv (z : Circle) : (z : ℂ)⁻¹ * z = 1 := inv_mul_cancel₀ (Circle.coe_ne_zero z)
  have ha : diagonal (star fun i => (a i : ℂ)) * diagonal (fun i => (a i : ℂ)) = 1 := by
    simp only [diagonal_mul_diagonal, Pi.star_apply, hstar, diagonal_one]
  have hb : diagonal (fun j => ((b j)⁻¹ : ℂ)) * diagonal (fun j => (b j : ℂ)) = 1 := by
    simp only [diagonal_mul_diagonal, hinv, diagonal_one]
  rw [flavorBilinear_smul_up_smul_down]
  simp only [← Matrix.mul_assoc, ha, Matrix.one_mul]
  rw [Matrix.mul_assoc, hb, Matrix.mul_one]

/-- Rephasing invariance for a unitary mixing matrix: the compensating change of `V` is the action
`V ↦ t_a V t_b⁻¹` of the diagonal torus of `U(n)`, so the rephased mixing matrix is again
unitary. -/
theorem flavorBilinear_unitaryTorusHom_mul_mul_inv [DecidableEq ι] (V : unitaryGroup ι ℂ)
    (a b : ι → Circle) (u : ι → Fin 4 → ℂ) (d : ι → Fin 4 → ℂ) (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    flavorBilinear (TauCeti.unitaryTorusHom ι a * V * (TauCeti.unitaryTorusHom ι b)⁻¹ :
        unitaryGroup ι ℂ) (fun i => (a i : ℂ) • u i) (fun j => (b j : ℂ) • d j) Γ =
      flavorBilinear V u d Γ := by
  have hV : ((TauCeti.unitaryTorusHom ι a * V * (TauCeti.unitaryTorusHom ι b)⁻¹ :
      unitaryGroup ι ℂ) : Matrix ι ι ℂ) =
        diagonal (fun i => (a i : ℂ)) * V * diagonal (fun j => ((b j : ℂ))⁻¹) := by
    simp only [← map_inv, Submonoid.coe_mul, TauCeti.coe_unitaryTorusHom, Pi.inv_apply,
      Circle.coe_inv]
  rw [hV, flavorBilinear_rephase]

/-- The complex conjugate of the flavour-summed bilinear exchanges the spinors and replaces the
mixing matrix by `Vᴴ` and the vertex by its Dirac bar:
`(Σᵢⱼ ū_i Γ V_ij d_j)* = Σᵢⱼ \bar{d}_j \bar{Γ} V*_ij u_i`. -/
@[simp]
theorem star_flavorBilinear (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (Γ : Matrix (Fin 4) (Fin 4) ℂ) :
    star (flavorBilinear V u d Γ) = flavorBilinear Vᴴ d u (diracBar Γ) := by
  simp only [flavorBilinear_def, star_sum, star_mul', star_diracBilinear, conjTranspose_apply]
  rw [Finset.sum_comm]

/-! ### The charged current -/

/-- The charged weak current `J^μ = Σᵢⱼ ū_i γ^μ P_L V_ij d_j` of up-type spinors `u`, down-type
spinors `d` and a mixing matrix `V`, in the Dirac representation: the flavour-summed bilinear with
the `V - A` vertex `γ^μ P_L`. The `W⁺` boson couples to it through
`L_CC = -(g / √2) W⁺_μ J^μ + h.c.`. -/
noncomputable def chargedCurrent (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (μ : Fin 4) : ℂ :=
  flavorBilinear V u d (γ μ * leftChiralProjector)

/-- Unfolding lemma for `chargedCurrent`. -/
lemma chargedCurrent_def (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (μ : Fin 4) :
    chargedCurrent V u d μ = flavorBilinear V u d (γ μ * leftChiralProjector) := (rfl)

/-- The charged current is additive in the up-type spinors. -/
@[simp]
lemma chargedCurrent_add_up (V : Matrix ι κ ℂ) (u u' : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (μ : Fin 4) :
    chargedCurrent V (u + u') d μ = chargedCurrent V u d μ + chargedCurrent V u' d μ := by
  rw [chargedCurrent_def, chargedCurrent_def, chargedCurrent_def, flavorBilinear_add_up]

/-- The charged current is additive in the down-type spinors. -/
@[simp]
lemma chargedCurrent_add_down (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d d' : κ → Fin 4 → ℂ)
    (μ : Fin 4) :
    chargedCurrent V u (d + d') μ = chargedCurrent V u d μ + chargedCurrent V u d' μ := by
  rw [chargedCurrent_def, chargedCurrent_def, chargedCurrent_def, flavorBilinear_add_down]

/-- The charged current is conjugate-linear in the up-type spinors. -/
@[simp]
lemma chargedCurrent_smul_up (V : Matrix ι κ ℂ) (c : ℂ) (u : ι → Fin 4 → ℂ)
    (d : κ → Fin 4 → ℂ) (μ : Fin 4) :
    chargedCurrent V (c • u) d μ = star c * chargedCurrent V u d μ := by
  rw [chargedCurrent_def, chargedCurrent_def, flavorBilinear_smul_up]

/-- The charged current is linear in the down-type spinors. -/
@[simp]
lemma chargedCurrent_smul_down (V : Matrix ι κ ℂ) (c : ℂ) (u : ι → Fin 4 → ℂ)
    (d : κ → Fin 4 → ℂ) (μ : Fin 4) :
    chargedCurrent V u (c • d) μ = c * chargedCurrent V u d μ := by
  rw [chargedCurrent_def, chargedCurrent_def, flavorBilinear_smul_down]

/-- The charged current of zero up-type spinors vanishes. -/
@[simp]
lemma chargedCurrent_zero_up (V : Matrix ι κ ℂ) (d : κ → Fin 4 → ℂ) (μ : Fin 4) :
    chargedCurrent V (0 : ι → Fin 4 → ℂ) d μ = 0 := by
  rw [chargedCurrent_def, flavorBilinear_zero_up]

/-- The charged current of zero down-type spinors vanishes. -/
@[simp]
lemma chargedCurrent_zero_down (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (μ : Fin 4) :
    chargedCurrent V u (0 : κ → Fin 4 → ℂ) μ = 0 := by
  rw [chargedCurrent_def, flavorBilinear_zero_down]

/-- The charged current commutes with negation of the up-type spinors. -/
@[simp]
lemma chargedCurrent_neg_up (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (μ : Fin 4) :
    chargedCurrent V (-u) d μ = -chargedCurrent V u d μ := by
  rw [chargedCurrent_def, chargedCurrent_def, flavorBilinear_neg_up]

/-- The charged current commutes with negation of the down-type spinors. -/
@[simp]
lemma chargedCurrent_neg_down (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (μ : Fin 4) :
    chargedCurrent V u (-d) μ = -chargedCurrent V u d μ := by
  rw [chargedCurrent_def, chargedCurrent_def, flavorBilinear_neg_down]

/-- The charged current commutes with subtraction in the up-type spinors. -/
@[simp]
lemma chargedCurrent_sub_up (V : Matrix ι κ ℂ) (u u' : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (μ : Fin 4) :
    chargedCurrent V (u - u') d μ = chargedCurrent V u d μ - chargedCurrent V u' d μ := by
  rw [chargedCurrent_def, chargedCurrent_def, chargedCurrent_def, flavorBilinear_sub_up]

/-- The charged current commutes with subtraction in the down-type spinors. -/
@[simp]
lemma chargedCurrent_sub_down (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d d' : κ → Fin 4 → ℂ)
    (μ : Fin 4) :
    chargedCurrent V u (d - d') μ = chargedCurrent V u d μ - chargedCurrent V u d' μ := by
  rw [chargedCurrent_def, chargedCurrent_def, chargedCurrent_def, flavorBilinear_sub_down]

/-- The charged current commutes with negation of the mixing matrix. -/
@[simp]
lemma chargedCurrent_neg_mixing (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (μ : Fin 4) :
    chargedCurrent (-V) u d μ = -chargedCurrent V u d μ := by
  rw [chargedCurrent_def, chargedCurrent_def, flavorBilinear_neg_mixing]

/-- The charged current commutes with subtraction in the mixing matrix. -/
@[simp]
lemma chargedCurrent_sub_mixing (V W : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (μ : Fin 4) :
    chargedCurrent (V - W) u d μ = chargedCurrent V u d μ - chargedCurrent W u d μ := by
  rw [chargedCurrent_def, chargedCurrent_def, chargedCurrent_def, flavorBilinear_sub_mixing]

/-- The charged current with the zero mixing matrix vanishes. -/
@[simp]
lemma chargedCurrent_zero_mixing (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ) (μ : Fin 4) :
    chargedCurrent (0 : Matrix ι κ ℂ) u d μ = 0 := by
  rw [chargedCurrent_def, flavorBilinear_zero_mixing]

/-- The charged current is additive in the mixing matrix. -/
@[simp]
lemma chargedCurrent_add_mixing (V W : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (μ : Fin 4) :
    chargedCurrent (V + W) u d μ = chargedCurrent V u d μ + chargedCurrent W u d μ := by
  rw [chargedCurrent_def, chargedCurrent_def, chargedCurrent_def, flavorBilinear_add_mixing]

/-- The charged current is linear in the mixing matrix. -/
@[simp]
lemma chargedCurrent_smul_mixing (c : ℂ) (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ)
    (d : κ → Fin 4 → ℂ) (μ : Fin 4) :
    chargedCurrent (c • V) u d μ = c * chargedCurrent V u d μ := by
  rw [chargedCurrent_def, chargedCurrent_def, flavorBilinear_smul_mixing]

/-- A mixing matrix with the single entry `V_ij = c` couples only `u_i` to `d_j`:
the charged current is `c ū_i γ^μ P_L d_j`. -/
@[simp]
lemma chargedCurrent_single [DecidableEq ι] [DecidableEq κ] (i : ι) (j : κ) (c : ℂ)
    (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ) (μ : Fin 4) :
    chargedCurrent (single i j c) u d μ =
      c * diracBilinear (u i) (γ μ * leftChiralProjector) (d j) := by
  rw [chargedCurrent_def, flavorBilinear_single]

/-! ### Rephasing -/

/-- Rescaling the quark spinors, `u_i ↦ a_i u_i` and `d_j ↦ b_j d_j`, changes the charged current
as the change `V ↦ diag(a*) V diag(b)` of the mixing matrix does. -/
theorem chargedCurrent_smul_up_smul_down [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℂ)
    (a : ι → ℂ) (b : κ → ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ) (μ : Fin 4) :
    chargedCurrent V (fun i => a i • u i) (fun j => b j • d j) μ =
      chargedCurrent (diagonal (star a) * V * diagonal b) u d μ := by
  rw [chargedCurrent_def, chargedCurrent_def, flavorBilinear_smul_up_smul_down]

/-- Rephasing invariance of the charged current: rephasing the quark spinors,
`u_i ↦ a_i u_i` and `d_j ↦ b_j d_j` with `|a_i| = |b_j| = 1`, together with the compensating change
`V ↦ diag(a) V diag(b)⁻¹` of the mixing matrix leaves the current unchanged. -/
theorem chargedCurrent_rephase [DecidableEq ι] [DecidableEq κ] (V : Matrix ι κ ℂ) (a : ι → Circle)
    (b : κ → Circle) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ) (μ : Fin 4) :
    chargedCurrent (diagonal (fun i => (a i : ℂ)) * V * diagonal (fun j => ((b j)⁻¹ : ℂ)))
        (fun i => (a i : ℂ) • u i) (fun j => (b j : ℂ) • d j) μ =
      chargedCurrent V u d μ := by
  rw [chargedCurrent_def, chargedCurrent_def, flavorBilinear_rephase]

/-- Rephasing invariance for a unitary mixing matrix: the compensating change of `V` is the action
`V ↦ t_a V t_b⁻¹` of the diagonal torus of `U(n)`, so the rephased mixing matrix is again
unitary. -/
theorem chargedCurrent_unitaryTorusHom_mul_mul_inv [DecidableEq ι] (V : unitaryGroup ι ℂ)
    (a b : ι → Circle) (u : ι → Fin 4 → ℂ) (d : ι → Fin 4 → ℂ) (μ : Fin 4) :
    chargedCurrent (TauCeti.unitaryTorusHom ι a * V * (TauCeti.unitaryTorusHom ι b)⁻¹ :
        unitaryGroup ι ℂ) (fun i => (a i : ℂ) • u i) (fun j => (b j : ℂ) • d j) μ =
      chargedCurrent V u d μ := by
  rw [chargedCurrent_def, chargedCurrent_def, flavorBilinear_unitaryTorusHom_mul_mul_inv]

/-! ### Chirality -/

/-- Only the left-handed parts of the down-type spinors enter the charged current. -/
@[simp]
theorem chargedCurrent_leftChiralProjector_mulVec_down (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ)
    (d : κ → Fin 4 → ℂ) (μ : Fin 4) :
    chargedCurrent V u (fun j => leftChiralProjector *ᵥ d j) μ = chargedCurrent V u d μ := by
  rw [chargedCurrent_def, chargedCurrent_def,
    flavorBilinear_mul_leftChiralProjector_leftChiralProjector_mulVec_down]

/-- Right-handed down-type spinors do not enter the charged current. -/
@[simp]
theorem chargedCurrent_rightChiralProjector_mulVec_down_eq_zero (V : Matrix ι κ ℂ)
    (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ) (μ : Fin 4) :
    chargedCurrent V u (fun j => rightChiralProjector *ᵥ d j) μ = 0 := by
  rw [chargedCurrent_def,
    flavorBilinear_mul_leftChiralProjector_rightChiralProjector_mulVec_down_eq_zero]

/-- Only the left-handed parts of the up-type spinors enter the charged current. -/
@[simp]
theorem chargedCurrent_leftChiralProjector_mulVec_up (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ)
    (d : κ → Fin 4 → ℂ) (μ : Fin 4) :
    chargedCurrent V (fun i => leftChiralProjector *ᵥ u i) d μ = chargedCurrent V u d μ := by
  rw [chargedCurrent_def, chargedCurrent_def, γ_mul_leftChiralProjector,
    flavorBilinear_leftChiralProjector_mulVec_up_rightChiralProjector_mul]

/-- Right-handed up-type spinors do not enter the charged current. -/
@[simp]
theorem chargedCurrent_rightChiralProjector_mulVec_up_eq_zero (V : Matrix ι κ ℂ)
    (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ) (μ : Fin 4) :
    chargedCurrent V (fun i => rightChiralProjector *ᵥ u i) d μ = 0 := by
  rw [chargedCurrent_def, γ_mul_leftChiralProjector,
    flavorBilinear_rightChiralProjector_mulVec_up_rightChiralProjector_mul_eq_zero]

/-! ### Hermitian conjugation -/

/-- The Hermitian conjugate of the charged current, to which the `W⁻` boson couples, is the
charged current of the down-type into the up-type spinors with mixing matrix `Vᴴ`:
`(J^μ)* = Σᵢⱼ \bar{d}_j γ^μ P_L V*_ij u_i`. -/
@[simp]
theorem star_chargedCurrent (V : Matrix ι κ ℂ) (u : ι → Fin 4 → ℂ) (d : κ → Fin 4 → ℂ)
    (μ : Fin 4) :
    star (chargedCurrent V u d μ) = chargedCurrent Vᴴ d u μ := by
  rw [chargedCurrent_def, chargedCurrent_def, star_flavorBilinear,
    diracBar_γ_mul_leftChiralProjector]

/-! ### The lepton vertex -/

/-- The vector/axial coupling pair `(1, 1)` of the charged-current vertex of an incoming lepton,
`γ^μ (1 - γ⁵) = 2 γ^μ P_L`. -/
def leptonChargedCurrentCouplings : VectorAxialCouplings := ⟨1, 1⟩

/-- The charge-conjugate pair `(-1, 1)`, describing the charged-current vertex of an incoming
antilepton in the conventions of `CrossSection.neutralCurrent`. -/
def antileptonChargedCurrentCouplings : VectorAxialCouplings := ⟨-1, 1⟩

/-- The lepton vertex has vector coupling `1`. -/
@[simp]
theorem leptonChargedCurrentCouplings_gV : leptonChargedCurrentCouplings.gV = 1 := (rfl)

/-- The lepton vertex has axial coupling `1`. -/
@[simp]
theorem leptonChargedCurrentCouplings_gA : leptonChargedCurrentCouplings.gA = 1 := (rfl)

/-- The antilepton vertex has vector coupling `-1`. -/
@[simp]
theorem antileptonChargedCurrentCouplings_gV : antileptonChargedCurrentCouplings.gV = -1 := (rfl)

/-- The antilepton vertex has axial coupling `1`. -/
@[simp]
theorem antileptonChargedCurrentCouplings_gA : antileptonChargedCurrentCouplings.gA = 1 := (rfl)

/-- The lepton vertex is purely left-handed: `g_R = 0`. -/
@[simp]
theorem leptonChargedCurrentCouplings_gR : leptonChargedCurrentCouplings.gR = 0 := by
  simp [VectorAxialCouplings.gR_def]

/-- The lepton vertex has `g_L = 1`. -/
@[simp]
theorem leptonChargedCurrentCouplings_gL : leptonChargedCurrentCouplings.gL = 1 := by
  norm_num [VectorAxialCouplings.gL_def]

/-- The antilepton vertex has no left-handed coupling: `g_L = 0`. -/
@[simp]
theorem antileptonChargedCurrentCouplings_gL : antileptonChargedCurrentCouplings.gL = 0 := by
  simp [VectorAxialCouplings.gL_def]

/-- The antilepton vertex has `g_R = -1`. -/
@[simp]
theorem antileptonChargedCurrentCouplings_gR : antileptonChargedCurrentCouplings.gR = -1 := by
  norm_num [VectorAxialCouplings.gR_def]

/-- The antilepton vertex is the charge conjugate of the lepton vertex. -/
@[simp]
theorem leptonChargedCurrentCouplings_chargeConj :
    leptonChargedCurrentCouplings.chargeConj = antileptonChargedCurrentCouplings := by
  ext <;> simp

/-- The lepton vertex is the charge conjugate of the antilepton vertex. -/
@[simp]
theorem antileptonChargedCurrentCouplings_chargeConj :
    antileptonChargedCurrentCouplings.chargeConj = leptonChargedCurrentCouplings := by
  ext <;> simp

/-- **The chiral decomposition of the vector/axial factor.** The vertex factor `g_V - g_A γ⁵` is
`2 g_L P_L + 2 g_R P_R`, with `P_L`, `P_R` the left and right chiral projectors. -/
theorem va_eq_smul_leftChiralProjector_add_smul_rightChiralProjector (c : VectorAxialCouplings) :
    c.gV • (1 : Matrix (Fin 4) (Fin 4) ℂ) - c.gA • γ5 =
      ((2 * c.gL : ℝ) : ℂ) • leftChiralProjector + ((2 * c.gR : ℝ) : ℂ) • rightChiralProjector := by
  rw [leftChiralProjector_eq, rightChiralProjector_eq, VectorAxialCouplings.gL_def,
    VectorAxialCouplings.gR_def, ← Complex.coe_smul, ← Complex.coe_smul]
  push_cast
  module

/-- The lepton vertex matrix `1 - γ⁵` is twice the left chiral projector. -/
theorem leptonChargedCurrentCouplings_va_eq_two_smul_leftChiralProjector :
    leptonChargedCurrentCouplings.gV • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        leptonChargedCurrentCouplings.gA • γ5 = (2 : ℂ) • leftChiralProjector := by
  rw [va_eq_smul_leftChiralProjector_add_smul_rightChiralProjector]
  norm_num

/-- The antilepton vertex matrix `-1 - γ⁵` is minus twice the right chiral projector. -/
theorem antileptonChargedCurrentCouplings_va_eq_neg_two_smul_rightChiralProjector :
    antileptonChargedCurrentCouplings.gV • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        antileptonChargedCurrentCouplings.gA • γ5 = (-2 : ℂ) • rightChiralProjector := by
  rw [va_eq_smul_leftChiralProjector_add_smul_rightChiralProjector]
  norm_num

end EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak
