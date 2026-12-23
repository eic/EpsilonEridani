/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.MomentumEigenstate

/-!
# Matrix elements of the Belinfante improvement

The Belinfante improvement is a divergence `∂_κ B^{κμν}`. Translation covariance implies
that a matrix element of this divergence is `i Δ_κ ⟨p'|B^{κμν}|p⟩`, summed over `κ`, where
`Δ = p' - p`. Consequently the canonical and improved tensors have identical forward
matrix elements, even between different polarisation states of the same momentum.

We work with linear operators on an inner product space of states, and require the
operator identity and the weak derivative identities for the selected matrix element.
The classical QCD field identity is proved in
`EpsilonEridani.QFT.QCD.EnergyMomentumTensor.Belinfante` as
`total_eq_canonical_add_divergence`. Its operator realisation is an input to the
matrix-element comparison here. The proof uses the existing `MomentumEigenstate` model
and the weak derivative of each component, expressed through its scalar matrix element.

## References

* F. J. Belinfante, *Physica* **7** (1940) 449.
* E. Leader and C. Lorcé, *Phys. Rep.* **541** (2014) 163, arXiv:1309.4235.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.QCD.EnergyMomentumTensor

open Lorentz.Vector
open scoped InnerProductSpace

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
  {U : Representation ℂ (Multiplicative Lorentz.Vector) H}
  {p p' : Lorentz.Vector}

/-- The matrix element of the superpotential divergence between momentum eigenstates.
For fixed upper indices `μ, ν`, `B κ` denotes the local operator `B^{κμν}`, while
`dB κ` represents `∂_κ B^{κμν}` at `x` in the selected matrix element. The Minkowski
pairing with the coordinate basis lowers the index of the momentum transfer. -/
theorem inner_sum_superpotentialDeriv (v : MomentumEigenstate U p')
    (u : MomentumEigenstate U p)
    (B : (Fin 1 ⊕ Fin 3) → Lorentz.Vector → Module.End ℂ H)
    (dB : (Fin 1 ⊕ Fin 3) → Module.End ℂ H)
    (hU : ∀ a (z w : H), ⟪U (Multiplicative.ofAdd a) z, U (Multiplicative.ofAdd a) w⟫_ℂ =
      ⟪z, w⟫_ℂ) (x : Lorentz.Vector)
    (hB : ∀ κ a w, B κ (x + a) (U (Multiplicative.ofAdd a) w) =
      U (Multiplicative.ofAdd a) (B κ x w))
    (hdB : ∀ κ, HasLineDerivAt ℝ (fun y => ⟪v.val, B κ y u.val⟫_ℂ)
      (⟪v.val, dB κ u.val⟫_ℂ) x (basis κ)) :
    ⟪v.val, (∑ κ, dB κ) u.val⟫_ℂ =
      ∑ κ, (↑⟪p' - p, basis κ⟫ₘ : ℂ) * Complex.I * ⟪v.val, B κ x u.val⟫_ℂ := by
  rw [LinearMap.sum_apply, inner_sum]
  exact Finset.sum_congr rfl fun κ _ =>
    (hdB κ).unique (v.hasLineDerivAt_inner_apply u (B κ) hU x (basis κ) (hB κ))

/-- The off-forward difference of the improved and canonical tensor matrix elements is the
momentum-transfer contraction of the superpotential. Here `hImprove` is the Belinfante operator
identity at `x` for a fixed component `μ, ν`. -/
theorem inner_improved_sub_canonical (v : MomentumEigenstate U p')
    (u : MomentumEigenstate U p)
    (canonicalTensor improvedTensor : Module.End ℂ H)
    (B : (Fin 1 ⊕ Fin 3) → Lorentz.Vector → Module.End ℂ H)
    (dB : (Fin 1 ⊕ Fin 3) → Module.End ℂ H)
    (hU : ∀ a (z w : H), ⟪U (Multiplicative.ofAdd a) z, U (Multiplicative.ofAdd a) w⟫_ℂ =
      ⟪z, w⟫_ℂ) (x : Lorentz.Vector)
    (hB : ∀ κ a w, B κ (x + a) (U (Multiplicative.ofAdd a) w) =
      U (Multiplicative.ofAdd a) (B κ x w))
    (hdB : ∀ κ, HasLineDerivAt ℝ (fun y => ⟪v.val, B κ y u.val⟫_ℂ)
      (⟪v.val, dB κ u.val⟫_ℂ) x (basis κ))
    (hImprove : improvedTensor = canonicalTensor + ∑ κ, dB κ) :
    ⟪v.val, improvedTensor u.val⟫_ℂ - ⟪v.val, canonicalTensor u.val⟫_ℂ =
      ∑ κ, (↑⟪p' - p, basis κ⟫ₘ : ℂ) * Complex.I * ⟪v.val, B κ x u.val⟫_ℂ := by
  rw [hImprove, LinearMap.add_apply, inner_add_right, add_sub_cancel_left,
    inner_sum_superpotentialDeriv v u B dB hU x hB hdB]

/-- For a fixed component of the canonical and improved energy-momentum tensors related by
an operator divergence, their forward matrix elements coincide. The derivative operators
are required to represent the weak coordinate derivatives of the translation-covariant
superpotential. The two states can have different spin labels, provided their momenta agree. -/
theorem inner_improved_eq_canonical_of_forward (v u : MomentumEigenstate U p)
    (canonicalTensor improvedTensor : Module.End ℂ H)
    (B : (Fin 1 ⊕ Fin 3) → Lorentz.Vector → Module.End ℂ H)
    (dB : (Fin 1 ⊕ Fin 3) → Module.End ℂ H)
    (hU : ∀ a (z w : H), ⟪U (Multiplicative.ofAdd a) z, U (Multiplicative.ofAdd a) w⟫_ℂ =
      ⟪z, w⟫_ℂ) (x : Lorentz.Vector)
    (hB : ∀ κ a w, B κ (x + a) (U (Multiplicative.ofAdd a) w) =
      U (Multiplicative.ofAdd a) (B κ x w))
    (hdB : ∀ κ, HasLineDerivAt ℝ (fun y => ⟪v.val, B κ y u.val⟫_ℂ)
      (⟪v.val, dB κ u.val⟫_ℂ) x (basis κ))
    (hImprove : improvedTensor = canonicalTensor + ∑ κ, dB κ) :
    ⟪v.val, improvedTensor u.val⟫_ℂ = ⟪v.val, canonicalTensor u.val⟫_ℂ := by
  apply sub_eq_zero.mp
  rw [inner_improved_sub_canonical v u canonicalTensor improvedTensor B dB hU x hB hdB hImprove]
  simp

end EpsilonEridani.QFT.QCD.EnergyMomentumTensor
