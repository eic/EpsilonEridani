/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Correlator
public import EpsilonEridani.Particles.Parton.TMD.GaugeLink.Derivative
public import EpsilonEridani.Mathematics.Analysis.Normed.Operator.LinearIsometryExtensions
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Local covariant-derivative quark bilinears

The Taylor derivatives of a straight-link quark matrix element are local matrix elements
with covariant derivatives on the ket field. The derivative acts on the colour component
of the field, including the straight gauge link, before the Dirac pairing at the base
point. For the vector insertion along a null direction `n` normalized by `P · n = 1`,
these give the directional expressions used for the all-`n` contractions of the
spin-`k+1` operators. Such contractions are unaffected by symmetrization or terms
proportional to the metric.

## References

* M. Diehl, *Generalized parton distributions*, Phys. Rept. 388 (2003) 41, §3.2 and §3.4.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011).
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GPD

open Fermion Fermion.Dirac
open scoped InnerProductSpace ComplexConjugate

variable {H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)

variable {Flavor : Type*} (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C)
  (A : Module.End ℂ Dirac) (f : Flavor)

/-- The local quark bilinear at `a`, with `k` right-acting covariant derivatives along `n`.
The spin insertion `A` acts on the ket and the derivative is evaluated at the base point.
The factor `i^k` used for the Mellin moments is supplied separately. -/
def localCovariantBilinear (a n : Lorentz.Vector) (v u : H) (k : ℕ) : ℂ :=
  ∑ i, ⟪ψ f a v (chiralBasis.coord i),
    ((W.covariantDerivAlong ρ a n)^[k]
      (fun t => QuarkSpinor.endLift A (ψ f (a + t • n) u) (chiralBasis.coord i))) 0⟫_ℂ

/-- The local matrix element as the chiral spin-component pairing. -/
theorem localCovariantBilinear_def (a n : Lorentz.Vector) (v u : H) (k : ℕ) :
    localCovariantBilinear W ρ ψ A f a n v u k =
      ∑ i, ⟪ψ f a v (chiralBasis.coord i),
        ((W.covariantDerivAlong ρ a n)^[k]
          (fun t => QuarkSpinor.endLift A (ψ f (a + t • n) u) (chiralBasis.coord i))) 0⟫_ℂ := (rfl)

/-- With no derivative insertions, the local bilinear is the coincident-point quark bilinear. -/
@[simp]
theorem localCovariantBilinear_zero (a n : Lorentz.Vector) (v u : H) :
    localCovariantBilinear W ρ ψ A f a n v u 0 =
      GPD.quarkBilocal W ρ ψ A f a a v u := by
  rw [GPD.quarkBilocal_of_link_eq_one W ρ ψ A f (W.apply_self a)]
  simp only [localCovariantBilinear_def, Function.iterate_zero, id_eq, zero_smul, add_zero]

/-- A simultaneous gauge transformation of the link and quark fields preserves the local
bilinear with any number of covariant-derivative insertions. -/
@[simp]
theorem localCovariantBilinear_gaugeLink_smul (Ω : Lorentz.Vector → G)
    (a n : Lorentz.Vector) (v u : H) (k : ℕ) :
    localCovariantBilinear (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f a n v u k = localCovariantBilinear W ρ ψ A f a n v u k := by
  have hCov := W.iterate_covariantDerivAlong_smul ρ a n Ω
  simp only [localCovariantBilinear_def, QuarkSpinor.endLift_apply, LinearMap.comp_apply,
    LinearMap.llcomp_apply, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
    hCov, zero_smul, add_zero, LinearIsometryEquiv.inner_map_map]

/-- Rescaling the spin insertion rescales the local matrix element at every derivative order. -/
@[simp]
theorem localCovariantBilinear_smul_spin (c : ℂ) (a n : Lorentz.Vector) (v u : H) (k : ℕ) :
    localCovariantBilinear W ρ ψ (c • A) f a n v u k =
      c * localCovariantBilinear W ρ ψ A f a n v u k := by
  simp only [localCovariantBilinear_def, map_smul, LinearMap.smul_apply,
    W.iterate_covariantDerivAlong_const_smul, inner_smul_right, Finset.mul_sum]

/-- The local matrix element is conjugate-linear under rescaling of the bra. -/
@[simp]
theorem localCovariantBilinear_smul_bra (c : ℂ) (a n : Lorentz.Vector) (v u : H) (k : ℕ) :
    localCovariantBilinear W ρ ψ A f a n (c • v) u k =
      conj c * localCovariantBilinear W ρ ψ A f a n v u k := by
  simp only [localCovariantBilinear_def, map_smul, LinearMap.smul_apply, inner_smul_left,
    Finset.mul_sum]

/-- The local matrix element is linear under rescaling of the ket. -/
@[simp]
theorem localCovariantBilinear_smul_ket (c : ℂ) (a n : Lorentz.Vector) (v u : H) (k : ℕ) :
    localCovariantBilinear W ρ ψ A f a n v (c • u) k =
      c * localCovariantBilinear W ρ ψ A f a n v u k := by
  simp only [localCovariantBilinear_def, map_smul, LinearMap.smul_apply,
    W.iterate_covariantDerivAlong_const_smul, inner_smul_right, Finset.mul_sum]

/-- The Taylor derivative of the straight-link bilocal, with the bra kept at the base point,
is the local bilinear with `k` covariant derivatives on the ket. -/
theorem iteratedDeriv_quarkBilocal_zero_eq_localCovariantBilinear
    (a n : Lorentz.Vector) (v u : H) (k : ℕ)
    (h : ∀ i, ContDiffAt ℝ k (fun t : ℝ => ρ (W a (a + t • n))
      (QuarkSpinor.endLift A (ψ f (a + t • n) u) (chiralBasis.coord i))) 0) :
    iteratedDeriv k (fun t : ℝ => GPD.quarkBilocal W ρ ψ A f a (a + t • n) v u) 0 =
      localCovariantBilinear W ρ ψ A f a n v u k := by
  simp only [GPD.quarkBilocal_def, GPD.quarkBilocalOfLink_def, GPD.quarkBilocalOfOperator_def,
    LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv, localCovariantBilinear_def]
  have hTransport := W.iteratedDeriv_map_apply_add_smul_zero_eq_iterate_covariantDerivAlong ρ a n
  rw [iteratedDeriv_fun_sum (fun i _ => contDiffAt_const.inner ℂ (h i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hPairing :=
    ((innerSL ℂ (ψ f a v (chiralBasis.coord i))).restrictScalars ℝ).iteratedDeriv_comp_left
      (h i) le_rfl
  simp only [ContinuousLinearMap.coe_restrictScalars', coe_innerSL_apply, Function.comp_def]
    at hPairing
  rw [hPairing, hTransport]

end EpsilonEridani.Particles.Parton.GPD
