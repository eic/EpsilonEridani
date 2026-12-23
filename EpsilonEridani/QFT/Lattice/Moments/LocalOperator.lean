/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Correlator
public import EpsilonEridani.Particles.Parton.TMD.GaugeLink.Derivative
public import EpsilonEridani.QFT.Lattice.Ioffe.LightCone
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Local covariant-derivative bilinears and light-cone moments

The Taylor coefficients of a straight-link quark matrix element are local matrix elements
with covariant derivatives on the ket field. The derivative acts on the colour component
of the field, including the straight gauge link, before the Dirac pairing at the base
point. For the vector insertion along a null direction `n` normalized by `P · n = 1`,
these give the directional expressions used for the all-`n` contractions of the
spin-`k+1` operators. Such contractions are unaffected by symmetrization or terms
proportional to the metric.

At fixed renormalization parameters, assume the forward bilocal with endpoints `a` and
`a + s • n` represents the collinear density, with the normalization and phase of
`GPD.quarkCorrelator_apply` (the inverse Fourier phase in the momentum-fraction correlator).
The profile identification with a density supported on `[0, 1]` excludes any negative-`x`
(antiquark) contribution to the bilocal's Fourier density. In this restricted case the local
matrix element with `k` factors of `i D_n` divided by two is the Mellin moment of order `k`.
The analytic condition for differentiating the density transform is integrability on its support.
Smoothness of the transported colour components allows differentiation of the bilocal; no
equations of motion are required.

## References

* M. Diehl, *Generalized parton distributions*, Phys. Rept. 388 (2003) 41, §3.2 and §3.4.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011).
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Lattice.Moments

open Particles.Parton Particles.Parton.PDF Fermion Fermion.Dirac MeasureTheory
open scoped InnerProductSpace

variable {H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)

section Local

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
  simp [localCovariantBilinear_def, GPD.quarkBilocal_def, GPD.quarkBilocalOfLink_def]

/-- A simultaneous gauge transformation of the link and quark fields preserves the local
bilinear with any number of covariant-derivative insertions. -/
@[simp]
theorem localCovariantBilinear_gaugeLink_smul (Ω : Lorentz.Vector → G)
    (a n : Lorentz.Vector) (v u : H) (k : ℕ) :
    localCovariantBilinear (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      A f a n v u k = localCovariantBilinear W ρ ψ A f a n v u k := by
  let ι : (C ≃ₗᵢ[ℂ] C) →* (C →L[ℂ] C) :=
    { toFun := fun e => e.toContinuousLinearEquiv.toContinuousLinearMap
      map_one' := by simp
      map_mul' := fun e e' => by simp }
  have hι (e : C ≃ₗᵢ[ℂ] C) (z : C) : ι e z = e z := rfl
  have hCov := W.iterate_covariantDerivAlong_smul (ι.comp ρ) a n Ω
  simp only [TMD.GaugeLink.covariantDerivAlong_comp _ ρ a n ι hι,
    MonoidHom.comp_apply, hι] at hCov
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

/-- The Taylor derivative of the straight-link bilocal, with the bra kept at the base point,
is the local bilinear with `k` covariant derivatives on the ket. -/
theorem iteratedDeriv_quarkBilocal_zero_eq_localCovariantBilinear
    (a n : Lorentz.Vector) (v u : H) (k : ℕ)
    (h : ∀ i, ContDiffAt ℝ k (fun t : ℝ => ρ (W a (a + t • n))
      (QuarkSpinor.endLift A (ψ f (a + t • n) u) (chiralBasis.coord i))) 0) :
    iteratedDeriv k (fun t : ℝ => GPD.quarkBilocal W ρ ψ A f a (a + t • n) v u) 0 =
      localCovariantBilinear W ρ ψ A f a n v u k := by
  simp only [GPD.quarkBilocal_def, GPD.quarkBilocalOfLink_def, localCovariantBilinear_def]
  let ι : (C ≃ₗᵢ[ℂ] C) →* (C →L[ℂ] C) :=
    { toFun := fun e => e.toContinuousLinearEquiv.toContinuousLinearMap
      map_one' := by simp
      map_mul' := fun e e' => by simp }
  have hι (e : C ≃ₗᵢ[ℂ] C) (z : C) : ι e z = e z := rfl
  have hTransport := W.iteratedDeriv_map_apply_add_smul_zero_eq_iterate_covariantDerivAlong
    (ι.comp ρ) a n
  simp only [TMD.GaugeLink.covariantDerivAlong_comp _ ρ a n ι hι,
    MonoidHom.comp_apply, hι] at hTransport
  let L (i : Fin 4) := (innerSL ℂ (ψ f a v (chiralBasis.coord i))).restrictScalars ℝ
  have h' (i : Fin 4) : ContDiffAt ℝ k (fun t : ℝ => ⟪ψ f a v (chiralBasis.coord i),
      ρ (W a (a + t • n)) (QuarkSpinor.endLift A (ψ f (a + t • n) u)
        (chiralBasis.coord i))⟫_ℂ) 0 := by
    simpa only [L, ContinuousLinearMap.coe_restrictScalars', coe_innerSL_apply,
      Function.comp_def] using (L i).contDiff.contDiffAt.comp 0 (h i)
  rw [iteratedDeriv_fun_sum (fun i _ => h' i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := (L i).iteratedDeriv_comp_left (h i) le_rfl
  rw [hTransport] at he
  simpa only [L, ContinuousLinearMap.coe_restrictScalars', coe_innerSL_apply,
    Function.comp_def] using he

end Local

variable {Flavor : Type} (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C) (f : Flavor)

/-- The Mellin moment at the selected scale equals `i^k / 2` times the local covariant
bilinear with vector spin insertion along `n`, for a density supported on `[0, 1]`.
The profile hypothesis `hProfile` uses the Fourier sign of `GPD.quarkCorrelator_apply`.
The direction `n` is arbitrary in the statement; for the physical collinear interpretation,
the caller supplies `hProfile` for a lightlike direction normalized by `P · n = 1`. -/
theorem mellinMoment_eq_localCovariantBilinear
    (pdf : Pdf Flavor) (Q2 : ℝ) (a n : Lorentz.Vector) (u : H) (k : ℕ)
    (hq : IntegrableOn (fun x => pdf f x Q2) (Set.Icc 0 1))
    (hs : ∀ᵐ x ∂volume, x ∉ Set.Icc (0 : ℝ) 1 → pdf f x Q2 = 0)
    (h : ∀ j, ContDiffAt ℝ k (fun t : ℝ => ρ (W a (a + t • n))
      (QuarkSpinor.endLift (vectorSpinInsertion n) (ψ f (a + t • n) u) (chiralBasis.coord j))) 0)
    (hProfile : ∀ t : ℝ,
      GPD.quarkBilocal W ρ ψ (vectorSpinInsertion n) f a (a + t • n) u u =
      2 * Ioffe.lightConeIoffeTimeDistribution (fun x => pdf f x Q2) (-t)) :
    (mellinMoment pdf k f Q2 : ℂ) = Complex.I ^ k / 2 *
      localCovariantBilinear W ρ ψ (vectorSpinInsertion n) f a n u u k := by
  have hD := iteratedDeriv_quarkBilocal_zero_eq_localCovariantBilinear
    W ρ ψ (vectorSpinInsertion n) f a n u u k h
  rw [← hD, funext hProfile, iteratedDeriv_const_mul_field, iteratedDeriv_comp_neg,
    neg_zero,
    Ioffe.iteratedDeriv_lightConeIoffeTimeDistribution_zero_eq_mellinMoment pdf f Q2 k hq hs]
  simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  symm
  calc
    _ = (Complex.I * (-1) * Complex.I) ^ k * (mellinMoment pdf k f Q2 : ℂ) := by
      rw [mul_pow, mul_pow]
      ring
    _ = _ := by simp

end EpsilonEridani.QFT.Lattice.Moments
