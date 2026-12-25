/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import EpsilonEridani.Particles.Parton.GPD.LocalOperator
public import EpsilonEridani.QFT.Lattice.Ioffe.LightCone
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Light-cone moments as local covariant-derivative bilinears

At fixed renormalization parameters, assume the forward bilocal with endpoints `a` and
`a + s • n` represents the collinear density for `s` near zero, with the normalization and phase of
`GPD.quarkCorrelator_apply` (the inverse Fourier phase in the momentum-fraction correlator).
The comparison density is supported on `[0, 1]` and has no negative-`x` (antiquark) contribution.
Under these hypotheses the local matrix element with `k` factors of `i D_n` divided by two is the
Mellin moment of order `k`.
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

open Particles.Parton Particles.Parton.PDF Particles.Parton.GPD Fermion Fermion.Dirac MeasureTheory
open Factorization.Convolution
open scoped Topology

variable {H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  (W : TMD.GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)

variable {Flavor : Type} (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C) (f : Flavor)

/-- At Mellin index `k + 1`, a density supported almost everywhere on `[0, 1]` has
Mellin transform equal to `i^k / 2` times `localCovariantBilinear` with `vectorSpinInsertion n`.
The profile hypothesis requires equality near zero and uses the Fourier sign of
`GPD.quarkCorrelator_apply`. The direction `n` is arbitrary. For the physical collinear
interpretation, the caller supplies the profile for a lightlike `n` with `P · n = 1`. -/
theorem mellinDis_eq_localCovariantBilinear
    (q : ℝ → ℝ) (a n : Lorentz.Vector) (u : H) (k : ℕ)
    (hq : IntegrableOn q (Set.Icc 0 1))
    (hs : ∀ᵐ x ∂volume, x ∉ Set.Icc (0 : ℝ) 1 → q x = 0)
    (h : ∀ j, ContDiffAt ℝ k (fun t : ℝ => ρ (W a (a + t • n))
      (QuarkSpinor.endLift (vectorSpinInsertion n) (ψ f (a + t • n) u) (chiralBasis.coord j))) 0)
    (hProfile : (fun t : ℝ =>
      GPD.quarkBilocal W ρ ψ (vectorSpinInsertion n) f a (a + t • n) u u) =ᶠ[𝓝 0]
      fun t => 2 * Ioffe.lightConeIoffeTimeDistribution q (-t)) :
    mellinDis q ((k : ℂ) + 1) = Complex.I ^ k / 2 *
      localCovariantBilinear W ρ ψ (vectorSpinInsertion n) f a n u u k := by
  have hD := iteratedDeriv_quarkBilocal_zero_eq_localCovariantBilinear
    W ρ ψ (vectorSpinInsertion n) f a n u u k h
  rw [← hD, hProfile.iteratedDeriv_eq k, iteratedDeriv_const_mul_field, iteratedDeriv_comp_neg,
    neg_zero, Ioffe.iteratedDeriv_lightConeIoffeTimeDistribution_zero_eq_mellinDis k hq hs]
  simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
  symm
  calc
    _ = (Complex.I * (-1) * Complex.I) ^ k * mellinDis q ((k : ℂ) + 1) := by
      rw [mul_pow, mul_pow]
      ring
    _ = _ := by simp

/-- The Mellin moment at the selected scale equals `i^k / 2` times `localCovariantBilinear`
with `vectorSpinInsertion n`, for a density supported almost everywhere on `[0, 1]`.
The profile hypothesis `hProfile` requires equality near zero and uses the Fourier sign of
`GPD.quarkCorrelator_apply`.
The direction `n` is arbitrary in the statement; for the physical collinear interpretation,
the caller supplies `hProfile` for a lightlike direction normalized by `P · n = 1`. -/
theorem mellinMoment_eq_localCovariantBilinear
    (pdf : Pdf Flavor) (Q2 : ℝ) (a n : Lorentz.Vector) (u : H) (k : ℕ)
    (hq : IntegrableOn (fun x => pdf f x Q2) (Set.Icc 0 1))
    (hs : ∀ᵐ x ∂volume, x ∉ Set.Icc (0 : ℝ) 1 → pdf f x Q2 = 0)
    (h : ∀ j, ContDiffAt ℝ k (fun t : ℝ => ρ (W a (a + t • n))
      (QuarkSpinor.endLift (vectorSpinInsertion n) (ψ f (a + t • n) u) (chiralBasis.coord j))) 0)
    (hProfile : (fun t : ℝ =>
      GPD.quarkBilocal W ρ ψ (vectorSpinInsertion n) f a (a + t • n) u u) =ᶠ[𝓝 0]
      fun t => 2 * Ioffe.lightConeIoffeTimeDistribution (fun x => pdf f x Q2) (-t)) :
    (mellinMoment pdf k f Q2 : ℂ) = Complex.I ^ k / 2 *
      localCovariantBilinear W ρ ψ (vectorSpinInsertion n) f a n u u k := by
  rw [← mellinDis_eq_mellinMoment pdf k f Q2]
  exact mellinDis_eq_localCovariantBilinear W ρ ψ f (fun x => pdf f x Q2) a n u k hq hs h hProfile

end EpsilonEridani.QFT.Lattice.Moments
