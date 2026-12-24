/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.DiracMatrix

/-!
# The forward unintegrated quark correlator

The forward Dirac correlator `Φ` is `GTMD.regularQuarkDiracMatrix` evaluated between
states of equal hadron momentum, with the fields at symmetric endpoints `-z/2` and `z/2`.
Distinct states `v` and `u` give off-diagonal spin-density elements. The normalization is
`1/(2π)³`, as in Bacchetta et al. Identifying the symmetric-endpoint correlator for equal
states with their one-endpoint expression requires translation covariance, which is not proved
here. The spin matrix `Φ γ⁰` has open chiral indices in ket, bra order. Its entries have the
forward Fourier phase with parton plus momentum `x p⁺`.

The construction describes the unsubtracted correlator of integrable light-front profiles
with an explicit gauge-link path and finite staple cutoff.
By `GTMD.trace_mul_regularQuarkDiracMatrix`, half the trace with a Dirac insertion `Γ`
equals `GTMD.regularQuarkCorrelator` with spin insertion `γ⁰ Γ`; the forward Fourier formula
is `trace_mul_regularQuarkDiracMatrix_eq_fourier`.
The general theorems `GTMD.eq_regularQuarkDiracMatrix_iff`,
`GTMD.regularQuarkDiracMatrix_gaugeLink_smul` and `GTMD.regularQuarkDiracMatrix_swap` apply
directly at equal momenta, giving uniqueness by trace projections, gauge invariance and the
state-exchange law. For equal states, `conjTranspose_regularQuarkDiracMatrix` proves Dirac
hermiticity `Φ† = γ⁰ Φ γ⁰`.

For states `v` and `u` of the same momentum `p`, the forward light-front parity law is
`Φ'(x, R k_T; Uv, Uu) = S Φ(x, k_T; v, u) S`, with both reflected states of momentum
`transverseIsometry R p`. Here `R` is the transverse reflection with unit normal `n`,
`S` is the matrix of `transverseReflectionSpin n`, and `U` intertwines the state
translations. The transformed fields and links define `Φ'`, with the same link path
and cutoff as `Φ`. Import `GTMD.Correlator.Parity` for
`GTMD.regularQuarkDiracMatrix_lightFrontParity`, applied with `p' := p`.

## References

* A. Bacchetta et al., *Semi-inclusive deep inelastic scattering at small transverse momentum*,
  JHEP 02 (2007) 093, §3.
* C. Lorcé and B. Pasquini, *Structure analysis of the generalized correlator of quark and gluon
  for a spin-1/2 target*, JHEP 09 (2013) 138, §3.2, for light-front parity.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.TMD

open MeasureTheory Lorentz.Vector Fermion Fermion.Dirac LightFront
open scoped InnerProductSpace Matrix

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  (W : GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)
  (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C)
  (f : Flavor) (L : LinkPath)
  {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p : Lorentz.Vector}
  (Λ : ℝ) (v u : MomentumEigenstate T p)

local notation "mat" => LinearMap.toMatrix chiralBasis chiralBasis
local notation "g₀" => mat (gamma (Sum.inl 0))

variable (h : ∀ A, Integrable (GTMD.quarkLightFrontProfile W ρ ψ A f L Λ v u))

/-- At fixed external momentum `p`, an entry of `Φ γ⁰` has Fourier phase
`exp(i (x p⁺ z⁻ - k_T · z_T))` and the color pairing of the corresponding ket and bra
spin components at the two light-front endpoints. -/
theorem regularQuarkDiracMatrix_mul_gamma_inl_zero_apply_eq_integral (x : ℝ) (kT : GTMD.Transverse)
    (i j : Fin 4) :
    (GTMD.regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT * g₀) i j =
      (8 * (Real.pi : ℂ) ^ 3)⁻¹ * ∫ z : ℝ × GTMD.Transverse,
        let a := ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2))
        let b := ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)
        Complex.exp (↑(x * plusComponent p * z.1 - ⟪kT, z.2⟫_ℝ) * Complex.I) *
          ⟪ψ f a v.val (chiralBasis.coord j),
            ρ (W.pathLink (L.cutoffPath (ofLightFront 0 1 0) Λ a b))
              (ψ f b u.val (chiralBasis.coord i))⟫_ℂ := by
  rw [GTMD.regularQuarkDiracMatrix_mul_gamma_inl_zero,
    GTMD.regularQuarkSpinMatrix_apply_eq_integral, ← two_smul ℝ p,
    inv_smul_smul₀ two_ne_zero]

/-- Half the trace with a Dirac insertion `Γ` is the forward Fourier transform of the profile
with spin insertion `γ⁰ Γ`, normalization `1/(16π³)` and longitudinal parton momentum `x p⁺`. -/
theorem trace_mul_regularQuarkDiracMatrix_eq_fourier (Γ : Module.End ℂ Dirac) (x : ℝ)
    (kT : GTMD.Transverse) :
    (2 : ℂ)⁻¹ * Matrix.trace (mat Γ * GTMD.regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT) =
      (16 * (Real.pi : ℂ) ^ 3)⁻¹ * GTMD.lightFrontFourier (x * plusComponent p) kT
        (GTMD.quarkLightFrontProfile W ρ ψ (gamma (Sum.inl 0) * Γ) f L Λ v u) := by
  rw [GTMD.trace_mul_regularQuarkDiracMatrix, GTMD.regularQuarkCorrelator_def,
    ← two_smul ℝ p, inv_smul_smul₀ two_ne_zero]

/-- For equal bra and ket, the forward correlator obeys Dirac hermiticity. -/
theorem conjTranspose_regularQuarkDiracMatrix
    (hv : ∀ A, Integrable (GTMD.quarkLightFrontProfile W ρ ψ A f L Λ v v))
    (x : ℝ) (kT : GTMD.Transverse) :
    (GTMD.regularQuarkDiracMatrix W ρ ψ f L Λ v v hv x kT)ᴴ =
      g₀ * GTMD.regularQuarkDiracMatrix W ρ ψ f L Λ v v hv x kT * g₀ := by
  have hs := congrArg (fun M => g₀ * M * g₀)
    (GTMD.regularQuarkDiracMatrix_swap W ρ ψ f L Λ v v hv x kT)
  simp only [← mul_assoc, toMatrix_gamma_inl_zero_mul_self, one_mul] at hs
  rw [mul_assoc _ g₀ g₀, toMatrix_gamma_inl_zero_mul_self, mul_one] at hs
  exact hs.symm

end EpsilonEridani.Particles.Parton.TMD
