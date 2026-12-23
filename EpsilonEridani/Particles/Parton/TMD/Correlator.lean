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
states of equal hadron momentum. Its normalization is `1/(2π)³` as in Bacchetta et al.,
so `Φ^[Γ] = (1/2) Tr(Γ Φ)`. The spin matrix `Φ γ⁰` has open chiral indices in ket,
bra order. Its entries have the forward Fourier phase with parton plus momentum `x p⁺`.

The construction describes the unsubtracted correlator of integrable light-front profiles
with an explicit gauge-link path and finite staple cutoff. Hermiticity and gauge invariance
follow from the general GTMD matrix theorems.

## References

* A. Bacchetta et al., *Semi-inclusive deep inelastic scattering at small transverse momentum*,
  JHEP 02 (2007) 093, §3.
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

/-- The forward Dirac quark correlator `Φ`, with equal external hadron momenta and an
explicit link path at finite staple cutoff. -/
def regularQuarkDiracMatrix (x : ℝ) (kT : GTMD.Transverse) : Matrix (Fin 4) (Fin 4) ℂ :=
  GTMD.regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT

theorem regularQuarkDiracMatrix_def (x : ℝ) (kT : GTMD.Transverse) :
    regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT =
      GTMD.regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT := (rfl)

/-- At fixed external momentum `p`, an entry of `Φ γ⁰` has Fourier phase
`exp(i (x p⁺ z⁻ - k_T · z_T))` and the color pairing of the corresponding ket and bra
spin components at the two light-front endpoints. -/
theorem regularQuarkDiracMatrix_mul_gamma_inl_zero_apply_eq_integral (x : ℝ) (kT : GTMD.Transverse)
    (i j : Fin 4) :
    (regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT * g₀) i j =
      (8 * (Real.pi : ℂ) ^ 3)⁻¹ * ∫ z : ℝ × GTMD.Transverse,
        let a := ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2))
        let b := ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)
        Complex.exp (↑(x * plusComponent p * z.1 - ⟪kT, z.2⟫_ℝ) * Complex.I) *
          ⟪ψ f a v.val (chiralBasis.coord j),
            ρ (W.pathLink (L.cutoffPath (ofLightFront 0 1 0) Λ a b))
              (ψ f b u.val (chiralBasis.coord i))⟫_ℂ := by
  have hp : (2⁻¹ : ℝ) • (p + p) = p := by
    rw [← two_smul ℝ p, smul_smul]
    norm_num
  simp only [regularQuarkDiracMatrix_def, gamma_toMatrix,
    GTMD.regularQuarkDiracMatrix_mul_gamma_inl_zero,
    GTMD.regularQuarkSpinMatrix_apply_eq_integral, hp]

/-- For equal bra and ket, the forward correlator obeys Dirac hermiticity. -/
theorem conjTranspose_regularQuarkDiracMatrix
    (hv : ∀ A, Integrable (GTMD.quarkLightFrontProfile W ρ ψ A f L Λ v v))
    (x : ℝ) (kT : GTMD.Transverse) :
    (regularQuarkDiracMatrix W ρ ψ f L Λ v v hv x kT)ᴴ =
      g₀ * regularQuarkDiracMatrix W ρ ψ f L Λ v v hv x kT * g₀ := by
  have hg : g₀ * g₀ = 1 := by
    rw [← LinearMap.toMatrix_mul, gamma_inl_zero_mul_self, LinearMap.toMatrix_one]
  have hs := congrArg (fun M => g₀ * M * g₀)
    (GTMD.regularQuarkDiracMatrix_swap W ρ ψ f L Λ v v hv x kT)
  simpa only [regularQuarkDiracMatrix_def, ← mul_assoc, hg, one_mul,
    mul_assoc _ g₀ g₀, mul_one] using hs.symm

end EpsilonEridani.Particles.Parton.TMD
