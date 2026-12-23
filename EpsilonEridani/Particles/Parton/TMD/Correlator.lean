/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.DiracMatrix

/-!
# The forward unintegrated quark correlator

The forward Dirac correlator `Φ`, `TMD.regularQuarkDiracMatrix`, is the
equal-hadron-momentum specialization of `GTMD.regularQuarkDiracMatrix`. Its normalization
is `1/(2π)³` as in Bacchetta et al.,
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
open scoped InnerProductSpace ComplexConjugate Matrix

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  (W : GaugeLink Lorentz.Vector G) (ρ : G →* C ≃ₗᵢ[ℂ] C)
  (ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C)
  (f : Flavor) (L : LinkPath)
  {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p : Lorentz.Vector}
  (Λ : ℝ) (v u : MomentumEigenstate T p)

local notation "mat" => LinearMap.toMatrix chiralBasis chiralBasis
local notation "g₀" => mat (gamma (Sum.inl 0))

/-- The forward Dirac quark correlator `Φ` between states of the same momentum, normalized
as in Bacchetta et al. so half the trace with a Dirac insertion gives the scalar projection. -/
def regularQuarkDiracMatrix
    (h : ∀ A, Integrable (GTMD.quarkLightFrontProfile W ρ ψ A f L Λ v u))
    (x : ℝ) (kT : GTMD.Transverse) : Matrix (Fin 4) (Fin 4) ℂ :=
  GTMD.regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT

variable (h : ∀ A, Integrable (GTMD.quarkLightFrontProfile W ρ ψ A f L Λ v u))

theorem regularQuarkDiracMatrix_def (x : ℝ) (kT : GTMD.Transverse) :
    regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT =
      GTMD.regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT := (rfl)

/-- Right multiplication by `γ⁰` recovers the forward spin matrix. -/
theorem regularQuarkDiracMatrix_mul_gamma_inl_zero (x : ℝ) (kT : GTMD.Transverse) :
    regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT * g₀ =
      GTMD.regularQuarkSpinMatrix W ρ ψ f L Λ v u h x kT := by
  rw [regularQuarkDiracMatrix_def, GTMD.regularQuarkDiracMatrix_mul_gamma_inl_zero]

/-- Half the trace with a Dirac insertion `Γ` gives the scalar forward projection. -/
theorem trace_mul_regularQuarkDiracMatrix (Γ : Module.End ℂ Dirac) (x : ℝ)
    (kT : GTMD.Transverse) :
    (2 : ℂ)⁻¹ * Matrix.trace (mat Γ * regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT) =
      GTMD.regularQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) f L Λ v u (h _) x kT := by
  rw [regularQuarkDiracMatrix_def, GTMD.trace_mul_regularQuarkDiracMatrix]

/-- The scalar Dirac projections uniquely characterize the forward Dirac correlator. -/
theorem eq_regularQuarkDiracMatrix_iff (M : Matrix (Fin 4) (Fin 4) ℂ) (x : ℝ)
    (kT : GTMD.Transverse) :
    M = regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT ↔
      ∀ Γ : Module.End ℂ Dirac, (2 : ℂ)⁻¹ * Matrix.trace (mat Γ * M) =
        GTMD.regularQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) f L Λ v u (h _) x kT := by
  rw [regularQuarkDiracMatrix_def, GTMD.eq_regularQuarkDiracMatrix_iff]

/-- Taking the Hermitian adjoint exchanges the two states and conjugates by `γ⁰`. -/
theorem regularQuarkDiracMatrix_swap (x : ℝ) (kT : GTMD.Transverse) :
    (regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT)ᴴ =
      g₀ * regularQuarkDiracMatrix W ρ ψ f L Λ u v
        (GTMD.integrable_quarkLightFrontProfile_swap_of_forall W ρ ψ f L Λ v u h) x kT * g₀ := by
  simpa only [regularQuarkDiracMatrix_def] using
    GTMD.regularQuarkDiracMatrix_swap W ρ ψ f L Λ v u h x kT

/-- For equal bra and ket, the forward Dirac correlator obeys `Φ† = γ⁰ Φ γ⁰`. -/
theorem regularQuarkDiracMatrix_conjTranspose
    (hv : ∀ A, Integrable (GTMD.quarkLightFrontProfile W ρ ψ A f L Λ v v))
    (x : ℝ) (kT : GTMD.Transverse) :
    (regularQuarkDiracMatrix W ρ ψ f L Λ v v hv x kT)ᴴ =
      g₀ * regularQuarkDiracMatrix W ρ ψ f L Λ v v hv x kT * g₀ := by
  simpa only [regularQuarkDiracMatrix_def] using
    GTMD.regularQuarkDiracMatrix_conjTranspose W ρ ψ f L Λ v hv x kT

/-- The forward Dirac correlator is invariant under simultaneous gauge transformation of
the link and quark fields. -/
@[simp]
theorem regularQuarkDiracMatrix_gaugeLink_smul (Ω : Lorentz.Vector → G) (x : ℝ)
    (kT : GTMD.Transverse) :
    regularQuarkDiracMatrix (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      f L Λ v u (fun A => GTMD.integrable_quarkLightFrontProfile_gaugeLink_smul
        W ρ ψ A f L Λ v u (h A) Ω) x kT =
      regularQuarkDiracMatrix W ρ ψ f L Λ v u h x kT := by
  simpa only [regularQuarkDiracMatrix_def] using
    GTMD.regularQuarkDiracMatrix_gaugeLink_smul W ρ ψ f L Λ v u h Ω x kT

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
  rw [regularQuarkDiracMatrix_mul_gamma_inl_zero, GTMD.regularQuarkSpinMatrix_apply_eq_integral, hp]

end EpsilonEridani.Particles.Parton.TMD
