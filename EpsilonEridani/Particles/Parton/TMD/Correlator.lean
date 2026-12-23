/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The forward unintegrated quark correlator

The Dirac-matrix-valued correlator at fixed momentum fraction `x` and transverse parton
momentum `k_T` is reconstructed from the scalar spin insertions of the existing off-forward
correlator, evaluated between states of the same momentum. The spin matrix has open chiral
indices in the order ket, bra. Multiplication on the right by `γ⁰` gives the Dirac correlator
`Φ` with the Dirac adjoint on the barred field. In the normalization of the off-forward
correlator, the projected correlator is `Tr(Γ Φ)` for any Dirac insertion `Γ`. Thus `Φ`
includes the factor `1/2` of the scalar projections (the Fourier normalization is `1/(16π³)`).

The gauge link is taken along an explicit path at finite staple cutoff. The construction is
for integrable light-front profiles in the external classical gauge-link model. It describes
the unsubtracted correlator, prior to rapidity subtraction and renormalisation.

## References

* A. Bacchetta et al., *Semi-inclusive deep inelastic scattering at small transverse momentum*,
  JHEP 02 (2007) 093, §3.
* S. Meissner, A. Metz and M. Schlegel, *Generalized parton correlation functions for a spin-1/2
  hadron*, JHEP 08 (2009) 056, for the scalar projections and normalization shared with GTMDs.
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
local notation "E[" i "," j "]" =>
  LinearEquiv.symm (LinearMap.toMatrix chiralBasis chiralBasis) (Matrix.single i j (1 : ℂ))

/-- The forward quark spin matrix, with entry `i,j` given by the Fourier transform of
`⟨ψ_j(-z/2), W ψ_i(z/2)⟩` between bra `v` and ket `u`. Both states have the same momentum `p`.
The matrix equals `Φ γ⁰`, so its diagonal-state form is Hermitian in the chiral basis. -/
def regularQuarkSpinMatrix
    (h : ∀ A, Integrable (GTMD.quarkLightFrontProfile W ρ ψ A f L Λ v u))
    (x : ℝ) (kT : GTMD.Transverse) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => GTMD.regularQuarkCorrelator W ρ ψ E[j,i] f L Λ v u (h _) x kT

variable (h : ∀ A, Integrable (GTMD.quarkLightFrontProfile W ρ ψ A f L Λ v u))

@[simp]
theorem regularQuarkSpinMatrix_apply (x : ℝ) (kT : GTMD.Transverse) (i j : Fin 4) :
    regularQuarkSpinMatrix W ρ ψ f L Λ v u h x kT i j =
      GTMD.regularQuarkCorrelator W ρ ψ E[j,i] f L Λ v u (h _) x kT := (rfl)

/-- The forward Dirac quark correlator `Φ`, with the usual `γ⁰` in the barred spinor. Its
spin projections have the normalization of `GTMD.regularQuarkCorrelator`. -/
def regularQuarkCorrelator (x : ℝ) (kT : GTMD.Transverse) : Matrix (Fin 4) (Fin 4) ℂ :=
  regularQuarkSpinMatrix W ρ ψ f L Λ v u h x kT * g₀

theorem regularQuarkCorrelator_def (x : ℝ) (kT : GTMD.Transverse) :
    regularQuarkCorrelator W ρ ψ f L Λ v u h x kT =
      regularQuarkSpinMatrix W ρ ψ f L Λ v u h x kT * g₀ := (rfl)

/-- Right multiplication by `γ⁰` recovers the spin matrix from the Dirac correlator. -/
@[simp]
theorem regularQuarkCorrelator_mul_gammaZero (x : ℝ) (kT : GTMD.Transverse) :
    regularQuarkCorrelator W ρ ψ f L Λ v u h x kT *
      !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] =
      regularQuarkSpinMatrix W ρ ψ f L Λ v u h x kT := by
  suffices regularQuarkCorrelator W ρ ψ f L Λ v u h x kT * g₀ =
      regularQuarkSpinMatrix W ρ ψ f L Λ v u h x kT by
    simpa only [gamma_toMatrix] using this
  rw [regularQuarkCorrelator_def, mul_assoc, ← LinearMap.toMatrix_mul, gamma_inl_zero_mul_self,
    LinearMap.toMatrix_one, mul_one]

private theorem profile_single (i j : Fin 4) (z : ℝ × GTMD.Transverse) :
    GTMD.quarkLightFrontProfile W ρ ψ E[i,j] f L Λ v u z =
      ⟪ψ f (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2))) v.val (chiralBasis.coord i),
        ρ (W.pathLink (L.cutoffPath (ofLightFront 0 1 0) Λ
          (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2)))
          (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2))))
          (ψ f (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)) u.val (chiralBasis.coord j))⟫_ℂ := by
  simp [GTMD.quarkLightFrontProfile_def, GTMD.quarkBilocalOfLinkPath_eq_sum,
    Matrix.single_apply, ite_and]

/-- At fixed external momentum `p`, an open spin-matrix entry has Fourier phase
`exp(i (x p⁺ z⁻ - k_T · z_T))` and the color pairing of the corresponding ket and bra
spin components at the two light-front endpoints. -/
theorem regularQuarkSpinMatrix_apply_eq_integral (x : ℝ) (kT : GTMD.Transverse)
    (i j : Fin 4) :
    regularQuarkSpinMatrix W ρ ψ f L Λ v u h x kT i j =
      (16 * (Real.pi : ℂ) ^ 3)⁻¹ * ∫ z : ℝ × GTMD.Transverse,
        let a := ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2))
        let b := ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)
        Complex.exp (↑(x * plusComponent p * z.1 - ⟪kT, z.2⟫_ℝ) * Complex.I) *
          ⟪ψ f a v.val (chiralBasis.coord j),
            ρ (W.pathLink (L.cutoffPath (ofLightFront 0 1 0) Λ a b))
              (ψ f b u.val (chiralBasis.coord i))⟫_ℂ := by
  have hp : (2⁻¹ : ℝ) • (p + p) = p := by
    rw [← two_smul ℝ p, smul_smul]
    norm_num
  simp only [regularQuarkSpinMatrix_apply, GTMD.regularQuarkCorrelator_def,
    GTMD.lightFrontFourier_def, hp, profile_single]

private theorem profile_eq_sum (A : Module.End ℂ Dirac) (z : ℝ × GTMD.Transverse) :
    GTMD.quarkLightFrontProfile W ρ ψ A f L Λ v u z =
      ∑ i, ∑ j, mat A i j * GTMD.quarkLightFrontProfile W ρ ψ E[i,j] f L Λ v u z := by
  simp only [profile_single]
  rw [GTMD.quarkLightFrontProfile_def, GTMD.quarkBilocalOfLinkPath_eq_sum]

/-- All spin projections are integrable exactly when the sixteen elementary chiral
projections are integrable. -/
theorem forall_integrable_quarkLightFrontProfile_iff :
    (∀ A, Integrable (GTMD.quarkLightFrontProfile W ρ ψ A f L Λ v u)) ↔
      ∀ i j : Fin 4, Integrable (GTMD.quarkLightFrontProfile W ρ ψ E[i,j] f L Λ v u) := by
  refine ⟨fun h i j => h _, fun h A => ?_⟩
  rw [funext (profile_eq_sum W ρ ψ f L Λ v u A)]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (h i j).const_mul _

/-- Contracting the open indices of the spin matrix recovers the scalar correlator with the
corresponding spin insertion. This holds for every Dirac endomorphism. -/
theorem trace_mul_regularQuarkSpinMatrix (A : Module.End ℂ Dirac) (x : ℝ)
    (kT : GTMD.Transverse) :
    Matrix.trace (mat A * regularQuarkSpinMatrix W ρ ψ f L Λ v u h x kT) =
      GTMD.regularQuarkCorrelator W ρ ψ A f L Λ v u (h A) x kT := by
  let phase : ℝ × GTMD.Transverse → ℂ := fun z =>
    Complex.exp (↑(x * plusComponent ((2⁻¹ : ℝ) • (p + p)) * z.1 - ⟪kT, z.2⟫_ℝ) * Complex.I)
  have hphase : Continuous phase := by fun_prop
  have hi (i j : Fin 4) : Integrable (fun z => phase z *
      (mat A i j * GTMD.quarkLightFrontProfile W ρ ψ E[i,j] f L Λ v u z)) :=
    ((h _).const_mul _).bdd_mul (c := 1) hphase.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        simp only [phase, Complex.norm_exp_ofReal_mul_I, le_refl])
  have hs (i : Fin 4) : Integrable (fun z => ∑ j, phase z *
      (mat A i j * GTMD.quarkLightFrontProfile W ρ ψ E[i,j] f L Λ v u z)) :=
    integrable_finsetSum _ fun j _ => hi i j
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, regularQuarkSpinMatrix_apply,
    GTMD.regularQuarkCorrelator_def, GTMD.lightFrontFourier_def]
  simp_rw [profile_eq_sum W ρ ψ f L Λ v u A, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hs i)]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), mul_left_comm (phase _), integral_const_mul,
    Finset.mul_sum, mul_left_comm (mat A _ _)]
  rfl

/-- The full Dirac correlator recovers the existing projected correlator for every insertion
`Γ`, using the corresponding spin insertion `γ⁰ Γ`. -/
theorem trace_mul_regularQuarkCorrelator (Γ : Module.End ℂ Dirac) (x : ℝ)
    (kT : GTMD.Transverse) :
    Matrix.trace (mat Γ * regularQuarkCorrelator W ρ ψ f L Λ v u h x kT) =
      GTMD.regularQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) f L Λ v u (h _) x kT := by
  rw [regularQuarkCorrelator_def, Matrix.trace_mul_cycle', ← mul_assoc, ← LinearMap.toMatrix_mul,
    trace_mul_regularQuarkSpinMatrix]

include h in
/-- Exchanging the bra and ket preserves integrability of all spin projections. -/
theorem integrable_quarkLightFrontProfile_swap (A : Module.End ℂ Dirac) :
    Integrable (GTMD.quarkLightFrontProfile W ρ ψ A f L Λ u v) := by
  simpa using GTMD.integrable_quarkLightFrontProfile_swap W ρ ψ (chiralAdjoint A) f L Λ v u (h _)

/-- Swapping the two states gives the Hermitian adjoint of the quark spin matrix. -/
theorem regularQuarkSpinMatrix_swap (x : ℝ) (kT : GTMD.Transverse) :
    regularQuarkSpinMatrix W ρ ψ f L Λ u v
      (integrable_quarkLightFrontProfile_swap W ρ ψ f L Λ v u h) x kT =
      (regularQuarkSpinMatrix W ρ ψ f L Λ v u h x kT)ᴴ := by
  have he (i j : Fin 4) : chiralAdjoint E[i,j] = E[j,i] := by
    apply (mat).injective
    simp [Matrix.conjTranspose_single]
  ext i j
  simp only [regularQuarkSpinMatrix_apply, Matrix.conjTranspose_apply, Complex.star_def]
  have hs := GTMD.regularQuarkCorrelator_swap W ρ ψ E[i,j] f L Λ v u (h _) x kT
  simpa only [he] using hs

/-- For equal bra and ket the forward spin matrix is Hermitian. -/
theorem isHermitian_regularQuarkSpinMatrix
    (hv : ∀ A, Integrable (GTMD.quarkLightFrontProfile W ρ ψ A f L Λ v v))
    (x : ℝ) (kT : GTMD.Transverse) :
    (regularQuarkSpinMatrix W ρ ψ f L Λ v v hv x kT).IsHermitian := by
  exact (regularQuarkSpinMatrix_swap W ρ ψ f L Λ v v hv x kT).symm

/-- Dirac hermiticity for the forward correlator: swapping the states and taking the
Hermitian adjoint is conjugation by `γ⁰`. -/
theorem regularQuarkCorrelator_swap (x : ℝ) (kT : GTMD.Transverse) :
    (regularQuarkCorrelator W ρ ψ f L Λ v u h x kT)ᴴ =
      g₀ * regularQuarkCorrelator W ρ ψ f L Λ u v
        (integrable_quarkLightFrontProfile_swap W ρ ψ f L Λ v u h) x kT * g₀ := by
  rw [regularQuarkCorrelator_def, Matrix.conjTranspose_mul, ← Module.End.toMatrix_chiralAdjoint,
    chiralAdjoint_gamma_inl_zero,
    ← regularQuarkSpinMatrix_swap W ρ ψ f L Λ v u h x kT,
    mul_assoc, gamma_toMatrix, regularQuarkCorrelator_mul_gammaZero]

/-- The diagonal-state Dirac correlator obeys `Φ† = γ⁰ Φ γ⁰`. -/
theorem regularQuarkCorrelator_conjTranspose
    (hv : ∀ A, Integrable (GTMD.quarkLightFrontProfile W ρ ψ A f L Λ v v))
    (x : ℝ) (kT : GTMD.Transverse) :
    (regularQuarkCorrelator W ρ ψ f L Λ v v hv x kT)ᴴ =
      g₀ * regularQuarkCorrelator W ρ ψ f L Λ v v hv x kT * g₀ :=
  regularQuarkCorrelator_swap W ρ ψ f L Λ v v hv x kT

/-- The complete set of scalar Dirac projections characterizes the open-index correlator. -/
theorem eq_regularQuarkCorrelator_iff (M : Matrix (Fin 4) (Fin 4) ℂ) (x : ℝ)
    (kT : GTMD.Transverse) :
    M = regularQuarkCorrelator W ρ ψ f L Λ v u h x kT ↔
      ∀ Γ : Module.End ℂ Dirac, Matrix.trace (mat Γ * M) =
        GTMD.regularQuarkCorrelator W ρ ψ (gamma (Sum.inl 0) * Γ) f L Λ v u (h _) x kT := by
  rw [Matrix.ext_iff_trace_mul_left]
  simp_rw [← trace_mul_regularQuarkCorrelator W ρ ψ f L Λ v u h]
  exact (mat).surjective.forall

/-- The Dirac correlator is gauge invariant under simultaneous transformation of the link
and the quark fields. -/
@[simp]
theorem regularQuarkCorrelator_gaugeLink_smul (Ω : Lorentz.Vector → G) (x : ℝ)
    (kT : GTMD.Transverse) :
    regularQuarkCorrelator (Ω • W) ρ
      (fun f z => (LinearMap.llcomp ℂ _ _ _ (ρ (Ω z)).toLinearEquiv.toLinearMap).comp (ψ f z))
      f L Λ v u (fun A => GTMD.integrable_quarkLightFrontProfile_gaugeLink_smul
        W ρ ψ A f L Λ v u (h A) Ω) x kT =
      regularQuarkCorrelator W ρ ψ f L Λ v u h x kT := by
  apply (eq_regularQuarkCorrelator_iff W ρ ψ f L Λ v u h _ x kT).2
  intro Γ
  rw [trace_mul_regularQuarkCorrelator]
  exact GTMD.regularQuarkCorrelator_gaugeLink_smul W ρ ψ _ f L Λ v u (h _) Ω x kT

end EpsilonEridani.Particles.Parton.TMD
