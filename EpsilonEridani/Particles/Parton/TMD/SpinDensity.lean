/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.PositiveDefinite
public import EpsilonEridani.Particles.Parton.GTMD.Correlator.SpectatorModel
public import EpsilonEridani.Particles.Parton.TMD.Positivity
public import EpsilonEridani.Particles.Parton.TMD.TimeReversal
import Physlib.Relativity.PauliMatrices.SelfAdjoint
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Positivity of the leading-twist spin-density matrix of the quark correlator

The leading-twist quark TMDs of a spin-half target are the coefficients of the parametrization
`TMD.LeadingTwistProjection.parametrization` of the three projections `γ⁺`, `γ⁺γ⁵` and `iσ^{t+}γ⁵`
of the forward quark correlator. `EpsilonEridani.Particles.Parton.TMD.Positivity` arranges eight
values of these functions into the matrix `TMD.LeadingTwistTMD.spinDensityMatrix` of Bacchetta,
Boglione, Henneman and Mulders and derives the bounds among them from its positive semidefiniteness.
This module proves the positive semidefiniteness for the values that are projected out of a
correlator with a finite limit at light-cone infinity,
`TMD.LeadingTwistTMD.posSemidef_spinDensityMatrix_of_isCutoffLimit`, so that every bound of that
module holds for them.

The argument has three steps.

* The forward spin matrix of the correlator, with open hadron and Dirac indices, is positive
  semidefinite when the legs of the gauge link have been taken to light-cone infinity
  (`GTMD.IsCutoffLimit.posSemidef_lightFrontFourier`).
* The spin insertions `γ⁰ Γ` of the three projections couple only the two good light-cone components
  of the quark field, one of each chirality, and on them they are `√2` times the chirality matrices
  of `TMD.LeadingTwistProjection.chiralityMatrix`
  (`TMD.LeadingTwistProjection.toMatrix_spinInsertion`). This derives from the gamma matrices the
  chirality matrices that `EpsilonEridani.Particles.Parton.TMD.Positivity` posits.
* The contractions with the target spin-density matrices `½ (1 + S · σ)` and the chirality matrices
  determine a matrix on the product of the target-spin and chirality spaces
  (`TMD.eq_of_forall_trace_kronecker_chiralityMatrix_mul_eq`). The spin-density matrix of the TMDs
  is therefore a positive multiple of a transposed principal submatrix of the spin matrix of the
  correlator.

The theorem is conditional. Its hypotheses are translation covariance along the null plane, flatness
of the gauge link at light-cone infinity, and convergence of the correlator as the cutoff of the
legs is removed. The last one fails for a correlator with a rapidity divergence, such as the
unsubtracted light-cone correlator of quantum chromodynamics, for which the theorem gives no bound.
It makes no statement about distributions defined with a rapidity regulator, a subtraction or a
renormalization, which need not preserve positivity.

The hypotheses hold for the spectator model of
`EpsilonEridani.Particles.Parton.GTMD.Correlator.SpectatorModel`, whose staple does not become
trivial in the limit, and
`TMD.LeadingTwistTMD.posSemidef_spinDensityMatrix_iff_exists_spectatorModel` shows that at a given
`(x, k_T)` the model takes every set of values with a positive-semidefinite matrix, including
non-zero T-odd ones.

## Main definitions

* `TMD.LeadingTwistProjection.spinInsertion`: the spin insertion `γ⁰ Γ` of a projection.

## Main results

* `TMD.LeadingTwistProjection.toMatrix_spinInsertion`: its matrix in the chiral basis.
* `TMD.eq_of_forall_trace_kronecker_chiralityMatrix_mul_eq`: the projections determine the matrix.
* `TMD.LeadingTwistTMD.posSemidef_spinDensityMatrix_of_isCutoffLimit`: the spin-density matrix of
  the TMDs projected out of the correlator is positive semidefinite.
* `TMD.LeadingTwistTMD.posSemidef_spinDensityMatrix_iff_exists_spectatorModel`: the values with a
  positive-semidefinite matrix are exactly those of the spectator model.

## References

* A. Bacchetta, M. Boglione, A. Henneman and P. J. Mulders, *Bounds on transverse momentum dependent
  distribution and fragmentation functions*, Phys. Rev. Lett. **85** (2000) 712,
  arXiv:hep-ph/9912490.
* A. Bacchetta et al., *Semi-inclusive deep inelastic scattering at small transverse momentum*,
  JHEP 02 (2007) 093, arXiv:hep-ph/0611265, §3.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.TMD

open Fermion Fermion.Dirac LightFront Filter Topology LinearMap.BilinForm.LightConeBasis
open GTMD (Transverse)
open scoped Matrix ComplexOrder ComplexStarModule Kronecker

local notation "mat" => LinearMap.toMatrix chiralBasis chiralBasis

/-- The spin-density matrix `½ (1 + S · σ)` of the target, `S = (S_T, S_L)`. -/
local notation "ρ[" SL "," ST "]" =>
  (1 / 2 : ℂ) • (1 + PauliMatrix.vectorMatrix ![(ST : Transverse) 0, (ST : Transverse) 1, SL])

namespace LeadingTwistProjection

/-! ### The chirality matrices from the Dirac matrices -/

/-- The spin insertion `γ⁰ Γ` of a leading-twist projection, with `Γ` the Dirac structure `γ⁺`,
`γ⁺γ⁵` or `iσ^{t+}γ⁵` of `GTMD.leadingTwistProjections` along the `z`-axis. The transverse direction
`t` enters only the tensor structure. -/
def spinInsertion (P : LeadingTwistProjection) (t : Transverse) : Module.End ℂ Dirac :=
  gamma (Sum.inl 0) *
    GTMD.leadingTwistProjections (minkowskiAxis 2) (ofLightFront 0 0 t) 0 P.leadingTwistIndex

theorem spinInsertion_def (P : LeadingTwistProjection) (t : Transverse) :
    P.spinInsertion t = gamma (Sum.inl 0) *
      GTMD.leadingTwistProjections (minkowskiAxis 2) (ofLightFront 0 0 t) 0 P.leadingTwistIndex :=
  (rfl)

/-- The chiral matrix of `γ · z` for a vector `z` with `z⁺ = 0`, `z⁻ = b` and transverse part
`t`. -/
private theorem toMatrix_gammaMatrix_ofLightFront (b : ℝ) (t : Transverse) :
    mat (gammaMatrix (ofLightFront 0 b t)) =
      !![0, 0, ((√2 * b : ℝ) : ℂ), -(t 0 - t 1 * Complex.I);
        0, 0, -(t 0 + t 1 * Complex.I), 0;
        0, t 0 - t 1 * Complex.I, 0, 0;
        t 0 + t 1 * Complex.I, ((√2 * b : ℝ) : ℂ), 0, 0] := by
  have hs : √2 * b = b / √2 + b / √2 := by
    field_simp
    rw [Real.sq_sqrt zero_le_two]
    ring
  rw [gammaMatrix_eq_sum, hs]
  simp only [Fintype.sum_sum_type, Fin.sum_univ_three, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, map_add, ← Complex.coe_smul, map_smul, gamma_toMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **The chirality matrices are the good components of the Dirac structures.** In the chiral basis
the spin insertion `γ⁰ Γ` of a leading-twist projection couples only the two good light-cone
components, the third basis vector (right-handed, chirality `λ = +`) and the second (left-handed,
`λ = -`), and there it is `√2` times the chirality matrix `chiralityMatrix`. -/
theorem toMatrix_spinInsertion (P : LeadingTwistProjection) (t : Transverse) :
    mat (P.spinInsertion t) = ((√2 : ℝ) : ℂ) •
      !![0, 0, 0, 0;
        0, P.chiralityMatrix t 1 1, P.chiralityMatrix t 1 0, 0;
        0, P.chiralityMatrix t 0 1, P.chiralityMatrix t 0 0, 0;
        0, 0, 0, 0] := by
  have ht : (minkowskiAxis (2 : Fin 3)).plus (ofLightFront 0 0 t) = 0 := by
    refine ((minkowskiAxis 2).mem_transverse_iff.1 ?_).1
    rw [mem_transverse_minkowskiAxis_iff]
    simp
  have hσ := I_smul_sigmaMatrix_eq_gammaMatrix_nMinus_mul_gammaMatrix_of_plus_eq_zero
    (minkowskiAxis 2) ht
  rw [minkowskiAxis_two_nMinus_eq_ofLightFront] at hσ
  rw [spinInsertion_def]
  cases P <;>
    simp only [leadingTwistIndex_vector, leadingTwistIndex_axial, leadingTwistIndex_tensor,
      GTMD.leadingTwistProjections_zero, GTMD.leadingTwistProjections_one,
      GTMD.leadingTwistProjections_two, hσ, minkowskiAxis_two_nMinus_eq_ofLightFront,
      LinearMap.toMatrix_mul, gamma5_toMatrix, toMatrix_gammaMatrix_ofLightFront,
      gamma_toMatrix] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, PauliMatrix.vectorMatrix, Fin.sum_univ_three,
      PauliMatrix.pauliMatrix, Matrix.vecMul_diagonal]
  ring

end LeadingTwistProjection

/-! ### The projections determine the matrix -/

/-- A linear functional on the `2 × 2` matrices that vanishes on the Pauli matrices is zero. -/
private theorem eq_zero_of_pauliMatrix {φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ}
    (h : ∀ μ, φ (PauliMatrix.pauliMatrix μ) = 0) : φ = 0 := by
  have hsa (A : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) : φ A = 0 := by
    rw [← PauliMatrix.sum_pauliCoeff A]
    simp only [AddSubgroup.val_finsetSum, selfAdjoint.val_smul, PauliMatrix.pauliSelfAdjoint,
      map_sum, LinearMap.map_smul_of_tower, h, smul_zero, Finset.sum_const_zero]
  ext1 M
  rw [← realPart_add_I_smul_imaginaryPart M, map_add, map_smul, hsa, hsa, smul_zero, add_zero,
    LinearMap.zero_apply]

/-- A linear functional that vanishes on the chirality matrices is zero. -/
private theorem eq_zero_of_chiralityMatrix {φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ}
    (h : ∀ (P : LeadingTwistProjection) t, φ (P.chiralityMatrix t) = 0) : φ = 0 := by
  have h1 := h .tensor (EuclideanSpace.single 0 1)
  have h2 := h .tensor (EuclideanSpace.single 1 1)
  simp only [LeadingTwistProjection.chiralityMatrix_tensor, map_neg, neg_eq_zero,
    PauliMatrix.vectorMatrix, Fin.sum_univ_three] at h1 h2
  refine eq_zero_of_pauliMatrix fun μ => ?_
  rcases μ with μ | μ <;> fin_cases μ
  · simpa [PauliMatrix.pauliMatrix_inl_zero_eq_one] using h .vector 0
  · simpa using h1
  · simpa using h2
  · simpa using h .axial 0

/-- A linear functional that vanishes on the target spin-density matrices is zero. -/
private theorem eq_zero_of_spinDensity {φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ}
    (h : ∀ SL ST, φ (ρ[SL,ST]) = 0) : φ = 0 := by
  have h0 := h 0 0
  have h1 := h 0 (EuclideanSpace.single 0 1)
  have h2 := h 0 (EuclideanSpace.single 1 1)
  have h3 := h 1 0
  simp only [PauliMatrix.vectorMatrix, Fin.sum_univ_three, map_smul, map_add] at h0 h1 h2 h3
  have h1' : φ 1 = 0 := by simpa using h0
  refine eq_zero_of_pauliMatrix fun μ => ?_
  rcases μ with μ | μ <;> fin_cases μ
  · simpa [PauliMatrix.pauliMatrix_inl_zero_eq_one] using h1'
  · simpa [h1'] using h1
  · simpa [h1'] using h2
  · simpa [h1'] using h3

/-- **A spin-density matrix is determined by its leading-twist projections**: two matrices on the
product of the target-spin and quark-chirality spaces are equal if their contractions with every
target spin-density matrix and every chirality matrix agree. -/
theorem eq_of_forall_trace_kronecker_chiralityMatrix_mul_eq
    {X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (h : ∀ (P : LeadingTwistProjection) (SL : ℝ) (ST t : Transverse),
      ((ρ[SL,ST]ᵀ ⊗ₖ P.chiralityMatrix t) * X).trace =
        ((ρ[SL,ST]ᵀ ⊗ₖ P.chiralityMatrix t) * Y).trace) : X = Y := by
  rw [← sub_eq_zero]
  let B : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
    LinearMap.mk₂ ℂ (fun N M => ((Nᵀ ⊗ₖ M) * (X - Y)).trace)
      (by intros; simp [Matrix.add_kronecker, add_mul]) (by intros; simp [Matrix.smul_kronecker])
      (by intros; simp [Matrix.kronecker_add, add_mul]) (by intros; simp [Matrix.kronecker_smul])
  have hB : B = 0 := by
    refine LinearMap.ext fun N => eq_zero_of_chiralityMatrix fun P t => ?_
    have hP : B.flip (P.chiralityMatrix t) = 0 := eq_zero_of_spinDensity fun SL ST => by
      simp only [B, LinearMap.flip_apply, LinearMap.mk₂_apply, mul_sub, Matrix.trace_sub, h,
        sub_self]
    exact LinearMap.congr_fun hP N
  ext ⟨i, k⟩ ⟨j, l⟩
  have := LinearMap.congr_fun₂ hB (Matrix.single i j 1) (Matrix.single l k 1)
  simpa [B, Matrix.single_kronecker_single, Matrix.trace_single_mul] using this

/-! ### Positivity -/

/-- The good components of the quark field, one of each chirality, in the row and column index of
the spin matrix of the correlator. -/
private def goodIndex (i : Fin 2 × Fin 2) : Fin 2 × Fin 4 := (i.1, ![2, 1] i.2)

/-- The normalization of the spin-density matrix relative to the correlator. -/
private def correlatorNorm : ℝ := 2 * (16 * Real.pi ^ 3)⁻¹ * √2

private theorem correlatorNorm_pos : 0 < correlatorNorm := by unfold correlatorNorm; positivity

/-- A projection of a correlator with spin matrix `Q`, bra index first, as the contraction of the
good components of `Q`. -/
private theorem sum_mul_sum_toMatrix_spinInsertion_eq_trace
    (Q : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) (P : LeadingTwistProjection) (SL : ℝ)
    (ST t : Transverse) :
    2 * ∑ s, ∑ s', ρ[SL,ST] s s' * ((16 * (Real.pi : ℂ) ^ 3)⁻¹ *
        ∑ i, ∑ j, mat (P.spinInsertion t) i j * Q (s', i) (s, j)) =
      ((ρ[SL,ST]ᵀ ⊗ₖ P.chiralityMatrix t) *
        correlatorNorm • (Q.submatrix goodIndex goodIndex)ᵀ).trace := by
  rw [P.toMatrix_spinInsertion]
  simp only [goodIndex, correlatorNorm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_four, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.smul_apply, Complex.real_smul,
    smul_eq_mul]
  simp
  ring

section Positivity

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  {W : GaugeLink Lorentz.Vector G} {ρ : G →* C ≃ₗᵢ[ℂ] C}
  {ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C} {f : Flavor} {L : LinkPath}
  {T : Representation ℂ (Multiplicative Lorentz.Vector) H}
  {τ : ℝ × Transverse → C →ₗᵢ[ℂ] C} {p : Lorentz.Vector}
  {v : Fin 2 → MomentumEigenstate T p}
  {F : ℝ × Transverse → Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}

/-- **The spin-density matrix of a quark correlator with a finite limit at light-cone infinity is
positive semidefinite.** Let `v` be a pair
of target states of momentum `p`, the helicity states `+` and `-`, and let the correlator between
them converge as the cutoff `Λ` of the gauge link is removed. If `a` are the values at `(x, k_T)` of
the eight leading-twist TMDs, that is, if for every spin `(S_L, S_T)` the three projections of the
limiting correlator in the target state with spin-density matrix `½ (1 + S · σ)` are those of
`LeadingTwistProjection.parametrization`, then the matrix `spinDensityMatrix M kT a` is positive
semidefinite. For `L` one of the staples this includes the T-odd functions. The bounds of
`EpsilonEridani.Particles.Parton.TMD.Positivity` follow, each from this matrix. -/
theorem LeadingTwistTMD.posSemidef_spinDensityMatrix_of_isCutoffLimit
    (h : GTMD.IsCutoffLimit W ρ ψ f L v F) (hcov : GTMD.IsNullPlaneCovariant W ρ ψ f T τ)
    (hflat : L.IsAsymptoticallyFlat W ρ (ofLightFront 0 1 0)
      (Set.range fun z : ℝ × Transverse => ofLightFront 0 z.1 z.2))
    {M x : ℝ} {kT : Transverse} {a : LeadingTwistTMD → ℝ}
    (ha : ∀ (P : LeadingTwistProjection) (SL : ℝ) (ST t : Transverse),
      Tendsto (fun Λ => ∑ s, ∑ s', ρ[SL,ST] s s' *
        GTMD.regularQuarkCorrelator W ρ ψ (P.spinInsertion t) f L Λ (v s') (v s)
          (h.integrable Λ s' s _) x kT) atTop
        (𝓝 ((P.parametrization M kT a SL ST t : ℝ) : ℂ))) :
    (spinDensityMatrix M kT a).PosSemidef := by
  let Q : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
    Matrix.of fun a b => GTMD.lightFrontFourier (x * Lorentz.Vector.plusComponent p) kT fun z =>
      F z a b
  have hD : (spinDensityMatrix M kT a).submatrix finProdFinEquiv finProdFinEquiv =
      correlatorNorm • (Q.submatrix goodIndex goodIndex)ᵀ := by
    refine eq_of_forall_trace_kronecker_chiralityMatrix_mul_eq fun P SL ST t => ?_
    have hP := tendsto_nhds_unique (ha P SL ST t) (tendsto_finsetSum _ fun s _ =>
      tendsto_finsetSum _ fun s' _ =>
        (h.tendsto_regularQuarkCorrelator (P.spinInsertion t) s' s x kT).const_mul _)
    rw [LeadingTwistProjection.trace_kronecker_mul_spinDensityMatrix, Complex.ofReal_mul, hP,
      ← sum_mul_sum_toMatrix_spinInsertion_eq_trace, Complex.ofReal_ofNat]
    simp only [Q, Matrix.of_apply]
  refine (Matrix.posSemidef_submatrix_equiv (finProdFinEquiv (m := 2) (n := 2))).1 ?_
  rw [hD]
  exact ((h.posSemidef_lightFrontFourier hcov hflat _ kT).submatrix goodIndex).transpose.smul
    correlatorNorm_pos.le

end Positivity

/-- The spectator amplitude with good components `w` and vanishing bad components. -/
private def goodAmplitude {E : Type*} [Zero E] (w : Fin 2 × Fin 2 → E) (c : Fin 2 × Fin 4) : E :=
  ![0, w (c.1, 1), w (c.1, 0), 0] c.2

private theorem goodAmplitude_goodIndex {E : Type*} [Zero E] (w : Fin 2 × Fin 2 → E)
    (i : Fin 2 × Fin 2) :
    goodAmplitude w (goodIndex i) = w i := by
  obtain ⟨s, i⟩ := i
  fin_cases i <;> rfl

open GTMD in
/-- **The positivity theorem is not vacuous, and nothing stronger follows from its hypotheses.** Fix
`(x, k_T)`, a target momentum `p` and a transverse displacement `q`. The spin-density matrix of the
values `a` is positive semidefinite if and only if `a` are the leading-twist TMDs at `(x, k_T)` of
the correlator `GTMD.SpectatorModel.correlator` for some spectator amplitudes `u`. One direction is
`posSemidef_spinDensityMatrix_of_isCutoffLimit`, whose hypotheses the model satisfies with a
future-pointing staple that displaces the transverse momentum by `-q`. The amplitudes in the other
direction depend on the point `(x, k_T)`: the theorem says nothing about the TMDs as functions. -/
theorem LeadingTwistTMD.posSemidef_spinDensityMatrix_iff_exists_spectatorModel
    (q : Transverse) (p : Lorentz.Vector) {M x : ℝ} {kT : Transverse} {a : LeadingTwistTMD → ℝ} :
    (spinDensityMatrix M kT a).PosSemidef ↔
      ∃ u : Fin 2 × Fin 4 → EuclideanSpace ℂ (Fin 2 × Fin 2),
        ∀ (P : LeadingTwistProjection) (SL : ℝ) (ST t : Transverse),
          Tendsto (fun Λ => ∑ s, ∑ s', ρ[SL,ST] s s' *
            SpectatorModel.correlator q p u (P.spinInsertion t) Λ s' s x kT) atTop
            (𝓝 ((P.parametrization M kT a SL ST t : ℝ) : ℂ)) := by
  refine ⟨fun h => ?_, fun ⟨u, hu⟩ => ?_⟩
  · have hr := SpectatorModel.momentumDensity_pos q p x kT
    obtain ⟨w, hw⟩ := Matrix.posSemidef_iff_exists_eq_gram.1
      ((h.submatrix (finProdFinEquiv (m := 2) (n := 2))).transpose.smul
        (inv_pos.2 (mul_pos correlatorNorm_pos hr)).le)
    refine ⟨goodAmplitude w, fun P SL ST t => ?_⟩
    let Q : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
      Matrix.of fun a b => (SpectatorModel.momentumDensity q p x kT : ℂ) *
        inner ℂ (goodAmplitude w a) (goodAmplitude w b)
    have hD : correlatorNorm • (Q.submatrix goodIndex goodIndex)ᵀ =
        (spinDensityMatrix M kT a).submatrix finProdFinEquiv finProdFinEquiv := by
      ext i j
      have hij := congrFun₂ hw j i
      simp only [Matrix.smul_apply, Matrix.transpose_apply, Matrix.gram_apply,
        Matrix.submatrix_apply, Complex.real_smul] at hij
      simp only [Q, Matrix.smul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
        Matrix.of_apply, goodAmplitude_goodIndex, ← hij, Complex.real_smul]
      rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (mul_pos correlatorNorm_pos hr).ne', Complex.ofReal_one, one_mul]
    have htr := sum_mul_sum_toMatrix_spinInsertion_eq_trace Q P SL ST t
    rw [hD, LeadingTwistProjection.trace_kronecker_mul_spinDensityMatrix, Complex.ofReal_mul,
      Complex.ofReal_ofNat] at htr
    rw [← mul_left_cancel₀ two_ne_zero htr]
    exact tendsto_finsetSum _ fun s _ => tendsto_finsetSum _ fun s' _ =>
      (SpectatorModel.tendsto_correlator q p _ (P.spinInsertion t) s' s x kT).const_mul _
  · simp only [SpectatorModel.correlator_def] at hu
    exact posSemidef_spinDensityMatrix_of_isCutoffLimit (SpectatorModel.isCutoffLimit q p u ())
      (SpectatorModel.isNullPlaneCovariant q p u ()) (SpectatorModel.isAsymptoticallyFlat q _) hu

end EpsilonEridani.Particles.Parton.TMD
