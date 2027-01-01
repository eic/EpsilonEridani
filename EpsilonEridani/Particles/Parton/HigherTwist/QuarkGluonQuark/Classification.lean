/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.LeadingTwist
public import EpsilonEridani.Particles.Parton.GTMD.Transverse
public import EpsilonEridani.Particles.Parton.HigherTwist.QuarkGluonQuark.TransverseCovariance
public import EpsilonEridani.Relativity.Fermions.Dirac.LightFrontParity
public import EpsilonEridani.Relativity.PauliMatrices.BasicExtensions
import EpsilonEridani.Relativity.PauliMatrices.VectorMatrixOp

/-!
# The quark-gluon-quark correlators of a nucleon at twist three

A quark-gluon-quark correlator has twist three when both quark fields are good and the field
strength is `F^{+i}` with `i` transverse. Its Dirac structure is then one of `γ⁺`, `γ⁺γ⁵` and
`iσ^{j+}γ⁵` (`EpsilonEridani.Particles.Parton.GTMD.leadingTwistBasis`), and for a nucleon it is a
`2 × 2` matrix `Φⁱ` in the helicities of the bra and the ket. This file proves that light-front
parity leaves exactly four independent functions of the two momentum fractions,

* `Φⁱ[γ⁺] = F_FT(x₁, x₂) ε_T^{ij} σ^j`,
* `Φⁱ[γ⁺γ⁵] = G_FT(x₁, x₂) σ^i`,
* `Φⁱ[iσ^{j+}γ⁵] = H_FU(x₁, x₂) ε_T^{ij} + H_FL(x₁, x₂) δ^{ij} σ³`,

with `σ` the Pauli matrices of the nucleon spin and `ε_T^{12} = 1`. In a nucleon of spin vector
`S = (S_T, S_L)`, with spin-density matrix `ρ = ½ (1 + S · σ)`, the traces `tr (ρ Φⁱ)` are
`F_FT ε_T^{ij} S_T^j`, `G_FT S_T^i` and `H_FU ε_T^{ij} + H_FL S_L δ^{ij}`
(`trace_half_smul_one_add_vectorMatrix_mul_vector`,
`trace_half_smul_one_add_vectorMatrix_mul_axial`,
`trace_half_smul_one_add_vectorMatrix_mul_tensor`). So an unpolarised nucleon has the one chiral-odd
correlator `H_FU`, longitudinal polarisation adds the chiral-odd `H_FL`, and transverse polarisation
adds the chiral-even `F_FT` and `G_FT`. The function `F_FT` is the Efremov-Teryaev-Qiu-Sterman
correlator, up to normalisation.

The only symmetry used is reflection in the lines of the transverse plane. These reflections
generate the rotations about the light-cone axis, so covariance under them is covariance under all
the transverse isometries. The reflection with unit normal `n` acts on the transverse index `i` by
its matrix, on the quark fields by `transverseReflectionSpin n`, and on the nucleon helicity
states by `n · σ`. The three matrix laws that result are equivalent to the decompositions above
(`spinHalf_vector_reflection_covariant_iff`, `spinHalf_axial_reflection_covariant_iff`,
`spinHalf_tensor_reflection_covariant_iff`), so no further structure is allowed and none of the four
is excluded. For the correlator of the external-link model the laws follow from the transformation
of the fields, links and states, which gives `existsUnique_quarkGluonQuarkFunctions`. An arbitrary
Dirac structure between good quark fields reduces to the three above by
`regularQuarkGluonQuarkCorrelatorMatrix_leadingTwistPart_eq`. Both results assume integrable
light-cone profiles for these three structures only, not for insertions of bad quark fields.

The reflection also acts on the colour space `C`, through `κ`: besides colour, `C` carries the
state left behind by the annihilated quark, and with a trivial action on `C` the vector
`F^{+i}(0)` could not be reflection covariant unless it vanished.

Hermiticity and time reversal are not used, so the four functions are complex here. Those
symmetries relate the values at `(x₁, x₂)` and `(x₂, x₁)`
(`regularQuarkGluonQuarkCorrelatorMatrix_swap` and
`EpsilonEridani.Particles.Parton.HigherTwist.QuarkGluonQuark.SpaceTimeReflection`) and exclude
none of the functions.

The transverse directions `e_t` enter the tensor structure through Clifford multiplication by the
lifted vector `ofLightFront 0 0 e_t`, which in the signature `(+,-,-,-)` gives `-iσ^{t+}γ⁵`. This
is the overall minus sign in the tensor statements, as in
`EpsilonEridani.Particles.Parton.TMD.Decomposition`.

## Main definitions

* `HigherTwist.QuarkGluonQuarkFunctions`: the four functions `F_FT`, `G_FT`, `H_FU`, `H_FL`.
* `HigherTwist.QuarkGluonQuarkFunctions.Parametrizes`: four functions give the twist-three
  correlators of a nucleon.

## Main results

* `HigherTwist.spinHalf_vector_reflection_covariant_iff`,
  `HigherTwist.spinHalf_axial_reflection_covariant_iff`,
  `HigherTwist.spinHalf_tensor_reflection_covariant_iff`: the spin matrices obeying the reflection
  laws.
* `HigherTwist.existsUnique_quarkGluonQuarkFunctions`: **classification** — in a theory invariant
  under light-front parity the twist-three quark-gluon-quark correlators of a nucleon are given by
  four functions of the two momentum fractions, which they determine.
* `HigherTwist.regularQuarkGluonQuarkCorrelatorMatrix_leadingTwistPart_eq`:
  **completeness** — the correlator of two good quark fields with any Dirac structure is a
  combination of the correlators with the three structures above.
* `HigherTwist.trace_half_smul_one_add_vectorMatrix_mul_vector`,
  `HigherTwist.trace_half_smul_one_add_vectorMatrix_mul_axial`,
  `HigherTwist.trace_half_smul_one_add_vectorMatrix_mul_tensor`: the correlators in a given
  polarisation state.

## References

* R. L. Jaffe and X. Ji, *Chiral-odd parton distributions and Drell–Yan processes*, Nucl. Phys. B
  **375** (1992) 527: the twist-three quark-gluon-quark correlators.
* D. Boer, P. J. Mulders and F. Pijlman, *Universality of T-odd effects in single spin and
  azimuthal asymmetries*, Nucl. Phys. B **667** (2003) 201.
* Y. Kanazawa, Y. Koike, A. Metz, D. Pitonyak and M. Schlegel, *Operator constraints for twist-3
  functions and Lorentz invariance properties of twist-3 observables*, Phys. Rev. D **93** (2016)
  054024: the names `F_FT`, `G_FT`, `H_FU`, `H_FL` of the four functions.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.HigherTwist

open MeasureTheory Lorentz.Vector Fermion Fermion.Dirac LightFront PauliMatrix Matrix
open GTMD (Transverse leadingTwistPart leadingTwistProjections)
open scoped InnerProductSpace

/-- The matrix of the reflection of the transverse plane with unit normal `n`. -/
local notation "B[" n "]" => transverseIsometryMatrix (Submodule.reflection ((ℝ ∙ n)ᗮ))

/-- The action `n · σ` of the reflection with unit normal `n` on the nucleon helicity states. -/
local notation "s[" n "]" => vectorMatrix ![n 0, n 1, 0]

/-! ### Spin matrices covariant under reflections -/

/-- Conjugation of a spin matrix by the transverse Pauli vector `n · σ`, entry by entry. -/
private theorem vectorMatrix_mul_mul_vectorMatrix (n : Transverse) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    s[n] * M * s[n] =
      !![((n 0 : ℂ) - n 1 * Complex.I) * (n 0 + n 1 * Complex.I) * M 1 1,
        ((n 0 : ℂ) - n 1 * Complex.I) ^ 2 * M 1 0;
        ((n 0 : ℂ) + n 1 * Complex.I) ^ 2 * M 0 1,
        ((n 0 : ℂ) - n 1 * Complex.I) * (n 0 + n 1 * Complex.I) * M 0 0] := by
  have h : s[n] = !![0, (n 0 : ℂ) - n 1 * Complex.I; (n 0 : ℂ) + n 1 * Complex.I, 0] := by
    rw [← vectorMatrixOp_ofReal, vectorMatrixOp_eq_matrix]
    simp [mul_comm]
  rw [h, Matrix.eta_fin_two M, Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private theorem sq_add_sq_of_norm_eq_one {n : Transverse} (hn : ‖n‖ = 1) :
    (n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq n
  rw [hn, Fin.sum_univ_two] at h
  exact_mod_cast h.symm.trans (one_pow 2)

private theorem norm_axis : ‖(!₂[1, 0] : Transverse)‖ = 1 := by simp [EuclideanSpace.norm_eq]

private theorem norm_diagonal : ‖(!₂[(√2)⁻¹, (√2)⁻¹] : Transverse)‖ = 1 := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  norm_num

private theorem ofReal_inv_sqrt_two_sq : (((√2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
  rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt zero_le_two]
  norm_num

private theorem transverseIsometryMatrix_reflection_axis :
    B[(!₂[1, 0] : Transverse)] = !![-1, 0; 0, 1] := by
  ext i j
  rw [transverseIsometryMatrix_reflection_apply norm_axis]
  fin_cases i <;> fin_cases j <;> norm_num

private theorem transverseIsometryMatrix_reflection_diagonal :
    B[(!₂[(√2)⁻¹, (√2)⁻¹] : Transverse)] = !![0, -1; -1, 0] := by
  have hr := ofReal_inv_sqrt_two_sq
  generalize hx : (((√2)⁻¹ : ℝ) : ℂ) = x at hr
  ext i j
  rw [transverseIsometryMatrix_reflection_apply norm_diagonal]
  fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_inv, hx] <;> grind

/-- A family of spin matrices with a prescribed conjugate under every reflection, evaluated at the
reflections with normals along the first axis and along the diagonal, which exchange the two axes
and generate the symmetry group of the square. -/
private theorem reflection_axis_and_diagonal {ι : Type*} {Φ : ι → Matrix (Fin 2) (Fin 2) ℂ}
    {Ψ : Transverse → ι → Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ n : Transverse, ‖n‖ = 1 → ∀ i, s[n] * Φ i * s[n] = Ψ n i) (i : ι) :
    !![Φ i 1 1, Φ i 1 0; Φ i 0 1, Φ i 0 0] = Ψ !₂[1, 0] i ∧
      !![Φ i 1 1, -Complex.I * Φ i 1 0; Complex.I * Φ i 0 1, Φ i 0 0] =
        Ψ !₂[(√2)⁻¹, (√2)⁻¹] i := by
  constructor
  · rw [← h _ norm_axis, vectorMatrix_mul_mul_vectorMatrix]
    simp
  · rw [← h _ norm_diagonal, vectorMatrix_mul_mul_vectorMatrix]
    have hr := ofReal_inv_sqrt_two_sq
    have hI := Complex.I_sq
    generalize hx : (((√2)⁻¹ : ℝ) : ℂ) = x at hr
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, of_apply, cons_val', cons_val_zero, cons_val_one,
        cons_val_fin_one, hx]
    · linear_combination (-2 * Φ i 1 1) * hr + x ^ 2 * Φ i 1 1 * hI
    · linear_combination (2 * Complex.I * Φ i 1 0) * hr - x ^ 2 * Φ i 1 0 * hI
    · linear_combination (-2 * Complex.I * Φ i 0 1) * hr - x ^ 2 * Φ i 0 1 * hI
    · linear_combination (-2 * Φ i 0 0) * hr + x ^ 2 * Φ i 0 0 * hI

/-- **The vector structure.** A transverse vector `Φⁱ` of nucleon spin matrices transforms under
the reflections as `(n · σ) Φⁱ (n · σ) = ∑ⱼ R_{ij} Φʲ`, the law of the Dirac structure `γ⁺`, exactly
when it is a multiple of `ε_T^{ij} σ^j`, that is of `(σ², -σ¹)`. -/
theorem spinHalf_vector_reflection_covariant_iff (Φ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ n : Transverse, ‖n‖ = 1 → ∀ i, s[n] * Φ i * s[n] = ∑ j, B[n] i j • Φ j) ↔
      ∃ c : ℂ, ∀ i, Φ i = c • ![σ2, -σ1] i := by
  have hI := Complex.I_mul_I
  constructor
  · intro h
    have e := reflection_axis_and_diagonal h
    simp only [transverseIsometryMatrix_reflection_axis,
      transverseIsometryMatrix_reflection_diagonal, Fin.sum_univ_two] at e
    simp only [Fin.forall_fin_two, ← Matrix.ext_iff, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      at e
    refine ⟨Complex.I * Φ 0 0 1, fun i => ?_⟩
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [pauliMatrix] <;> grind
  · rintro ⟨c, hc⟩ n hn i
    have hz := sq_add_sq_of_norm_eq_one hn
    simp only [vectorMatrix_mul_mul_vectorMatrix, hc, Fin.sum_univ_two,
      transverseIsometryMatrix_reflection_apply hn]
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [pauliMatrix] <;> grind

/-- **The axial structure.** A transverse vector `Φⁱ` of nucleon spin matrices transforms under the
reflections as `(n · σ) Φⁱ (n · σ) = -∑ⱼ R_{ij} Φʲ`, the law of the Dirac structure `γ⁺γ⁵`, exactly
when it is a multiple of `σ^i`. -/
theorem spinHalf_axial_reflection_covariant_iff (Φ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ n : Transverse, ‖n‖ = 1 → ∀ i, s[n] * Φ i * s[n] = -∑ j, B[n] i j • Φ j) ↔
      ∃ c : ℂ, ∀ i, Φ i = c • ![σ1, σ2] i := by
  have hI := Complex.I_mul_I
  constructor
  · intro h
    have e := reflection_axis_and_diagonal h
    simp only [transverseIsometryMatrix_reflection_axis,
      transverseIsometryMatrix_reflection_diagonal, Fin.sum_univ_two] at e
    simp only [Fin.forall_fin_two, ← Matrix.ext_iff, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul] at e
    refine ⟨Φ 0 0 1, fun i => ?_⟩
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [pauliMatrix] <;> grind
  · rintro ⟨c, hc⟩ n hn i
    have hz := sq_add_sq_of_norm_eq_one hn
    simp only [vectorMatrix_mul_mul_vectorMatrix, hc, Fin.sum_univ_two,
      transverseIsometryMatrix_reflection_apply hn]
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [pauliMatrix] <;> grind

/-- **The tensor structure.** A transverse two-tensor `Φ^{it}` of nucleon spin matrices transforms
under the reflections as `(n · σ) Φ^{it} (n · σ) = -∑ⱼₖ R_{ij} R_{tk} Φ^{jk}`, the law of the Dirac
structures `iσ^{t+}γ⁵`, exactly when it is a combination of `ε_T^{it}` and `δ^{it} σ³`. In
particular it has no part in the transverse Pauli matrices. The overall sign is a convention, that
of `existsUnique_quarkGluonQuarkFunctions` below. -/
theorem spinHalf_tensor_reflection_covariant_iff (Φ : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
    (∀ n : Transverse, ‖n‖ = 1 → ∀ i t,
      s[n] * Φ i t * s[n] = -∑ j, ∑ k, (B[n] i j * B[n] t k) • Φ j k) ↔
      ∃ a b : ℂ, ∀ i t, Φ i t =
        -(a • !![0, 1; -1, 0] i t • 1 + b • (1 : Matrix (Fin 2) (Fin 2) ℂ) i t • σ3) := by
  have hI := Complex.I_mul_I
  constructor
  · intro h
    have e := reflection_axis_and_diagonal (Φ := fun q : Fin 2 × Fin 2 => Φ q.1 q.2)
      (Ψ := fun n q => -∑ j, ∑ k, (B[n] q.1 j * B[n] q.2 k) • Φ j k) fun n hn q => h n hn q.1 q.2
    simp only [transverseIsometryMatrix_reflection_axis,
      transverseIsometryMatrix_reflection_diagonal, Fin.sum_univ_two] at e
    simp only [Prod.forall, Fin.forall_fin_two, ← Matrix.ext_iff, of_apply, cons_val',
      cons_val_zero, cons_val_one, cons_val_fin_one, Matrix.add_apply, Matrix.neg_apply,
      Matrix.smul_apply, smul_eq_mul] at e
    refine ⟨-(Φ 0 1 0 0 + Φ 0 1 1 1) / 2, -(Φ 0 0 0 0 - Φ 0 0 1 1) / 2, fun i t => ?_⟩
    ext a b
    fin_cases i <;> fin_cases t <;> fin_cases a <;> fin_cases b <;> simp [pauliMatrix] <;> grind
  · rintro ⟨c, d, hc⟩ n hn i t
    have hz := sq_add_sq_of_norm_eq_one hn
    simp only [vectorMatrix_mul_mul_vectorMatrix, hc, Fin.sum_univ_two,
      transverseIsometryMatrix_reflection_apply hn]
    ext a b
    fin_cases i <;> fin_cases t <;> fin_cases a <;> fin_cases b <;> simp [pauliMatrix] <;> grind

/-! ### Polarisation states -/

section Polarisation

variable (S : Fin 3 → ℝ) (c d : ℂ) (i t : Fin 2)

/-- In a nucleon of spin vector `S` the vector structure is `ε_T^{ij} S^j`: only transverse
polarisation contributes. -/
theorem trace_half_smul_one_add_vectorMatrix_mul_vector :
    trace (((1 / 2 : ℂ) • (1 + vectorMatrix S)) * (c • ![σ2, -σ1] i)) =
      c * ![(S 1 : ℂ), -S 0] i := by
  have h₀ := trace_pauliMatrix_mul_half_smul_one_add_vectorMatrix S 0
  have h₁ := trace_pauliMatrix_mul_half_smul_one_add_vectorMatrix S 1
  rw [trace_mul_comm]
  generalize (1 / 2 : ℂ) • (1 + vectorMatrix S) = X at h₀ h₁ ⊢
  fin_cases i <;> simp [h₀, h₁]

/-- In a nucleon of spin vector `S` the axial structure is `S^i`: only transverse polarisation
contributes. -/
theorem trace_half_smul_one_add_vectorMatrix_mul_axial :
    trace (((1 / 2 : ℂ) • (1 + vectorMatrix S)) * (c • ![σ1, σ2] i)) =
      c * ![(S 0 : ℂ), S 1] i := by
  have h₀ := trace_pauliMatrix_mul_half_smul_one_add_vectorMatrix S 0
  have h₁ := trace_pauliMatrix_mul_half_smul_one_add_vectorMatrix S 1
  rw [trace_mul_comm]
  generalize (1 / 2 : ℂ) • (1 + vectorMatrix S) = X at h₀ h₁ ⊢
  fin_cases i <;> simp [h₀, h₁]

/-- In a nucleon of spin vector `S` the tensor structure is `c ε_T^{it} + d S³ δ^{it}`, up to the
overall sign: the first term is present without polarisation, the second is proportional to the
longitudinal polarisation, and transverse polarisation does not contribute. -/
theorem trace_half_smul_one_add_vectorMatrix_mul_tensor :
    trace (((1 / 2 : ℂ) • (1 + vectorMatrix S)) *
        -(c • !![0, 1; -1, 0] i t • 1 + d • (1 : Matrix (Fin 2) (Fin 2) ℂ) i t • σ3)) =
      -(c * !![0, 1; -1, 0] i t + d * S 2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i t) := by
  have h₁ := trace_half_smul_one_add_vectorMatrix S
  have h₃ := trace_pauliMatrix_mul_half_smul_one_add_vectorMatrix S 2
  rw [trace_mul_comm]
  generalize (1 / 2 : ℂ) • (1 + vectorMatrix S) = X at h₁ h₃ ⊢
  simp only [neg_mul, add_mul, smul_mul_assoc, one_mul, trace_neg, trace_add, trace_smul, h₁, h₃]
  fin_cases i <;> fin_cases t <;> simp

end Polarisation

/-! ### The correlators of a nucleon -/

/-- The four independent quark-gluon-quark correlators of a nucleon at twist three, as functions of
the momentum fractions `x₁` and `x₂` of the left and the right quark field. -/
@[ext]
structure QuarkGluonQuarkFunctions where
  /-- The chiral-even correlator `F_FT` of a transversely polarised nucleon, with the Dirac
  structure `γ⁺`: the Efremov-Teryaev-Qiu-Sterman correlator, up to normalisation. -/
  fFT : ℝ → ℝ → ℂ
  /-- The chiral-even correlator `G_FT` of a transversely polarised nucleon, with the Dirac
  structure `γ⁺γ⁵`. -/
  gFT : ℝ → ℝ → ℂ
  /-- The chiral-odd correlator `H_FU` of an unpolarised nucleon, with the Dirac structure
  `iσ^{j+}γ⁵`. -/
  hFU : ℝ → ℝ → ℂ
  /-- The chiral-odd correlator `H_FL` of a longitudinally polarised nucleon, with the Dirac
  structure `iσ^{j+}γ⁵`. -/
  hFL : ℝ → ℝ → ℂ

variable {Flavor H C G : Type*} [AddCommGroup H] [Module ℂ H]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C] [Group G]
  {W : TMD.GaugeLink Lorentz.Vector G} {ρ : G →* C ≃ₗᵢ[ℂ] C}
  {ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C}
  {F : Lorentz.Vector → Fin 2 → Module.End ℂ C} {f : Flavor}
  {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p : Lorentz.Vector}

/-- The spin insertion `γ⁰ γ⁺` of the vector structure. -/
local notation "Γᵥ" => gamma (Sum.inl 0) * gammaMatrix (ofLightFront 0 1 0)

/-- The spin insertion `γ⁰ γ⁺ γ⁵` of the axial structure. -/
local notation "Γₐ" => gamma (Sum.inl 0) * (gammaMatrix (ofLightFront 0 1 0) * gamma5)

/-- The spin insertion `γ⁰ iσ^{t+} γ⁵` of the tensor structure along the transverse axis `t`. -/
local notation "Γₜ[" t "]" => gamma (Sum.inl 0) * (Complex.I • sigmaMatrix
  (ofLightFront 0 0 (EuclideanSpace.single t 1)) (ofLightFront 0 1 0) * gamma5)

namespace QuarkGluonQuarkFunctions

/-- The four functions `D` **parametrise** the twist-three quark-gluon-quark correlators of a
nucleon with helicity states `us`: the helicity matrices of the correlators with the Dirac
structures `γ⁺`, `γ⁺γ⁵` and `iσ^{t+}γ⁵`, whose light-cone profiles are integrable, are the spin
structures `ε_T^{ij} σ^j`, `σ^i` and `ε_T^{it}`, `δ^{it} σ³` with coefficients `F_FT`, `G_FT`,
`H_FU` and `H_FL`. -/
structure Parametrizes (D : QuarkGluonQuarkFunctions) (us : Fin 2 → MomentumEigenstate T p)
    (hV : ∀ i a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ Γᵥ F f i (us a) (us b)))
    (hA : ∀ i a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ Γₐ F f i (us a) (us b)))
    (hT : ∀ t i a b,
      Integrable (quarkGluonQuarkLightConeProfile W ρ ψ Γₜ[t] F f i (us a) (us b))) : Prop where
  /-- The vector structure: `Φⁱ[γ⁺] = F_FT ε_T^{ij} σ^j`. -/
  vector (i : Fin 2) (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ Γᵥ F f i us (hV i) x₁ x₂ =
      D.fFT x₁ x₂ • ![σ2, -σ1] i
  /-- The axial structure: `Φⁱ[γ⁺γ⁵] = G_FT σ^i`. -/
  axial (i : Fin 2) (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ Γₐ F f i us (hA i) x₁ x₂ =
      D.gFT x₁ x₂ • ![σ1, σ2] i
  /-- The tensor structure: `Φⁱ[iσ^{t+}γ⁵] = H_FU ε_T^{it} + H_FL δ^{it} σ³`, with the minus sign of
  `/e_t = -γ^t` for the transverse unit vector `e_t`. -/
  tensor (i t : Fin 2) (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ Γₜ[t] F f i us (hT t i) x₁ x₂ =
      -(D.hFU x₁ x₂ • !![0, 1; -1, 0] i t • 1 +
        D.hFL x₁ x₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ) i t • σ3)

namespace Parametrizes

variable {D D' : QuarkGluonQuarkFunctions} {us : Fin 2 → MomentumEigenstate T p}
  {hV : ∀ i a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ Γᵥ F f i (us a) (us b))}
  {hA : ∀ i a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ Γₐ F f i (us a) (us b))}
  {hT : ∀ t i a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ Γₜ[t] F f i (us a) (us b))}

/-- `F_FT` is minus the helicity-flip entry of the vector matrix along the second axis. -/
theorem fFT_eq (h : D.Parametrizes us hV hA hT) (x₁ x₂ : ℝ) :
    D.fFT x₁ x₂ = -regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ Γᵥ F f 1 us (hV 1) x₁ x₂ 0 1 := by
  rw [h.vector]
  simp [pauliMatrix]

/-- `G_FT` is the helicity-flip entry of the axial matrix along the first axis. -/
theorem gFT_eq (h : D.Parametrizes us hV hA hT) (x₁ x₂ : ℝ) :
    D.gFT x₁ x₂ = regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ Γₐ F f 0 us (hA 0) x₁ x₂ 0 1 := by
  rw [h.axial]
  simp [pauliMatrix]

/-- `H_FU` is minus a helicity-diagonal entry of the tensor matrix along two different axes. -/
theorem hFU_eq (h : D.Parametrizes us hV hA hT) (x₁ x₂ : ℝ) :
    D.hFU x₁ x₂ =
      -regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ Γₜ[1] F f 0 us (hT 1 0) x₁ x₂ 0 0 := by
  rw [h.tensor]
  simp [pauliMatrix]

/-- `H_FL` is minus the positive-helicity entry of the tensor matrix along twice the same axis. -/
theorem hFL_eq (h : D.Parametrizes us hV hA hT) (x₁ x₂ : ℝ) :
    D.hFL x₁ x₂ =
      -regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ Γₜ[0] F f 0 us (hT 0 0) x₁ x₂ 0 0 := by
  rw [h.tensor]
  simp [pauliMatrix]

/-- The correlators determine the four functions. -/
theorem unique (h : D.Parametrizes us hV hA hT) (h' : D'.Parametrizes us hV hA hT) : D = D' := by
  ext x₁ x₂
  · rw [h.fFT_eq, h'.fFT_eq]
  · rw [h.gFT_eq, h'.gFT_eq]
  · rw [h.hFU_eq, h'.hFU_eq]
  · rw [h.hFL_eq, h'.hFL_eq]

end Parametrizes

end QuarkGluonQuarkFunctions

section Reflection

/-! ### The reflection laws of the helicity matrices -/

variable {us : Fin 2 → MomentumEigenstate T p} {n : Transverse} {U : H →ₗ[ℂ] H} {κ : C ≃ₗᵢ[ℂ] C}
  {θ : G →* G} {i : Fin 2} (hρ : ∀ g c, ρ (θ g) (κ c) = κ (ρ g c))
  (hW : ∀ a b, W (transverseIsometry (Submodule.reflection ((ℝ ∙ n)ᗮ)) a)
    (transverseIsometry (Submodule.reflection ((ℝ ∙ n)ᗮ)) b) = θ (W a b))
  (hψ : ∀ a w ℓ, ψ f (transverseIsometry (Submodule.reflection ((ℝ ∙ n)ᗮ)) a) (U w) ℓ =
    κ (QuarkSpinor.endLift (transverseReflectionSpin n) (ψ f a w) ℓ))
  (hF : ∀ x, F 0 i (κ x) = κ (∑ j, B[n] i j • F 0 j x))
  (hU : ∀ a, U (us a).val = ∑ m, s[n] m a • (us m).val)

include hρ hW hψ hF hU

/-- **Light-front parity of the nucleon helicity matrix.** In a theory invariant under the
reflection of the transverse plane in the line normal to `n`, which acts on the helicity states by
`n · σ`, conjugation of the helicity matrix by `n · σ` reflects the transverse index and replaces
the spin insertion `A` by its congruence `A'` with the spin matrix of the reflection. -/
theorem vectorMatrix_mul_regularQuarkGluonQuarkCorrelatorMatrix_mul {A A' : Module.End ℂ Dirac}
    (hA : chiralAdjoint (transverseReflectionSpin n) * (A * transverseReflectionSpin n) = A')
    (h : ∀ a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i (us a) (us b)))
    (h' : ∀ j a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A' F f j (us a) (us b)))
    (x₁ x₂ : ℝ) :
    s[n] * regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ A F f i us h x₁ x₂ * s[n] =
      ∑ j, B[n] i j • regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ A' F f j us (h' j) x₁ x₂ := by
  subst hA
  have key := conjTranspose_mul_regularQuarkGluonQuarkCorrelatorMatrix_mul ρ A f _ U
    (transverseReflectionSpin n) κ θ hρ hW hψ hF hU rfl h h' x₁ x₂
  rwa [conjTranspose_vectorMatrix] at key

/-- The reflection law of the helicity matrices with the Dirac structure `γ⁺`: they form a
transverse vector. -/
theorem vectorMatrix_mul_regularQuarkGluonQuarkCorrelatorMatrix_vector_mul (hn : ‖n‖ = 1)
    (hV : ∀ i a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ Γᵥ F f i (us a) (us b)))
    (x₁ x₂ : ℝ) :
    s[n] * regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ Γᵥ F f i us (hV i) x₁ x₂ * s[n] =
      ∑ j, B[n] i j • regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ Γᵥ F f j us (hV j) x₁ x₂ :=
  vectorMatrix_mul_regularQuarkGluonQuarkCorrelatorMatrix_mul hρ hW hψ hF hU (by
    rw [← vectorSpinInsertion_apply, transverseReflectionSpin_congr_vectorSpinInsertion hn,
      transverseIsometry_ofLightFront, map_zero]) (hV i) hV x₁ x₂

/-- The reflection law of the helicity matrices with the Dirac structure `γ⁺γ⁵`: they form a
transverse axial vector. -/
theorem vectorMatrix_mul_regularQuarkGluonQuarkCorrelatorMatrix_axial_mul (hn : ‖n‖ = 1)
    (hA : ∀ i a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ Γₐ F f i (us a) (us b)))
    (x₁ x₂ : ℝ) :
    s[n] * regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ Γₐ F f i us (hA i) x₁ x₂ * s[n] =
      -∑ j, B[n] i j • regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ Γₐ F f j us (hA j) x₁ x₂ := by
  rw [vectorMatrix_mul_regularQuarkGluonQuarkCorrelatorMatrix_mul hρ hW hψ hF hU
    (A' := (-1 : ℂ) • Γₐ) (by
      rw [← mul_assoc (gamma _) (gammaMatrix _), ← vectorSpinInsertion_apply,
        transverseReflectionSpin_congr_axialSpinInsertion hn, transverseIsometry_ofLightFront,
        map_zero, neg_one_smul]) (hA i) fun j a b =>
          integrable_quarkGluonQuarkLightConeProfile_smul_spin W ρ ψ _ F f j _ _ (hA j a b) _]
  simp only [regularQuarkGluonQuarkCorrelatorMatrix_smul_spin W ρ ψ _ F f _ us _ (hA _),
    neg_one_smul, _root_.smul_neg, Finset.sum_neg_distrib]

/-- The reflection law of the helicity matrices with the Dirac structures `iσ^{t+}γ⁵`: they form a
transverse two-tensor, up to a sign. -/
theorem vectorMatrix_mul_regularQuarkGluonQuarkCorrelatorMatrix_tensor_mul (hn : ‖n‖ = 1)
    (hT : ∀ t i a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ Γₜ[t] F f i (us a) (us b)))
    (t : Fin 2) (x₁ x₂ : ℝ) :
    s[n] * regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ Γₜ[t] F f i us (hT t i) x₁ x₂ * s[n] =
      -∑ j, ∑ k, (B[n] i j * B[n] t k) •
        regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ Γₜ[k] F f j us (hT k j) x₁ x₂ := by
  rw [vectorMatrix_mul_regularQuarkGluonQuarkCorrelatorMatrix_mul hρ hW hψ hF hU
    (A' := ∑ k, -B[n] t k • Γₜ[k]) (by
      rw [transverseReflectionSpin_congr_sigmaMatrix_single_mul_gamma5 hn,
        transverseIsometry_ofLightFront, map_zero]) (hT t i) fun j a b =>
          integrable_quarkGluonQuarkLightConeProfile_sum_smul_spin W ρ ψ F f j _ _ _ _
            fun k _ => hT k j a b]
  simp only [regularQuarkGluonQuarkCorrelatorMatrix_sum_smul_spin W ρ ψ F f _ us _ _
    fun k => hT k _, Fin.sum_univ_two]
  module

end Reflection

/-! ### The classification -/

section Classification

variable {us : Fin 2 → MomentumEigenstate T p}
  {U : Transverse → H →ₗ[ℂ] H} {κ : Transverse → C ≃ₗᵢ[ℂ] C} {θ : Transverse → G →* G}
  (hρ : ∀ n, ‖n‖ = 1 → ∀ g c, ρ (θ n g) (κ n c) = κ n (ρ g c))
  (hW : ∀ n, ‖n‖ = 1 → ∀ a b, W (transverseIsometry (Submodule.reflection ((ℝ ∙ n)ᗮ)) a)
    (transverseIsometry (Submodule.reflection ((ℝ ∙ n)ᗮ)) b) = θ n (W a b))
  (hψ : ∀ n, ‖n‖ = 1 → ∀ a w ℓ,
    ψ f (transverseIsometry (Submodule.reflection ((ℝ ∙ n)ᗮ)) a) (U n w) ℓ =
      κ n (QuarkSpinor.endLift (transverseReflectionSpin n) (ψ f a w) ℓ))
  (hF : ∀ n, ‖n‖ = 1 → ∀ i x, F 0 i (κ n x) = κ n (∑ j, B[n] i j • F 0 j x))
  (hU : ∀ n, ‖n‖ = 1 → ∀ a, U n (us a).val = ∑ m, s[n] m a • (us m).val)

include hρ hW hψ hF hU

/-- **Classification of the twist-three quark-gluon-quark correlators of a nucleon.** In a theory
invariant under light-front parity, let `us` be the two helicity states of a nucleon, on which the
reflection with unit normal `n` acts by `n · σ`. When the light-cone profiles with the Dirac
structures `γ⁺`, `γ⁺γ⁵` and `iσ^{t+}γ⁵` are integrable, the helicity matrices of the correlators
are given by four functions `F_FT`, `G_FT`, `H_FU` and `H_FL` of the momentum fractions
(`QuarkGluonQuarkFunctions.Parametrizes`), and the correlators determine these functions. -/
theorem existsUnique_quarkGluonQuarkFunctions
    (hV : ∀ i a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ Γᵥ F f i (us a) (us b)))
    (hA : ∀ i a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ Γₐ F f i (us a) (us b)))
    (hT : ∀ t i a b,
      Integrable (quarkGluonQuarkLightConeProfile W ρ ψ Γₜ[t] F f i (us a) (us b))) :
    ∃! D : QuarkGluonQuarkFunctions, D.Parametrizes us hV hA hT := by
  have hv (x₁ x₂ : ℝ) := (spinHalf_vector_reflection_covariant_iff _).1 fun n hn i =>
    vectorMatrix_mul_regularQuarkGluonQuarkCorrelatorMatrix_vector_mul (hρ n hn) (hW n hn)
      (hψ n hn) (hF n hn i) (hU n hn) hn hV x₁ x₂
  have ha (x₁ x₂ : ℝ) := (spinHalf_axial_reflection_covariant_iff _).1 fun n hn i =>
    vectorMatrix_mul_regularQuarkGluonQuarkCorrelatorMatrix_axial_mul (hρ n hn) (hW n hn)
      (hψ n hn) (hF n hn i) (hU n hn) hn hA x₁ x₂
  have ht (x₁ x₂ : ℝ) := (spinHalf_tensor_reflection_covariant_iff fun i t =>
    regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ Γₜ[t] F f i us (hT t i) x₁ x₂).1 fun n hn i t =>
      vectorMatrix_mul_regularQuarkGluonQuarkCorrelatorMatrix_tensor_mul (hρ n hn) (hW n hn)
        (hψ n hn) (hF n hn i) (hU n hn) hn hT t x₁ x₂
  choose FFT hFFT using hv
  choose GFT hGFT using ha
  choose HFU HFL hHF using ht
  exact ⟨⟨FFT, GFT, HFU, HFL⟩, ⟨fun i x₁ x₂ => hFFT x₁ x₂ i, fun i x₁ x₂ => hGFT x₁ x₂ i,
    fun i t x₁ x₂ => hHF x₁ x₂ i t⟩, fun D hD => hD.unique ⟨fun i x₁ x₂ => hFFT x₁ x₂ i,
      fun i x₁ x₂ => hGFT x₁ x₂ i, fun i t x₁ x₂ => hHF x₁ x₂ i t⟩⟩

end Classification

/-! ### Completeness in the Dirac structure -/

section Completeness

/-- The light-cone profile of two good quark fields with any Dirac structure `Γ` is integrable when
the profiles with the structures `γ⁺`, `γ⁺γ⁵` and `iσ^{t+}γ⁵` are. -/
theorem integrable_quarkGluonQuarkLightConeProfile_leadingTwistPart {i : Fin 2}
    {v u : MomentumEigenstate T p}
    (hV : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ Γᵥ F f i v u))
    (hA : Integrable (quarkGluonQuarkLightConeProfile W ρ ψ Γₐ F f i v u))
    (hT : ∀ t, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ Γₜ[t] F f i v u))
    (Γ : Module.End ℂ Dirac) :
    Integrable (quarkGluonQuarkLightConeProfile W ρ ψ (gamma (Sum.inl 0) *
      leadingTwistPart (LinearMap.BilinForm.LightConeBasis.minkowskiAxis 2) Γ) F f i v u) := by
  obtain ⟨v', a, τ, hΓ⟩ := GTMD.exists_leadingTwistPart_minkowskiAxis_two_eq Γ
  simp only [hΓ, mul_add, Finset.mul_sum, mul_smul_comm]
  exact integrable_quarkGluonQuarkLightConeProfile_add_spin W ρ ψ _ F f i v u
    (integrable_quarkGluonQuarkLightConeProfile_add_spin W ρ ψ _ F f i v u
      (integrable_quarkGluonQuarkLightConeProfile_smul_spin W ρ ψ _ F f i v u hV _) _
      (integrable_quarkGluonQuarkLightConeProfile_smul_spin W ρ ψ _ F f i v u hA _)) _
    (integrable_quarkGluonQuarkLightConeProfile_sum_smul_spin W ρ ψ F f i v u _ _ fun t _ => hT t)

/-- **Completeness.** The quark-gluon-quark correlator `\bar{ψ}₊ Γ F^{+i} ψ₊` of two good quark
fields, whose spin insertion is `γ⁰ P₋ Γ P₊`
(`GTMD.chiralAdjoint_goodProjector_mul_gamma_inl_zero_mul_mul_goodProjector`), is the combination
of the correlators with the structures `γ⁺`, `γ⁺γ⁵` and `iσ^{t+}γ⁵` that has the coefficients `v`,
`a` and `τ` of the expansion of `P₋ Γ P₊` in these structures. The coefficients exist for every
Dirac structure `Γ` and involve neither the fields nor the states
(`GTMD.exists_leadingTwistPart_minkowskiAxis_two_eq`). So for a nucleon in a theory
invariant under light-front parity the four functions of `existsUnique_quarkGluonQuarkFunctions`
give the quark-gluon-quark correlators of two good quark fields with every Dirac structure. -/
theorem regularQuarkGluonQuarkCorrelatorMatrix_leadingTwistPart_eq {ι : Type*}
    {us : ι → MomentumEigenstate T p} {i : Fin 2}
    (hV : ∀ a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ Γᵥ F f i (us a) (us b)))
    (hA : ∀ a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ Γₐ F f i (us a) (us b)))
    (hT : ∀ t a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ Γₜ[t] F f i (us a) (us b)))
    {Γ : Module.End ℂ Dirac} {v a : ℂ} {τ : Fin 2 → ℂ}
    (hΓ : leadingTwistPart (LinearMap.BilinForm.LightConeBasis.minkowskiAxis 2) Γ =
      v • gammaMatrix (ofLightFront 0 1 0) + a • (gammaMatrix (ofLightFront 0 1 0) * gamma5) +
        ∑ t, τ t • (Complex.I • sigmaMatrix (ofLightFront 0 0 (EuclideanSpace.single t 1))
          (ofLightFront 0 1 0) * gamma5)) (x₁ x₂ : ℝ) :
    regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ (gamma (Sum.inl 0) *
        leadingTwistPart (LinearMap.BilinForm.LightConeBasis.minkowskiAxis 2) Γ) F f i us
        (fun a b => integrable_quarkGluonQuarkLightConeProfile_leadingTwistPart (hV a b) (hA a b)
          (fun t => hT t a b) Γ) x₁ x₂ =
      v • regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ Γᵥ F f i us hV x₁ x₂ +
        a • regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ Γₐ F f i us hA x₁ x₂ +
        ∑ t, τ t • regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ Γₜ[t] F f i us (hT t) x₁ x₂ := by
  have hsV (m k : ι) := integrable_quarkGluonQuarkLightConeProfile_smul_spin W ρ ψ _ F f i _ _
    (hV m k) v
  have hsA (m k : ι) := integrable_quarkGluonQuarkLightConeProfile_smul_spin W ρ ψ _ F f i _ _
    (hA m k) a
  have e : gamma (Sum.inl 0) *
      leadingTwistPart (LinearMap.BilinForm.LightConeBasis.minkowskiAxis 2) Γ =
        v • Γᵥ + a • Γₐ + ∑ t, τ t • Γₜ[t] := by
    simp only [hΓ, mul_add, Finset.mul_sum, mul_smul_comm]
  -- Exchange the insertion for its expansion, then use linearity term by term.
  rw [← regularQuarkGluonQuarkCorrelatorMatrix_congr_spin W ρ ψ _ F f i us e,
    regularQuarkGluonQuarkCorrelatorMatrix_add_spin W ρ ψ _ F f i us _
      (fun m k => integrable_quarkGluonQuarkLightConeProfile_add_spin W ρ ψ _ F f i _ _ (hsV m k) _
        (hsA m k))
      (fun m k => integrable_quarkGluonQuarkLightConeProfile_sum_smul_spin W ρ ψ F f i _ _ _ _
        fun t _ => hT t m k),
    regularQuarkGluonQuarkCorrelatorMatrix_add_spin W ρ ψ _ F f i us _ hsV hsA,
    regularQuarkGluonQuarkCorrelatorMatrix_sum_smul_spin W ρ ψ F f i us _ _ hT]
  simp only [regularQuarkGluonQuarkCorrelatorMatrix_smul_spin W ρ ψ _ F f i us _ hV,
    regularQuarkGluonQuarkCorrelatorMatrix_smul_spin W ρ ψ _ F f i us _ hA]

end Completeness

end EpsilonEridani.Particles.Parton.HigherTwist
