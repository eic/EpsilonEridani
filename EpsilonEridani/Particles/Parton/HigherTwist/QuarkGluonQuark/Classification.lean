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
(`trace_spinDensity_mul_vector`, `trace_spinDensity_mul_axial`, `trace_spinDensity_mul_tensor`).
So an unpolarised nucleon has the one chiral-odd correlator `H_FU`, longitudinal polarisation adds
the chiral-odd `H_FL`, and transverse polarisation adds the chiral-even `F_FT` and `G_FT`. The
function `F_FT` is the Efremov-Teryaev-Qiu-Sterman correlator, up to normalisation.

The only symmetry used is reflection in the lines of the transverse plane. These reflections
generate the rotations about the light-cone axis, so covariance under them is covariance under all
the transverse isometries. The reflection with unit normal `n` acts on the transverse index `i` by
its matrix, on the quark fields by `transverseReflectionSpin n`, and on the nucleon helicity
states by `n · σ`. The three matrix laws that result are equivalent to the decompositions above
(`vector_reflection_iff`, `axial_reflection_iff`, `tensor_reflection_iff`), so no further structure
is allowed and none of the four is excluded. For the correlator of the external-link model the laws
follow from the transformation of the fields, links and states, which gives
`existsUnique_quarkGluonQuarkFunctions`; the reduction of an arbitrary Dirac structure between good
quark fields to the three above is
`exists_regularQuarkGluonQuarkCorrelatorMatrix_leadingTwistPart_eq`.

The reflection also acts on the colour space `C`, through `κ`: besides colour, `C` carries the
state left behind by the annihilated quark, and with a trivial action on `C` the vector
`F^{+i}(0)` could not be reflection covariant unless it vanished.

Hermiticity and time reversal are not used, so the four functions are complex here. Those
symmetries relate the values at `(x₁, x₂)` and `(x₂, x₁)`
(`regularQuarkGluonQuarkCorrelator_swap` and
`EpsilonEridani.Particles.Parton.HigherTwist.QuarkGluonQuark.SpaceTimeReflection`) and exclude
none of the functions.

The transverse directions `e_t` enter the tensor structure through Clifford multiplication by the
lifted vector `ofLightFront 0 0 e_t`, which in the signature `(+,-,-,-)` gives `-iσ^{t+}γ⁵`. This
is the overall minus sign in the tensor statements, as in
`EpsilonEridani.Particles.Parton.TMD.Decomposition`.

## Main definitions

* `HigherTwist.QuarkGluonQuarkFunctions`: the four functions `F_FT`, `G_FT`, `H_FU`, `H_FL`.

## Main results

* `HigherTwist.vector_reflection_iff`, `HigherTwist.axial_reflection_iff`,
  `HigherTwist.tensor_reflection_iff`: the spin matrices obeying the reflection laws.
* `HigherTwist.existsUnique_quarkGluonQuarkFunctions`: **classification** — in a theory invariant
  under light-front parity the twist-three quark-gluon-quark correlators of a nucleon are given by
  four functions of the two momentum fractions, which they determine.
* `HigherTwist.exists_regularQuarkGluonQuarkCorrelatorMatrix_leadingTwistPart_eq`:
  **completeness** — the correlator of two good quark fields with any Dirac structure is a
  combination of the correlators with the three structures above.
* `HigherTwist.trace_spinDensity_mul_vector`, `HigherTwist.trace_spinDensity_mul_axial`,
  `HigherTwist.trace_spinDensity_mul_tensor`: the correlators in a given polarisation state.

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
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [vectorMatrix, Fin.sum_univ_three, pauliMatrix, sub_eq_add_neg]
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
theorem vector_reflection_iff (Φ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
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
theorem axial_reflection_iff (Φ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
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
theorem tensor_reflection_iff (Φ : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) :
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
theorem trace_spinDensity_mul_vector :
    trace (((1 / 2 : ℂ) • (1 + vectorMatrix S)) * (c • ![σ2, -σ1] i)) =
      c * ![(S 1 : ℂ), -S 0] i := by
  have hI := Complex.I_mul_I
  fin_cases i <;>
    simp [vectorMatrix, Fin.sum_univ_three, pauliMatrix, trace_fin_two, one_fin_two] <;> grind

/-- In a nucleon of spin vector `S` the axial structure is `S^i`: only transverse polarisation
contributes. -/
theorem trace_spinDensity_mul_axial :
    trace (((1 / 2 : ℂ) • (1 + vectorMatrix S)) * (c • ![σ1, σ2] i)) =
      c * ![(S 0 : ℂ), S 1] i := by
  have hI := Complex.I_mul_I
  fin_cases i <;>
    simp [vectorMatrix, Fin.sum_univ_three, pauliMatrix, trace_fin_two, one_fin_two] <;> grind

/-- In a nucleon of spin vector `S` the tensor structure is `c ε_T^{it} + d S³ δ^{it}`, up to the
overall sign: the first term is present without polarisation, the second is proportional to the
longitudinal polarisation, and transverse polarisation does not contribute. -/
theorem trace_spinDensity_mul_tensor :
    trace (((1 / 2 : ℂ) • (1 + vectorMatrix S)) *
        -(c • !![0, 1; -1, 0] i t • 1 + d • (1 : Matrix (Fin 2) (Fin 2) ℂ) i t • σ3)) =
      -(c * !![0, 1; -1, 0] i t + d * S 2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i t) := by
  fin_cases i <;> fin_cases t <;>
    simp [vectorMatrix, Fin.sum_univ_three, pauliMatrix, trace_fin_two, one_fin_two] <;> ring

end Polarisation

/-! ### The correlators of a nucleon -/

/-- The spin matrix of a reflection carries the tensor insertions along the two transverse axes to
minus their reflected combinations. -/
private theorem transverseReflectionSpin_congr_tensor_single {n : Transverse} (hn : ‖n‖ = 1)
    (t : Fin 2) :
    chiralAdjoint (transverseReflectionSpin n) * (gamma (Sum.inl 0) *
        (Complex.I • sigmaMatrix (ofLightFront 0 0 (EuclideanSpace.single t 1))
          (ofLightFront 0 1 0) * gamma5) * transverseReflectionSpin n) =
      ∑ k, -B[n] t k • (gamma (Sum.inl 0) *
        (Complex.I • sigmaMatrix (ofLightFront 0 0 (EuclideanSpace.single k 1))
          (ofLightFront 0 1 0) * gamma5)) := by
  -- The reflected transverse vector, expanded in the basis.
  have he : transverseIsometry (Submodule.reflection ((ℝ ∙ n)ᗮ))
      (ofLightFront 0 0 (EuclideanSpace.single t 1)) =
      ∑ k, Submodule.reflection ((ℝ ∙ n)ᗮ) (EuclideanSpace.single t 1) k •
        ofLightFront 0 0 (EuclideanSpace.single k 1) := by
    apply ext_lightFront
    · simp [Fin.sum_univ_two]
    · simp [Fin.sum_univ_two]
    · rw [transversePart_transverseIsometry]
      ext k
      fin_cases k <;> simp [Fin.sum_univ_two]
  -- The matrix of a reflection is symmetric.
  have hB (k : Fin 2) : B[n] t k =
      (Submodule.reflection ((ℝ ∙ n)ᗮ) (EuclideanSpace.single t 1) k : ℝ) := by
    rw [← transverseIsometryMatrix_apply, transverseIsometryMatrix_reflection_apply hn,
      transverseIsometryMatrix_reflection_apply hn]
    simp only [eq_comm (a := t)]
    ring
  have hn₀ : transverseIsometry (Submodule.reflection ((ℝ ∙ n)ᗮ)) (ofLightFront 0 1 0) =
      ofLightFront 0 1 0 := by simp [transverseIsometry_apply]
  rw [transverseReflectionSpin_congr_sigmaMatrix_mul_gamma5 hn, he, hn₀]
  simp only [Fin.sum_univ_two, hB, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    ← Complex.coe_smul, _root_.smul_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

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
  {W : TMD.GaugeLink Lorentz.Vector G} (ρ : G →* C ≃ₗᵢ[ℂ] C)
  {ψ : Flavor → Lorentz.Vector → H →ₗ[ℂ] QuarkSpinor C}
  {F : Lorentz.Vector → Fin 2 → Module.End ℂ C} (f : Flavor)
  {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p : Lorentz.Vector}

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
  (h : ∀ A i a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i (us a) (us b)))

include hρ hW hψ hF hU

/-- **Light-front parity of the nucleon helicity matrix.** In a theory invariant under the
reflection of the transverse plane with unit normal `n`, which acts on the helicity states by
`n · σ`, conjugation of the helicity matrix by `n · σ` reflects the transverse index and transforms
the spin insertion by congruence with the spin matrix of the reflection. -/
theorem vectorMatrix_mul_regularQuarkGluonQuarkCorrelatorMatrix_mul {n : Transverse}
    (hn : ‖n‖ = 1) (A : Module.End ℂ Dirac) (i : Fin 2) (x₁ x₂ : ℝ) :
    s[n] * regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ A F f i us (h A i) x₁ x₂ * s[n] =
      ∑ j, B[n] i j • regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ
        (chiralAdjoint (transverseReflectionSpin n) * (A * transverseReflectionSpin n)) F f j us
        (h _ j) x₁ x₂ := by
  have key := conjTranspose_mul_regularQuarkGluonQuarkCorrelatorMatrix_mul ρ A f _ (U n)
    (transverseReflectionSpin n) (κ n) (θ n) (hρ n hn) (hW n hn) (hψ n hn) (hF n hn i) (hU n hn)
    (h _ i) (fun j => h _ j) x₁ x₂
  rwa [conjTranspose_vectorMatrix] at key

/-- **Classification of the twist-three quark-gluon-quark correlators of a nucleon.** In a theory
invariant under light-front parity, let `us` be the two helicity states of a nucleon, on which the
reflection with unit normal `n` acts by `n · σ`. The helicity matrices of the correlators with the
Dirac structures `γ⁺`, `γ⁺γ⁵` and `iσ^{t+}γ⁵` are given by four functions `F_FT`, `G_FT`, `H_FU` and
`H_FL` of the momentum fractions, and the correlators determine these functions. The minus sign of
the last line is that of `/e_t = -γ^t` for the transverse unit vector `e_t`. -/
theorem existsUnique_quarkGluonQuarkFunctions :
    ∃! D : QuarkGluonQuarkFunctions, ∀ x₁ x₂ i,
      regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ
          (gamma (Sum.inl 0) * gammaMatrix (ofLightFront 0 1 0)) F f i us (h _ i) x₁ x₂ =
        D.fFT x₁ x₂ • ![σ2, -σ1] i ∧
      regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ
          (gamma (Sum.inl 0) * (gammaMatrix (ofLightFront 0 1 0) * gamma5)) F f i us (h _ i)
          x₁ x₂ =
        D.gFT x₁ x₂ • ![σ1, σ2] i ∧
      ∀ t, regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ
          (gamma (Sum.inl 0) * (Complex.I • sigmaMatrix
            (ofLightFront 0 0 (EuclideanSpace.single t 1)) (ofLightFront 0 1 0) * gamma5))
          F f i us (h _ i) x₁ x₂ =
        -(D.hFU x₁ x₂ • !![0, 1; -1, 0] i t • 1 +
          D.hFL x₁ x₂ • (1 : Matrix (Fin 2) (Fin 2) ℂ) i t • σ3) := by
  let M (A : Module.End ℂ Dirac) (i : Fin 2) (x₁ x₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
    regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ A F f i us (h A i) x₁ x₂
  have law {n : Transverse} (hn : ‖n‖ = 1) (A : Module.End ℂ Dirac) (i : Fin 2) (x₁ x₂ : ℝ) :
      s[n] * M A i x₁ x₂ * s[n] = ∑ j, B[n] i j • M (chiralAdjoint (transverseReflectionSpin n) *
        (A * transverseReflectionSpin n)) j x₁ x₂ :=
    vectorMatrix_mul_regularQuarkGluonQuarkCorrelatorMatrix_mul ρ f hρ hW hψ hF hU h hn A i x₁ x₂
  have hadd (A A' : Module.End ℂ Dirac) (i : Fin 2) (x₁ x₂ : ℝ) :
      M (A + A') i x₁ x₂ = M A i x₁ x₂ + M A' i x₁ x₂ :=
    regularQuarkGluonQuarkCorrelatorMatrix_add_spin W ρ ψ A F f i us A' _ _ x₁ x₂
  have hsmul (z : ℂ) (A : Module.End ℂ Dirac) (i : Fin 2) (x₁ x₂ : ℝ) :
      M (z • A) i x₁ x₂ = z • M A i x₁ x₂ :=
    regularQuarkGluonQuarkCorrelatorMatrix_smul_spin W ρ ψ A F f i us z _ x₁ x₂
  have hn₀ (R : Transverse ≃ₗᵢ[ℝ] Transverse) :
      transverseIsometry R (ofLightFront 0 1 0) = ofLightFront 0 1 0 := by
    simp [transverseIsometry_apply]
  -- The laws of the three Dirac structures.
  have hv (x₁ x₂ : ℝ) := (vector_reflection_iff
    fun i => M (gamma (Sum.inl 0) * gammaMatrix (ofLightFront 0 1 0)) i x₁ x₂).1 fun n hn i => by
      rw [law hn, ← vectorSpinInsertion_apply,
        transverseReflectionSpin_congr_vectorSpinInsertion hn, hn₀]
  have ha (x₁ x₂ : ℝ) := (axial_reflection_iff
    fun i => M (gamma (Sum.inl 0) * (gammaMatrix (ofLightFront 0 1 0) * gamma5)) i x₁ x₂).1
      fun n hn i => by
        rw [law hn, ← mul_assoc (gamma _) (gammaMatrix _), ← vectorSpinInsertion_apply,
          transverseReflectionSpin_congr_axialSpinInsertion hn, hn₀, ← neg_one_smul ℂ]
        simp only [hsmul, Fin.sum_univ_two]
        module
  have ht (x₁ x₂ : ℝ) := (tensor_reflection_iff fun i t => M (gamma (Sum.inl 0) *
    (Complex.I • sigmaMatrix (ofLightFront 0 0 (EuclideanSpace.single t 1)) (ofLightFront 0 1 0) *
      gamma5)) i x₁ x₂).1 fun n hn i t => by
        rw [law hn, transverseReflectionSpin_congr_tensor_single hn]
        simp only [Fin.sum_univ_two, hadd, hsmul]
        module
  choose FFT hFFT using hv
  choose GFT hGFT using ha
  choose HFU HFL hHF using ht
  refine ⟨⟨FFT, GFT, HFU, HFL⟩, fun x₁ x₂ i => ⟨hFFT x₁ x₂ i, hGFT x₁ x₂ i, hHF x₁ x₂ i⟩,
    fun D hD => ?_⟩
  -- Each function is read off from one entry of one matrix.
  ext x₁ x₂
  · have := congrFun₂ ((hD x₁ x₂ 0).1.symm.trans (hFFT x₁ x₂ 0)) 1 0
    simpa [pauliMatrix] using this
  · have := congrFun₂ ((hD x₁ x₂ 0).2.1.symm.trans (hGFT x₁ x₂ 0)) 0 1
    simpa [pauliMatrix] using this
  · have := congrFun₂ (((hD x₁ x₂ 0).2.2 1).symm.trans (hHF x₁ x₂ 0 1)) 0 0
    simpa [pauliMatrix] using this
  · have := congrFun₂ (((hD x₁ x₂ 0).2.2 0).symm.trans (hHF x₁ x₂ 0 0)) 0 0
    simpa [pauliMatrix] using this

end Classification

/-! ### Completeness in the Dirac structure -/

/-- **Completeness.** For every Dirac structure `Γ` there are coefficients `v`, `a` and `τ`,
depending on `Γ` alone, such that the quark-gluon-quark correlator `\bar{ψ}₊ Γ F^{+i} ψ₊` of two
good quark fields, whose spin insertion is `γ⁰ P₋ Γ P₊`
(`GTMD.chiralAdjoint_goodProjector_mul_gamma_inl_zero_mul_mul_goodProjector`), is the combination
with these coefficients of the correlators with the structures `γ⁺`, `γ⁺γ⁵` and `iσ^{t+}γ⁵`. So the
functions of `existsUnique_quarkGluonQuarkFunctions` give all the correlators of twist three. -/
theorem exists_regularQuarkGluonQuarkCorrelatorMatrix_leadingTwistPart_eq {ι : Type*}
    (us : ι → MomentumEigenstate T p)
    (h : ∀ A i a b, Integrable (quarkGluonQuarkLightConeProfile W ρ ψ A F f i (us a) (us b)))
    (Γ : Module.End ℂ Dirac) :
    ∃ (v a : ℂ) (τ : Fin 2 → ℂ), ∀ i x₁ x₂,
      regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ (gamma (Sum.inl 0) *
          leadingTwistPart (LinearMap.BilinForm.LightConeBasis.minkowskiAxis 2) Γ) F f i us
          (h _ i) x₁ x₂ =
        v • regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ
          (gamma (Sum.inl 0) * gammaMatrix (ofLightFront 0 1 0)) F f i us (h _ i) x₁ x₂ +
        a • regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ
          (gamma (Sum.inl 0) * (gammaMatrix (ofLightFront 0 1 0) * gamma5)) F f i us (h _ i) x₁ x₂ +
        ∑ t, τ t • regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ
          (gamma (Sum.inl 0) * (Complex.I • sigmaMatrix
            (ofLightFront 0 0 (EuclideanSpace.single t 1)) (ofLightFront 0 1 0) * gamma5))
          F f i us (h _ i) x₁ x₂ := by
  let L := LinearMap.BilinForm.LightConeBasis.minkowskiAxis (2 : Fin 3)
  let e (t : Fin 2) : Lorentz.Vector := ofLightFront 0 0 (EuclideanSpace.single t 1)
  have he (t : Fin 2) : e t ∈ L.transverse := by
    rw [LinearMap.BilinForm.LightConeBasis.mem_transverse_minkowskiAxis_iff]
    simp [e, ofLightFront_inl, ofLightFront_inr_two]
  have hli : LinearIndependent ℝ ![e 0, e 1] := by
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    have hT := congrArg transversePart hxy
    exact ⟨by simpa [e] using congrArg (· 0) hT, by simpa [e] using congrArg (· 1) hT⟩
  have hΓ : leadingTwistPart L Γ ∈
      Submodule.span ℂ (Set.range (leadingTwistProjections L (e 0) (e 1))) := by
    rw [GTMD.span_leadingTwistProjections_eq_range_leadingTwistPart L (he 0) (he 1) hli]
    exact LinearMap.mem_range_self _ _
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hΓ
  refine ⟨c 0, c 1, ![c 2, c 3], fun i x₁ x₂ => ?_⟩
  let M (A : Module.End ℂ Dirac) : Matrix ι ι ℂ :=
    regularQuarkGluonQuarkCorrelatorMatrix W ρ ψ A F f i us (h A i) x₁ x₂
  have hadd (A A' : Module.End ℂ Dirac) : M (A + A') = M A + M A' :=
    regularQuarkGluonQuarkCorrelatorMatrix_add_spin W ρ ψ A F f i us A' _ _ x₁ x₂
  have hsmul (z : ℂ) (A : Module.End ℂ Dirac) : M (z • A) = z • M A :=
    regularQuarkGluonQuarkCorrelatorMatrix_smul_spin W ρ ψ A F f i us z _ x₁ x₂
  have key := congrArg (fun B => M (gamma (Sum.inl 0) * B)) hc
  simp only [Fin.sum_univ_four, mul_add, mul_smul_comm, hadd, hsmul,
    GTMD.leadingTwistProjections_zero, GTMD.leadingTwistProjections_one,
    GTMD.leadingTwistProjections_two, GTMD.leadingTwistProjections_three, L,
    LinearMap.BilinForm.LightConeBasis.minkowskiAxis_two_nMinus_eq_ofLightFront] at key
  rw [Fin.sum_univ_two, ← add_assoc]
  exact key.symm

end EpsilonEridani.Particles.Parton.HigherTwist
