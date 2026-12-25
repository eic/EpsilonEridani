/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import EpsilonEridani.Particles.Nuclei.Light.SpinDensityMatrix
import TauCeti.LinearAlgebra.Matrix.OfReal

/-!
# The polarization coefficients of a vector state

A produced spin-one state, such as a spin-triplet S-wave quarkonium, is described by a `3 × 3`
density matrix `ρ`: positive semidefinite, of unit trace, written here in the Cartesian basis of
`EpsilonEridani.Spin.spinOneMatrix` (`(Sₖ)ₐᵦ = -i εₖₐᵦ`). Its polarization is measured through the
angular distribution of a decay into a fermion pair, `J/ψ → μ⁺μ⁻` say. For massless fermions
coupled through a vector or axial current, helicity conservation gives the pair angular-momentum
projection `±1` along the decay axis `n`, so the distribution is the probability
`tr (ρ (n · S)²)` that the spin of the state along `n` is `±1`, `(n · S)²` being the projector
onto those states (`EpsilonEridani.Spin.sq_sum_smul_spinOneMatrix`). This is
`decayAngularDistribution ρ n`; only the real part of `ρ` enters it.

## Frames

The decay angles are measured in the rest frame of the state, with respect to a frame: an
orthogonal matrix `F` whose rows are the `x`-, `y`- and `z`-axes, in the fixed basis in which `ρ`
is written. In the frames used in practice (helicity, Collins-Soper, Gottfried-Jackson) the
`z`-axis, the polar axis, lies in the production plane, the `y`-axis is normal to it, and the
frames differ by a rotation about the `y`-axis. The frame is an argument of every coefficient
below, never implicit. `reInFrame F ρ = F (Re ρ) Fᵀ` is the real part of `ρ` in the frame `F`; a
change of frame acts on it by conjugation (`reInFrame_mul`), and its trace is that of `ρ`
(`trace_reInFrame`).

## The coefficients

In the direction with polar angle `θ` and azimuth `φ` with respect to `F`,
`decayAngularDistribution_eq_lambda` expands the distribution as

`(tr ρ + ρ_zz) / 2 · (1 + λ_θ cos² θ + λ_φ sin² θ cos 2φ + λ_θφ sin 2θ cos φ
  + λ_φ^⊥ sin² θ sin 2φ + λ_θφ^⊥ sin 2θ sin φ)`,

where `ρ_zz` is a component of `reInFrame F ρ` and the coefficients (`lambdaTheta`, `lambdaPhi`,
`lambdaThetaPhi`, `lambdaPhiPerp`, `lambdaThetaPhiPerp`) are explicit ratios of linear
functionals of the components of `reInFrame F ρ`, for instance
`λ_θ = (tr ρ - 3 ρ_zz) / (tr ρ + ρ_zz)`. The last two vanish when `ρ` is symmetric under
reflection in the production plane. The coefficients are homogeneous of degree zero in `ρ`
(`lambdaTheta_smul` and its siblings), so the trace of `ρ` need not be normalised. Their
numerators are components of the tensor polarization `EpsilonEridani.Spin.tensorPolarization` of
`reInFrame F ρ` (`lambdaTheta_eq_re_tensorPolarization` and its siblings), and the distribution
itself is affine in the tensor polarization of `ρ`
(`decayAngularDistribution_eq_tensorPolarization`).

## Results

* **The physical region** (`mem_polarizationRegion_iff_exists`). In any frame, the triples
  `(λ_θ, λ_φ, λ_θφ)` of density matrices are exactly the points of `polarizationRegion`:
  `λ_θ ≤ 1`, `|λ_φ| ≤ (1 + λ_θ) / 2` and `4 λ_θφ² ≤ (1 - λ_θ) (1 + λ_θ - 2 λ_φ)`. The three
  conditions are the non-negativity of `ρ_xx`, `ρ_yy`, `ρ_zz` and of the `xz` minor of
  `reInFrame F ρ`: over the normaliser `N = tr ρ + ρ_zz`, `1 - λ_θ = 4 ρ_zz / N` and
  `1 + λ_θ ∓ 2 λ_φ = 4 ρ_xx / N`, `4 ρ_yy / N` (`one_sub_lambdaTheta`,
  `one_add_lambdaTheta_sub_two_mul_lambdaPhi`, `one_add_lambdaTheta_add_two_mul_lambdaPhi`).
  In particular `λ_θ ∈ [-1, 1]` (`lambdaTheta_mem_Icc`), and the region is
  convex and closed (`convex_polarizationRegion`, `isClosed_polarizationRegion`).
* **The invariant** (`lambdaTilde_eq_lambdaTilde_of_apply_one_eq`). The combination
  `lambdaTilde = (λ_θ + 3 λ_φ) / (1 - λ_φ)` equals `(3 ρ_yy - tr ρ) / (tr ρ - ρ_yy)`
  (`lambdaTilde_eq`), and so takes the same value in any two frames with the same `y`-axis:
  it may be compared between the helicity, Collins-Soper and Gottfried-Jackson frames, whereas
  `λ_θ`, `λ_φ` and `λ_θφ` individually may not. The exceptional locus `λ_φ = 1`, where the
  quotient is undefined and `lambdaTilde` takes the value `0`, is the set where `ρ_yy` carries
  the whole trace (`lambdaPhi_eq_one_iff`).

## References

* P. Faccioli, C. Lourenço, J. Seixas and H. K. Wöhri, *Towards the experimental clarification of
  quarkonium polarization*, Eur. Phys. J. C 69 (2010) 657 [arXiv:1006.2738].
* P. Faccioli, C. Lourenço and J. Seixas, *Rotation-invariant relations in vector meson decays
  into fermion pairs*, Phys. Rev. Lett. 105 (2010) 061601 [arXiv:1005.2601].
* P. Faccioli, C. Lourenço, J. Seixas and H. K. Wöhri, *Model-independent constraints on the
  shape parameters of dilepton angular distributions*, Phys. Rev. D 83 (2011) 056008
  [arXiv:1102.3946].
-/

public section

namespace EpsilonEridani.QFT.Quarkonium

open Matrix ComplexOrder Real

/-- The Cartesian components, in the frame `F`, of the real part of a spin-one density matrix
`ρ`. -/
noncomputable def reInFrame (F : orthogonalGroup (Fin 3) ℝ) (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (F : Matrix (Fin 3) (Fin 3) ℝ) * ρ.map Complex.re * (F : Matrix (Fin 3) (Fin 3) ℝ)ᵀ

theorem reInFrame_def (F : orthogonalGroup (Fin 3) ℝ) (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    reInFrame F ρ =
      (F : Matrix (Fin 3) (Fin 3) ℝ) * ρ.map Complex.re * (F : Matrix (Fin 3) (Fin 3) ℝ)ᵀ :=
  (rfl)

variable (F : orthogonalGroup (Fin 3) ℝ) (ρ : Matrix (Fin 3) (Fin 3) ℂ)

/-- In the identity frame, `reInFrame` is the real part of `ρ`. -/
@[simp]
theorem reInFrame_one : reInFrame 1 ρ = ρ.map Complex.re := by
  rw [reInFrame_def, UnitaryGroup.one_val, transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- A change of frame acts on the components by conjugation: passing from the frame `F` to the
frame `G * F` conjugates `reInFrame F ρ` by `G`. -/
theorem reInFrame_mul (G : orthogonalGroup (Fin 3) ℝ) :
    reInFrame (G * F) ρ =
      (G : Matrix (Fin 3) (Fin 3) ℝ) * reInFrame F ρ * (G : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
  simp only [reInFrame_def, UnitaryGroup.mul_val, transpose_mul, Matrix.mul_assoc]

/-- `reInFrame` is homogeneous under real rescalings of `ρ`. -/
-- `simp↓`: the post-order simp lemma `Complex.coe_smul` would first rewrite `(c : ℂ) • ρ` to
-- `c • ρ`, so a plain `@[simp]` tag never fires (and fails the simpNF linter).
@[simp↓]
theorem reInFrame_smul (c : ℝ) : reInFrame F ((c : ℂ) • ρ) = c • reInFrame F ρ := by
  have h : ((c : ℂ) • ρ).map Complex.re = c • ρ.map Complex.re := by ext; simp
  rw [reInFrame_def, reInFrame_def, h, Matrix.mul_smul, Matrix.smul_mul]

/-- The `ij` component of `ρ` in the frame `F` depends only on the `i`-th and `j`-th axes of `F`. -/
theorem reInFrame_apply (i j : Fin 3) :
    reInFrame F ρ i j =
      (F : Matrix (Fin 3) (Fin 3) ℝ) i ⬝ᵥ
        (ρ.map Complex.re *ᵥ (F : Matrix (Fin 3) (Fin 3) ℝ) j) := by
  rw [reInFrame_def, mul_mul_apply, transpose_transpose]

/-- A change of frame preserves the trace. -/
@[simp]
theorem trace_reInFrame : (reInFrame F ρ).trace = ρ.trace.re := by
  rw [reInFrame_def, trace_mul_cycle, (mem_orthogonalGroup_iff' _ _).mp F.property, one_mul,
    ← Complex.coe_reAddGroupHom, ← AddMonoidHom.map_trace]

/-- The real part of the trace of `ρ` is the sum of its diagonal components in any frame. -/
theorem re_trace_eq_reInFrame :
    ρ.trace.re = reInFrame F ρ 0 0 + reInFrame F ρ 1 1 + reInFrame F ρ 2 2 := by
  rw [← trace_reInFrame, trace_fin_three]

/-- The real part of a positive semidefinite density matrix is positive semidefinite in every
frame. -/
theorem posSemidef_reInFrame {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hρ : ρ.PosSemidef) :
    (reInFrame F ρ).PosSemidef := by
  have h : ρ.map RCLike.re = ρ.map Complex.re := by ext; simp
  have := hρ.map_rclikeRe.mul_mul_conjTranspose_same (F : Matrix (Fin 3) (Fin 3) ℝ)
  rwa [h, conjTranspose_eq_transpose_of_trivial, ← reInFrame_def] at this

/-- The components of a Hermitian matrix in any frame form a symmetric real matrix. -/
theorem isSymm_reInFrame {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hρ : ρ.IsHermitian) :
    (reInFrame F ρ).IsSymm := by
  have h := isHermitian_mul_mul_conjTranspose (F : Matrix (Fin 3) (Fin 3) ℝ)
    (hρ.map Complex.re fun z ↦ by simp)
  rw [conjTranspose_eq_transpose_of_trivial, ← reInFrame_def] at h
  exact h.isSymm

/-- A real matrix `R` of components in the frame `F`, carried back to the fixed basis as
`Fᵀ R F`, has components `R` in the frame `F`. -/
-- `simp↓`: the post-order simp lemma `Matrix.map_ofReal_mul` would first split the `map` over
-- the product, so a plain `@[simp]` tag never fires (and fails the simpNF linter).
@[simp↓]
theorem reInFrame_transpose_mul_mul_map_ofReal (R : Matrix (Fin 3) (Fin 3) ℝ) :
    reInFrame F (((F : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * R * F).map ((↑) : ℝ → ℂ)) = R := by
  have hA := (mem_orthogonalGroup_iff _ _).mp F.property
  have h : (((F : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * R * F).map ((↑) : ℝ → ℂ)).map Complex.re =
      (F : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * R * F := by rw [Matrix.map_map]; ext; simp
  rw [reInFrame_def, h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA, Matrix.one_mul,
    Matrix.mul_assoc, hA, Matrix.mul_one]

/-- Every real positive semidefinite matrix `R` of unit trace is the matrix of components, in the
frame `F`, of a density matrix: a positive semidefinite matrix of unit trace. -/
theorem exists_posSemidef_reInFrame_eq {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R.PosSemidef)
    (htr : R.trace = 1) :
    ∃ ρ : Matrix (Fin 3) (Fin 3) ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧ reInFrame F ρ = R := by
  have hre := reInFrame_transpose_mul_mul_map_ofReal F R
  set A := (F : Matrix (Fin 3) (Fin 3) ℝ)
  refine ⟨(Aᵀ * R * A).map ((↑) : ℝ → ℂ), ?_, ?_, hre⟩
  · refine posSemidef_map_ofReal_iff.mpr ?_
    simpa [conjTranspose_eq_transpose_of_trivial] using hR.conjTranspose_mul_mul_same A
  · have h : (Aᵀ * R * A).trace = 1 := by
      rw [trace_mul_cycle, (mem_orthogonalGroup_iff _ _).mp F.property, Matrix.one_mul, htr]
    rw [trace_map_ofReal, h, Complex.ofReal_one]

/-- The angular distribution, up to normalisation, of the decay of a spin-one state with density
matrix `ρ` into a final state of angular-momentum projection `±1` along the direction `n`, such
as a pair of massless fermions: `tr (ρ (n · S)²)`, the probability that the spin projection of the
state along a unit vector `n` is `±1`. -/
noncomputable def decayAngularDistribution (ρ : Matrix (Fin 3) (Fin 3) ℂ) (n : Fin 3 → ℝ) : ℝ :=
  Complex.re (ρ * (∑ k, (n k : ℂ) • Spin.spinOneMatrix k) ^ 2).trace

theorem decayAngularDistribution_def (n : Fin 3 → ℝ) :
    decayAngularDistribution ρ n =
      Complex.re (ρ * (∑ k, (n k : ℂ) • Spin.spinOneMatrix k) ^ 2).trace :=
  (rfl)

/-- The angular distribution is `|n|² tr ρ - nᵀ (Re ρ) n`. -/
theorem decayAngularDistribution_eq (n : Fin 3 → ℝ) :
    decayAngularDistribution ρ n = (n ⬝ᵥ n) * ρ.trace.re - n ⬝ᵥ (ρ.map Complex.re *ᵥ n) := by
  rw [decayAngularDistribution_def, Spin.sq_sum_smul_spinOneMatrix]
  simp only [mul_sub, mul_smul_comm, mul_one, trace_sub, trace_smul, Complex.sub_re, smul_eq_mul,
    Complex.re_ofReal_mul]
  congr 1
  simp only [trace, diag_apply, Matrix.mul_apply, Matrix.map_apply, vecMulVec_apply,
    Complex.re_sum, Complex.re_mul_ofReal, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The angular distribution in terms of the tensor polarization `Pᵢⱼ` of `ρ`:
`(2/3) |n|² tr ρ + (1/3) ∑ᵢⱼ nᵢ nⱼ Re Pᵢⱼ`, from `(n · S)² = (2/3) |n|² + (1/3) ∑ᵢⱼ nᵢ nⱼ Σᵢⱼ`. -/
theorem decayAngularDistribution_eq_tensorPolarization (n : Fin 3 → ℝ) :
    decayAngularDistribution ρ n = 2 / 3 * (n ⬝ᵥ n) * ρ.trace.re +
      1 / 3 * ∑ i, ∑ j, n i * n j * (Spin.tensorPolarization Spin.spinOneMatrix ρ i j).re := by
  rw [decayAngularDistribution_eq]
  simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, mulVec, map_apply, one_div,
    Spin.tensorPolarization_spinOneMatrix, Complex.sub_re, Complex.mul_re, Complex.div_ofNat_re,
    Complex.re_ofNat, Complex.add_re, Complex.div_ofNat_im, Complex.im_ofNat, zero_div,
    Complex.add_im, zero_mul, sub_zero, ↓reduceIte, zero_ne_one, Complex.zero_re, zero_sub,
    mul_neg, Fin.reduceEq, one_ne_zero]
  ring

/-- The frame-rotation law of the angular distribution: in a direction with Cartesian components
`m` in the frame `F`, the distribution is computed from the components `reInFrame F ρ`. -/
theorem decayAngularDistribution_transpose_mulVec (m : Fin 3 → ℝ) :
    decayAngularDistribution ρ ((F : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ m) =
      (m ⬝ᵥ m) * ρ.trace.re - m ⬝ᵥ (reInFrame F ρ *ᵥ m) := by
  set A := (F : Matrix (Fin 3) (Fin 3) ℝ)
  -- a quadratic form at `Aᵀ m` is the conjugated form at `m`; for `M = 1` it is `m ⬝ᵥ m`
  have key (M : Matrix (Fin 3) (Fin 3) ℝ) :
      (Aᵀ *ᵥ m) ⬝ᵥ (M *ᵥ (Aᵀ *ᵥ m)) = m ⬝ᵥ ((A * M * Aᵀ) *ᵥ m) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m A, ← mulVec_transpose]
  have hA : A * Aᵀ = 1 := (mem_orthogonalGroup_iff _ _).mp F.property
  have hm : (Aᵀ *ᵥ m) ⬝ᵥ (Aᵀ *ᵥ m) = m ⬝ᵥ m := by simpa [hA] using key 1
  rw [decayAngularDistribution_eq, reInFrame_def, hm, key]

/-! ### The polarization coefficients -/

/-- The polar anisotropy `λ_θ` of a spin-one state with density matrix `ρ`, in the frame `F`:
the coefficient of `cos² θ` in the decay angular distribution. -/
noncomputable def lambdaTheta (F : orthogonalGroup (Fin 3) ℝ) (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    ℝ :=
  (ρ.trace.re - 3 * reInFrame F ρ 2 2) / (ρ.trace.re + reInFrame F ρ 2 2)

/-- The azimuthal anisotropy `λ_φ` in the frame `F`: the coefficient of `sin² θ cos 2φ`. -/
noncomputable def lambdaPhi (F : orthogonalGroup (Fin 3) ℝ) (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    ℝ :=
  (reInFrame F ρ 1 1 - reInFrame F ρ 0 0) / (ρ.trace.re + reInFrame F ρ 2 2)

/-- The polar-azimuthal correlation `λ_θφ` in the frame `F`: the coefficient of
`sin 2θ cos φ`. -/
noncomputable def lambdaThetaPhi (F : orthogonalGroup (Fin 3) ℝ)
    (ρ : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  -(reInFrame F ρ 0 2 + reInFrame F ρ 2 0) / (ρ.trace.re + reInFrame F ρ 2 2)

/-- The coefficient `λ_φ^⊥` of `sin² θ sin 2φ` in the frame `F`; it vanishes for a density
matrix symmetric under reflection in the `xz`-plane of `F`. -/
noncomputable def lambdaPhiPerp (F : orthogonalGroup (Fin 3) ℝ)
    (ρ : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  -(reInFrame F ρ 0 1 + reInFrame F ρ 1 0) / (ρ.trace.re + reInFrame F ρ 2 2)

/-- The coefficient `λ_θφ^⊥` of `sin 2θ sin φ` in the frame `F`; it vanishes for a density
matrix symmetric under reflection in the `xz`-plane of `F`. -/
noncomputable def lambdaThetaPhiPerp (F : orthogonalGroup (Fin 3) ℝ)
    (ρ : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  -(reInFrame F ρ 1 2 + reInFrame F ρ 2 1) / (ρ.trace.re + reInFrame F ρ 2 2)

theorem lambdaTheta_def : lambdaTheta F ρ =
    (ρ.trace.re - 3 * reInFrame F ρ 2 2) /
      (ρ.trace.re + reInFrame F ρ 2 2) :=
  (rfl)

theorem lambdaPhi_def : lambdaPhi F ρ =
    (reInFrame F ρ 1 1 - reInFrame F ρ 0 0) / (ρ.trace.re + reInFrame F ρ 2 2) :=
  (rfl)

theorem lambdaThetaPhi_def : lambdaThetaPhi F ρ =
    -(reInFrame F ρ 0 2 + reInFrame F ρ 2 0) / (ρ.trace.re + reInFrame F ρ 2 2) :=
  (rfl)

theorem lambdaPhiPerp_def : lambdaPhiPerp F ρ =
    -(reInFrame F ρ 0 1 + reInFrame F ρ 1 0) / (ρ.trace.re + reInFrame F ρ 2 2) :=
  (rfl)

theorem lambdaThetaPhiPerp_def : lambdaThetaPhiPerp F ρ =
    -(reInFrame F ρ 1 2 + reInFrame F ρ 2 1) / (ρ.trace.re + reInFrame F ρ 2 2) :=
  (rfl)

/-- For a non-vanishing normaliser `N = tr ρ + ρ_zz`, `1 - λ_θ = 4 ρ_zz / N`. -/
theorem one_sub_lambdaTheta (h : ρ.trace.re + reInFrame F ρ 2 2 ≠ 0) :
    1 - lambdaTheta F ρ = 4 * reInFrame F ρ 2 2 / (ρ.trace.re + reInFrame F ρ 2 2) := by
  rw [lambdaTheta_def, one_sub_div h]
  congr 1
  ring

/-- For a non-vanishing normaliser `N = tr ρ + ρ_zz`, `1 + λ_θ - 2 λ_φ = 4 ρ_xx / N`. -/
theorem one_add_lambdaTheta_sub_two_mul_lambdaPhi (h : ρ.trace.re + reInFrame F ρ 2 2 ≠ 0) :
    1 + lambdaTheta F ρ - 2 * lambdaPhi F ρ =
      4 * reInFrame F ρ 0 0 / (ρ.trace.re + reInFrame F ρ 2 2) := by
  rw [lambdaTheta_def, lambdaPhi_def, eq_div_iff h]
  field_simp
  linarith [re_trace_eq_reInFrame F ρ]

/-- For a non-vanishing normaliser `N = tr ρ + ρ_zz`, `1 + λ_θ + 2 λ_φ = 4 ρ_yy / N`. -/
theorem one_add_lambdaTheta_add_two_mul_lambdaPhi (h : ρ.trace.re + reInFrame F ρ 2 2 ≠ 0) :
    1 + lambdaTheta F ρ + 2 * lambdaPhi F ρ =
      4 * reInFrame F ρ 1 1 / (ρ.trace.re + reInFrame F ρ 2 2) := by
  rw [lambdaTheta_def, lambdaPhi_def, eq_div_iff h]
  field_simp
  linarith [re_trace_eq_reInFrame F ρ]

/-- For a non-vanishing normaliser `N = tr ρ + ρ_zz`, `1 - λ_φ = 2 (tr ρ - ρ_yy) / N`. -/
theorem one_sub_lambdaPhi (h : ρ.trace.re + reInFrame F ρ 2 2 ≠ 0) :
    1 - lambdaPhi F ρ =
      2 * (ρ.trace.re - reInFrame F ρ 1 1) / (ρ.trace.re + reInFrame F ρ 2 2) := by
  rw [lambdaPhi_def, eq_div_iff h]
  field_simp
  linarith [re_trace_eq_reInFrame F ρ]

/-- The real part of the tensor polarization of the components `R = reInFrame F ρ`, regarded as a
density matrix: `Re Pᵢⱼ = δᵢⱼ tr ρ - (3/2) (Rᵢⱼ + Rⱼᵢ)`. -/
theorem re_tensorPolarization_spinOneMatrix_reInFrame (i j : Fin 3) :
    (Spin.tensorPolarization Spin.spinOneMatrix ((reInFrame F ρ).map ((↑) : ℝ → ℂ)) i j).re =
      (if i = j then ρ.trace.re else 0) - 3 / 2 * (reInFrame F ρ i j + reInFrame F ρ j i) := by
  rw [Spin.tensorPolarization_spinOneMatrix, trace_map_ofReal, trace_reInFrame]
  split_ifs <;> simp

/-- The numerator of `λ_θ` is the tensor polarization `P_zz` of the components of `ρ` in the
frame `F`. -/
theorem lambdaTheta_eq_re_tensorPolarization :
    lambdaTheta F ρ =
      (Spin.tensorPolarization Spin.spinOneMatrix ((reInFrame F ρ).map (↑)) 2 2).re /
        (ρ.trace.re + reInFrame F ρ 2 2) := by
  rw [re_tensorPolarization_spinOneMatrix_reInFrame, lambdaTheta_def, ite_eq_left rfl]
  ring

/-- The numerator of `λ_φ` is a third of `P_xx - P_yy`, in terms of the tensor polarization of the
components of `ρ` in the frame `F`. -/
theorem lambdaPhi_eq_re_tensorPolarization :
    lambdaPhi F ρ =
      ((Spin.tensorPolarization Spin.spinOneMatrix ((reInFrame F ρ).map (↑)) 0 0).re -
        (Spin.tensorPolarization Spin.spinOneMatrix ((reInFrame F ρ).map (↑)) 1 1).re) /
        (3 * (ρ.trace.re + reInFrame F ρ 2 2)) := by
  rw [re_tensorPolarization_spinOneMatrix_reInFrame, re_tensorPolarization_spinOneMatrix_reInFrame,
    lambdaPhi_def, ite_eq_left rfl, ite_eq_left rfl, ← mul_div_mul_left _ _ (three_ne_zero' ℝ)]
  ring

/-- The numerator of `λ_θφ` is two thirds of `P_xz`, in terms of the tensor polarization of the
components of `ρ` in the frame `F`. -/
theorem lambdaThetaPhi_eq_re_tensorPolarization :
    lambdaThetaPhi F ρ =
      2 * (Spin.tensorPolarization Spin.spinOneMatrix ((reInFrame F ρ).map (↑)) 0 2).re /
        (3 * (ρ.trace.re + reInFrame F ρ 2 2)) := by
  rw [re_tensorPolarization_spinOneMatrix_reInFrame, lambdaThetaPhi_def, ite_eq_right (by decide),
    ← mul_div_mul_left _ _ (three_ne_zero' ℝ)]
  ring

/-- The numerator of `λ_φ^⊥` is two thirds of `P_xy`, in terms of the tensor polarization of the
components of `ρ` in the frame `F`. -/
theorem lambdaPhiPerp_eq_re_tensorPolarization :
    lambdaPhiPerp F ρ =
      2 * (Spin.tensorPolarization Spin.spinOneMatrix ((reInFrame F ρ).map (↑)) 0 1).re /
        (3 * (ρ.trace.re + reInFrame F ρ 2 2)) := by
  rw [re_tensorPolarization_spinOneMatrix_reInFrame, lambdaPhiPerp_def, ite_eq_right (by decide),
    ← mul_div_mul_left _ _ (three_ne_zero' ℝ)]
  ring

/-- The numerator of `λ_θφ^⊥` is two thirds of `P_yz`, in terms of the tensor polarization of the
components of `ρ` in the frame `F`. -/
theorem lambdaThetaPhiPerp_eq_re_tensorPolarization :
    lambdaThetaPhiPerp F ρ =
      2 * (Spin.tensorPolarization Spin.spinOneMatrix ((reInFrame F ρ).map (↑)) 1 2).re /
        (3 * (ρ.trace.re + reInFrame F ρ 2 2)) := by
  rw [re_tensorPolarization_spinOneMatrix_reInFrame, lambdaThetaPhiPerp_def,
    ite_eq_right (by decide), ← mul_div_mul_left _ _ (three_ne_zero' ℝ)]
  ring

/-- Rescaling `ρ` by a real number rescales each of its components in the frame `F`. -/
theorem reInFrame_smul_apply (c : ℝ) (i j : Fin 3) :
    reInFrame F ((c : ℂ) • ρ) i j = c * reInFrame F ρ i j := by
  simp

/-- Rescaling `ρ` by a real number rescales the normaliser `tr ρ + ρ_zz` of the coefficients. -/
theorem re_trace_add_reInFrame_apply_two_two_smul (c : ℝ) :
    ((c : ℂ) • ρ).trace.re + reInFrame F ((c : ℂ) • ρ) 2 2 =
      c * (ρ.trace.re + reInFrame F ρ 2 2) := by
  rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul, reInFrame_smul_apply, mul_add]

/-- `λ_θ` is unchanged by a non-zero real rescaling of `ρ`. -/
theorem lambdaTheta_smul {c : ℝ} (hc : c ≠ 0) : lambdaTheta F ((c : ℂ) • ρ) = lambdaTheta F ρ := by
  rw [lambdaTheta_def, lambdaTheta_def, re_trace_add_reInFrame_apply_two_two_smul,
    ← mul_div_mul_left _ (ρ.trace.re + reInFrame F ρ 2 2) hc]
  simp only [reInFrame_smul_apply, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  ring

/-- `λ_φ` is unchanged by a non-zero real rescaling of `ρ`. -/
theorem lambdaPhi_smul {c : ℝ} (hc : c ≠ 0) : lambdaPhi F ((c : ℂ) • ρ) = lambdaPhi F ρ := by
  rw [lambdaPhi_def, lambdaPhi_def, re_trace_add_reInFrame_apply_two_two_smul,
    ← mul_div_mul_left _ (ρ.trace.re + reInFrame F ρ 2 2) hc]
  simp only [reInFrame_smul_apply]
  ring

/-- `λ_θφ` is unchanged by a non-zero real rescaling of `ρ`. -/
theorem lambdaThetaPhi_smul {c : ℝ} (hc : c ≠ 0) :
    lambdaThetaPhi F ((c : ℂ) • ρ) = lambdaThetaPhi F ρ := by
  rw [lambdaThetaPhi_def, lambdaThetaPhi_def, re_trace_add_reInFrame_apply_two_two_smul,
    ← mul_div_mul_left _ (ρ.trace.re + reInFrame F ρ 2 2) hc]
  simp only [reInFrame_smul_apply]
  ring

/-- `λ_φ^⊥` is unchanged by a non-zero real rescaling of `ρ`. -/
theorem lambdaPhiPerp_smul {c : ℝ} (hc : c ≠ 0) :
    lambdaPhiPerp F ((c : ℂ) • ρ) = lambdaPhiPerp F ρ := by
  rw [lambdaPhiPerp_def, lambdaPhiPerp_def, re_trace_add_reInFrame_apply_two_two_smul,
    ← mul_div_mul_left _ (ρ.trace.re + reInFrame F ρ 2 2) hc]
  simp only [reInFrame_smul_apply]
  ring

/-- `λ_θφ^⊥` is unchanged by a non-zero real rescaling of `ρ`. -/
theorem lambdaThetaPhiPerp_smul {c : ℝ} (hc : c ≠ 0) :
    lambdaThetaPhiPerp F ((c : ℂ) • ρ) = lambdaThetaPhiPerp F ρ := by
  rw [lambdaThetaPhiPerp_def, lambdaThetaPhiPerp_def, re_trace_add_reInFrame_apply_two_two_smul,
    ← mul_div_mul_left _ (ρ.trace.re + reInFrame F ρ 2 2) hc]
  simp only [reInFrame_smul_apply]
  ring

/-- For a positive semidefinite `ρ`, the normaliser `tr ρ + ρ_zz` of the coefficients is
non-negative. -/
theorem re_trace_add_reInFrame_apply_two_two_nonneg {ρ : Matrix (Fin 3) (Fin 3) ℂ}
    (hρ : ρ.PosSemidef) : 0 ≤ ρ.trace.re + reInFrame F ρ 2 2 := by
  rw [← trace_reInFrame]
  exact add_nonneg (posSemidef_reInFrame F hρ).trace_nonneg (posSemidef_reInFrame F hρ).diag_nonneg

/-- For a positive semidefinite `ρ`, the normaliser `tr ρ + ρ_zz` of the coefficients vanishes
exactly when the diagonal of `reInFrame F ρ` does; every coefficient is then `0`. -/
theorem re_trace_add_reInFrame_apply_two_two_eq_zero_iff {ρ : Matrix (Fin 3) (Fin 3) ℂ}
    (hρ : ρ.PosSemidef) :
    ρ.trace.re + reInFrame F ρ 2 2 = 0 ↔ ∀ i, reInFrame F ρ i i = 0 := by
  have hR := posSemidef_reInFrame F hρ
  have hx := hR.diag_nonneg (i := 0)
  have hy := hR.diag_nonneg (i := 1)
  have hz := hR.diag_nonneg (i := 2)
  rw [re_trace_eq_reInFrame]
  refine ⟨fun h i => ?_, fun h => by rw [h 0, h 1, h 2]; norm_num⟩
  fin_cases i <;> dsimp <;> linarith

/-- **The decay angular distribution in terms of the polarization coefficients.** In the direction
with polar angle `θ` and azimuth `φ` with respect to the frame `F`, the angular distribution is
`(1 + λ_θ cos² θ + λ_φ sin² θ cos 2φ + λ_θφ sin 2θ cos φ + λ_φ^⊥ sin² θ sin 2φ
  + λ_θφ^⊥ sin 2θ sin φ)` up to the normalisation `(tr ρ + ρ_zz) / 2`. -/
theorem decayAngularDistribution_eq_lambda (θ φ : ℝ)
    (h : ρ.trace.re + reInFrame F ρ 2 2 ≠ 0) :
    decayAngularDistribution ρ
        ((F : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ![sin θ * cos φ, sin θ * sin φ, cos θ]) =
      (ρ.trace.re + reInFrame F ρ 2 2) / 2 *
        (1 + lambdaTheta F ρ * cos θ ^ 2 + lambdaPhi F ρ * sin θ ^ 2 * cos (2 * φ) +
          lambdaThetaPhi F ρ * sin (2 * θ) * cos φ +
          lambdaPhiPerp F ρ * sin θ ^ 2 * sin (2 * φ) +
          lambdaThetaPhiPerp F ρ * sin (2 * θ) * sin φ) := by
  rw [decayAngularDistribution_transpose_mulVec, lambdaTheta_def, lambdaPhi_def,
    lambdaThetaPhi_def, lambdaPhiPerp_def, lambdaThetaPhiPerp_def]
  rw [re_trace_eq_reInFrame F ρ] at h ⊢
  set R := reInFrame F ρ
  simp only [dotProduct, mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h ⊢
  rw [cos_two_mul, sin_two_mul, sin_two_mul]
  -- after clearing the denominator `N = R₀₀ + R₁₁ + 2 R₂₂`, the two sides differ only by
  -- multiples of `sin² φ + cos² φ - 1` and `sin² θ + cos² θ - 1`
  field_simp
  linear_combination (2 * sin θ ^ 2 * (R 0 0 + R 2 2)) * sin_sq_add_cos_sq φ +
    (R 0 0 + R 1 1 + 2 * R 2 2) * sin_sq_add_cos_sq θ

/-! ### The physical region -/

/-- The physical region of the polarization coefficients `(λ_θ, λ_φ, λ_θφ)`:
`λ_θ ≤ 1`, `|λ_φ| ≤ (1 + λ_θ) / 2` and `4 λ_θφ² ≤ (1 - λ_θ) (1 + λ_θ - 2 λ_φ)`. -/
def polarizationRegion : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ≤ 1 ∧ |p.2.1| ≤ (1 + p.1) / 2 ∧ 4 * p.2.2 ^ 2 ≤ (1 - p.1) * (1 + p.1 - 2 * p.2.1)}

@[simp]
theorem mem_polarizationRegion {p : ℝ × ℝ × ℝ} :
    p ∈ polarizationRegion ↔
      p.1 ≤ 1 ∧ |p.2.1| ≤ (1 + p.1) / 2 ∧ 4 * p.2.2 ^ 2 ≤ (1 - p.1) * (1 + p.1 - 2 * p.2.1) :=
  Iff.rfl

/-- The coefficients `(λ_θ, λ_φ, λ_θφ)` of a positive semidefinite density matrix, in any frame,
lie in the physical region. -/
theorem lambda_mem_polarizationRegion {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hρ : ρ.PosSemidef) :
    (lambdaTheta F ρ, lambdaPhi F ρ, lambdaThetaPhi F ρ) ∈ polarizationRegion := by
  have hR := posSemidef_reInFrame F hρ
  rcases (re_trace_add_reInFrame_apply_two_two_nonneg F hρ).eq_or_lt with hD | hD
  · -- a vanishing normaliser makes the triple `(0, 0, 0)`, which lies in the region
    rw [lambdaTheta_def, lambdaPhi_def, lambdaThetaPhi_def, ← hD, div_zero, div_zero, div_zero]
    norm_num
  -- `1 - λ_θ`, `1 + λ_θ ∓ 2 λ_φ` are the diagonal components `4 ρ_zz`, `4 ρ_xx`, `4 ρ_yy` over
  -- the normaliser, so they are non-negative
  have hz := div_nonneg (mul_nonneg zero_le_four (hR.diag_nonneg (i := 2))) hD.le
  have hx := div_nonneg (mul_nonneg zero_le_four (hR.diag_nonneg (i := 0))) hD.le
  have hy := div_nonneg (mul_nonneg zero_le_four (hR.diag_nonneg (i := 1))) hD.le
  rw [← one_sub_lambdaTheta F ρ hD.ne'] at hz
  rw [← one_add_lambdaTheta_sub_two_mul_lambdaPhi F ρ hD.ne'] at hx
  rw [← one_add_lambdaTheta_add_two_mul_lambdaPhi F ρ hD.ne'] at hy
  refine ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  -- the minor condition is the Cauchy-Schwarz bound `ρ_xz² ≤ ρ_xx ρ_zz`, over `N²`
  rw [one_sub_lambdaTheta F ρ hD.ne', one_add_lambdaTheta_sub_two_mul_lambdaPhi F ρ hD.ne',
    lambdaThetaPhi_def, (isSymm_reInFrame F hρ.isHermitian).apply 0 2, div_pow,
    mul_div_assoc', div_mul_div_comm, ← sq]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith [hR.sq_apply_le 0 2]

/-- Every point of the physical region is attained, in any frame, by a density matrix: a
positive semidefinite matrix of unit trace. -/
theorem exists_posSemidef_of_mem_polarizationRegion {p : ℝ × ℝ × ℝ}
    (hp : p ∈ polarizationRegion) :
    ∃ ρ : Matrix (Fin 3) (Fin 3) ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (lambdaTheta F ρ, lambdaPhi F ρ, lambdaThetaPhi F ρ) = p := by
  obtain ⟨a, b, c⟩ := p
  obtain ⟨ha, hb, hc⟩ := mem_polarizationRegion.mp hp
  dsimp only at ha hb hc
  have hk : 0 < 3 + a := by linarith [abs_nonneg b]
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  -- the components, in the frame `F`, of the real density matrix realising `(a, b, c)`
  set R₀ : Matrix (Fin 3) (Fin 3) ℝ :=
    !![(1 + a - 2 * b) / (3 + a), 0, -(2 * c) / (3 + a);
      0, (1 + a + 2 * b) / (3 + a), 0;
      -(2 * c) / (3 + a), 0, (1 - a) / (3 + a)] with hR₀
  have hR₀psd : R₀.PosSemidef := by
    have h := posSemidef_fin_three_xz_iff (𝕜 := ℝ) (p := (1 + a - 2 * b) / (3 + a))
      (s := (1 + a + 2 * b) / (3 + a)) (r := (1 - a) / (3 + a)) (q := -(2 * c) / (3 + a))
    simp only [RCLike.ofReal_real_eq_id, id] at h
    refine h.mpr ⟨div_nonneg (by linarith) hk.le,
      div_nonneg (by linarith) hk.le, div_nonneg (by linarith) hk.le, ?_⟩
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  -- the entries of `R₀` that the trace and the coefficients read off
  have h₀₀ : R₀ 0 0 = (1 + a - 2 * b) / (3 + a) := by simp [hR₀]
  have h₁₁ : R₀ 1 1 = (1 + a + 2 * b) / (3 + a) := by simp [hR₀]
  have h₂₂ : R₀ 2 2 = (1 - a) / (3 + a) := by simp [hR₀]
  have h₀₂ : R₀ 0 2 = -(2 * c) / (3 + a) := by simp [hR₀]
  have h₂₀ : R₀ 2 0 = -(2 * c) / (3 + a) := by simp [hR₀]
  have htr : R₀.trace = 1 := by
    rw [trace_fin_three, h₀₀, h₁₁, h₂₂]
    field_simp
    ring
  obtain ⟨ρ, hρ, hρtr, hre⟩ := exists_posSemidef_reInFrame_eq F hR₀psd htr
  refine ⟨ρ, hρ, hρtr, ?_⟩
  rw [lambdaTheta_def, lambdaPhi_def, lambdaThetaPhi_def, hre, hρtr, Complex.one_re, h₀₀, h₁₁,
    h₂₂, h₀₂, h₂₀]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> field_simp <;> ring

/-- **The physical region of the polarization coefficients.** In any frame, a point
`(λ_θ, λ_φ, λ_θφ)` is the coefficient triple of some density matrix if and only if it lies in
`polarizationRegion`. -/
theorem mem_polarizationRegion_iff_exists {p : ℝ × ℝ × ℝ} :
    p ∈ polarizationRegion ↔ ∃ ρ : Matrix (Fin 3) (Fin 3) ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (lambdaTheta F ρ, lambdaPhi F ρ, lambdaThetaPhi F ρ) = p :=
  ⟨exists_posSemidef_of_mem_polarizationRegion F, fun ⟨_, hρ, _, h⟩ =>
    h ▸ lambda_mem_polarizationRegion F hρ⟩

/-- The polar anisotropy of a positive semidefinite density matrix lies in `[-1, 1]`. -/
theorem lambdaTheta_mem_Icc {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hρ : ρ.PosSemidef) :
    lambdaTheta F ρ ∈ Set.Icc (-1) 1 := by
  obtain ⟨h₁, h₂, -⟩ := lambda_mem_polarizationRegion F hρ
  exact ⟨by linarith [abs_nonneg (lambdaPhi F ρ)], h₁⟩

/-- The physical region is convex. -/
theorem convex_polarizationRegion : Convex ℝ polarizationRegion := by
  rintro ⟨a₁, b₁, c₁⟩ ⟨ha₁, hb₁, hc₁⟩ ⟨a₂, b₂, c₂⟩ ⟨ha₂, hb₂, hc₂⟩ s t hs ht hst
  dsimp only at ha₁ hb₁ hc₁ ha₂ hb₂ hc₂
  obtain ⟨hb₁l, hb₁r⟩ := abs_le.mp hb₁
  obtain ⟨hb₂l, hb₂r⟩ := abs_le.mp hb₂
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_polarizationRegion]
  -- the two factors of the last condition are affine and non-negative on the region
  set u₁ := 1 - a₁
  set u₂ := 1 - a₂
  set w₁ := 1 + a₁ - 2 * b₁
  set w₂ := 1 + a₂ - 2 * b₂
  have hu₁ : 0 ≤ u₁ := by linarith
  have hu₂ : 0 ≤ u₂ := by linarith
  have hw₁ : 0 ≤ w₁ := by linarith
  have hw₂ : 0 ≤ w₂ := by linarith
  -- the cross term `8 c₁ c₂ ≤ u₁ w₂ + u₂ w₁`
  have hcross : 8 * (c₁ * c₂) ≤ u₁ * w₂ + u₂ * w₁ := by
    have h₁ : (8 * (c₁ * c₂)) ^ 2 ≤ (u₁ * w₂ + u₂ * w₁) ^ 2 := by
      nlinarith [mul_le_mul hc₁ hc₂ (by positivity) (mul_nonneg hu₁ hw₁),
        sq_nonneg (u₁ * w₂ - u₂ * w₁)]
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h₁ (by positivity))
  refine ⟨by nlinarith, abs_le.mpr ⟨by nlinarith, by nlinarith⟩, ?_⟩
  have ht' : t = 1 - s := by linarith
  subst ht'
  nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hc₁),
    mul_nonneg (sq_nonneg (1 - s)) (sub_nonneg.mpr hc₂), mul_nonneg hs ht,
    mul_nonneg (mul_nonneg hs ht) (sub_nonneg.mpr hcross)]

/-- The physical region is closed. -/
theorem isClosed_polarizationRegion : IsClosed polarizationRegion := by
  simp only [polarizationRegion, Set.ofPred_and]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))

/-! ### The frame-invariant combination -/

/-- The combination `lambdaTilde = (λ_θ + 3 λ_φ) / (1 - λ_φ)` of the polarization coefficients
in the frame `F`. It is `0` on the exceptional locus `λ_φ = 1`, where the quotient is undefined. -/
noncomputable def lambdaTilde (F : orthogonalGroup (Fin 3) ℝ) (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    ℝ :=
  (lambdaTheta F ρ + 3 * lambdaPhi F ρ) / (1 - lambdaPhi F ρ)

theorem lambdaTilde_def :
    lambdaTilde F ρ = (lambdaTheta F ρ + 3 * lambdaPhi F ρ) / (1 - lambdaPhi F ρ) :=
  (rfl)

/-- The exceptional locus `λ_φ = 1` of `lambdaTilde` is where the `yy` component of `ρ` in the
frame `F` carries the whole trace. -/
theorem lambdaPhi_eq_one_iff (h : ρ.trace.re + reInFrame F ρ 2 2 ≠ 0) :
    lambdaPhi F ρ = 1 ↔ reInFrame F ρ 1 1 = ρ.trace.re := by
  rw [eq_comm, ← sub_eq_zero, one_sub_lambdaPhi F ρ h, div_eq_zero_iff, or_iff_left h,
    eq_comm (a := reInFrame F ρ 1 1)]
  simp [sub_eq_zero]

/-- `lambdaTilde` in terms of the `yy` component of `ρ` in the frame `F` and the trace of `ρ`. -/
theorem lambdaTilde_eq (h : ρ.trace.re + reInFrame F ρ 2 2 ≠ 0) :
    lambdaTilde F ρ =
      (3 * reInFrame F ρ 1 1 - ρ.trace.re) / (ρ.trace.re - reInFrame F ρ 1 1) := by
  -- numerator and denominator of `lambdaTilde` are twice those of the target over the
  -- common normaliser `tr ρ + ρ_zz`
  have hnum : lambdaTheta F ρ + 3 * lambdaPhi F ρ = 2 * (3 * reInFrame F ρ 1 1 - ρ.trace.re) /
      (ρ.trace.re + reInFrame F ρ 2 2) := by
    have hsplit : lambdaTheta F ρ + 3 * lambdaPhi F ρ =
        (1 + lambdaTheta F ρ + 2 * lambdaPhi F ρ) - (1 - lambdaPhi F ρ) := by ring
    rw [hsplit, one_add_lambdaTheta_add_two_mul_lambdaPhi F ρ h, one_sub_lambdaPhi F ρ h,
      ← sub_div]
    congr 1
    ring
  rw [lambdaTilde_def, hnum, one_sub_lambdaPhi F ρ h, div_div_div_cancel_right₀ h,
    mul_div_mul_left _ _ two_ne_zero]

/-- For a positive semidefinite density matrix, `lambdaTilde` in terms of the `yy` component of
`ρ` in the frame `F` and the trace of `ρ`. -/
theorem lambdaTilde_eq_of_posSemidef {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hρ : ρ.PosSemidef) :
    lambdaTilde F ρ =
      (3 * reInFrame F ρ 1 1 - ρ.trace.re) / (ρ.trace.re - reInFrame F ρ 1 1) := by
  by_cases hD : ρ.trace.re + reInFrame F ρ 2 2 = 0
  · -- the diagonal vanishes, so both sides are `0`
    have hd := (re_trace_add_reInFrame_apply_two_two_eq_zero_iff F hρ).mp hD
    have hT : ρ.trace.re = 0 := by
      rw [re_trace_eq_reInFrame, hd 0, hd 1, hd 2]
      norm_num
    rw [lambdaTilde_def, lambdaTheta_def, lambdaPhi_def, hD, hd 1, hT]
    simp
  · exact lambdaTilde_eq F ρ hD

/-- **Frame invariance of `lambdaTilde`.** For a positive semidefinite density matrix,
`lambdaTilde` takes the same value in any two frames with the same `y`-axis, that is, in any two
frames related by a rotation about the normal to the production plane. -/
theorem lambdaTilde_eq_lambdaTilde_of_apply_one_eq {F F' : orthogonalGroup (Fin 3) ℝ}
    (hF : (F : Matrix (Fin 3) (Fin 3) ℝ) 1 = (F' : Matrix (Fin 3) (Fin 3) ℝ) 1)
    {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hρ : ρ.PosSemidef) :
    lambdaTilde F ρ = lambdaTilde F' ρ := by
  rw [lambdaTilde_eq_of_posSemidef F hρ, lambdaTilde_eq_of_posSemidef F' hρ, reInFrame_apply,
    reInFrame_apply, hF]

end EpsilonEridani.QFT.Quarkonium
