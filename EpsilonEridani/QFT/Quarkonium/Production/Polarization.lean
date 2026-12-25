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
change of frame acts on it by conjugation, and its trace is that of `ρ`.

## The coefficients

In the direction with polar angle `θ` and azimuth `φ` with respect to `F`,
`decayAngularDistribution_eq_lambda` expands the distribution as

`(tr ρ + ρ_zz) / 2 · (1 + λ_θ cos² θ + λ_φ sin² θ cos 2φ + λ_θφ sin 2θ cos φ
  + λ_φ^⊥ sin² θ sin 2φ + λ_θφ^⊥ sin 2θ sin φ)`,

where `ρ_zz` is a component of `reInFrame F ρ` and the coefficients (`lambdaTheta`, `lambdaPhi`,
`lambdaThetaPhi`, `lambdaPhiPerp`, `lambdaThetaPhiPerp`) are explicit ratios of linear
functionals of the components of `reInFrame F ρ`, for instance
`λ_θ = (tr ρ - 3 ρ_zz) / (tr ρ + ρ_zz)`. The last two vanish when `ρ` is symmetric under
reflection in the production plane. The coefficients are homogeneous of degree zero in `ρ`, so
the trace of `ρ` need not be normalised.

## Results

* **The physical region** (`mem_polarizationRegion_iff_exists`). In any frame, the triples
  `(λ_θ, λ_φ, λ_θφ)` of density matrices are exactly the points of `polarizationRegion`:
  `λ_θ ≤ 1`, `|λ_φ| ≤ (1 + λ_θ) / 2` and `4 λ_θφ² ≤ (1 - λ_θ) (1 + λ_θ - 2 λ_φ)`. The three
  conditions are the non-negativity of `ρ_xx`, `ρ_yy`, `ρ_zz` and of the `xz` minor of
  `reInFrame F ρ`. In particular `λ_θ ∈ [-1, 1]` (`lambdaTheta_mem_Icc`), and the region is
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

/-- The `ij` component of `ρ` in the frame `F` depends only on the `i`-th and `j`-th axes of `F`. -/
theorem reInFrame_apply (i j : Fin 3) :
    reInFrame F ρ i j =
      (F : Matrix (Fin 3) (Fin 3) ℝ) i ⬝ᵥ
        (ρ.map Complex.re *ᵥ (F : Matrix (Fin 3) (Fin 3) ℝ) j) := by
  rw [reInFrame_def, mul_mul_apply, transpose_transpose]

/-- A change of frame preserves the trace. -/
@[simp]
theorem trace_reInFrame : (reInFrame F ρ).trace = ρ.trace.re := by
  rw [reInFrame_def, trace_mul_cycle, (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp F.property, one_mul]
  simp [trace]

/-- The real part of a positive semidefinite density matrix is positive semidefinite in every
frame. -/
theorem posSemidef_reInFrame {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hρ : ρ.PosSemidef) :
    (reInFrame F ρ).PosSemidef := by
  have h : ρ.map RCLike.re = ρ.map Complex.re := by ext; simp
  have := hρ.map_rclikeRe.mul_mul_conjTranspose_same (F : Matrix (Fin 3) (Fin 3) ℝ)
  rwa [h, conjTranspose_eq_transpose_of_trivial, ← reInFrame_def] at this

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

/-- The frame-rotation law of the angular distribution: in a direction with Cartesian components
`m` in the frame `F`, the distribution is computed from the components `reInFrame F ρ`. -/
theorem decayAngularDistribution_transpose_mulVec (m : Fin 3 → ℝ) :
    decayAngularDistribution ρ ((F : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ m) =
      (m ⬝ᵥ m) * (reInFrame F ρ).trace - m ⬝ᵥ (reInFrame F ρ *ᵥ m) := by
  set A := (F : Matrix (Fin 3) (Fin 3) ℝ)
  have hA : A * Aᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp F.property
  have hm : (Aᵀ *ᵥ m) ⬝ᵥ (Aᵀ *ᵥ m) = m ⬝ᵥ m := by
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hA, one_mulVec, dotProduct_comm]
  rw [decayAngularDistribution_eq, trace_reInFrame, reInFrame_def, hm, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_mulVec m A, ← mulVec_transpose]

/-! ### The polarization coefficients -/

/-- The polar anisotropy `λ_θ` of a spin-one state with density matrix `ρ`, in the frame `F`:
the coefficient of `cos² θ` in the decay angular distribution. -/
noncomputable def lambdaTheta (F : orthogonalGroup (Fin 3) ℝ) (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    ℝ :=
  ((reInFrame F ρ).trace - 3 * reInFrame F ρ 2 2) / ((reInFrame F ρ).trace + reInFrame F ρ 2 2)

/-- The azimuthal anisotropy `λ_φ` in the frame `F`: the coefficient of `sin² θ cos 2φ`. -/
noncomputable def lambdaPhi (F : orthogonalGroup (Fin 3) ℝ) (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    ℝ :=
  (reInFrame F ρ 1 1 - reInFrame F ρ 0 0) / ((reInFrame F ρ).trace + reInFrame F ρ 2 2)

/-- The polar-azimuthal correlation `λ_θφ` in the frame `F`: the coefficient of
`sin 2θ cos φ`. -/
noncomputable def lambdaThetaPhi (F : orthogonalGroup (Fin 3) ℝ)
    (ρ : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  -(reInFrame F ρ 0 2 + reInFrame F ρ 2 0) / ((reInFrame F ρ).trace + reInFrame F ρ 2 2)

/-- The coefficient `λ_φ^⊥` of `sin² θ sin 2φ` in the frame `F`; it vanishes for a density
matrix symmetric under reflection in the `xz`-plane of `F`. -/
noncomputable def lambdaPhiPerp (F : orthogonalGroup (Fin 3) ℝ)
    (ρ : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  -(reInFrame F ρ 0 1 + reInFrame F ρ 1 0) / ((reInFrame F ρ).trace + reInFrame F ρ 2 2)

/-- The coefficient `λ_θφ^⊥` of `sin 2θ sin φ` in the frame `F`; it vanishes for a density
matrix symmetric under reflection in the `xz`-plane of `F`. -/
noncomputable def lambdaThetaPhiPerp (F : orthogonalGroup (Fin 3) ℝ)
    (ρ : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  -(reInFrame F ρ 1 2 + reInFrame F ρ 2 1) / ((reInFrame F ρ).trace + reInFrame F ρ 2 2)

theorem lambdaTheta_def : lambdaTheta F ρ =
    ((reInFrame F ρ).trace - 3 * reInFrame F ρ 2 2) /
      ((reInFrame F ρ).trace + reInFrame F ρ 2 2) :=
  (rfl)

theorem lambdaPhi_def : lambdaPhi F ρ =
    (reInFrame F ρ 1 1 - reInFrame F ρ 0 0) / ((reInFrame F ρ).trace + reInFrame F ρ 2 2) :=
  (rfl)

theorem lambdaThetaPhi_def : lambdaThetaPhi F ρ =
    -(reInFrame F ρ 0 2 + reInFrame F ρ 2 0) / ((reInFrame F ρ).trace + reInFrame F ρ 2 2) :=
  (rfl)

theorem lambdaPhiPerp_def : lambdaPhiPerp F ρ =
    -(reInFrame F ρ 0 1 + reInFrame F ρ 1 0) / ((reInFrame F ρ).trace + reInFrame F ρ 2 2) :=
  (rfl)

theorem lambdaThetaPhiPerp_def : lambdaThetaPhiPerp F ρ =
    -(reInFrame F ρ 1 2 + reInFrame F ρ 2 1) / ((reInFrame F ρ).trace + reInFrame F ρ 2 2) :=
  (rfl)

/-- **The decay angular distribution in terms of the polarization coefficients.** In the direction
with polar angle `θ` and azimuth `φ` with respect to the frame `F`, the angular distribution is
`(1 + λ_θ cos² θ + λ_φ sin² θ cos 2φ + λ_θφ sin 2θ cos φ + λ_φ^⊥ sin² θ sin 2φ
  + λ_θφ^⊥ sin 2θ sin φ)` up to the normalisation `(tr ρ + ρ_zz) / 2`. -/
theorem decayAngularDistribution_eq_lambda (θ φ : ℝ)
    (h : (reInFrame F ρ).trace + reInFrame F ρ 2 2 ≠ 0) :
    decayAngularDistribution ρ
        ((F : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ![sin θ * cos φ, sin θ * sin φ, cos θ]) =
      ((reInFrame F ρ).trace + reInFrame F ρ 2 2) / 2 *
        (1 + lambdaTheta F ρ * cos θ ^ 2 + lambdaPhi F ρ * sin θ ^ 2 * cos (2 * φ) +
          lambdaThetaPhi F ρ * sin (2 * θ) * cos φ +
          lambdaPhiPerp F ρ * sin θ ^ 2 * sin (2 * φ) +
          lambdaThetaPhiPerp F ρ * sin (2 * θ) * sin φ) := by
  rw [decayAngularDistribution_transpose_mulVec, lambdaTheta_def, lambdaPhi_def,
    lambdaThetaPhi_def, lambdaPhiPerp_def, lambdaThetaPhiPerp_def]
  set R := reInFrame F ρ
  simp only [trace_fin_three, dotProduct, mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h ⊢
  rw [cos_two_mul, sin_two_mul, sin_two_mul]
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
  rw [lambdaTheta_def, lambdaPhi_def, lambdaThetaPhi_def]
  set R := reInFrame F ρ
  have hx := hR.diag_nonneg (i := 0)
  have hy := hR.diag_nonneg (i := 1)
  have hz := hR.diag_nonneg (i := 2)
  have hc := hR.sq_apply_le 0 2
  have hsymm : R 2 0 = R 0 2 := by simpa using hR.1.apply 0 2
  rw [trace_fin_three, hsymm]
  rcases (add_nonneg (add_nonneg (add_nonneg hx hy) hz) hz).eq_or_lt with hD | hD
  · simp [← hD]
  refine ⟨?_, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [div_le_one hD]; linarith
  · rw [le_div_iff₀ hD]; field_simp; linarith
  · rw [div_le_iff₀ hD]; field_simp; linarith
  · rw [div_pow, ← sub_nonneg]
    field_simp
    nlinarith

/-- A real `3 × 3` matrix whose only off-diagonal entries are its `xz` entries, equal to each
other, is positive semidefinite when its diagonal entries and its `xz` minor are non-negative. -/
private theorem posSemidef_xzBlock {p s r q : ℝ} (hp : 0 ≤ p) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hq : q ^ 2 ≤ p * r) :
    (!![p, 0, q; 0, s, 0; q, 0, r] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, of_apply, cons_val',
    cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, empty_val',
    cons_val_fin_one, head_fin_const]
  -- the `xz` block is a non-negative binary quadratic form
  have h₁ : 0 ≤ p * x 0 ^ 2 + 2 * q * x 0 * x 2 + r * x 2 ^ 2 := by
    rcases hp.eq_or_lt with h₀ | h₀
    · have hq₀ : q = 0 := by nlinarith [sq_nonneg q]
      subst hq₀ h₀
      nlinarith [mul_nonneg hr (sq_nonneg (x 2))]
    · nlinarith [sq_nonneg (p * x 0 + q * x 2), mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg (x 2))]
  nlinarith [mul_nonneg hs (sq_nonneg (x 1))]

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
    refine posSemidef_xzBlock (div_nonneg (by linarith) hk.le) (div_nonneg (by linarith) hk.le)
      (div_nonneg (by linarith) hk.le) ?_
    rw [div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)
  set A := (F : Matrix (Fin 3) (Fin 3) ℝ)
  have hA : A * Aᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).mp F.property
  have hre : reInFrame F ((Aᵀ * R₀ * A).map ((↑) : ℝ → ℂ)) = R₀ := by
    have : ((Aᵀ * R₀ * A).map ((↑) : ℝ → ℂ)).map Complex.re = Aᵀ * R₀ * A := by ext; simp
    rw [reInFrame_def, this, ← mul_assoc, ← mul_assoc, hA, one_mul, mul_assoc, hA, mul_one]
  refine ⟨(Aᵀ * R₀ * A).map (↑), ?_, ?_, ?_⟩
  · refine posSemidef_map_ofReal_iff.mpr ?_
    simpa [conjTranspose_eq_transpose_of_trivial] using hR₀psd.conjTranspose_mul_mul_same A
  · have := trace_reInFrame F ((Aᵀ * R₀ * A).map ((↑) : ℝ → ℂ))
    rw [hre] at this
    have him : ((Aᵀ * R₀ * A).map ((↑) : ℝ → ℂ)).trace.im = 0 := by simp [trace]
    apply Complex.ext
    · rw [← this, trace_fin_three]
      simp only [hR₀, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, head_cons,
        tail_cons, empty_val', cons_val_fin_one, head_fin_const, Complex.one_re]
      field_simp
      ring
    · simpa using him
  · rw [lambdaTheta_def, lambdaPhi_def, lambdaThetaPhi_def, hre, trace_fin_three]
    simp only [hR₀, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, head_cons,
      tail_cons, empty_val', cons_val_fin_one, head_fin_const]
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
theorem lambdaPhi_eq_one_iff (h : (reInFrame F ρ).trace + reInFrame F ρ 2 2 ≠ 0) :
    lambdaPhi F ρ = 1 ↔ reInFrame F ρ 1 1 = ρ.trace.re := by
  rw [lambdaPhi_def, div_eq_one_iff_eq h, ← trace_reInFrame F ρ, trace_fin_three]
  constructor <;> intro h' <;> linarith

/-- `lambdaTilde` in terms of the `yy` component of `ρ` in the frame `F` and the trace of `ρ`. -/
theorem lambdaTilde_eq (h : (reInFrame F ρ).trace + reInFrame F ρ 2 2 ≠ 0) :
    lambdaTilde F ρ =
      (3 * reInFrame F ρ 1 1 - ρ.trace.re) / (ρ.trace.re - reInFrame F ρ 1 1) := by
  rw [lambdaTilde_def, lambdaTheta_def, lambdaPhi_def, ← trace_reInFrame F ρ]
  set R := reInFrame F ρ
  rw [trace_fin_three] at h ⊢
  have h₁ : 1 - (R 1 1 - R 0 0) / (R 0 0 + R 1 1 + R 2 2 + R 2 2) =
      2 * (R 0 0 + R 1 1 + R 2 2 - R 1 1) / (R 0 0 + R 1 1 + R 2 2 + R 2 2) := by
    field_simp; ring
  have h₂ : (R 0 0 + R 1 1 + R 2 2 - 3 * R 2 2) / (R 0 0 + R 1 1 + R 2 2 + R 2 2) +
      3 * ((R 1 1 - R 0 0) / (R 0 0 + R 1 1 + R 2 2 + R 2 2)) =
      2 * (3 * R 1 1 - (R 0 0 + R 1 1 + R 2 2)) / (R 0 0 + R 1 1 + R 2 2 + R 2 2) := by
    field_simp; ring
  rw [h₁, h₂, div_div_div_cancel_right₀ h, mul_div_mul_left _ _ two_ne_zero]

/-- For a positive semidefinite density matrix, `lambdaTilde` in terms of the `yy` component of
`ρ` in the frame `F` and the trace of `ρ`. -/
theorem lambdaTilde_eq_of_posSemidef {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hρ : ρ.PosSemidef) :
    lambdaTilde F ρ =
      (3 * reInFrame F ρ 1 1 - ρ.trace.re) / (ρ.trace.re - reInFrame F ρ 1 1) := by
  have hR := posSemidef_reInFrame F hρ
  by_cases hD : (reInFrame F ρ).trace + reInFrame F ρ 2 2 = 0
  · have hx := hR.diag_nonneg (i := 0)
    have hy := hR.diag_nonneg (i := 1)
    have hz := hR.diag_nonneg (i := 2)
    have hT := trace_reInFrame F ρ
    rw [trace_fin_three] at hD hT
    have hy0 : reInFrame F ρ 1 1 = 0 := by linarith
    have hT0 : ρ.trace.re = 0 := by linarith
    rw [lambdaTilde_def, lambdaTheta_def, lambdaPhi_def, trace_fin_three, hD, hy0, hT0]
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
