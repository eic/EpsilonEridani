/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.TracelessProduct
public import EpsilonEridani.Particles.Nuclei.Light.SpinDensityMatrix
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Orthogonal.Expansion

/-!
# The covariant tensor polarization of a spin-one target

The Cartesian basis of the spin space of a spin-one target of momentum `p` and mass `M ≠ 0` is
realized in Minkowski space by three polarization vectors `e₀`, `e₁`, `e₂`, orthogonal to `p` and to
each other and of norm `-M²`, in the `+---` convention. This file uses such a triad to turn the
tensor polarization `Spin.tensorPolarization` of a spin-one density matrix into a symmetric
traceless tensor orthogonal to `p`.

The tensor `T` is represented by the endomorphism `A` with `T(v, w) = g (A v) w`, which lies in
TauCeti's `LinearMap.BilinForm.tracelessSelfAdjointSubmodule g p`. For a pure state with
polarization vector `E`, where `E·p = 0` and `E*·E = -M²`, it is

  `T_{μν} = Re (E*_μ E_ν) + (M² g_{μν} - p_μ p_ν) / 3`.

## Main definitions

* `PolarizationTriad`: three orthogonal polarization vectors of a target, normalized to `-M²`.
* `PolarizationTriad.tensorPolarization`: the tensor polarization of a spin-one density matrix as an
  endomorphism, real-linear in the density matrix.

## Main results

* `PolarizationTriad.apply_e_sq_of_mem_span`: `(eₖ·v)² = (p·v)² - p² v²` for `v` in the plane of `p`
  and `eₖ`.
* `PolarizationTriad.sum_apply_smul_e`: completeness of the polarization vectors.
* `PolarizationTriad.tensorPolarization_eq_sum_tracelessProduct`: the tensor polarization of `ρ` is
  the sum of the symmetric traceless products of `eᵢ` and `eⱼ` with coefficients `Re ρᵢⱼ`.
* `PolarizationTriad.tensorPolarization_vecMulVec_star`: for a pure state it is the tensor `T_{μν}`
  above, written with the real and imaginary parts of the polarization vector.
* `PolarizationTriad.tensorPolarization_mem_tracelessSelfAdjointSubmodule`: the tensor polarization
  is self-adjoint, traceless and annihilates `p`.

## References

* P. Hoodbhoy, R. L. Jaffe and A. Manohar, *Novel effects in deep inelastic scattering from
  spin-one hadrons*, Nucl. Phys. B312 (1989) 571.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Nuclei.SpinOne

open Module (End)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {g : LinearMap.BilinForm ℝ V}

/-- A polarization triad of a target of momentum `p`: three vectors orthogonal to `p` and to each
other, normalized to `-p² = -M²`. Only these pairings are required. For a symmetric metric, `p² ≠ 0`
and a space of dimension four, the triad is a basis of the space orthogonal to `p`, with the
completeness relation `PolarizationTriad.sum_apply_smul_e`. If `p² = 0` it can be degenerate. -/
@[ext]
structure PolarizationTriad (g : LinearMap.BilinForm ℝ V) (p : V) where
  /-- The polarization vectors. -/
  e : Fin 3 → V
  /-- The polarization vectors are orthogonal to the target momentum. -/
  p_orthogonal (i : Fin 3) : g p (e i) = 0
  /-- The polarization vectors are orthogonal to each other and have norm `-p²`. -/
  pairing (i j : Fin 3) : g (e i) (e j) = if i = j then -g p p else 0

namespace PolarizationTriad

variable {p : V} (E : PolarizationTriad g p) (ρ : Matrix (Fin 3) (Fin 3) ℂ)

/-- A vector in the plane of `p` and `eₖ` is orthogonal to the other polarization vectors. -/
lemma apply_e_eq_zero_of_mem_span {k : Fin 3} {v : V} (hv : v ∈ Submodule.span ℝ {p, E.e k})
    {j : Fin 3} (hj : j ≠ k) : g v (E.e j) = 0 := by
  obtain ⟨a, c, rfl⟩ := Submodule.mem_span_pair.mp hv
  simp [E.p_orthogonal, E.pairing, hj.symm]

/-- The component along `eₖ` of a vector `v` in the plane of `p` and `eₖ` is fixed up to a sign by
the invariants of `p` and `v`: `(eₖ·v)² = (p·v)² - p² v²`. -/
lemma apply_e_sq_of_mem_span (hSymm : g.IsSymm) {k : Fin 3} {v : V}
    (hv : v ∈ Submodule.span ℝ {p, E.e k}) :
    g (E.e k) v ^ 2 = g p v ^ 2 - g p p * g v v := by
  obtain ⟨a, c, rfl⟩ := Submodule.mem_span_pair.mp hv
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, E.pairing,
    E.p_orthogonal, hSymm.eq _ p, ite_true]
  ring

/-- The tensor polarization of a target in the spin state `ρ`, a density matrix in the Cartesian
basis: `-(1/3) ∑ᵢⱼ Pᵢⱼ eᵢ ⊗ eⱼ`, with `Pᵢⱼ` the components `Spin.tensorPolarization` of `ρ`. The
trace of `ρ` and its vector polarization do not enter. It is real-linear in `ρ`, so that the tensor
polarization of a mixture is the mixture of the tensor polarizations. -/
def tensorPolarization : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℝ] End ℝ V where
  toFun ρ := -(1 / 3 : ℝ) • ∑ i, ∑ j, (Spin.tensorPolarization Spin.spinOneMatrix ρ i j).re •
    (g (E.e i)).smulRight (E.e j)
  map_add' ρ σ := by
    simp only [Spin.tensorPolarization_def, Matrix.add_mul, Matrix.trace_add, Complex.add_re,
      add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' c ρ := by
    simp only [Spin.tensorPolarization_def, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re,
      smul_assoc, ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]

/-- The tensor polarization of `ρ` as an endomorphism. -/
lemma tensorPolarization_eq_sum :
    E.tensorPolarization ρ = -(1 / 3 : ℝ) • ∑ i, ∑ j,
      (Spin.tensorPolarization Spin.spinOneMatrix ρ i j).re • (g (E.e i)).smulRight (E.e j) :=
  (rfl)

/-- The value of the tensor polarization of `ρ` on a vector. -/
lemma tensorPolarization_apply (v : V) :
    E.tensorPolarization ρ v = -(1 / 3 : ℝ) • ∑ i, ∑ j,
      ((Spin.tensorPolarization Spin.spinOneMatrix ρ i j).re * g (E.e i) v) • E.e j := by
  simp [tensorPolarization_eq_sum, LinearMap.sum_apply, smul_smul]

/-- The tensor polarization of `ρ` as a tensor: the real symmetric part `∑ᵢⱼ Re ρᵢⱼ eᵢ ⊗ eⱼ` of the
density matrix with its trace part `(tr ρ / 3) ∑ᵢ eᵢ ⊗ eᵢ` removed. -/
lemma apply_tensorPolarization_apply (v w : V) :
    g (E.tensorPolarization ρ v) w =
      (∑ i, ∑ j, (ρ i j).re * (g (E.e i) v * g (E.e j) w + g (E.e j) v * g (E.e i) w)) / 2
        - ρ.trace.re / 3 * ∑ i, g (E.e i) v * g (E.e i) w := by
  simp only [tensorPolarization_apply, Spin.re_tensorPolarization_spinOneMatrix, map_smul,
    map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, Fin.sum_univ_three,
    Fin.reduceEq, ite_true, ite_false]
  ring

/-- The tensor polarization of the pure state with polarization vector `eₖ`, as a tensor. -/
lemma apply_tensorPolarization_single_same_apply (k : Fin 3) (v w : V) :
    g (E.tensorPolarization (Matrix.single k k 1) v) w =
      g (E.e k) v * g (E.e k) w - (∑ i, g (E.e i) v * g (E.e i) w) / 3 := by
  rw [apply_tensorPolarization_apply]
  fin_cases k <;> simp [Fin.sum_univ_three, Matrix.single_apply] <;> ring

/-- Completeness of the polarization vectors in four dimensions: `∑ᵢ eᵢ ⊗ eᵢ = p ⊗ p - p²`. -/
lemma sum_apply_smul_e (hSymm : g.IsSymm) (hp : g p p ≠ 0) (hV : Module.finrank ℝ V = 4) (v : V) :
    ∑ i, g (E.e i) v • E.e i = g p v • p - g p p • v := by
  have hortho : g.iIsOrtho ![p, E.e 0, E.e 1, E.e 2] := by
    refine LinearMap.BilinForm.iIsOrtho_def.mpr fun i j hij => ?_
    fin_cases i <;> fin_cases j <;>
      simp [E.p_orthogonal, E.pairing, hSymm.eq _ p] at hij ⊢
  have h₀ (i : Fin 4) :
      g (![p, E.e 0, E.e 1, E.e 2] i) (![p, E.e 0, E.e 1, E.e 2] i) ≠ 0 := by
    fin_cases i <;> simp [E.pairing, hp]
  obtain ⟨b, hb⟩ := hortho.exists_basis_coe_eq h₀ (by rw [hV, Fintype.card_fin])
  have h := LinearMap.BilinForm.iIsOrtho.sum_div_smul_basis (b := b) (hb ▸ hortho) (hb ▸ h₀) v
  simp only [hb, Fin.sum_univ_four, Matrix.cons_val, E.pairing, ite_true] at h
  rw [Fin.sum_univ_three]
  linear_combination (norm := (match_scalars <;> field_simp <;> ring)) (-g p p) • h

/-- **The tensor polarization in terms of symmetric traceless products.** In four dimensions it is
the sum over `i` and `j` of the symmetric traceless products of `eᵢ` and `eⱼ` with coefficients
`Re ρᵢⱼ`. -/
theorem tensorPolarization_eq_sum_tracelessProduct (hSymm : g.IsSymm) (hp : g p p ≠ 0)
    (hV : Module.finrank ℝ V = 4) :
    E.tensorPolarization ρ = ∑ i, ∑ j, (ρ i j).re • g.tracelessProduct p (E.e i) (E.e j) := by
  ext v
  have h := E.sum_apply_smul_e hSymm hp hV v
  simp only [Fin.sum_univ_three] at h
  simp only [tensorPolarization_apply, Spin.re_tensorPolarization_spinOneMatrix,
    Fin.sum_univ_three, Matrix.trace_fin_three, Complex.add_re, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.BilinForm.tracelessProduct_apply_apply, hV, E.pairing,
    Fin.reduceEq, ite_true, ite_false]
  linear_combination (norm := (match_scalars <;> field_simp <;> ring))
    (-((ρ 0 0).re + (ρ 1 1).re + (ρ 2 2).re) / 3) • h

/-- **The tensor polarization of a pure state.** Let `c` be the complex amplitudes of the state and
`E = ∑ᵢ cᵢ eᵢ` its polarization vector. In four dimensions the tensor polarization is the sum of the
symmetric traceless products of the real part of `E` with itself and of the imaginary part of `E`
with itself. For `∑ᵢ |cᵢ|² = 1` this is `Re (E* ⊗ E) + (M² - p ⊗ p) / 3`. -/
theorem tensorPolarization_vecMulVec_star (hSymm : g.IsSymm) (hp : g p p ≠ 0)
    (hV : Module.finrank ℝ V = 4) (c : Fin 3 → ℂ) :
    E.tensorPolarization (Matrix.vecMulVec c (star c)) =
      g.tracelessProduct p (∑ i, (c i).re • E.e i) (∑ i, (c i).re • E.e i)
        + g.tracelessProduct p (∑ i, (c i).im • E.e i) (∑ i, (c i).im • E.e i) := by
  rw [E.tensorPolarization_eq_sum_tracelessProduct _ hSymm hp hV]
  simp only [Fin.sum_univ_three, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  module

/-- In four dimensions the tensor polarization of the pure state with polarization vector `eₖ` is
the symmetric traceless product `eₖ ⊗ eₖ + (M² - p ⊗ p) / 3` of `eₖ` with itself. -/
theorem tensorPolarization_single_same (hSymm : g.IsSymm) (hp : g p p ≠ 0)
    (hV : Module.finrank ℝ V = 4) (k : Fin 3) :
    E.tensorPolarization (Matrix.single k k 1) = g.tracelessProduct p (E.e k) (E.e k) := by
  rw [E.tensorPolarization_eq_sum_tracelessProduct _ hSymm hp hV]
  fin_cases k <;> simp [Fin.sum_univ_three]

/-- The tensor polarization of `ρ` is self-adjoint, traceless and annihilates the target
momentum. -/
theorem tensorPolarization_mem_tracelessSelfAdjointSubmodule [FiniteDimensional ℝ V]
    (hSymm : g.IsSymm) :
    E.tensorPolarization ρ ∈ g.tracelessSelfAdjointSubmodule p := by
  refine LinearMap.BilinForm.mem_tracelessSelfAdjointSubmodule_iff.mpr ⟨fun v w => ?_, ?_, ?_⟩
  · rw [← hSymm.eq (E.tensorPolarization ρ w), apply_tensorPolarization_apply,
      apply_tensorPolarization_apply]
    simp only [Fin.sum_univ_three]
    ring
  · have h := congrArg Complex.re (Spin.sum_tensorPolarization_self Spin.spinOneMatrix ρ)
    simp only [Fin.sum_univ_three, Complex.add_re, Complex.zero_re] at h
    simp only [tensorPolarization_eq_sum, map_smul, map_add, LinearMap.trace_smulRight, E.pairing,
      Fin.sum_univ_three, smul_eq_mul, Fin.reduceEq, ite_true, ite_false]
    linear_combination (g p p / 3) * h
  · simp [tensorPolarization_apply, hSymm.eq _ p, E.p_orthogonal]

end PolarizationTriad

end EpsilonEridani.Particles.Nuclei.SpinOne
