/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Jets.EventShape.CParameter
public import EpsilonEridani.QFT.Jets.Frame.Coordinates
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
import EpsilonEridani.Mathematics.Analysis.Matrix.SpectrumExtensions
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Spectrum

/-!
# The linearised momentum tensor and the sharp bound on the `C` parameter

In a system `x : V → ℝ^ι` of spatial coordinates of a frame (`Frame.IsSpatialCoordinates`), the
**linearised momentum tensor** of a final state `s` is the matrix

  `Θ_ij = (∑_{p ∈ s} x_i(p) x_j(p) / |p|) / ∑_{p ∈ s} |p|`,

with `|p|` the spatial norm. It is linear in the size of each momentum, unlike the quadratic
sphericity tensor `∑ p_i p_j / ∑ |p|²`, which is what makes observables built from it collinear
safe. It is positive semidefinite, of unit trace whenever some momentum has nonzero spatial norm,
and the trace of its square is `∑_{a, b} |a| |b| cos² θ_ab / (∑_a |a|)²`.

The `C` parameter `Frame.cParameter`, defined as a sum over pairs without reference to axes, is
therefore `(3 / 2) ((tr Θ)² - tr Θ²)`, in any system of spatial coordinates. In three spatial
dimensions this is `C = 3 (λ₁ λ₂ + λ₂ λ₃ + λ₃ λ₁)`, with `λ_i` the eigenvalues of `Θ`, the form in
which the `C` parameter was introduced.

The tensor also gives the sharp upper bound. A symmetric `d × d` matrix has
`(tr Θ)² ≤ d tr Θ²`, by the Cauchy–Schwarz inequality for its eigenvalues, so
`C ≤ (3 / 2) (1 - 1 / d)` in `d` spatial dimensions, and `C ≤ 1` in at most three. Three momenta of
equal size along orthogonal axes attain `C = 1`
(`Frame.Witness.cParameter_restFrameFour_orthogonal`).

## Main definitions

* `Frame.linearizedMomentumTensor`: the linearised momentum tensor of a final state in given
  spatial coordinates.

## Main statements

* `Frame.posSemidef_linearizedMomentumTensor`: the tensor is positive semidefinite.
* `Frame.IsSpatialCoordinates.trace_linearizedMomentumTensor`: it has unit trace when the total
  spatial norm is nonzero.
* `Frame.IsSpatialCoordinates.cParameter_eq_trace`: `C = (3 / 2) ((tr Θ)² - tr Θ²)`.
* `Frame.IsSpatialCoordinates.cParameter_eq_eigenvalues`: `C = 3 (λ₁ λ₂ + λ₂ λ₃ + λ₃ λ₁)` in three
  spatial dimensions.
* `Frame.cParameter_le_of_finrank_le`, `Frame.cParameter_le_one`: `C ≤ (3 / 2) (1 - 1 / d)` on a
  momentum space of dimension at most `d + 1`, and `C ≤ 1` in dimension at most four.

## References

* G. Parisi, *Super inclusive cross sections*, Phys. Lett. B 74 (1978) 65.
* J. F. Donoghue, F. E. Low and S.-Y. Pi, *Tensor analysis of hadronic jets in quantum
  chromodynamics*, Phys. Rev. D 20 (1979) 2759.
* R. K. Ellis, W. J. Stirling and B. R. Webber, *QCD and Collider Physics*, Cambridge University
  Press (1996), §3.3.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Jets

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open Matrix Module

variable {V : Type} [AddCommGroup V] [Module ℝ V]

namespace Frame

variable {g : Bilin V} (F : Frame g) {ι : Type*} (x : V →ₗ[ℝ] (ι → ℝ))

/-- The **linearised momentum tensor** `Θ_ij = (∑_p x_i(p) x_j(p) / |p|) / ∑_p |p|` of a final
state, with `|p|` the spatial norm and `x_i(p)` the components of `p` along the axes; `x` is meant
to be a system of spatial coordinates, `Frame.IsSpatialCoordinates`. It is `0` on a final state of
zero total spatial norm. -/
def linearizedMomentumTensor (s : Multiset V) : Matrix ι ι ℝ :=
  (s.map F.spatialNorm).sum⁻¹ •
    (s.map fun p => (F.spatialNorm p)⁻¹ • vecMulVec (x p) (x p)).sum

theorem linearizedMomentumTensor_def (s : Multiset V) :
    F.linearizedMomentumTensor x s = (s.map F.spatialNorm).sum⁻¹ •
      (s.map fun p => (F.spatialNorm p)⁻¹ • vecMulVec (x p) (x p)).sum :=
  (rfl)

/-- The components of the linearised momentum tensor. -/
theorem linearizedMomentumTensor_apply (s : Multiset V) (i j : ι) :
    F.linearizedMomentumTensor x s i j =
      (s.map fun p => x p i * x p j / F.spatialNorm p).sum / (s.map F.spatialNorm).sum := by
  have h := map_multiset_sum (entryAddMonoidHom ℝ i j)
    (s.map fun p => (F.spatialNorm p)⁻¹ • vecMulVec (x p) (x p))
  rw [entryAddMonoidHom_apply, Multiset.map_map] at h
  rw [linearizedMomentumTensor_def, Matrix.smul_apply, h, smul_eq_mul, inv_mul_eq_div]
  simp [vecMulVec_apply, inv_mul_eq_div]

@[simp]
theorem linearizedMomentumTensor_zero : F.linearizedMomentumTensor x 0 = 0 := by
  simp [linearizedMomentumTensor_def]

/-- The linearised momentum tensor is positive semidefinite, and in particular symmetric. -/
theorem posSemidef_linearizedMomentumTensor (s : Multiset V) :
    (F.linearizedMomentumTensor x s).PosSemidef := by
  rw [linearizedMomentumTensor_def]
  refine PosSemidef.smul (Multiset.sum_induction _ _ (fun _ _ => PosSemidef.add) .zero ?_)
    (inv_nonneg.2 (Multiset.sum_nonneg ?_))
  · refine Multiset.forall_mem_map_iff.2 fun p _ => ?_
    simpa using (posSemidef_vecMulVec_self_star (x p)).smul (inv_nonneg.2 (F.spatialNorm_nonneg p))
  · exact Multiset.forall_mem_map_iff.2 fun p _ => F.spatialNorm_nonneg p

variable {F x} [Fintype ι]

namespace IsSpatialCoordinates

/-- The linearised momentum tensor has **unit trace** when some momentum has nonzero spatial norm,
that is, when the total spatial norm is nonzero. -/
theorem trace_linearizedMomentumTensor (hx : F.IsSpatialCoordinates x) {s : Multiset V}
    (hs : (s.map F.spatialNorm).sum ≠ 0) : (F.linearizedMomentumTensor x s).trace = 1 := by
  have h (p : V) : (F.spatialNorm p)⁻¹ * F.spatialNorm p ^ 2 = F.spatialNorm p := by
    rw [sq, ← mul_assoc, inv_mul_mul_self]
  rw [linearizedMomentumTensor_def, trace_smul, ← traceLinearMap_apply ι ℝ ℝ, map_multiset_sum,
    Multiset.map_map]
  simp only [Function.comp_def, map_smul, traceLinearMap_apply, trace_vecMulVec,
    ← hx.spatialNorm_sq, smul_eq_mul, h]
  exact inv_mul_cancel₀ hs

/-- The trace of the square of the linearised momentum tensor is
`∑_{a, b} |a| |b| cos² θ_ab / (∑_a |a|)²`. -/
theorem trace_linearizedMomentumTensor_sq [DecidableEq ι] (hx : F.IsSpatialCoordinates x)
    (s : Multiset V) :
    (F.linearizedMomentumTensor x s ^ 2).trace =
      (s.map fun a => (s.map fun b =>
        F.spatialNorm a * F.spatialNorm b * F.cosAngle a b ^ 2).sum).sum /
        (s.map F.spatialNorm).sum ^ 2 := by
  have key (a b : V) : traceLinearMap ι ℝ ℝ (((F.spatialNorm a)⁻¹ • vecMulVec (x a) (x a)) *
      ((F.spatialNorm b)⁻¹ • vecMulVec (x b) (x b))) =
        F.spatialNorm a * F.spatialNorm b * F.cosAngle a b ^ 2 := by
    rw [smul_mul_smul_comm, vecMulVec_mul_vecMulVec, map_smul, traceLinearMap_apply,
      trace_vecMulVec, dotProduct_smul, ← hx.spatialNorm_mul_spatialNorm_mul_cosAngle, ← mul_inv]
    by_cases h : F.spatialNorm a * F.spatialNorm b = 0
    · simp [h]
    · simp only [smul_eq_mul]
      field_simp
  rw [linearizedMomentumTensor_def, smul_pow, trace_smul, inv_pow, smul_eq_mul, inv_mul_eq_div, sq,
    ← Multiset.sum_map_mul_right, ← traceLinearMap_apply ι ℝ ℝ, map_multiset_sum, Multiset.map_map]
  simp only [Function.comp_def, ← Multiset.sum_map_mul_left, map_multiset_sum, Multiset.map_map,
    key]

/-- The `C` parameter in terms of the linearised momentum tensor, `C = (3 / 2) ((tr Θ)² - tr Θ²)`,
in any system of spatial coordinates. -/
theorem cParameter_eq_trace [DecidableEq ι] (hx : F.IsSpatialCoordinates x) (s : Multiset V) :
    F.cParameter s = 3 / 2 * ((F.linearizedMomentumTensor x s).trace ^ 2 -
      (F.linearizedMomentumTensor x s ^ 2).trace) := by
  by_cases hs : (s.map F.spatialNorm).sum = 0
  · simp [F.cParameter_eq_zero_of_sum_map_spatialNorm_eq_zero hs, linearizedMomentumTensor_def, hs]
  have hN : (s.map fun a => (s.map (F.cParameterWeight a)).sum).sum =
      (s.map F.spatialNorm).sum ^ 2 - (s.map fun a => (s.map fun b =>
        F.spatialNorm a * F.spatialNorm b * F.cosAngle a b ^ 2).sum).sum := by
    simp only [cParameterWeight_def, mul_sub, mul_one, Multiset.sum_map_sub,
      Multiset.sum_map_mul_left, Multiset.sum_map_mul_right, sq (s.map F.spatialNorm).sum]
  rw [hx.trace_linearizedMomentumTensor hs, hx.trace_linearizedMomentumTensor_sq, cParameter_def,
    hN, mul_div_assoc, sub_div, div_self (pow_ne_zero 2 hs), one_pow]

/-- **The `C` parameter from the eigenvalues of the linearised momentum tensor.** In three spatial
dimensions, `C = 3 (λ₁ λ₂ + λ₂ λ₃ + λ₃ λ₁)`. The tensor is Hermitian by
`Frame.posSemidef_linearizedMomentumTensor`. -/
theorem cParameter_eq_eigenvalues {x : V →ₗ[ℝ] (Fin 3 → ℝ)} (hx : F.IsSpatialCoordinates x)
    {s : Multiset V} (hΘ : (F.linearizedMomentumTensor x s).IsHermitian) :
    F.cParameter s = 3 * (hΘ.eigenvalues 0 * hΘ.eigenvalues 1 +
      hΘ.eigenvalues 1 * hΘ.eigenvalues 2 + hΘ.eigenvalues 2 * hΘ.eigenvalues 0) := by
  rw [hx.cParameter_eq_trace, hΘ.trace_eq_sum_eigenvalues, hΘ.trace_pow_eq_sum_eigenvalues_pow]
  simp only [RCLike.ofReal_real_eq_id, id_eq, Fin.sum_univ_three]
  ring

/-- With at most `d` spatial coordinates, `C ≤ (3 / 2) (1 - 1 / d)`. -/
theorem cParameter_le_of_card_le (hx : F.IsSpatialCoordinates x) {d : ℕ}
    (hd : Fintype.card ι ≤ d) (s : Multiset V) : F.cParameter s ≤ 3 / 2 * (1 - (d : ℝ)⁻¹) := by
  classical
  by_cases hs : (s.map F.spatialNorm).sum = 0
  · rw [F.cParameter_eq_zero_of_sum_map_spatialNorm_eq_zero hs]
    exact mul_nonneg (by norm_num) (sub_nonneg.2 (Nat.cast_inv_le_one _))
  -- `1 = (tr Θ)² ≤ card ι * tr Θ²`.
  have h := (F.posSemidef_linearizedMomentumTensor x s).isHermitian
    |>.sq_re_trace_le_card_mul_re_trace_sq
  simp only [RCLike.re_to_real, hx.trace_linearizedMomentumTensor hs, one_pow] at h
  have ht := pos_of_mul_pos_right (one_pos.trans_le h) (Nat.cast_nonneg _)
  have h' := h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hd) ht.le)
  have hd₀ : (0 : ℝ) < d := pos_of_mul_pos_left (one_pos.trans_le h') ht.le
  rw [hx.cParameter_eq_trace, hx.trace_linearizedMomentumTensor hs, one_pow]
  gcongr
  exact (inv_le_iff_one_le_mul₀' hd₀).2 h'

end IsSpatialCoordinates

/-- **The bound on the `C` parameter in `d` spatial dimensions**, `C ≤ (3 / 2) (1 - 1 / d)` on a
momentum space of dimension at most `d + 1`, for a symmetric form nonpositive on spatial momenta. -/
theorem cParameter_le_of_finrank_le [Module.Finite ℝ V] (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) {d : ℕ} (hd : finrank ℝ V ≤ d + 1)
    (s : Multiset V) : F.cParameter s ≤ 3 / 2 * (1 - (d : ℝ)⁻¹) := by
  obtain ⟨x, hx⟩ := F.exists_isSpatialCoordinates hg hs
  refine hx.cParameter_le_of_card_le ?_ s
  have := F.finrank_range_spatialPart_add_one
  rw [Fintype.card_fin]
  omega

/-- **The sharp bound `C ≤ 1`** in at most three spatial dimensions, that is, on a momentum space of
dimension at most four, for a symmetric form nonpositive on spatial momenta, as a Minkowski form
is. -/
theorem cParameter_le_one [Module.Finite ℝ V] (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (hV : finrank ℝ V ≤ 4)
    (s : Multiset V) : F.cParameter s ≤ 1 :=
  (cParameter_le_of_finrank_le hg hs (d := 3) hV s).trans_eq (by norm_num)

end Frame

end Jets
end QFT
end EpsilonEridani
