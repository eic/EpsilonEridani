/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Jets.Frame.Coordinates
public import EpsilonEridani.QFT.Jets.Observable.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Trace
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# The linearised momentum tensor

In a system `x : V → ℝ^ι` of spatial coordinates of a frame (`Frame.IsSpatialCoordinates`), the
**linearised momentum tensor** of a final state `s` is the matrix

  `Θ_ij = (∑_{p ∈ s} x_i(p) x_j(p) / |p|) / ∑_{p ∈ s} |p|`,

with `|p|` the spatial norm. Each particle contributes to the numerator and to the denominator a
term positively homogeneous of degree one in its momentum, unlike the quadratic sphericity tensor
`∑ p_i p_j / ∑ |p|²`. A collinear splitting therefore preserves both sums, and the tensor, with
every observable built from it, is collinear safe. It is positive semidefinite, of unit trace
whenever some momentum has nonzero spatial norm, and the trace of its square is
`∑_{a, b} |a| |b| cos² θ_ab / (∑_a |a|)²`.

The `C` parameter is expressed through this tensor in
`EpsilonEridani.QFT.Jets.EventShape.CParameter.Tensor`.

## Main definitions

* `Frame.linearizedMomentumTensor`: the linearised momentum tensor of a final state in given
  spatial coordinates.

## Main statements

* `Frame.linearizedMomentumTensor_map_smul`: the tensor is unchanged when every momentum is rescaled
  by the same nonzero factor.
* `Frame.linearizedMomentumTensor_eq_mul_mul_transpose`: a linear change of coordinates `y = Q x`
  changes the tensor to `Q Θ Qᵀ`.
* `Frame.posSemidef_linearizedMomentumTensor`: the tensor is positive semidefinite.
* `Frame.rank_linearizedMomentumTensor_le`: its rank is at most the dimension of the span of the
  coordinate vectors of the final state, so at most two for a planar event.
* `Frame.isCollinearSafe_linearizedMomentumTensor`: the tensor is collinear safe.
* `Frame.IsSpatialCoordinates.linearizedMomentumTensor_map_spatialPart`: in spatial coordinates, the
  tensor depends only on the spatial parts of the momenta.
* `Frame.IsSpatialCoordinates.trace_linearizedMomentumTensor`: in spatial coordinates, it has unit
  trace when the total spatial norm is nonzero.
* `Frame.IsSpatialCoordinates.trace_linearizedMomentumTensor_mul_self`: in spatial coordinates, the
  trace of its square as a sum over pairs of particles.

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

/-- The tensor of a final state of zero total spatial norm is `0`, by the convention
`0⁻¹ = 0`. -/
theorem linearizedMomentumTensor_eq_zero_of_sum_map_spatialNorm_eq_zero {s : Multiset V}
    (h : (s.map F.spatialNorm).sum = 0) : F.linearizedMomentumTensor x s = 0 := by
  rw [linearizedMomentumTensor_def, h, _root_.inv_zero, zero_smul]

@[simp]
theorem linearizedMomentumTensor_zero : F.linearizedMomentumTensor x 0 = 0 :=
  F.linearizedMomentumTensor_eq_zero_of_sum_map_spatialNorm_eq_zero x (by simp)

/-- Adding a momentum of zero spatial norm does not change the tensor. -/
@[simp]
theorem linearizedMomentumTensor_cons_of_spatialNorm_eq_zero {p : V} (hp : F.spatialNorm p = 0)
    (s : Multiset V) :
    F.linearizedMomentumTensor x (p ::ₘ s) = F.linearizedMomentumTensor x s := by
  simp [linearizedMomentumTensor_def, hp]

/-- The term of a momentum in the numerator of the tensor is homogeneous of degree one in the size
of the momentum. -/
private theorem inv_spatialNorm_smul_vecMulVec_smul (c : ℝ) (p : V) :
    (F.spatialNorm (c • p))⁻¹ • vecMulVec (x (c • p)) (x (c • p)) =
      |c| • (F.spatialNorm p)⁻¹ • vecMulVec (x p) (x p) := by
  simp only [spatialNorm_smul, map_smul, smul_vecMulVec, vecMulVec_smul, smul_smul]
  congr 1
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [← abs_mul_abs_self c]
    field_simp

/-- The tensor is unchanged when every momentum is rescaled by the same nonzero factor `c`: the
sums in its numerator and in its denominator both scale by `|c|`. -/
@[simp]
theorem linearizedMomentumTensor_map_smul {c : ℝ} (hc : c ≠ 0) (s : Multiset V) :
    F.linearizedMomentumTensor x (s.map (c • ·)) = F.linearizedMomentumTensor x s := by
  have h : (s.map fun p => |c| • (F.spatialNorm p)⁻¹ • vecMulVec (x p) (x p)).sum =
      |c| • (s.map fun p => (F.spatialNorm p)⁻¹ • vecMulVec (x p) (x p)).sum := by
    rw [Multiset.smul_sum, Multiset.map_map, Function.comp_def]
  simp only [linearizedMomentumTensor_def, Multiset.map_map, Function.comp_def,
    inv_spatialNorm_smul_vecMulVec_smul, h]
  simp only [spatialNorm_smul, Multiset.sum_map_mul_left, smul_smul]
  rw [_root_.mul_inv_rev, inv_mul_cancel_right₀ (abs_ne_zero.2 hc)]

/-- **Change of coordinates**: when the coordinates `y` are obtained from `x` by a matrix `Q`, the
tensor in the coordinates `y` is `Q Θ Qᵀ`, with `Θ` the tensor in the coordinates `x`. -/
theorem linearizedMomentumTensor_eq_mul_mul_transpose {κ : Type*} [Fintype ι]
    {y : V →ₗ[ℝ] (κ → ℝ)} (Q : Matrix κ ι ℝ) (hy : ∀ p, y p = Q *ᵥ x p) (s : Multiset V) :
    F.linearizedMomentumTensor y s = Q * F.linearizedMomentumTensor x s * Qᵀ := by
  have h : (s.map fun p => (F.spatialNorm p)⁻¹ • vecMulVec (y p) (y p)).sum =
      Q * (s.map fun p => (F.spatialNorm p)⁻¹ • vecMulVec (x p) (x p)).sum * Qᵀ := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons p s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_cons, Multiset.sum_cons, hy]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec,
        vecMulVec_mul, vecMul_transpose]
  rw [linearizedMomentumTensor_def, linearizedMomentumTensor_def, h, Matrix.mul_smul,
    Matrix.smul_mul]

/-- The linearised momentum tensor is positive semidefinite, and in particular symmetric. -/
theorem posSemidef_linearizedMomentumTensor (s : Multiset V) :
    (F.linearizedMomentumTensor x s).PosSemidef := by
  rw [linearizedMomentumTensor_def]
  refine PosSemidef.smul ((PosSemidef.addSubmonoid ι ℝ).multiset_sum_mem _ ?_)
    (inv_nonneg.2 (Multiset.sum_nonneg ?_))
  · refine Multiset.forall_mem_map_iff.2 fun p _ => ?_
    exact (posSemidef_vecMulVec_self (x p)).smul (inv_nonneg.2 (F.spatialNorm_nonneg p))
  · exact Multiset.forall_mem_map_iff.2 fun p _ => F.spatialNorm_nonneg p

/-- The linearised momentum tensor is collinear safe: the sums in its numerator and in its
denominator are sums of positively homogeneous functions of the momenta. -/
theorem isCollinearSafe_linearizedMomentumTensor :
    IsCollinearSafe (F.linearizedMomentumTensor x) := by
  have h := (isCollinearSafe_multisetSum.comp_multisetMap_of_smul (f := F.spatialNorm)
    fun c hc p => by rw [spatialNorm_smul, abs_of_nonneg hc, smul_eq_mul]).map₂
    (fun (N : ℝ) (T : Matrix ι ι ℝ) => N⁻¹ • T)
    (isCollinearSafe_multisetSum.comp_multisetMap_of_smul
      (f := fun p => (F.spatialNorm p)⁻¹ • vecMulVec (x p) (x p))
      fun c hc p => by rw [F.inv_spatialNorm_smul_vecMulVec_smul, abs_of_nonneg hc])
  simpa only [isCollinearSafe_def, linearizedMomentumTensor_def] using h

/-- The rank of the linearised momentum tensor is at most the dimension of the span of the
coordinate vectors of the momenta of the final state. -/
theorem rank_linearizedMomentumTensor_le (s : Multiset V) :
    (F.linearizedMomentumTensor x s).rank ≤
      finrank ℝ (Submodule.span ℝ (x '' {p | p ∈ s})) := by
  have : Module.Finite ℝ (Submodule.span ℝ (x '' {p | p ∈ s})) :=
    Module.Finite.span_of_finite ℝ (s.finite_toSet.image x)
  rw [← finrank_span_range_col]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨j, rfl⟩
  -- The matrices whose `j`-th column lies in the span form a submodule, which contains each summand
  -- since its columns are proportional to some `x p`.
  let S := (Submodule.span ℝ (x '' {p | p ∈ s})).comap
    (LinearMap.proj j ∘ₗ (colLinearEquiv ι ι ℝ ℝ).toLinearMap)
  suffices h : F.linearizedMomentumTensor x s ∈ S by simpa [S] using h
  rw [linearizedMomentumTensor_def]
  refine S.smul_mem _ (multiset_sum_mem _ (Multiset.forall_mem_map_iff.2 fun p hp => ?_))
  refine S.smul_mem _ (Submodule.mem_comap.2 ?_)
  simpa [col_vecMulVec] using
    Submodule.smul_mem _ (x p j) (Submodule.subset_span (Set.mem_image_of_mem x hp))

variable {F x} [Fintype ι]

namespace IsSpatialCoordinates

/-- Replacing every momentum of a final state by its spatial part does not change the linearised
momentum tensor in spatial coordinates. -/
@[simp]
theorem linearizedMomentumTensor_map_spatialPart (hx : F.IsSpatialCoordinates x) (s : Multiset V) :
    F.linearizedMomentumTensor x (s.map F.spatialPart) = F.linearizedMomentumTensor x s := by
  simp only [linearizedMomentumTensor_def, Multiset.map_map, Function.comp_def,
    spatialNorm_spatialPart, hx.apply_spatialPart]

/-- The linearised momentum tensor has **unit trace** when some momentum has nonzero spatial norm,
that is, when the total spatial norm is nonzero. -/
theorem trace_linearizedMomentumTensor (hx : F.IsSpatialCoordinates x) {s : Multiset V}
    (hs : (s.map F.spatialNorm).sum ≠ 0) : (F.linearizedMomentumTensor x s).trace = 1 := by
  have h (p : V) : (F.spatialNorm p)⁻¹ * F.spatialNorm p ^ 2 = F.spatialNorm p := by
    rw [sq, ← mul_assoc, inv_mul_mul_self]
  rw [linearizedMomentumTensor_def, trace_smul, trace_multiset_sum, Multiset.map_map]
  simp only [Function.comp_def, trace_smul, trace_vecMulVec, ← hx.spatialNorm_sq, smul_eq_mul, h]
  exact inv_mul_cancel₀ hs

/-- The trace of the square of the linearised momentum tensor is
`∑_{a, b} |a| |b| cos² θ_ab / (∑_a |a|)²`. -/
theorem trace_linearizedMomentumTensor_mul_self (hx : F.IsSpatialCoordinates x) (s : Multiset V) :
    (F.linearizedMomentumTensor x s * F.linearizedMomentumTensor x s).trace =
      (s.map fun a => (s.map fun b =>
        F.spatialNorm a * F.spatialNorm b * F.cosAngle a b ^ 2).sum).sum /
        (s.map F.spatialNorm).sum ^ 2 := by
  have key (a b : V) : (((F.spatialNorm a)⁻¹ • vecMulVec (x a) (x a)) *
      ((F.spatialNorm b)⁻¹ • vecMulVec (x b) (x b))).trace =
        F.spatialNorm a * F.spatialNorm b * F.cosAngle a b ^ 2 := by
    simp only [smul_mul_smul_comm, vecMulVec_mul_vecMulVec, trace_smul, trace_vecMulVec,
      dotProduct_smul, smul_eq_mul, ← hx.spatialNorm_mul_spatialNorm_mul_cosAngle]
    calc _ = (F.spatialNorm a)⁻¹ * F.spatialNorm a * F.spatialNorm a *
          ((F.spatialNorm b)⁻¹ * F.spatialNorm b * F.spatialNorm b) * F.cosAngle a b ^ 2 := by ring
      _ = _ := by rw [inv_mul_mul_self, inv_mul_mul_self]
  rw [linearizedMomentumTensor_def, smul_mul_smul_comm, trace_smul, trace_sum_map_mul_sum_map]
  simp only [key]
  rw [smul_eq_mul, ← mul_inv, ← sq, inv_mul_eq_div]

end IsSpatialCoordinates

end Frame

end Jets
end QFT
end EpsilonEridani
