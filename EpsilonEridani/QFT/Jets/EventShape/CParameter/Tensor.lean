/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Jets.EventShape.CParameter.Basic
public import EpsilonEridani.QFT.Jets.EventShape.MomentumTensor
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import EpsilonEridani.Mathematics.Analysis.Matrix.SpectrumExtensions
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# The `C` parameter from the linearised momentum tensor, and its sharp bound

The `C` parameter `Frame.cParameter` is defined as a sum over pairs without reference to axes. In
any system of spatial coordinates it is `(3 / 2) ((tr Θ)² - tr Θ²)`, with `Θ` the linearised
momentum tensor `Frame.linearizedMomentumTensor`, that is, three times the second elementary
symmetric function of the eigenvalues of `Θ`. In three spatial dimensions this is
`C = 3 (λ₁ λ₂ + λ₂ λ₃ + λ₃ λ₁)`, with `λ_i` the eigenvalues, the form in which the `C` parameter was
introduced.

The tensor also gives the sharp upper bound. A symmetric matrix of rank at most `d` has
`(tr Θ)² ≤ d tr Θ²` (`Matrix.IsHermitian.sq_re_trace_le_rank_mul_re_trace_mul_self`), so
`C ≤ (3 / 2) (1 - 1 / d)` whenever `Θ` has rank at most `d`, in particular when the spatial parts of
the momenta span a space of dimension at most `d`; for a planar event, `d = 2`, this is
`C ≤ 3 / 4`. For a form symmetric and nonpositive on spatial momenta, spatial coordinates exist, and
the bound holds in `d` spatial dimensions without reference to them, with `C ≤ 1` in at most three.
Three momenta of equal nonzero spatial norm along orthogonal axes attain `C = 1`
(`Frame.Witness.cParameter_restFrameFour_orthogonal`).

## Main statements

* `Frame.IsSpatialCoordinates.cParameter_eq_three_halves_mul_sq_trace_sub_trace_mul_self`:
  `C = (3 / 2) ((tr Θ)² - tr Θ²)`.
* `Frame.IsSpatialCoordinates.cParameter_eq_three_mul_esymm_two_eigenvalues`: `C` is three times the
  second elementary symmetric function of the eigenvalues of `Θ`.
* `Frame.IsSpatialCoordinates.cParameter_eq_three_mul_sum_eigenvalue_products`:
  `C = 3 (λ₁ λ₂ + λ₂ λ₃ + λ₃ λ₁)` for three spatial coordinates.
* `Frame.IsSpatialCoordinates.cParameter_le_of_rank_le`: `C ≤ (3 / 2) (1 - 1 / d)` when `Θ` has
  rank at most `d`, and `Frame.IsSpatialCoordinates.cParameter_le_of_finrank_span_le` when the
  coordinate vectors of the momenta span a space of dimension at most `d`.
* `Frame.cParameter_le_of_finrank_span_spatialPart_le`: for a form symmetric and nonpositive on
  spatial momenta, `C ≤ (3 / 2) (1 - 1 / d)` when the spatial parts of the momenta span a space of
  dimension at most `d`.
* `Frame.cParameter_le_of_finrank_range_le`: the same bound when the form has rank at most `d` on
  spatial momenta.
* `Frame.cParameter_le_of_finrank_le`, `Frame.cParameter_le_one`: for a form symmetric and
  nonpositive on spatial momenta, `C ≤ (3 / 2) (1 - 1 / d)` on a momentum space of dimension at most
  `d + 1`, and `C ≤ 1` in dimension at most four.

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

variable {g : Bilin V} {F : Frame g} {ι : Type*} [Fintype ι] {x : V →ₗ[ℝ] (ι → ℝ)}

namespace IsSpatialCoordinates

/-- The `C` parameter in terms of the linearised momentum tensor, `C = (3 / 2) ((tr Θ)² - tr Θ²)`,
in any system of spatial coordinates. -/
theorem cParameter_eq_three_halves_mul_sq_trace_sub_trace_mul_self (hx : F.IsSpatialCoordinates x)
    (s : Multiset V) :
    F.cParameter s = 3 / 2 * ((F.linearizedMomentumTensor x s).trace ^ 2 -
      (F.linearizedMomentumTensor x s * F.linearizedMomentumTensor x s).trace) := by
  by_cases hs : (s.map F.spatialNorm).sum = 0
  · simp [F.cParameter_eq_zero_of_sum_map_spatialNorm_eq_zero hs,
      F.linearizedMomentumTensor_eq_zero_of_sum_map_spatialNorm_eq_zero x hs]
  have hN : (s.map fun a => (s.map (F.cParameterWeight a)).sum).sum =
      (s.map F.spatialNorm).sum ^ 2 - (s.map fun a => (s.map fun b =>
        F.spatialNorm a * F.spatialNorm b * F.cosAngle a b ^ 2).sum).sum := by
    simp only [cParameterWeight_def, mul_sub, mul_one, Multiset.sum_map_sub,
      Multiset.sum_map_mul_left, Multiset.sum_map_mul_right, sq (s.map F.spatialNorm).sum]
  rw [hx.trace_linearizedMomentumTensor hs, hx.trace_linearizedMomentumTensor_mul_self,
    cParameter_def, hN, mul_div_assoc, sub_div, div_self (pow_ne_zero 2 hs), one_pow]

/-- **The `C` parameter from the eigenvalues of the linearised momentum tensor**: in any system of
spatial coordinates, `C` is three times the second elementary symmetric function `∑_{i < j} λ_i λ_j`
of the eigenvalues. -/
theorem cParameter_eq_three_mul_esymm_two_eigenvalues [DecidableEq ι]
    (hx : F.IsSpatialCoordinates x) (s : Multiset V) :
    F.cParameter s = 3 * (Finset.univ.val.map
      (F.posSemidef_linearizedMomentumTensor x s).isHermitian.eigenvalues).esymm 2 := by
  have hΘ := (F.posSemidef_linearizedMomentumTensor x s).isHermitian
  -- The traces of `Θ` and `Θ²` are the first two power sums of the eigenvalues, which Newton's
  -- identity in degree two relates to the elementary symmetric function.
  have h := Multiset.sum_map_pow_two_eq_esymm (Finset.univ.val.map hΘ.eigenvalues)
  rw [Multiset.esymm_one, Multiset.map_map, Finset.sum_map_val, Finset.sum_map_val] at h
  rw [hx.cParameter_eq_three_halves_mul_sq_trace_sub_trace_mul_self, ← sq,
    hΘ.trace_eq_sum_eigenvalues, hΘ.trace_pow_eq_sum_eigenvalues_pow]
  simp only [RCLike.ofReal_real_eq_id, id_eq, Function.comp_apply] at h ⊢
  linear_combination (-3 / 2) * h

/-- **The `C` parameter from the three eigenvalues of the linearised momentum tensor.** With three
spatial coordinates, `C = 3 (λ₁ λ₂ + λ₂ λ₃ + λ₃ λ₁)`. This is the case `ι = Fin 3` of
`Frame.IsSpatialCoordinates.cParameter_eq_three_mul_esymm_two_eigenvalues`. -/
theorem cParameter_eq_three_mul_sum_eigenvalue_products {x : V →ₗ[ℝ] (Fin 3 → ℝ)}
    (hx : F.IsSpatialCoordinates x) (s : Multiset V) :
    letI eig := (F.posSemidef_linearizedMomentumTensor x s).isHermitian.eigenvalues
    F.cParameter s = 3 * (eig 0 * eig 1 + eig 1 * eig 2 + eig 2 * eig 0) := by
  have h (f : Fin 3 → ℝ) : Finset.univ.val.map f = f 0 ::ₘ f 1 ::ₘ {f 2} := rfl
  rw [hx.cParameter_eq_three_mul_esymm_two_eigenvalues, h, Multiset.esymm_cons,
    Multiset.esymm_pair_one, Multiset.esymm_pair_two]
  ring

/-- When the linearised momentum tensor has rank at most `d`, `C ≤ (3 / 2) (1 - 1 / d)`. -/
theorem cParameter_le_of_rank_le (hx : F.IsSpatialCoordinates x) {d : ℕ} {s : Multiset V}
    (hd : (F.linearizedMomentumTensor x s).rank ≤ d) :
    F.cParameter s ≤ 3 / 2 * (1 - (d : ℝ)⁻¹) := by
  by_cases hs : (s.map F.spatialNorm).sum = 0
  · rw [F.cParameter_eq_zero_of_sum_map_spatialNorm_eq_zero hs]
    exact mul_nonneg (by norm_num) (sub_nonneg.2 (Nat.cast_inv_le_one _))
  -- `1 = (tr Θ)² ≤ rank Θ * tr Θ²`.
  have h := (F.posSemidef_linearizedMomentumTensor x s).isHermitian
    |>.sq_re_trace_le_rank_mul_re_trace_mul_self
  rw [RCLike.re_to_real, RCLike.re_to_real, hx.trace_linearizedMomentumTensor hs, one_pow] at h
  have ht := pos_of_mul_pos_right (one_pos.trans_le h) (Nat.cast_nonneg _)
  have h' := h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hd) ht.le)
  have hd₀ : (0 : ℝ) < d := pos_of_mul_pos_left (one_pos.trans_le h') ht.le
  rw [hx.cParameter_eq_three_halves_mul_sq_trace_sub_trace_mul_self,
    hx.trace_linearizedMomentumTensor hs, one_pow]
  gcongr
  exact (inv_le_iff_one_le_mul₀' hd₀).2 h'

/-- When the coordinate vectors of the momenta span a space of dimension at most `d`,
`C ≤ (3 / 2) (1 - 1 / d)`. -/
theorem cParameter_le_of_finrank_span_le (hx : F.IsSpatialCoordinates x) {d : ℕ} {s : Multiset V}
    (hd : finrank ℝ (Submodule.span ℝ (x '' {p | p ∈ s})) ≤ d) :
    F.cParameter s ≤ 3 / 2 * (1 - (d : ℝ)⁻¹) :=
  hx.cParameter_le_of_rank_le ((F.rank_linearizedMomentumTensor_le x s).trans hd)

/-- With at most `d` spatial coordinates, `C ≤ (3 / 2) (1 - 1 / d)`. -/
theorem cParameter_le_of_card_le (hx : F.IsSpatialCoordinates x) {d : ℕ}
    (hd : Fintype.card ι ≤ d) (s : Multiset V) : F.cParameter s ≤ 3 / 2 * (1 - (d : ℝ)⁻¹) :=
  hx.cParameter_le_of_rank_le ((rank_le_card_width _).trans hd)

end IsSpatialCoordinates

/-- When the spatial parts of the momenta span a space of dimension at most `d`,
`C ≤ (3 / 2) (1 - 1 / d)`, for a form symmetric and nonpositive on spatial momenta. For a planar
event, `d = 2`, this is `C ≤ 3 / 4`. -/
theorem cParameter_le_of_finrank_span_spatialPart_le [Module.Finite ℝ V]
    (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) {d : ℕ} {s : Multiset V}
    (hd : finrank ℝ (Submodule.span ℝ (F.spatialPart '' {p | p ∈ s})) ≤ d) :
    F.cParameter s ≤ 3 / 2 * (1 - (d : ℝ)⁻¹) := by
  obtain ⟨x, hx⟩ := F.exists_isSpatialCoordinates hg hs
  refine hx.cParameter_le_of_finrank_span_le (le_trans ?_ hd)
  -- The coordinate vectors are the images under `x` of the spatial parts.
  have h : x '' {p | p ∈ s} = x '' (F.spatialPart '' {p | p ∈ s}) := by
    simp only [Set.image_image, hx.apply_spatialPart]
  rw [h, ← Submodule.map_span]
  exact Submodule.finrank_map_le _ _

/-- When the form is symmetric and nonpositive on spatial momenta and of rank at most `d` there,
`C ≤ (3 / 2) (1 - 1 / d)`. -/
theorem cParameter_le_of_finrank_range_le [Module.Finite ℝ V]
    (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) {d : ℕ}
    (hd : finrank ℝ (LinearMap.range (g.restrict (LinearMap.range F.spatialPart))) ≤ d)
    (s : Multiset V) : F.cParameter s ≤ 3 / 2 * (1 - (d : ℝ)⁻¹) := by
  obtain ⟨x, hx⟩ := F.exists_isSpatialCoordinates_of_finrank_range_le hg hs hd
  exact hx.cParameter_le_of_card_le (Fintype.card_fin d).le s

/-- **The bound on the `C` parameter in `d` spatial dimensions**, `C ≤ (3 / 2) (1 - 1 / d)` on a
momentum space of dimension at most `d + 1`, for a form symmetric and nonpositive on spatial
momenta. -/
theorem cParameter_le_of_finrank_le [Module.Finite ℝ V]
    (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) {d : ℕ} (hd : finrank ℝ V ≤ d + 1)
    (s : Multiset V) : F.cParameter s ≤ 3 / 2 * (1 - (d : ℝ)⁻¹) := by
  refine cParameter_le_of_finrank_range_le hg hs ((LinearMap.finrank_range_le _).trans ?_) s
  have := F.finrank_range_spatialPart_add_one
  omega

/-- **The sharp bound `C ≤ 1`** in at most three spatial dimensions, that is, on a momentum space of
dimension at most four, for a form symmetric and nonpositive on spatial momenta, as a Minkowski form
is. -/
theorem cParameter_le_one [Module.Finite ℝ V]
    (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (hV : finrank ℝ V ≤ 4)
    (s : Multiset V) : F.cParameter s ≤ 1 :=
  (cParameter_le_of_finrank_le hg hs (d := 3) hV s).trans_eq (by norm_num)

end Frame

end Jets
end QFT
end EpsilonEridani
