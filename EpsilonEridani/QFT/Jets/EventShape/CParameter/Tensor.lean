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
`C ≤ (3 / 2) (1 - 1 / d)` whenever `Θ`, taken in spatial coordinates, has rank at most `d`. For a
form symmetric and nonpositive on spatial momenta and of finite rank there, spatial coordinates
exist, and the bound can be stated without them. For such a form of rank at most `d` on spatial
momenta, in particular in `d` spatial dimensions, `C ≤ (3 / 2) (1 - 1 / d)`, which is `C ≤ 1` in at
most three spatial dimensions. The same bound holds for a final state whose spatial parts span a
space of dimension at most `d` on which the form is symmetric and nonpositive, so that a planar
event, `d = 2`, has `C ≤ 3 / 4`. For `d = 1` it gives `C = 0`, and for a form symmetric and negative
definite on the span of the spatial parts the converse holds: `C = 0` only for final states whose
spatial parts lie along one axis. Three momenta of equal nonzero spatial norm along
orthogonal axes attain `C = 1` (`Frame.Witness.cParameter_restFrameFour_orthogonal`).

## Main statements

* `Frame.IsSpatialCoordinates.cParameter_eq_three_halves_mul_sq_trace_sub_trace_mul_self`:
  `C = (3 / 2) ((tr Θ)² - tr Θ²)`.
* `Frame.IsSpatialCoordinates.cParameter_eq_three_mul_esymm_two_eigenvalues`: `C` is three times the
  second elementary symmetric function of the eigenvalues of `Θ`.
* `Frame.IsSpatialCoordinates.cParameter_eq_three_mul_sum_eigenvalue_products`:
  `C = 3 (λ₁ λ₂ + λ₂ λ₃ + λ₃ λ₁)` for three spatial coordinates.
* `Frame.IsSpatialCoordinates.cParameter_le_of_rank_le`: `C ≤ (3 / 2) (1 - 1 / d)` when `Θ`, taken
  in a system of spatial coordinates, has rank at most `d`, and
  `Frame.IsSpatialCoordinates.cParameter_le_of_finrank_span_le` when the vectors of spatial
  coordinates of the momenta span a space of dimension at most `d`.
* `Frame.cParameter_le_of_finrank_span_spatialPart_le`: `C ≤ (3 / 2) (1 - 1 / d)` when the spatial
  parts of the momenta span a space of dimension at most `d` on which the form is symmetric and
  nonpositive.
* `Frame.cParameter_eq_zero_iff_finrank_span_spatialPart_le_one`: for a form symmetric and negative
  definite on the span of the spatial parts of the momenta, `C = 0` exactly when that span has
  dimension at most one.
* `Frame.cParameter_le_of_rank_range_le`: the same bound for every final state when the form is
  symmetric, nonpositive and of rank at most `d` on spatial momenta.
* `Frame.cParameter_le_of_finrank_le`, `Frame.cParameter_le_one`: for a form symmetric and
  nonpositive on spatial momenta, `C ≤ (3 / 2) (1 - 1 / d)` on a momentum space of dimension at most
  `d + 1`, and `C ≤ 1` in dimension at most four, where `C ∈ [0, 1]` by
  `Frame.cParameter_mem_Icc`.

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
    cParameter_def, hN, mul_div_assoc, same_sub_div (pow_ne_zero 2 hs), one_pow]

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
  have h (f : Fin 3 → ℝ) : Finset.univ.val.map f = f 0 ::ₘ f 1 ::ₘ {f 2} := by
    simp [Fin.univ_val_map, List.ofFn_succ, ← Multiset.cons_coe]
  rw [hx.cParameter_eq_three_mul_esymm_two_eigenvalues, h, Multiset.esymm_cons,
    Multiset.esymm_pair_one, Multiset.esymm_pair_two]
  ring

/-- When the linearised momentum tensor in a system of spatial coordinates has rank at most `d`,
`C ≤ (3 / 2) (1 - 1 / d)`. -/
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

/-- When the vectors of spatial coordinates of the momenta, in a system satisfying
`Frame.IsSpatialCoordinates`, span a space of dimension at most `d`, `C ≤ (3 / 2) (1 - 1 / d)`. -/
theorem cParameter_le_of_finrank_span_le (hx : F.IsSpatialCoordinates x) {d : ℕ} {s : Multiset V}
    (hd : finrank ℝ (Submodule.span ℝ (x '' {p | p ∈ s})) ≤ d) :
    F.cParameter s ≤ 3 / 2 * (1 - (d : ℝ)⁻¹) :=
  hx.cParameter_le_of_rank_le ((F.rank_linearizedMomentumTensor_le x s).trans hd)

/-- With at most `d` spatial coordinates, `C ≤ (3 / 2) (1 - 1 / d)`. -/
theorem cParameter_le_of_card_le (hx : F.IsSpatialCoordinates x) {d : ℕ}
    (hd : Fintype.card ι ≤ d) (s : Multiset V) : F.cParameter s ≤ 3 / 2 * (1 - (d : ℝ)⁻¹) :=
  hx.cParameter_le_of_rank_le ((rank_le_card_width _).trans hd)

end IsSpatialCoordinates

/-- When the form is symmetric and nonpositive on spatial momenta and of rank at most `d` there,
`C ≤ (3 / 2) (1 - 1 / d)`. The momentum space may be infinite-dimensional. -/
theorem cParameter_le_of_rank_range_le
    (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) {d : ℕ}
    (hd : Module.rank ℝ (LinearMap.range (g.restrict (LinearMap.range F.spatialPart))) ≤ d)
    (s : Multiset V) : F.cParameter s ≤ 3 / 2 * (1 - (d : ℝ)⁻¹) := by
  obtain ⟨x, hx⟩ := F.exists_isSpatialCoordinates_of_rank_range_le hg hs hd
  exact hx.cParameter_le_of_card_le (Fintype.card_fin d).le s

/-- When the spatial parts of the momenta span a space of dimension at most `d`,
`C ≤ (3 / 2) (1 - 1 / d)`, for a form symmetric and nonpositive on that span. For a planar event,
`d = 2`, this is `C ≤ 3 / 4`. The momentum space may be infinite-dimensional. -/
theorem cParameter_le_of_finrank_span_spatialPart_le {d : ℕ} {s : Multiset V}
    (hg : (g.restrict (Submodule.span ℝ (F.spatialPart '' {p | p ∈ s}))).IsSymm)
    (hs : ∀ v ∈ Submodule.span ℝ (F.spatialPart '' {p | p ∈ s}), g v v ≤ 0)
    (hd : finrank ℝ (Submodule.span ℝ (F.spatialPart '' {p | p ∈ s})) ≤ d) :
    F.cParameter s ≤ 3 / 2 * (1 - (d : ℝ)⁻¹) := by
  -- Restrict the frame to the finite-dimensional span `U` of the momenta and the frame vector.
  let U := Submodule.span ℝ (insert F.n {p | p ∈ s})
  have hn : F.n ∈ U := Submodule.subset_span (Set.mem_insert _ _)
  have : Module.Finite ℝ U := Module.Finite.span_of_finite ℝ (s.finite_toSet.insert _)
  have hsU : ∀ p ∈ s, p ∈ U := fun p hp => Submodule.subset_span (Set.mem_insert_of_mem _ hp)
  obtain ⟨t, ht⟩ : ∃ t : Multiset U, t.map (↑) = s := CanLift.prf s hsU
  -- The spatial parts of `U` are spanned by those of the momenta.
  have hmap : (LinearMap.range (F.restrict U hn).spatialPart).map U.subtype =
      Submodule.span ℝ (F.spatialPart '' {p | p ∈ s}) := by
    have h : U.subtype ∘ₗ (F.restrict U hn).spatialPart = F.spatialPart ∘ₗ U.subtype := by
      ext p
      simp
    rw [← LinearMap.range_comp, h, LinearMap.range_comp, Submodule.range_subtype,
      Submodule.map_span, Set.image_insert_eq, spatialPart_n, Submodule.span_insert_zero]
  have hmem (a : U) : F.spatialPart a ∈ Submodule.span ℝ (F.spatialPart '' {p | p ∈ s}) := by
    rw [← hmap, ← F.coe_spatialPart_restrict U hn]
    exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ a)
  rw [← ht, ← F.cParameter_restrict U hn]
  refine cParameter_le_of_rank_range_le
    ((F.restrict U hn).isSymm_restrict_range_spatialPart_iff.2 fun a b => ?_) (fun v => ?_) ?_ t
  · simpa [LinearMap.BilinForm.restrict_apply] using hg.eq ⟨_, hmem a⟩ ⟨_, hmem b⟩
  · simpa [LinearMap.BilinForm.restrict_apply] using hs _ (hmem v)
  refine (rank_range_le _).trans ?_
  rw [← Module.finrank_eq_rank, Nat.cast_le, ← Submodule.finrank_map_subtype_eq, hmap]
  exact hd

/-- **The two-jet endpoint of the `C` parameter**: for a form symmetric and negative definite on the
span of the spatial parts of the final state, as a Minkowski form is, `C = 0` exactly when that span
has dimension at most one, that is, when all spatial parts lie along one axis. -/
theorem cParameter_eq_zero_iff_finrank_span_spatialPart_le_one {s : Multiset V}
    (hg : (g.restrict (Submodule.span ℝ (F.spatialPart '' {p | p ∈ s}))).IsSymm)
    (hs : ∀ v ∈ Submodule.span ℝ (F.spatialPart '' {p | p ∈ s}), v ≠ 0 → g v v < 0) :
    F.cParameter s = 0 ↔ finrank ℝ (Submodule.span ℝ (F.spatialPart '' {p | p ∈ s})) ≤ 1 := by
  have hs' : ∀ v ∈ Submodule.span ℝ (F.spatialPart '' {p | p ∈ s}), g v v ≤ 0 := fun v hv => by
    rcases eq_or_ne v 0 with rfl | h
    · simp
    · exact (hs v hv h).le
  refine ⟨fun hC => ?_, fun hd => ?_⟩
  · by_cases h0 : ∀ b ∈ s, F.spatialPart b = 0
    · rw [Submodule.span_eq_bot.2 (Set.forall_mem_image.2 h0), finrank_bot]
      exact zero_le_one
    push Not at h0
    obtain ⟨b, hb, hb0⟩ := h0
    have hmem {a : V} (ha : a ∈ s) : F.spatialPart a ∈
        Submodule.span ℝ (F.spatialPart '' {p | p ∈ s}) :=
      Submodule.subset_span (Set.mem_image_of_mem _ ha)
    have hnorm {a : V} (ha : a ∈ s) (ha0 : F.spatialPart a ≠ 0) : F.spatialNorm a ≠ 0 :=
      ((F.spatialNorm_pos_iff a).2 (hs _ (hmem ha) ha0)).ne'
    -- Every spatial part is a multiple of that of `b`.
    refine (Submodule.finrank_mono (Submodule.span_le.2 (Set.forall_mem_image.2
      fun a ha => ?_))).trans (finrank_span_singleton hb0).le
    by_cases ha0 : F.spatialPart a = 0
    · simp [ha0]
    exact Submodule.mem_span_singleton.2 (F.exists_smul_spatialPart_eq_of_abs_cosAngle_eq_one hg hs
      (hmem hb) (hmem ha) ((cParameter_eq_zero_iff hg hs').1 hC b hb a ha (hnorm hb hb0)
        (hnorm ha ha0)))
  · refine le_antisymm ?_ (cParameter_nonneg hg hs')
    simpa using cParameter_le_of_finrank_span_spatialPart_le hg hs' hd

/-- **The bound on the `C` parameter in `d` spatial dimensions**, `C ≤ (3 / 2) (1 - 1 / d)` on a
momentum space of dimension at most `d + 1`, for a form symmetric and nonpositive on spatial
momenta. -/
theorem cParameter_le_of_finrank_le [Module.Finite ℝ V]
    (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) {d : ℕ} (hd : finrank ℝ V ≤ d + 1)
    (s : Multiset V) : F.cParameter s ≤ 3 / 2 * (1 - (d : ℝ)⁻¹) := by
  refine cParameter_le_of_rank_range_le hg hs ((rank_range_le _).trans ?_) s
  rw [← Module.finrank_eq_rank, Nat.cast_le]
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

/-- **The range of the `C` parameter**, `0 ≤ C ≤ 1`, in at most three spatial dimensions, for a form
symmetric and nonpositive on spatial momenta, as a Minkowski form is. -/
theorem cParameter_mem_Icc [Module.Finite ℝ V]
    (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (hV : finrank ℝ V ≤ 4)
    (s : Multiset V) : F.cParameter s ∈ Set.Icc 0 1 :=
  ⟨cParameter_nonneg (F.isSymm_restrict_span_image_spatialPart hg _)
    fun _ => F.apply_self_nonpos_of_mem_span_image_spatialPart hs, cParameter_le_one hg hs hV s⟩

end Frame

end Jets
end QFT
end EpsilonEridani
