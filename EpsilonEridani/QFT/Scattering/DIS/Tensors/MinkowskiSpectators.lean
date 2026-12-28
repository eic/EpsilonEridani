/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Tensors.Basic
public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
import EpsilonEridani.Relativity.Causality.TimeLikeExtensions

/-!
# Spectators for Minkowski DIS kinematics

For a non-null momentum transfer `q` and timelike transverse target momentum `p_T`, the
orthogonal complement of `p_T` and `q` is negative definite. Reflection in the difference of
two distinct spectators of equal norm exchanges them and fixes the kinematics. This discharges
the geometric hypotheses of the hadronic tensor decomposition in Minkowski spacetime.

With at least two spatial dimensions the complement contains a unit spacelike vector. It supplies
the probe in `uniquenessAssumptionsOfSpectator` that distinguishes the metric structure from the
rank-one structure. A massive on-shell target, such as a pion or kaon, has timelike `p_T` for a
spacelike probe by `pTransverse_self_pos_iff`.

The geometric inputs are Physlib's `minkowskiProduct_self_neg_of_timeLike_orthogonal` and
`exists_minkowskiProduct_self_eq_neg_one_forall_minkowskiProduct_eq_zero` from
`EpsilonEridani.Relativity.Causality.TimeLikeExtensions`.
-/

public section

namespace EpsilonEridani.QFT.Scattering.DIS.Tensors.Hadronic

open Kinematics
open Lorentz.Vector
open LinearMap.BilinForm (linMulLin)

local notation "η" => minkowskiProduct.toBilinForm

variable {d : ℕ} {K : DisKinematics (Lorentz.Vector d)}

/-- A non-null probe and a timelike transverse target momentum supply the splitting, negative
definiteness and stabilizer transitivity needed for the Minkowski hadronic decomposition. -/
theorem spectatorAssumptions_minkowski (hqq : η K.q K.q ≠ 0)
    (hTT : 0 < η (pTransverse η K) (pTransverse η K)) : SpectatorAssumptions η K := by
  have hsymm := isSymm_toBilinForm_minkowskiProduct (d := d)
  have hneg {u : Lorentz.Vector d} (hTu : η (pTransverse η K) u = 0) (hu : u ≠ 0) :
      η u u < 0 :=
    minkowskiProduct_self_neg_of_timeLike_orthogonal ((timeLike_iff_norm_sq_pos _).2 hTT) hu hTu
  refine ⟨isSpanningWithOrthogonalCompl_pTransverse_q η K hqq hTT.ne',
    fun _ hTu _ hu => hneg hTu hu, ?_⟩
  intro u u' hTu hqu hTu' hqu' heq
  by_cases huu' : u = u'
  · exact ⟨LinearMap.id, (η).isPairStabilizer_id _ _, huu'⟩
  have hdT : η (pTransverse η K) (u - u') = 0 := by rw [map_sub, hTu, hTu', sub_zero]
  have hdq : η K.q (u - u') = 0 := by rw [map_sub, hqu, hqu', sub_zero]
  have hdp := apply_p_eq_zero_of_spectator η K hsymm hdq hdT
  exact ⟨(η).reflection (u - u'),
    (η).isPairStabilizer_reflection hsymm _ hdp (by rwa [hsymm.eq]),
    (η).reflection_sub_apply_left hsymm heq (hneg hdT (sub_ne_zero.mpr huu')).ne⟩

/-- In Minkowski spacetime with at least two spatial dimensions, a timelike transverse target
momentum admits a unit spacelike spectator orthogonal to it and to the momentum transfer. -/
theorem exists_unit_spectator_minkowski (hd : 1 < d)
    (hTT : 0 < η (pTransverse η K) (pTransverse η K)) :
    ∃ e : Lorentz.Vector d, η e e = -1 ∧ η (pTransverse η K) e = 0 ∧ η K.q e = 0 := by
  obtain ⟨e, he, heT, heq⟩ :=
    exists_minkowskiProduct_self_eq_neg_one_forall_minkowskiProduct_eq_zero
      (ι := Unit) (by simpa using hd) hTT (fun _ => K.q)
  exact ⟨e, he, heT, heq ()⟩

/-- The two transverse tensor structures of the hadronic decomposition are linearly
independent in Minkowski spacetime with at least two spatial dimensions, provided the probe
is non-null and `p_T` is timelike. -/
theorem linearIndependent_transverseStructures_minkowski (hd : 1 < d) (hqq : η K.q K.q ≠ 0)
    (hTT : 0 < η (pTransverse η K) (pTransverse η K)) :
    LinearIndependent ℝ ![transverseMetric η K, linMulLin (η (pTransverse η K))
      (η (pTransverse η K))] := by
  obtain ⟨e, he, heT, heq⟩ := exists_unit_spectator_minkowski hd hTT
  have hee : η e e ≠ 0 := he.trans_ne (neg_ne_zero.mpr one_ne_zero)
  exact (uniquenessAssumptionsOfSpectator isSymm_toBilinForm_minkowskiProduct hqq hTT.ne'
    heq heT hee).linearIndependent

end EpsilonEridani.QFT.Scattering.DIS.Tensors.Hadronic
