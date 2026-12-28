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
the probe in `uniquenessAssumptionsOfSpectator`. Linear independence of the two transverse
structures only requires `p_T ≠ 0` in these dimensions. A massive on-shell target, such as a pion
or kaon, has timelike `p_T` for a spacelike probe by `pTransverse_self_pos_iff`.

The geometric inputs are Physlib's `minkowskiProduct_self_neg_of_timeLike_orthogonal` and
`exists_minkowskiProduct_self_eq_neg_one_forall_minkowskiProduct_eq_zero` from
`EpsilonEridani.Relativity.Causality.TimeLikeExtensions`.
-/

public section

namespace EpsilonEridani.QFT.Scattering.DIS.Tensors.Hadronic

open Kinematics
open Lorentz.Vector
open LinearMap.BilinForm (linMulLin linMulLin_apply)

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
independent in Minkowski spacetime with at least two spatial dimensions whenever the transverse
target momentum `p_T` is nonzero. -/
theorem linearIndependent_transverseStructures_minkowski (hd : 1 < d)
    (hT : pTransverse η K ≠ 0) :
    LinearIndependent ℝ ![transverseMetric η K, linMulLin (η (pTransverse η K))
      (η (pTransverse η K))] := by
  have hη := nondegenerate_toBilinForm_minkowskiProduct (d := d)
  set t := pTransverse η K
  have hex : ∃ v : Lorentz.Vector d, η t v ≠ 0 := by
    by_contra! h
    exact hT (hη.1 t h)
  obtain ⟨v, hv⟩ := hex
  refine (linearIndependent_fin2 (K := ℝ)
    (f := ![transverseMetric η K, linMulLin (η t) (η t)])).mpr ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · intro h
    have hvv := congrArg (fun B : LinearMap.BilinForm ℝ (Lorentz.Vector d) => B v v) h
    exact (mul_ne_zero hv hv) (by simpa only [linMulLin_apply, LinearMap.zero_apply] using hvv)
  · intro a ha
    -- Proportionality forces any vector orthogonal to both `q` and `p_T` to pair to zero.
    let f : Lorentz.Vector d →ₗ[ℝ] ℝ × ℝ := (η K.q).prod (η t)
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro u hu
      have hqu : η K.q u = 0 := by
        simpa only [f, LinearMap.prod_apply, Function.prod_apply, Prod.fst_zero] using
          congrArg Prod.fst hu
      have hTu : η t u = 0 := by
        simpa only [f, LinearMap.prod_apply, Function.prod_apply, Prod.snd_zero] using
          congrArg Prod.snd hu
      apply hη.1 u
      intro w
      have huw := congrArg (fun B : LinearMap.BilinForm ℝ (Lorentz.Vector d) => B u w) ha
      simpa [transverseMetric_apply, hqu, hTu] using huw
    have hdim := LinearMap.finrank_le_finrank_of_injective hf
    rw [Lorentz.Vector.finrank_eq, Module.finrank_prod, Module.finrank_self] at hdim
    omega

end EpsilonEridani.QFT.Scattering.DIS.Tensors.Hadronic
