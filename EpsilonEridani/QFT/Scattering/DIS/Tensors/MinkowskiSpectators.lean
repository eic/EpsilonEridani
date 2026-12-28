/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Tensors.Basic
public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MinkowskiProductExtensions
import Physlib.Relativity.Causality.TimeLike

/-!
# Spectators for Minkowski DIS kinematics

For a non-null momentum transfer `q` and timelike transverse target momentum `p_T`, the
orthogonal complement of `p_T` and `q` is negative definite. Reflection in the difference of
two distinct spectators of equal norm exchanges them and fixes the kinematics. This discharges
the geometric hypotheses of the hadronic tensor decomposition in Minkowski spacetime.

With at least two spatial dimensions and `p_T ≠ 0`, the two transverse structures are
linearly independent, so the decomposition determines its coefficients. A massive on-shell
target, such as a pion or kaon, has timelike `p_T` for a spacelike probe by
`pTransverse_self_pos_iff`.

The negative definiteness uses Physlib's `minkowskiProduct_self_neg_of_timeLike_orthogonal`.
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
  refine SpectatorAssumptions.of_definite isSymm_toBilinForm_minkowskiProduct hqq hTT.ne' ?_
  intro u hTu _ hu
  exact minkowskiProduct_self_neg_of_timeLike_orthogonal ((timeLike_iff_norm_sq_pos _).2 hTT)
    hu hTu

/-- The two transverse tensor structures of the hadronic decomposition are linearly
independent in Minkowski spacetime with at least two spatial dimensions whenever the transverse
target momentum `p_T` is nonzero. -/
theorem linearIndependent_transverseStructures_minkowski (hd : 1 < d)
    (hT : pTransverse η K ≠ 0) :
    LinearIndependent ℝ ![transverseMetric η K, linMulLin (η (pTransverse η K))
      (η (pTransverse η K))] := by
  refine linearIndependent_transverseStructures nondegenerate_toBilinForm_minkowskiProduct ?_ hT
  rw [Lorentz.Vector.finrank_eq]
  omega

end EpsilonEridani.QFT.Scattering.DIS.Tensors.Hadronic
