/-
Copyright (c) 2027 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Orthogonal.Projection
public import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Continuity of the pairing after orthogonal projection

For fixed `u`, pairing two vectors after applying `g.orthogonalProjectionCompl u` to each
is continuous whenever the original bilinear pairing is continuous. The map projects along
`K ∙ u` when `g u u ≠ 0` and is the identity when `g u u = 0`.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Pairing after applying `g.orthogonalProjectionCompl u` to both vectors is continuous when
`g` is continuous. The map projects along `K ∙ u` if `g u u ≠ 0` and is the identity otherwise. -/
theorem continuous_orthogonalProjectionCompl_pairing (g : BilinForm K V) (u : V)
    [TopologicalSpace K] [IsTopologicalRing K] [TopologicalSpace V]
    (hg : Continuous (fun p : V × V => g p.1 p.2)) :
    Continuous (fun p : V × V =>
      g (g.orthogonalProjectionCompl u p.1) (g.orthogonalProjectionCompl u p.2)) := by
  simp_rw [g.orthogonalProjectionCompl_pairing]
  exact hg.sub (((hg.comp (continuous_fst.prodMk continuous_const)).mul
    (hg.comp (continuous_const.prodMk continuous_snd))).div_const _)

end LinearMap.BilinForm
