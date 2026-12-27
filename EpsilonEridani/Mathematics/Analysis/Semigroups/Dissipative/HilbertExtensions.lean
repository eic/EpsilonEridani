/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Diagonal
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Diagonal

/-!
# Dissipative diagonal operators

The diagonal operator `b.diagonalPMap c` of a Hilbert basis `b` of a real Hilbert space multiplies
the `i`-th coordinate by `c i`, on the vectors whose rescaled coordinates are square-summable. It is
m-dissipative exactly when no coefficient is positive. By the Lumer–Phillips theorem
(`TauCeti.Semigroups.IsMDissipative.yosidaLimitSemigroup_generator`) such an operator generates a
contraction semigroup, so an evolution equation solved by separation of variables, with modes `b i`
and decay rates `-c i`, is solved by a semigroup whose generator has an explicit domain.

## Main results

* `HilbertBasis.isMDissipative_diagonalPMap_iff`: `b.diagonalPMap c` is m-dissipative if and only
  if `c i ≤ 0` for every `i`.
-/

public section

open TauCeti.Semigroups
open scoped InnerProductSpace

namespace HilbertBasis

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : HilbertBasis ι ℝ E)
  {c : ι → ℝ}

/-- **A diagonal operator is m-dissipative exactly when its coefficients are nonpositive.** -/
theorem isMDissipative_diagonalPMap_iff :
    IsMDissipative (b.diagonalPMap c) ↔ ∀ i, c i ≤ 0 := by
  refine ⟨fun h i => ?_, fun hc => ?_⟩
  · have hi := (isDissipative_iff_real_inner_nonpos _).1 h.isDissipative
      ⟨b i, b.self_mem_diagonalPMap_domain c i⟩
    simpa [real_inner_smul_left, b.orthonormal.1 i] using hi
  have hdis : IsDissipative (b.diagonalPMap c) := by
    refine (isDissipative_iff_real_inner_nonpos _).2 fun x => ?_
    refine (b.hasSum_inner_mul_inner (b.diagonalPMap c x) x).nonpos fun i => ?_
    rw [real_inner_comm, inner_diagonalPMap_apply, mul_assoc]
    exact mul_nonpos_of_nonpos_of_nonneg (hc i) (mul_self_nonneg _)
  -- The point `1` is at distance at least `1` from every coefficient.
  have hres : (1 : ℝ) ∈ (b.diagonalPMap c).continuousResolventSet :=
    (b.mem_continuousResolventSet_diagonalPMap_iff c).2
      ⟨1, one_pos, fun i => by
        rw [Real.norm_eq_abs]
        exact le_abs.2 (.inl (by linarith [hc i]))⟩
  exact hdis.isMDissipative one_pos (LinearPMap.smul_sub_bijective hres).surjective

end HilbertBasis
