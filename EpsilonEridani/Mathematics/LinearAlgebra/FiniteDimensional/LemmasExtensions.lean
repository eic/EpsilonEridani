/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A common non-zero zero of few linear functionals

Fewer linear functionals than the dimension of the space have a common non-zero zero: collecting
them into one linear map into a space of smaller dimension, its kernel is non-trivial by
`LinearMap.ker_ne_bot_of_finrank_lt`. This is the dimension count behind the existence of a
non-zero vector annihilated by a family of covectors, such as a *spectator* Minkowski-orthogonal
to a set of momenta in the kinematics of gravitational form factors.

## Main results

- `LinearMap.exists_ne_zero_forall_apply_eq_zero`: a finite family of linear functionals, fewer
  than the dimension of the space, has a common non-zero zero.
-/

public section

namespace LinearMap

variable {K V ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- **A common non-zero zero of few linear functionals.** A finite family of linear functionals
on a vector space, with fewer members than the dimension of the space, vanishes simultaneously on
some non-zero vector: their common kernel, the kernel of the map collecting them into `ι → K`, is
non-trivial by `LinearMap.ker_ne_bot_of_finrank_lt`. -/
theorem exists_ne_zero_forall_apply_eq_zero [FiniteDimensional K V] [Fintype ι]
    (f : ι → V →ₗ[K] K) (hn : Fintype.card ι < Module.finrank K V) :
    ∃ v : V, v ≠ 0 ∧ ∀ i, f i v = 0 := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp
    (ker_ne_bot_of_finrank_lt (f := LinearMap.pi fun i => f i) (by
      rw [Module.finrank_pi]
      exact hn))
  exact ⟨v, hv0, fun i => congrFun (mem_ker.mp hv) i⟩

end LinearMap
