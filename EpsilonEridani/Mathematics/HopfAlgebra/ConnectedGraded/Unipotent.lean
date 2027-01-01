/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.LinearAlgebra.Graded.LinearMap
import EpsilonEridani.Mathematics.Algebra.Module.GradedModule.TensorProduct.Contraction
import EpsilonEridani.Mathematics.RingTheory.Coalgebra.Comodule.FixedVector
import EpsilonEridani.Mathematics.RingTheory.Coalgebra.Graded.Convolution

/-!
# Connected graded commutative Hopf algebras are unipotent

Let `H` be a bialgebra over a field with an `ℕ`-grading preserved by the comultiplication and with
degree-zero piece consisting of scalars. A convolution product of `n` functionals vanishing at `1`
vanishes in degrees below `n`, so all sufficiently long products kill a given vector of an
`H`-comodule. Every nonzero comodule therefore contains a nonzero fixed vector. If `H` is a
commutative Hopf algebra, this says that it is the coordinate ring of a unipotent affine group.

In perturbative renormalisation this applies to the Hopf algebra of Feynman graphs graded by loop
number, whose group of characters is thus pro-unipotent (Connes–Kreimer).

## Main statements

* `EpsilonEridani.hasNonzeroFixedVector_of_connectedGrading`: a nonzero comodule over a connected
  graded bialgebra has a nonzero fixed vector.
* `EpsilonEridani.unipotentCommHopfAlgProperty_of_connectedGrading`: a connected graded commutative
  Hopf algebra is unipotent.

## References

* A. Connes and D. Kreimer, "Renormalization in quantum field theory and the Riemann–Hilbert
  problem II", *Commun. Math. Phys.* **216** (2001) 215.
* J. S. Milne, *Algebraic Groups* (2017), 6.45. Unipotence by fixed vectors.
-/

public section

open TauCeti

namespace EpsilonEridani

/-- **Comodules over a connected graded bialgebra have fixed vectors.** If the comultiplication of
`H` preserves an `ℕ`-grading whose degree-zero piece consists of scalars, every nonzero
`H`-comodule contains a nonzero vector `w` with coaction `w ⊗ 1`. -/
theorem hasNonzeroFixedVector_of_connectedGrading {k H M : Type*} [Field k] [Ring H]
    [Bialgebra k H] [AddCommGroup M] [Module k M] [Comodule k H M] [Nontrivial M]
    (G : InternalGrading k H ℕ)
    (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := k) (A := H)) G.piece
      (G.tensorProduct G).piece 0)
    (h₀ : G.piece 0 ≤ 1) : Comodule.HasNonzeroFixedVector k H M := by
  -- A product of `n` functionals vanishing at `1` vanishes in degrees below `n`.
  have hprod (l : List (WithConv (H →ₗ[k] k))) (hl : ∀ f ∈ l, f.ofConv 1 = 0) :
      ∀ i < l.length, G.piece i ≤ LinearMap.ker l.prod.ofConv := by
    induction l with
    | nil => simp
    | cons f l ih =>
      intro i hi
      rw [List.prod_cons]
      refine piece_le_ker_convMul G hΔ (p := 1) (fun j hj => ?_)
        (ih fun g hg => hl g (List.mem_cons_of_mem f hg)) (by simpa [add_comm] using hi)
      rw [Nat.lt_one_iff.mp hj]
      exact h₀.trans (Submodule.one_le.mpr (hl f List.mem_cons_self))
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  obtain ⟨s, hs⟩ := G.exists_finset_forall_tensorComponent_eq_zero
    (Comodule.coact (R := k) (C := H) (M := M) v)
  refine Comodule.hasNonzeroFixedVector_of_forall_convolutionAction_prod_eq_zero (s.sup id + 1) hv
    fun l hl hl1 => ?_
  rw [Comodule.convolutionAction_apply]
  exact hs _ fun i hi => hprod l hl1 i (hl ▸ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))

/-- **Connected graded commutative Hopf algebras are unipotent**: they are the coordinate rings of
unipotent affine groups. -/
theorem unipotentCommHopfAlgProperty_of_connectedGrading {k H : Type*} [Field k] [CommRing H]
    [HopfAlgebra k H] (G : InternalGrading k H ℕ)
    (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := k) (A := H)) G.piece
      (G.tensorProduct G).piece 0)
    (h₀ : G.piece 0 ≤ 1) :
    unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k H) :=
  (unipotentCommHopfAlgProperty_iff _ _).mpr fun _ _ _ _ _ _ =>
    hasNonzeroFixedVector_of_connectedGrading G hΔ h₀

end EpsilonEridani
