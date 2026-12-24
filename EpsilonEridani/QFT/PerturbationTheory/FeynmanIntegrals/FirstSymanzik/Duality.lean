/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Basic
public import EpsilonEridani.Mathematics.Matroid.BasisGeneratingPolynomial

/-!
# Matroid duality for the first Symanzik polynomial

The first Symanzik polynomial `U_G = ∑_F ∏_{e ∈ E(G) \ F} X e` of a multigraph depends on `G`
only through its cycle matroid, whose bases are the spanning forests `F`: it is the basis
generating polynomial of the dual of the cycle matroid. Consequently:

* graphs with the same cycle matroid have the same first Symanzik polynomial, although they may
  have different vertices and incidences (for instance, graphs related by Whitney's vertex
  identifications and twists), and a relabelling of the edges that carries one cycle matroid to
  the other renames the variables;
* if the cycle matroid of `H` is the dual of that of `G`, as for a connected plane graph and its
  planar dual, then at a point `x` with no zero coordinate on `E(G)`,
  `U_H(x) = (∏_{e ∈ E(G)} x e) * U_G(x⁻¹)`.

## Main results

* `symanzikU_eq_basisGeneratingPolynomial_dual`: `U_G` is the basis generating polynomial of
  the dual of the cycle matroid of `G`.
* `symanzikU_eq_of_cycleMatroid_eq`: graphs with equal cycle matroids have equal first Symanzik
  polynomials.
* `symanzikU_eq_rename_of_map_cycleMatroid_eq`: a relabelling of the edges carrying the cycle
  matroid of `G` to that of `H` renames the variables of `U_G` to give `U_H`.
* `eval_symanzikU_of_cycleMatroid_eq_dual`: if the cycle matroid of `H` is dual to that of `G`,
  then `U_H(x) = (∏_{e ∈ E(G)} x e) * U_G(x⁻¹)`.

## References

* C. Bogner and S. Weinzierl, *Feynman graph polynomials*, Int. J. Mod. Phys. A 25 (2010) 2585,
  §§6–7.
* J. Oxley, *Matroid Theory*, second edition, Oxford University Press (2011), Chapter 2 and §5.3.
-/

public section

open Set Graph Matroid MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α α' β β' R : Type*} [CommSemiring R] {G : Graph α β}

variable (R) in
/-- **The first Symanzik polynomial of a matroid.** The first Symanzik polynomial of `G` is the
basis generating polynomial of the dual of its cycle matroid, `∑_F ∏_{e ∈ E(G) \ F} X e` over
the bases `F` of the cycle matroid. -/
theorem symanzikU_eq_basisGeneratingPolynomial_dual (G : Graph α β) :
    symanzikU R G = (cycleMatroid G)✶.basisGeneratingPolynomial R := by
  simp [symanzikU_def, basisGeneratingPolynomial_dual]

/-- Multigraphs with equal cycle matroids have equal first Symanzik polynomials. -/
theorem symanzikU_eq_of_cycleMatroid_eq {H : Graph α' β} (h : cycleMatroid G = cycleMatroid H) :
    symanzikU R G = symanzikU R H := by
  rw [symanzikU_eq_basisGeneratingPolynomial_dual, h, symanzikU_eq_basisGeneratingPolynomial_dual]

/-- **Isomorphic cycle matroids.** If a map `f` of edges, injective on `E(G)`, carries the cycle
matroid of `G` to that of `H`, then the first Symanzik polynomial of `H` is that of `G` with
each variable `X e` renamed to `X (f e)`. -/
theorem symanzikU_eq_rename_of_map_cycleMatroid_eq [Finite E(G)] {H : Graph α' β'} (f : β → β')
    (hf : InjOn f E(G))
    (h : (cycleMatroid G).map f (by rwa [cycleMatroid_ground]) = cycleMatroid H) :
    symanzikU R H = rename f (symanzikU R G) := by
  rw [symanzikU_eq_basisGeneratingPolynomial_dual, ← h, map_dual,
    symanzikU_eq_basisGeneratingPolynomial_dual]
  exact basisGeneratingPolynomial_map f _

/-- **Duality.** If the cycle matroid of `H` is the dual of the cycle matroid of `G`, as for a
connected plane graph `G` and its planar dual `H`, then at a point `x` of a semifield with no
zero coordinate on the edges of `G`, `U_H(x) = (∏_{e ∈ E(G)} x e) * U_G(x⁻¹)`. -/
theorem eval_symanzikU_of_cycleMatroid_eq_dual {K : Type*} [Semifield K] [Finite E(G)]
    {H : Graph α' β} (h : cycleMatroid H = (cycleMatroid G)✶) {x : β → K}
    (hx : ∀ e ∈ E(G), x e ≠ 0) :
    eval x (symanzikU K H) = (∏ᶠ e ∈ E(G), x e) * eval x⁻¹ (symanzikU K G) := by
  rw [symanzikU_eq_basisGeneratingPolynomial_dual, h, symanzikU_eq_basisGeneratingPolynomial_dual]
  simpa using eval_basisGeneratingPolynomial_dual (M := (cycleMatroid G)✶) (x := x)
    fun e he => hx e (by simpa using he)

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
