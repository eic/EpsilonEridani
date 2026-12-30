/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Basic

/-!
# Matroid duality for the first Symanzik polynomial

The first Symanzik polynomial `U_G = ∑_F ∏_{e ∈ E(G) \ F} X e` of a multigraph depends on `G`
only through its cycle matroid, whose bases are the spanning forests `F`: it is the basis
generating polynomial of the dual of the cycle matroid
(`symanzikU_eq_basisGeneratingPolynomial_dual`). Consequently:

* graphs with the same cycle matroid have the same first Symanzik polynomial, although they may
  have different vertices and incidences (for instance, graphs related by Whitney's vertex
  identifications and twists), and a relabelling of the edges that carries one cycle matroid to
  the other renames the variables;
* if the cycle matroid of `H` is the dual of that of `G`, as for a connected plane graph and its
  planar dual, then at a point `x` with no zero coordinate at the edges of `G` that are not
  bridges, `U_H(x) = (∏_{e ∈ E(G)} x e) * U_G(x⁻¹)`.

## Main results

* `symanzikU_eq_of_cycleMatroid_eq`: graphs with equal cycle matroids have equal first Symanzik
  polynomials.
* `symanzikU_restrict_edgeSet`: a subgraph `H ≤ G` has the first Symanzik polynomial of the
  spanning subgraph of `G` on its edges.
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

/-- Multigraphs with equal cycle matroids have equal first Symanzik polynomials. -/
theorem symanzikU_eq_of_cycleMatroid_eq {H : Graph α' β} (h : cycleMatroid G = cycleMatroid H) :
    symanzikU R G = symanzikU R H := by
  rw [symanzikU_eq_basisGeneratingPolynomial_dual, h, symanzikU_eq_basisGeneratingPolynomial_dual]

/-- **Isolated vertices.** A subgraph `H` of `G` has the first Symanzik polynomial of the spanning
subgraph of `G` on the edges of `H`: the vertices of `G` meeting no edge of `H` do not
contribute. -/
theorem symanzikU_restrict_edgeSet {H : Graph α β} (hle : H ≤ G) :
    symanzikU R (G.restrict E(H)) = symanzikU R H :=
  symanzikU_eq_of_cycleMatroid_eq (cycleMatroid_eq_of_le_of_edgeSet_eq (le_restrict_edgeSet hle)
    (edgeSet_restrict_of_subset hle.edgeSet_mono).symm).symm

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
zero coordinate at the edges of `G` that are not bridges,
`U_H(x) = (∏_{e ∈ E(G)} x e) * U_G(x⁻¹)`. The coordinates at the bridges of `G` may vanish: a
bridge lies in every spanning forest of `G`, so it is a loop of `H` and both sides then vanish. -/
theorem eval_symanzikU_of_cycleMatroid_eq_dual {K : Type*} [Semifield K] [Finite E(G)]
    {H : Graph α' β} (h : cycleMatroid H = (cycleMatroid G)✶) {x : β → K}
    (hx : ∀ e ∈ E(G), ¬ G.IsBridge e → x e ≠ 0) :
    eval x (symanzikU K H) = (∏ᶠ e ∈ E(G), x e) * eval x⁻¹ (symanzikU K G) := by
  rw [symanzikU_eq_basisGeneratingPolynomial_dual, h, symanzikU_eq_basisGeneratingPolynomial_dual]
  simpa using eval_basisGeneratingPolynomial_dual (M := (cycleMatroid G)✶) (x := x)
    fun e he => hx e (by simpa only [dual_ground, cycleMatroid_ground] using he.mem_ground)
      (cycleMatroid_isColoop_iff.not.mp (dual_isLoop_iff_isColoop.not.mp he.not_isLoop))

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
