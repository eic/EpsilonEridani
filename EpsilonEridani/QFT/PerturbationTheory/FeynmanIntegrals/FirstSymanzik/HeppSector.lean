/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Basic
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.HeppSector.Basic
import EpsilonEridani.Mathematics.Algebra.BigOperators.FinprodExtensions

/-!
# The first Symanzik polynomial in Hepp sector coordinates

For a graph with finitely many vertices and edges, rescaling the edge parameters along a
family of restrictions gives a factor of the corresponding loop number in each rescaling
variable. The exponent in a forest monomial counts the edges of the restriction outside
the forest. `Graph.IsSpanningForest.loopNumber_restrict_le_ncard` bounds this count below,
and `Graph.IsSpanningForest.ncard_sdiff_inter_eq_loopNumber_restrict_iff` identifies the
forests that attain the bound. The constant term after factoring is the sum of the original
monomials of the forests that attain all the bounds.

In the edge order of a Hepp sector, replace the parameter of edge `i` by the product of the
sector variables from `i` onwards. The prefixes admit exactly one spanning forest attaining
all the minima, by `existsUnique_isSpanningForest_edgePrefix`. That forest contributes one
after the original edge parameters are specialized to one. The remaining polynomial has
natural coefficients and zero constant term.

See K. Hepp, *Proof of the Bogoliubov–Parasiuk theorem on renormalization*, Commun. Math.
Phys. 2 (1966), 301–326.
-/

public section

open Finset Graph MvPolynomial Set

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β : Type*} {G : Graph α β} {m n : ℕ}

private theorem prod_edgeRescalingParameters_eq_loopNumber_mul [Finite V(G)] [Finite E(G)]
    {A : Type*} [CommMonoid A] (F : Fin m → Set β) (x : β → A) (t : Fin m → A)
    {T : Set β} (hT : G.IsSpanningForest T) :
    (∏ e ∈ (E(G) \ T).toFinite.toFinset, (x e * edgeRescalingParameters F t e)) =
      (∏ j, t j ^ loopNumber (G.restrict (F j))) *
        ((∏ e ∈ (E(G) \ T).toFinite.toFinset, x e) *
          ∏ j, t j ^ (((E(G) \ T) ∩ F j).ncard - loopNumber (G.restrict (F j)))) := by
  rw [Finset.prod_mul_distrib, prod_edgeRescalingParameters, Finite.coe_toFinset, ← mul_left_comm,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_add, Nat.add_sub_of_le (hT.loopNumber_restrict_le_ncard (F j))]

/-- For a graph with finitely many vertices and edges, rescaling along a family of edge sets
extracts the loop-number monomial. The constant term of the quotient in the rescaling variables
is the sum of the omitted-edge monomials of the forests that span every restriction in the
family. The remainder `P` has zero constant term. Taking `x = X` retains the edge variables
as polynomial coefficients, and taking a nested family gives simultaneous subgraph rescaling. -/
theorem exists_eval_symanzikU_edgeRescaling_eq_mul [Finite V(G)] [Finite E(G)]
    {R : Type*} [CommSemiring R] (F : Fin m → Set β) (x : β → R) :
    ∃ P : MvPolynomial (Fin m) R, constantCoeff P = 0 ∧
      ∀ {A : Type*} [CommSemiring A] (f : R →+* A) (t : Fin m → A),
        eval (fun e => f (x e) * edgeRescalingParameters F t e) (symanzikU A G) =
          (∏ j, t j ^ loopNumber (G.restrict (F j))) *
            (f (∑ᶠ T ∈ {T | G.IsSpanningForest T ∧
                ∀ j, (G.restrict (F j)).IsSpanningForest (T ∩ F j)},
              ∏ᶠ e ∈ E(G) \ T, x e) + eval₂ f t P) := by
  classical
  let forests := (finite_setOf_isSpanningForest (G := G)).toFinset
  let adapted (T : Set β) := ∀ j, (G.restrict (F j)).IsSpanningForest (T ∩ F j)
  let loops (j : Fin m) := loopNumber (G.restrict (F j))
  let count (T : Set β) (j : Fin m) := ((E(G) \ T) ∩ F j).ncard
  let term (T : Set β) : MvPolynomial (Fin m) R :=
    C (∏ e ∈ (E(G) \ T).toFinite.toFinset, x e) * ∏ j, X j ^ (count T j - loops j)
  have hmem {T : Set β} : T ∈ forests ↔ G.IsSpanningForest T := by simp [forests]
  have hcount {T : Set β} (hT : G.IsSpanningForest T) (j : Fin m) :
      count T j = loops j ↔ (G.restrict (F j)).IsSpanningForest (T ∩ F j) :=
    hT.ncard_sdiff_inter_eq_loopNumber_restrict_iff (F j)
  refine ⟨∑ T ∈ forests.filter (fun T => ¬ adapted T), term T, ?_, ?_⟩
  · rw [map_sum]
    refine Finset.sum_eq_zero fun T hT => ?_
    have hTF := hmem.mp (Finset.mem_filter.mp hT).1
    obtain ⟨j, hj⟩ := not_forall.mp (Finset.mem_filter.mp hT).2
    have hlt : loops j < count T j :=
      lt_of_le_of_ne (hTF.loopNumber_restrict_le_ncard (F j))
        (Ne.symm (fun h => hj ((hcount hTF j).mp h)))
    have hzero : (∏ j, (0 : R) ^ (count T j - loops j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow (Nat.sub_ne_zero_of_lt hlt))
    simp [term, hzero]
  · intro A _ f t
    have hfin : {T | G.IsSpanningForest T ∧ adapted T}.Finite :=
      finite_setOf_isSpanningForest.subset fun _ h => h.1
    have hfilter : hfin.toFinset = forests.filter adapted := by
      ext T
      simp [hmem]
    rw [symanzikU_eq_sum_prod, map_sum,
      finsum_mem_eq_finite_toFinset_sum _ hfin, hfilter, mul_add, eval₂_sum, map_sum,
      Finset.mul_sum, Finset.mul_sum]
    change (∑ T ∈ forests, _) = _
    rw [← Finset.sum_filter_add_sum_filter_not forests adapted
      (fun T => eval _ (∏ e ∈ (E(G) \ T).toFinite.toFinset, X e))]
    have hterm {T : Set β} (hT : G.IsSpanningForest T) :
        eval (fun e => f (x e) * edgeRescalingParameters F t e)
          (∏ e ∈ (E(G) \ T).toFinite.toFinset, X e) =
            (∏ j, t j ^ loops j) * eval₂ f t (term T) := by
      simpa only [map_prod, eval_X, term, eval₂_mul, eval₂_C, eval₂_prod, eval₂_pow,
        eval₂_X, Function.comp_apply, count, loops] using
        prod_edgeRescalingParameters_eq_loopNumber_mul F (f ∘ x) t hT
    congr 1
    · refine Finset.sum_congr rfl fun T hT => ?_
      obtain ⟨hTF, hTa⟩ := Finset.mem_filter.mp hT
      have heq (j : Fin m) := (hcount (hmem.mp hTF) j).mpr (hTa j)
      rw [hterm (hmem.mp hTF), finprod_mem_eq_finite_toFinset_prod _ (E(G) \ T).toFinite]
      simp [term, heq, loops]
    · exact Finset.sum_congr rfl fun T hT => hterm (hmem.mp (Finset.mem_filter.mp hT).1)

/-- For a graph with finitely many vertices and edges, the first Symanzik polynomial in Hepp
coordinates is the prefix-loop monomial times `1 + P`, where `P` has natural coefficients and
zero constant term. The edge order supplies finiteness of the edges. The identity holds as a
polynomial substitution and at every coordinate value, including on the sector boundary. -/
theorem exists_eval_symanzikU_heppSectorParameters_eq_mul [Finite V(G)] (σ : Fin n ≃ E(G)) :
    ∃ P : MvPolynomial (Fin n) ℕ, constantCoeff P = 0 ∧
      ∀ {A : Type*} [CommSemiring A] (t : Fin n → A),
        eval (heppSectorParameters σ t) (symanzikU A G) =
          (∏ j, t j ^ loopNumber (G.restrict (edgePrefix σ j))) *
            (1 + eval₂ (Nat.castRingHom A) t P) := by
  classical
  let : Finite E(G) := Finite.of_equiv (Fin n) σ
  obtain ⟨P, hP, hfactor⟩ := exists_eval_symanzikU_edgeRescaling_eq_mul (G := G)
    (edgePrefix σ) (fun _ => (1 : ℕ))
  obtain ⟨T, hT, huniq⟩ := existsUnique_isSpanningForest_edgePrefix σ
  have hset : {U | G.IsSpanningForest U ∧
      ∀ j, (G.restrict (edgePrefix σ j)).IsSpanningForest (U ∩ edgePrefix σ j)} = {T} := by
    ext U
    exact ⟨huniq U, fun h => (Set.mem_singleton_iff.mp h).symm ▸ hT⟩
  refine ⟨P, hP, ?_⟩
  intro A _ t
  simpa [heppSectorParameters, hset] using hfactor (Nat.castRingHom A) t

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
