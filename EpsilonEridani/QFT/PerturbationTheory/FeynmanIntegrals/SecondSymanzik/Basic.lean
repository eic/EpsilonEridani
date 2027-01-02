/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.SpanningKForest
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Basic
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import EpsilonEridani.Mathematics.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.MvPolynomial.PDeriv
import EpsilonEridani.Mathematics.Algebra.MvPolynomial.EvalExtensions
import Mathlib.Algebra.MvPolynomial.Supported

/-!
# The second Symanzik polynomial

For a connected multigraph, each spanning two-forest contributes the quadratic form evaluated at
the total external momentum entering one of its components, times the product of the variables of
the omitted edges. The weight is written as the average of the two evaluations, which coincide
when the external momenta sum to zero. This uses the unordered spanning two-forest indexing of
`Graph.IsSpanningKForest` and counts each forest once.

The second Symanzik polynomial adds the mass term to this sum. Both pieces are homogeneous of
degree one more than the cycle rank. With a nonnegative quadratic form, the momentum part has
nonnegative coefficients, and one nonzero edge mass suffices for strict positivity on the
positive orthant. These are the polynomials used in the Euclidean parametric representation.

## References

* C. Bogner and S. Weinzierl, *Feynman graph polynomials*, Int. J. Mod. Phys. A 25 (2010) 2585,
  §3.
-/

public section

open Set Graph MvPolynomial
open scoped BigOperators

namespace EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} [Fintype L]
variable {F : Set β}

/-- The sum of the external momenta attached to vertices of a component of a spanning
restriction. -/
noncomputable def componentMomentum [AddCommMonoid M] (a : L → V(G)) (p : L → M)
    (D : (G.restrict F).ConnectedComponent) : M :=
  open Classical in
  ∑ l ∈ Finset.univ.filter (fun l => (a l : α) ∈ V(D.val)), p l

open Classical in
/-- Component momentum is the sum over precisely the legs attached to the component. -/
theorem componentMomentum_def [AddCommMonoid M] (a : L → V(G)) (p : L → M)
    (D : (G.restrict F).ConnectedComponent) :
    componentMomentum a p D = ∑ l ∈ Finset.univ.filter (fun l => (a l : α) ∈ V(D.val)), p l :=
  (rfl)

/-- The momentum of each component vanishes when all external momenta are zero. -/
@[simp] theorem componentMomentum_zero [AddCommMonoid M] (a : L → V(G))
    (D : (G.restrict F).ConnectedComponent) : componentMomentum (M := M) a 0 D = 0 := by
  simp [componentMomentum_def]

/-- Component momentum is the sum over the legs whose component is the given one. -/
theorem componentMomentum_eq_sum_connectedComponentOf [AddCommMonoid M]
    [DecidableEq (G.restrict F).ConnectedComponent] (a : L → V(G)) (p : L → M)
    (D : (G.restrict F).ConnectedComponent) :
    componentMomentum a p D =
      ∑ l with (G.restrict F).connectedComponentOf (a l : α) (by simp) = D, p l := by
  classical
  rw [componentMomentum_def]
  exact Finset.sum_congr (Finset.filter_congr fun l _ =>
    ⟨fun hl => (D.eq_connectedComponentOf hl).symm,
      fun hl => hl ▸ mem_vertexSet_connectedComponentOf_self _⟩) fun _ _ => rfl

/-- External momentum is partitioned by the components of a spanning restriction. -/
theorem sum_componentMomentum [AddCommMonoid M] (a : L → V(G)) (p : L → M)
    [Fintype (G.restrict F).ConnectedComponent] :
    ∑ D : (G.restrict F).ConnectedComponent, componentMomentum a p D = ∑ l, p l := by
  classical
  simp only [componentMomentum_eq_sum_connectedComponentOf]
  exact Finset.sum_fiberwise ..

private theorem natCard_components_of_connected {k : ℕ} (hF : G.IsSpanningKForest k F)
    (hG : G.Connected) : Nat.card (G.restrict F).ConnectedComponent = k := by
  rw [← componentCount_def, hF.componentCount_restrict_of_connected hG]

private theorem univ_eq_pair_of_natCard_eq_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : Nat.card ι = 2) {i j : ι} (hij : i ≠ j) : Finset.univ = {i, j} := by
  symm
  apply Finset.eq_univ_of_card
  rw [Finset.card_pair hij, ← Nat.card_eq_fintype_card, hcard]

/-- In a spanning two-forest of a connected graph, the two component momenta are opposite
when the total external momentum vanishes. -/
theorem componentMomentum_eq_neg [AddCommGroup M] (a : L → V(G)) (p : L → M)
    (hG : G.Connected) (hF : G.IsSpanningKForest 2 F) (hp : ∑ l, p l = 0)
    {E D : (G.restrict F).ConnectedComponent} (hED : E ≠ D) :
    componentMomentum a p E = -componentMomentum a p D := by
  classical
  have hcard := natCard_components_of_connected hF hG
  have : Finite (G.restrict F).ConnectedComponent := Nat.finite_of_card_ne_zero (by simp [hcard])
  let := Fintype.ofFinite (G.restrict F).ConnectedComponent
  have hsum := sum_componentMomentum (F := F) a p
  rw [univ_eq_pair_of_natCard_eq_two hcard hED, Finset.sum_pair hED, hp] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

variable [AddCommGroup M] [Module ℝ M]

/-- The momentum weight of a spanning two-forest is half the sum of the quadratic evaluations
of its component momenta. For a connected graph with conserved external momenta this gives
the same value as taking the quadratic form of the momentum through either side. -/
noncomputable def twoForestWeight (G : Graph α β) (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M)
    (F : Set β) : ℝ :=
  (∑ᶠ D : (G.restrict F).ConnectedComponent, Q (componentMomentum a p D)) / 2

/-- The momentum weight is half the sum of the quadratic evaluations of the component momenta. -/
theorem twoForestWeight_def (G : Graph α β) (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M)
    (F : Set β) :
    twoForestWeight G Q a p F =
      (∑ᶠ D : (G.restrict F).ConnectedComponent, Q (componentMomentum a p D)) / 2 :=
  (rfl)

/-- The two-forest weight vanishes when all external momenta are zero. -/
@[simp] theorem twoForestWeight_zero_momentum (Q : QuadraticForm ℝ M) (a : L → V(G)) :
    twoForestWeight G Q a 0 F = 0 := by
  simp [twoForestWeight_def]

/-- Either component of a spanning two-forest gives its momentum weight when the total
external momentum vanishes. -/
theorem twoForestWeight_eq_of_sum_eq_zero (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M)
    (hG : G.Connected) (hF : G.IsSpanningKForest 2 F) (hp : ∑ l, p l = 0)
    (D : (G.restrict F).ConnectedComponent) :
    twoForestWeight G Q a p F = Q (componentMomentum a p D) := by
  classical
  have hcard := natCard_components_of_connected hF hG
  have : Finite (G.restrict F).ConnectedComponent := Nat.finite_of_card_ne_zero (by simp [hcard])
  let := Fintype.ofFinite (G.restrict F).ConnectedComponent
  obtain ⟨E, hED, _⟩ := (Nat.card_eq_two_iff' D).mp hcard
  rw [twoForestWeight_def, finsum_eq_sum_of_fintype, univ_eq_pair_of_natCard_eq_two hcard hED,
    Finset.sum_pair hED, componentMomentum_eq_neg a p hG hF hp hED, Q.map_neg, add_self_div_two]

section Finset

open Finset

/-- The momentum weight of a set of edges is half the sum of the bilinear form over the pairs of
external legs that it joins. -/
theorem twoForestWeight_eq_sum_reachable (Q : QuadraticForm ℝ M)
    (a : L → V(G)) (p : L → M) (F : Set β)
    [∀ l l', Decidable ((G.restrict F).Reachable (a l) (a l'))] :
    twoForestWeight G Q a p F = (∑ l, ∑ l', if (G.restrict F).Reachable (a l) (a l') then
      QuadraticMap.associated Q (p l) (p l') else 0) / 2 := by
  classical
  let c (l : L) := (G.restrict F).connectedComponentOf (a l : α) (by simp)
  have hP (D : (G.restrict F).ConnectedComponent) :
      componentMomentum a p D = ∑ l with c l = D, p l :=
    componentMomentum_eq_sum_connectedComponentOf a p D
  rw [twoForestWeight_def, finsum_eq_sum_of_support_subset (s := univ.image c)]
  · congr 1
    rw [← sum_fiberwise_of_maps_to (g := c) (t := univ.image c)
      fun l _ => mem_image_of_mem c (mem_univ l)]
    refine sum_congr rfl fun D _ => ?_
    rw [← QuadraticMap.associated_eq_self_apply ℝ Q, hP]
    simp only [map_sum, LinearMap.sum_apply]
    rw [sum_comm]
    refine sum_congr rfl fun l hl => ?_
    rw [sum_filter]
    refine sum_congr rfl fun l' _ => ?_
    refine if_congr ?_ rfl rfl
    rw [← (mem_filter.mp hl).2, eq_comm, connectedComponentOf_eq_connectedComponentOf_iff]
  · intro D hD
    by_contra hn
    refine hD ?_
    have h0 : ∑ l with c l = D, p l = 0 := by
      rw [filter_false_of_mem fun l _ hl => hn (by simp [← hl]), sum_empty]
    simp only [hP, h0, map_zero]

/-- For external momenta that sum to zero, the momentum weight of a set of edges is minus half the
sum of the bilinear form over the pairs of external legs that it separates. -/
theorem twoForestWeight_eq_neg_sum_not_reachable
    (Q : QuadraticForm ℝ M) (a : L → V(G)) {p : L → M} (hp : ∑ l, p l = 0) (F : Set β)
    [∀ l l', Decidable ((G.restrict F).Reachable (a l) (a l'))] :
    twoForestWeight G Q a p F = -(∑ l, ∑ l', if (G.restrict F).Reachable (a l) (a l') then 0 else
      QuadraticMap.associated Q (p l) (p l')) / 2 := by
  have htotal : ∑ l, ∑ l', QuadraticMap.associated (R := ℝ) Q (p l) (p l') = 0 := by
    simp only [← map_sum, hp, map_zero, sum_const_zero]
  rw [twoForestWeight_eq_sum_reachable]
  refine congrArg (· / 2) (eq_neg_of_add_eq_zero_left (Eq.trans ?_ htotal))
  simp only [← sum_add_distrib]
  exact sum_congr rfl fun l _ => sum_congr rfl fun l' _ => by split_ifs <;> simp

end Finset

/-- The momentum part of the second Symanzik polynomial, summed over spanning two-forests.
The edge variables use the ambient edge label type, as in `symanzikU`. -/
noncomputable def symanzikF₀ (G : Graph α β) (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M) :
    MvPolynomial β ℝ :=
  ∑ᶠ F ∈ {F | G.IsSpanningKForest 2 F},
    C (twoForestWeight G Q a p F) * ∏ᶠ e ∈ E(G) \ F, X e

/-- The momentum polynomial is the weighted sum of omitted-edge monomials over spanning
two-forests. -/
theorem symanzikF₀_def (G : Graph α β) (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M) :
    symanzikF₀ G Q a p = ∑ᶠ F ∈ {F | G.IsSpanningKForest 2 F},
      C (twoForestWeight G Q a p F) * ∏ᶠ e ∈ E(G) \ F, X e :=
  (rfl)

/-- The spanning two-forest expansion as a finite sum of monomials. -/
theorem symanzikF₀_eq_sum_prod (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M)
    [Finite E(G)] :
    symanzikF₀ G Q a p = ∑ F ∈ (finite_setOf_isSpanningKForest (G := G) (k := 2)).toFinset,
      C (twoForestWeight G Q a p F) * ∏ e ∈ (E(G) \ F).toFinite.toFinset, X e := by
  rw [symanzikF₀_def, finsum_mem_eq_finite_toFinset_sum _ finite_setOf_isSpanningKForest]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [finprod_mem_eq_finite_toFinset_prod _ (E(G) \ F).toFinite]

/-- The second Symanzik polynomial, including the mass term
`U · ∑ₑ mₑ² Xₑ`. -/
noncomputable def symanzikF (G : Graph α β) (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M)
    (m : β → ℝ) : MvPolynomial β ℝ :=
  symanzikF₀ G Q a p + symanzikU ℝ G * ∑ᶠ e ∈ E(G), C (m e ^ 2) * X e

/-- The second Symanzik polynomial is the sum of its momentum and mass terms. -/
theorem symanzikF_def (G : Graph α β) (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M)
    (m : β → ℝ) :
    symanzikF G Q a p m = symanzikF₀ G Q a p + symanzikU ℝ G * ∑ᶠ e ∈ E(G), C (m e ^ 2) * X e :=
  (rfl)

/-- The second Symanzik polynomial depends only on the masses assigned to graph edges. -/
theorem symanzikF_congr_mass (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M)
    {m m' : β → ℝ} (hm : Set.EqOn m m' E(G)) :
    symanzikF G Q a p m = symanzikF G Q a p m' := by
  rw [symanzikF_def, symanzikF_def]
  congr 2
  exact finsum_mem_congr rfl fun e he => by rw [hm he]

/-- At zero masses the second Symanzik polynomial is its momentum part. -/
@[simp] theorem symanzikF_zero_mass (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M) :
    symanzikF G Q a p 0 = symanzikF₀ G Q a p := by
  simp [symanzikF_def]

/-- At zero external momenta the momentum part of the second Symanzik polynomial vanishes. -/
@[simp] theorem symanzikF₀_zero_momentum (Q : QuadraticForm ℝ M) (a : L → V(G)) :
    symanzikF₀ G Q a 0 = 0 := by
  simp [symanzikF₀_def]

/-- A nonnegative quadratic form gives nonnegative component weights. -/
theorem twoForestWeight_nonneg (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M)
    (hQ : ∀ x, 0 ≤ Q x) : 0 ≤ twoForestWeight G Q a p F := by
  rw [twoForestWeight_def]
  exact div_nonneg (finsum_nonneg fun _ => hQ _) (by norm_num)

/-- The momentum polynomial depends only on the Gram entries of the external momenta.
The polar bilinear forms give twice the Gram entries of the corresponding quadratic forms. -/
theorem symanzikF₀_eq_of_polarBilin_eq {N : Type*} [AddCommGroup N] [Module ℝ N]
    (Q : QuadraticForm ℝ M) (Q' : QuadraticForm ℝ N) (a : L → V(G))
    (p : L → M) (p' : L → N)
    (h : ∀ i j, Q.polarBilin (p i) (p j) = Q'.polarBilin (p' i) (p' j)) :
    symanzikF₀ G Q a p = symanzikF₀ G Q' a p' := by
  rw [symanzikF₀_def, symanzikF₀_def]
  refine finsum_mem_congr rfl fun F _ => ?_
  suffices hWeight : twoForestWeight G Q a p F = twoForestWeight G Q' a p' F by rw [hWeight]
  simp only [twoForestWeight_def]
  apply congrArg (· / 2)
  refine finsum_congr fun D => ?_
  have hGram : Q.polarBilin (componentMomentum a p D) (componentMomentum a p D) =
      Q'.polarBilin (componentMomentum a p' D) (componentMomentum a p' D) := by
    simp only [componentMomentum_def, LinearMap.map_sum₂]
    simp only [map_sum, h]
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, two_nsmul] at hGram
  linarith

/-- The value of the second Symanzik polynomial, with the mass term summed over the edges. -/
theorem eval_symanzikF [Fintype E(G)] (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M)
    (m x : β → ℝ) : eval x (symanzikF G Q a p m) =
      eval x (symanzikF₀ G Q a p) + eval x (symanzikU ℝ G) * ∑ e : E(G), m e ^ 2 * x e := by
  rw [symanzikF_def, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  simp

variable [Finite E(G)]

/-- The momentum part of the second Symanzik polynomial involves only the variables of the edges of
the graph. -/
theorem vars_symanzikF₀_subset_edgeSet (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M) :
    ↑(vars (symanzikF₀ G Q a p)) ⊆ E(G) := by
  rw [← mem_supported, symanzikF₀_eq_sum_prod]
  refine sum_mem fun F _ => mul_mem (Subalgebra.algebraMap_mem _ _) (prod_mem fun e he => ?_)
  exact X_mem_supported.mpr ((Set.Finite.mem_toFinset _).mp he).1

/-- The second Symanzik polynomial involves only the variables of the edges of the graph. -/
theorem vars_symanzikF_subset_edgeSet (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M)
    (m : β → ℝ) : ↑(vars (symanzikF G Q a p m)) ⊆ E(G) := by
  rw [← mem_supported, symanzikF_def, finsum_mem_eq_finite_toFinset_sum _ (toFinite E(G))]
  refine add_mem (mem_supported.mpr (vars_symanzikF₀_subset_edgeSet Q a p))
    (mul_mem (mem_supported.mpr vars_symanzikU_subset_edgeSet) (sum_mem fun e he => ?_))
  exact mul_mem (Subalgebra.algebraMap_mem _ _)
    (X_mem_supported.mpr ((Set.Finite.mem_toFinset _).mp he))

/-- Evaluation of the second Symanzik polynomial depends only on the graph's edge weights. -/
theorem eval_symanzikF_congr (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M)
    (m : β → ℝ) {x x' : β → ℝ} (hx : Set.EqOn x x' E(G)) :
    eval x (symanzikF G Q a p m) = eval x' (symanzikF G Q a p m) :=
  show eval₂Hom (RingHom.id ℝ) x _ = eval₂Hom (RingHom.id ℝ) x' _ from
    MvPolynomial.eval₂Hom_congr' rfl (fun _ hi _ =>
      hx (vars_symanzikF_subset_edgeSet Q a p m hi)) rfl

/-- Evaluation of any partial derivative of the second Symanzik polynomial depends only
on the graph's edge weights. -/
theorem eval_pderiv_symanzikF_congr (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M)
    (m : β → ℝ) (e : β) {x x' : β → ℝ} (hx : Set.EqOn x x' E(G)) :
    eval x (pderiv e (symanzikF G Q a p m)) = eval x' (pderiv e (symanzikF G Q a p m)) :=
  show eval₂Hom (RingHom.id ℝ) x _ = eval₂Hom (RingHom.id ℝ) x' _ from
    MvPolynomial.eval₂Hom_congr' rfl (fun _ hi _ =>
      hx (vars_symanzikF_subset_edgeSet Q a p m (vars_pderiv_subset _ _ hi))) rfl

/-- The momentum part of the second Symanzik polynomial is homogeneous of degree one
more than the size of the complement of any spanning forest. -/
theorem symanzikF₀_isHomogeneous_of_isSpanningForest {T : Set β} (hT : G.IsSpanningForest T)
    (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M) :
    (symanzikF₀ G Q a p).IsHomogeneous ((E(G) \ T).ncard + 1) := by
  rw [symanzikF₀_eq_sum_prod]
  refine IsHomogeneous.sum _ _ _ fun F hF => ?_
  have hforest : G.IsSpanningKForest 2 F := by simpa using hF
  have hcard : (E(G) \ F).ncard = (E(G) \ T).ncard + 1 :=
    ncard_sdiff_eq_add_of_isSpanningKForest hforest hT (Set.toFinite _)
  exact hcard ▸ (isHomogeneous_prod_X_sdiff F).C_mul _

/-- The second Symanzik polynomial is homogeneous of degree one more than the size of the
complement of any spanning forest. -/
theorem symanzikF_isHomogeneous_of_isSpanningForest {T : Set β} (hT : G.IsSpanningForest T)
    (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M) (m : β → ℝ) :
    (symanzikF G Q a p m).IsHomogeneous ((E(G) \ T).ncard + 1) := by
  rw [symanzikF_def, finsum_mem_eq_finite_toFinset_sum _ (toFinite E(G))]
  exact (symanzikF₀_isHomogeneous_of_isSpanningForest hT Q a p).add
    ((symanzikU_isHomogeneous_of_isSpanningForest hT).mul
      (IsHomogeneous.sum _ _ _ fun e _ => isHomogeneous_C_mul_X _ _))

/-- The momentum part of the second Symanzik polynomial is homogeneous of degree one
more than the cycle rank. -/
theorem symanzikF₀_isHomogeneous [Finite V(G)] (Q : QuadraticForm ℝ M) (a : L → V(G))
    (p : L → M) : (symanzikF₀ G Q a p).IsHomogeneous (G.loopNumber + 1) := by
  obtain ⟨T, hT⟩ := G.exists_isSpanningForest
  simpa only [hT.ncard_sdiff_eq_loopNumber] using
    symanzikF₀_isHomogeneous_of_isSpanningForest hT Q a p

/-- The second Symanzik polynomial is homogeneous of degree one more than the cycle rank. -/
theorem symanzikF_isHomogeneous [Finite V(G)] (Q : QuadraticForm ℝ M) (a : L → V(G))
    (p : L → M) (m : β → ℝ) :
    (symanzikF G Q a p m).IsHomogeneous (G.loopNumber + 1) := by
  obtain ⟨T, hT⟩ := G.exists_isSpanningForest
  simpa only [hT.ncard_sdiff_eq_loopNumber] using
    symanzikF_isHomogeneous_of_isSpanningForest hT Q a p m

/-- A nonnegative quadratic form gives nonnegative coefficients in the momentum polynomial. -/
theorem coeff_symanzikF₀_nonneg (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M)
    (hQ : ∀ x, 0 ≤ Q x) (n : β →₀ ℕ) :
    0 ≤ (symanzikF₀ G Q a p).coeff n := by
  classical
  rw [symanzikF₀_eq_sum_prod, coeff_sum]
  refine Finset.sum_nonneg fun F _ => ?_
  rw [coeff_C_mul]
  refine mul_nonneg (twoForestWeight_nonneg Q a p hQ) ?_
  rw [← finprod_mem_eq_finite_toFinset_prod _ (E(G) \ F).toFinite,
    EpsilonEridani.MvPolynomial.coeff_finprod_X (E(G) \ F) (E(G) \ F).toFinite n]
  split_ifs <;> norm_num

/-- The momentum polynomial is nonnegative on the nonnegative orthant when the quadratic
form is nonnegative. -/
theorem eval_symanzikF₀_nonneg (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M)
    (hQ : ∀ x, 0 ≤ Q x) {x : β → ℝ}
    (hx : ∀ e ∈ E(G), 0 ≤ x e) : 0 ≤ eval x (symanzikF₀ G Q a p) := by
  rw [symanzikF₀_eq_sum_prod, map_sum]
  refine Finset.sum_nonneg fun F _ => ?_
  rw [map_mul, eval_C]
  exact mul_nonneg (twoForestWeight_nonneg Q a p hQ) (eval_prod_X_sdiff_nonneg F hx)

/-- For a nonnegative quadratic form, the second Symanzik polynomial is strictly positive
on the positive orthant if at least one internal edge has nonzero mass. -/
theorem eval_symanzikF_pos (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M) (m : β → ℝ)
    (hQ : ∀ x, 0 ≤ Q x) {x : β → ℝ}
    (hx : ∀ e ∈ E(G), 0 < x e) (hm : ∃ e ∈ E(G), m e ≠ 0) : 0 < eval x (symanzikF G Q a p m) := by
  rw [symanzikF_def, finsum_mem_eq_finite_toFinset_sum _ (toFinite E(G)), map_add, map_mul, map_sum]
  refine add_pos_of_nonneg_of_pos (eval_symanzikF₀_nonneg Q a p hQ fun e he => (hx e he).le)
    (mul_pos (eval_symanzikU_pos hx) ?_)
  obtain ⟨e, he, hme⟩ := hm
  refine Finset.sum_pos' (fun f hf => ?_) ⟨e, by simpa using he, ?_⟩
  · rw [map_mul, eval_C, eval_X]
    exact mul_nonneg (sq_nonneg _) (hx f (by simpa using hf)).le
  · rw [map_mul, eval_C, eval_X]
    exact mul_pos (sq_pos_of_ne_zero hme) (hx e he)

/-- For a nonnegative quadratic form, the momentum part of the second Symanzik polynomial is
positive on the open positive orthant unless it is the zero polynomial. -/
theorem eval_symanzikF₀_pos_iff (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M)
    (hQ : ∀ x, 0 ≤ Q x) {x : β → ℝ} (hx : ∀ e ∈ E(G), 0 < x e) :
    0 < eval x (symanzikF₀ G Q a p) ↔ symanzikF₀ G Q a p ≠ 0 :=
  eval_pos_iff_of_coeff_nonneg (coeff_symanzikF₀_nonneg Q a p hQ)
    fun e he => hx e (vars_symanzikF₀_subset_edgeSet Q a p he)

/-- For a nonnegative quadratic form, the second Symanzik polynomial is positive on the open
positive orthant unless it is the zero polynomial. -/
theorem eval_symanzikF_pos_iff (Q : QuadraticForm ℝ M) (a : L → V(G)) (p : L → M) (m : β → ℝ)
    (hQ : ∀ x, 0 ≤ Q x) {x : β → ℝ} (hx : ∀ e ∈ E(G), 0 < x e) :
    0 < eval x (symanzikF G Q a p m) ↔ symanzikF G Q a p m ≠ 0 := by
  refine ⟨fun h h₀ => by simp [h₀] at h, fun h => ?_⟩
  by_cases hm : ∃ e ∈ E(G), m e ≠ 0
  · exact eval_symanzikF_pos Q a p m hQ hx hm
  · push Not at hm
    have hF : symanzikF G Q a p m = symanzikF₀ G Q a p := by
      rw [symanzikF_def, finsum_mem_congr rfl fun e he => by rw [hm e he]]
      simp
    rw [hF] at h ⊢
    exact (eval_symanzikF₀_pos_iff Q a p hQ hx).mpr h

end EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals
