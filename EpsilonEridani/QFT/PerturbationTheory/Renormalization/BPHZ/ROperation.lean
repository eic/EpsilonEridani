/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.Forests.Basic
public import Mathlib.Algebra.BigOperators.Finprod
import EpsilonEridani.Mathematics.Graph.Subgraph
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Data.Fintype.BigOperators

/-!
# The R-operation and Zimmermann's forest formula

Fix a superficial degree of divergence `ω`, so that `IsRenormalizationPart ω Γ γ` says which
subgraphs of a graph `Γ` are renormalisation parts, a commutative ring `A` of values, and for each
graph `γ` a *subtraction operator* `T γ : A →+ A`, written `T_γ` below. A scheme with the same
operator for every graph, such as minimal subtraction, is a constant family `fun _ => T₀`. The
unrenormalised values are a function `U` with `U Γ F` the value of the graph `Γ.contract F` obtained
from `Γ` by contracting the lines `F`; in particular `U Γ ∅` is the value of `Γ` itself. Bogoliubov
and Parasiuk define, by recursion over subgraphs,

* the *prepared value* `R‾(Γ) = Σ_M U(Γ/M) · Π_{γ ∈ M} C(γ)` (`preparedValue`), the sum over the
  sets `M` of pairwise disjoint proper renormalisation parts of `Γ`, the term `M = ∅` being
  `U(Γ)`;
* the *counterterm* `C(Γ) = -T_Γ(R‾(Γ))` (`counterterm`) if `Γ` is a renormalisation part of
  itself (`IsRenormalizationPart ω Γ Γ`), and `C(Γ) = 0` otherwise: a graph without an overall
  divergence has no overall subtraction;
* the *renormalised value* `R(Γ) = R‾(Γ) + C(Γ)` (`renormalizedValue`).

Zimmermann's forest formula solves this recursion. For a forest `F` of `Γ`, the term
`Π_{γ ∈ F} (-T_γ) U(Γ)` (`forestTerm`) applies the subtractions from the innermost element of the
forest outwards: the cograph of `Γ` by the maximal elements of `F` below `Γ` is multiplied by
`-T_γ` of the terms of these maximal elements `γ`, each computed from the elements of `F` strictly
inside it, and `-T_Γ` is applied as well if `Γ ∈ F`. The forest formula states that, for every
finite graph `Γ`, `R‾(Γ)` is the sum of these terms over the normal forests of `Γ`. The proof is the
bijection `normalForestEquivSigma` between normal forests and sets of disjoint parts carrying a
normal forest each.

The operator of the overall subtraction, equal to `T_Γ` if `Γ` is a renormalisation part of itself
and to `0` otherwise, is written `S_Γ` below (`overallSubtraction`), so that `C(Γ) = -S_Γ(R‾(Γ))`
and `R(Γ) = (1 - S_Γ) R‾(Γ)` for every `Γ`. For every finite `Γ`, `C(Γ)` is therefore the sum over
the normal forests `F` of `-S_Γ` of the term of `F`. If `Γ` is a renormalisation part of itself, the
overall subtraction amounts to adding `Γ` to the forest; if it is not, no forest contains `Γ`. In
both cases `C(Γ)` is the sum of the terms over the full forests of `Γ`, and `R(Γ)` the sum over all
of its forests.

This is the R-operation on values, in which subtracting a part `γ` of `Γ` produces the product
`C(γ) · U(Γ/γ)` in `A`. It applies when inserting the counterterm of each part into the cograph acts
on the chosen value `U(Γ/γ)` as multiplication by the element `C(γ)` of `A`. An example is
dimensionally regularised values, with the pole-part projection as every `T_γ`, of a scalar theory
whose divergent parts are logarithmically divergent, each with a constant counterterm multiplying
the one vertex to which the part is contracted in `Γ/γ`. Two kinds of insertion are outside this
model:

* a counterterm that depends on the external momenta of `γ`, as is possible when `ω γ > 0`, is
  inserted under the integral of `Γ/γ` and does not factor out;
* a counterterm with several external structures, such as Lorentz, spinor or colour tensors, is
  contracted with the cograph structure by structure, even if its coefficients are independent of
  all momenta.

Both need a sum over the external structures of `γ` (its counterterm vertices), which is not treated
here.

The forest formula is a combinatorial identity: no property of the `T_γ` beyond additivity is used,
and no property of `U`, so the formulas for `R‾`, `C` and `R` hold for every finite graph, every
subtraction operator and every choice of unrenormalised values. The momentum-space form, in which
the Taylor operator of `γ` acts on the integrand of `Γ`, is not of this product form and is not
treated here.

## Main definitions

* `overallSubtraction ω T Γ`: the operator `S_Γ`, which is `T_Γ` on renormalisation parts and `0`
  on other graphs.
* `preparedValue ω U T Γ`, `counterterm ω U T Γ`, `renormalizedValue ω U T Γ`: the R-operation.
* `forestTerm U T Γ F`: the term `Π_{γ ∈ F} (-T_γ) U(Γ)` of the forest formula.

## Main statements

* `preparedValue_eq`, `preparedValue_eq_add_finsum_nonempty`: the recursion defining `R‾`, valid
  for finite graphs, without and with the term `U(Γ)` of `M = ∅` split off.
* `eq_preparedValue_of_forall_le`: on the subgraphs of a finite graph, the recursion determines
  `R‾`.
* `preparedValue_eq_finsum_forestTerm`: the forest formula for `R‾(Γ)`, for every finite `Γ`.
* `counterterm_eq_finsum_neg_map_forestTerm`, `renormalizedValue_eq_finsum_forestTerm_sub_map`: for
  every finite `Γ`, `C(Γ)` and `R(Γ)` are the sums over the normal forests of `-S_Γ` and of
  `1 - S_Γ` of their terms.
* `counterterm_eq_finsum_forestTerm`, `renormalizedValue_eq_finsum_forestTerm`: the forest formula
  for `C(Γ)`, over full forests, and for `R(Γ)`, over all forests, for every finite `Γ`.
* `preparedValue_of_forall_not_lt`, `renormalizedValue_of_forall_not_lt`: for a graph without
  proper renormalisation parts, `R‾(Γ) = U(Γ)` and `R(Γ) = (1 - S_Γ) U(Γ)`.

## References

* N. N. Bogoliubov and O. S. Parasiuk, *Über die Multiplikation der Kausalfunktionen in der
  Quantentheorie der Felder*, Acta Math. **97** (1957) 227–266.
* W. Zimmermann, *Convergence of Bogoliubov's method of renormalization in momentum space*,
  Commun. Math. Phys. **15** (1969) 208–234, §2–3.
* J. C. Collins, *Renormalization*, Cambridge University Press (1984), ch. 5.
-/

public section

open Set
open scoped Graph

namespace EpsilonEridani.QFT.PerturbationTheory.Renormalization

variable {α β A : Type*} [CommRing A] {ω : Graph α β → ℝ} {U : Graph α β → Set β → A}
  {T : Graph α β → A →+ A} {Γ : Graph α β} {F : Set (Graph α β)}

/-! ### The R-operation -/

open scoped Classical in
/-- Bogoliubov's prepared value `R‾(Γ) = Σ_M U(Γ/M) · Π_{γ ∈ M} (-T_γ(R‾(γ)))`, the sum over the
sets `M` of pairwise disjoint proper renormalisation parts of `Γ`, where `U Γ F` is the value of
`Γ` with the lines `F` contracted. It is the value of `Γ` with all its subdivergences subtracted,
but not its overall divergence. The recursion is over proper subgraphs of finite graphs; see
`preparedValue_eq`. -/
noncomputable def preparedValue (ω : Graph α β → ℝ) (U : Graph α β → Set β → A)
    (T : Graph α β → A →+ A) (Γ : Graph α β) : A :=
  ∑ᶠ M : {M // IsNormalForest ω Γ M ∧ M.PairwiseDisjoint id},
    U Γ (⋃ γ ∈ M.val, E(γ)) * ∏ᶠ γ : M.val,
      -T γ (if _h : (γ : Graph α β) < Γ ∧ V(Γ).Finite ∧ E(Γ).Finite then
        preparedValue ω U T γ else 0)
termination_by V(Γ).ncard + E(Γ).ncard
decreasing_by
  have := _h.2.1.to_subtype
  have := _h.2.2.to_subtype
  exact Graph.ncard_vertexSet_add_ncard_edgeSet_lt_of_lt _h.1

open scoped Classical in
/-- The operator `S_Γ` of the overall subtraction of `Γ`: the subtraction operator `T_Γ` if `Γ` is a
renormalisation part of itself, and `0` otherwise, since a graph without an overall divergence has
no overall subtraction. -/
noncomputable def overallSubtraction (ω : Graph α β → ℝ) (T : Graph α β → A →+ A)
    (Γ : Graph α β) : A →+ A :=
  if IsRenormalizationPart ω Γ Γ then T Γ else 0

/-- The overall subtraction of a renormalisation part, of itself or of a larger graph `G`, is its
subtraction operator. -/
theorem overallSubtraction_of_isRenormalizationPart {G : Graph α β}
    (h : IsRenormalizationPart ω G Γ) : overallSubtraction ω T Γ = T Γ :=
  ite_eq_left (isRenormalizationPart_iff.mpr ⟨le_rfl, (isRenormalizationPart_iff.mp h).2⟩)

/-- A graph which is not a renormalisation part of itself has no overall subtraction. -/
@[simp]
theorem overallSubtraction_of_not_isRenormalizationPart (h : ¬ IsRenormalizationPart ω Γ Γ) :
    overallSubtraction ω T Γ = 0 :=
  ite_eq_right h

/-- The counterterm `C(Γ) = -S_Γ(R‾(Γ))` of the R-operation. It is `-T_Γ(R‾(Γ))` if `Γ` is a
renormalisation part of itself, and `0` otherwise. -/
noncomputable def counterterm (ω : Graph α β → ℝ) (U : Graph α β → Set β → A)
    (T : Graph α β → A →+ A) (Γ : Graph α β) : A :=
  -overallSubtraction ω T Γ (preparedValue ω U T Γ)

/-- The renormalised value `R(Γ) = R‾(Γ) + C(Γ)` of the R-operation. It is `(1 - T_Γ) R‾(Γ)` if `Γ`
is a renormalisation part of itself, and `R‾(Γ)` otherwise. -/
noncomputable def renormalizedValue (ω : Graph α β → ℝ) (U : Graph α β → Set β → A)
    (T : Graph α β → A →+ A) (Γ : Graph α β) : A :=
  preparedValue ω U T Γ + counterterm ω U T Γ

theorem counterterm_def (Γ : Graph α β) :
    counterterm ω U T Γ = -overallSubtraction ω T Γ (preparedValue ω U T Γ) := (rfl)

theorem renormalizedValue_def (Γ : Graph α β) :
    renormalizedValue ω U T Γ = preparedValue ω U T Γ + counterterm ω U T Γ := (rfl)

/-- The counterterm of a renormalisation part, of itself or of a larger graph `G`, is
`C(Γ) = -T_Γ(R‾(Γ))`. -/
theorem counterterm_of_isRenormalizationPart {G : Graph α β} (h : IsRenormalizationPart ω G Γ) :
    counterterm ω U T Γ = -T Γ (preparedValue ω U T Γ) := by
  rw [counterterm_def, overallSubtraction_of_isRenormalizationPart h]

/-- A graph which is not a renormalisation part of itself has no counterterm. -/
@[simp]
theorem counterterm_of_not_isRenormalizationPart (h : ¬ IsRenormalizationPart ω Γ Γ) :
    counterterm ω U T Γ = 0 := by
  rw [counterterm_def, overallSubtraction_of_not_isRenormalizationPart h, AddMonoidHom.zero_apply,
    neg_zero]

/-- The renormalised value is `(1 - S_Γ)` applied to the prepared value. -/
theorem renormalizedValue_eq_sub (Γ : Graph α β) :
    renormalizedValue ω U T Γ =
      preparedValue ω U T Γ - overallSubtraction ω T Γ (preparedValue ω U T Γ) := by
  rw [renormalizedValue_def, counterterm_def, sub_eq_add_neg]

/-- The renormalised value of a renormalisation part, of itself or of a larger graph `G`, is
`R(Γ) = (1 - T_Γ) R‾(Γ)`. -/
theorem renormalizedValue_of_isRenormalizationPart {G : Graph α β}
    (h : IsRenormalizationPart ω G Γ) :
    renormalizedValue ω U T Γ = preparedValue ω U T Γ - T Γ (preparedValue ω U T Γ) := by
  rw [renormalizedValue_eq_sub, overallSubtraction_of_isRenormalizationPart h]

/-- The renormalised value of a graph which is not a renormalisation part of itself is its prepared
value. -/
@[simp]
theorem renormalizedValue_of_not_isRenormalizationPart (h : ¬ IsRenormalizationPart ω Γ Γ) :
    renormalizedValue ω U T Γ = preparedValue ω U T Γ := by
  rw [renormalizedValue_def, counterterm_of_not_isRenormalizationPart h, add_zero]

/-- **Bogoliubov's recursion.** For a finite graph `Γ`,
`R‾(Γ) = Σ_M U(Γ/M) · Π_{γ ∈ M} C(γ)`, the sum over the sets `M` of pairwise disjoint proper
renormalisation parts of `Γ` (`isNormalForest_and_pairwiseDisjoint_iff`). -/
theorem preparedValue_eq (Γ : Graph α β) [Finite V(Γ)] [Finite E(Γ)] :
    preparedValue ω U T Γ = ∑ᶠ M : {M // IsNormalForest ω Γ M ∧ M.PairwiseDisjoint id},
      U Γ (⋃ γ ∈ M.val, E(γ)) * ∏ᶠ γ : M.val, counterterm ω U T γ := by
  rw [preparedValue]
  refine finsum_congr fun M => congrArg _ (finprod_congr fun γ => ?_)
  rw [counterterm_of_isRenormalizationPart
    (M.property.1.isZimmermannForest.isRenormalizationPart γ.property)]
  simp [M.property.1.lt γ.property, toFinite]

/-- Bogoliubov's recursion with the unrenormalised value split off: for a finite graph `Γ`,
`R‾(Γ) = U(Γ) + Σ_{M ≠ ∅} U(Γ/M) · Π_{γ ∈ M} C(γ)`, the sum over the nonempty sets `M` of pairwise
disjoint proper renormalisation parts of `Γ`. -/
theorem preparedValue_eq_add_finsum_nonempty (Γ : Graph α β) [Finite V(Γ)] [Finite E(Γ)] :
    preparedValue ω U T Γ = U Γ ∅ +
      ∑ᶠ M : {M // (IsNormalForest ω Γ M ∧ M.PairwiseDisjoint id) ∧ M.Nonempty},
        U Γ (⋃ γ ∈ M.val, E(γ)) * ∏ᶠ γ : M.val, counterterm ω U T γ := by
  let S : Set (Set (Graph α β)) := {M | IsNormalForest ω Γ M ∧ M.PairwiseDisjoint id}
  let f (M : Set (Graph α β)) : A := U Γ (⋃ γ ∈ M, E(γ)) * ∏ᶠ γ : M, counterterm ω U T γ
  have hS : insert ∅ {M ∈ S | M.Nonempty} = S := by
    ext M
    rcases M.eq_empty_or_nonempty with rfl | hM
    · simp [S]
    · simp [hM, hM.ne_empty]
  have hfin : S.Finite := finite_setOf_isNormalForest.subset fun _ hM => hM.1
  have hempty : ∅ ∉ {M ∈ S | M.Nonempty} := fun h => not_nonempty_empty h.2
  have h := finsum_mem_insert f hempty (hfin.subset (sep_subset S Set.Nonempty))
  have hf : f ∅ = U Γ ∅ := by simp [f, finprod_of_isEmpty]
  rw [hS, hf, ← finsum_set_coe_eq_finsum_mem, ← finsum_set_coe_eq_finsum_mem] at h
  dsimp only [S, f, coe_eq_subtype, mem_ofPred_eq] at h
  rw [preparedValue_eq]
  exact h

/-- **Uniqueness of the prepared value.** On the subgraphs of a finite graph `Γ`, Bogoliubov's
recursion determines `R‾`: a function `P` satisfying
`P(γ) = Σ_M U(γ/M) · Π_{δ ∈ M} (-T_δ(P(δ)))` for every `γ ≤ Γ` agrees with `R‾` at `Γ`. -/
theorem eq_preparedValue_of_forall_le {P : Graph α β → A} (Γ : Graph α β) [Finite V(Γ)]
    [Finite E(Γ)]
    (hP : ∀ γ ≤ Γ, P γ = ∑ᶠ M : {M // IsNormalForest ω γ M ∧ M.PairwiseDisjoint id},
      U γ (⋃ δ ∈ M.val, E(δ)) * ∏ᶠ δ : M.val, -T δ (P δ)) :
    P Γ = preparedValue ω U T Γ := by
  rw [hP Γ le_rfl, preparedValue_eq]
  refine finsum_congr fun M => congrArg _ (finprod_congr fun γ => ?_)
  have hγ : (γ : Graph α β) < Γ := M.property.1.lt γ.property
  have : Finite V(γ.val) := Graph.finite_vertexSet_of_le hγ.le
  have : Finite E(γ.val) := Graph.finite_edgeSet_of_le hγ.le
  rw [counterterm_of_isRenormalizationPart
      (M.property.1.isZimmermannForest.isRenormalizationPart γ.property),
    eq_preparedValue_of_forall_le γ.val fun δ hδ => hP δ (hδ.trans hγ.le)]
termination_by V(Γ).ncard + E(Γ).ncard
decreasing_by exact Graph.ncard_vertexSet_add_ncard_edgeSet_lt_of_lt hγ

/-! ### The terms of the forest formula -/

open scoped Classical in
/-- The term `Π_{γ ∈ F} (-T_γ) U(Γ)` of the forest formula, for a forest `F` of `Γ`. Let `M` be
the set of maximal elements of `F` strictly inside `Γ`. The term is
`U(Γ/M) · Π_{γ ∈ M} (-T_γ)(Π_{δ ∈ F, δ < γ} (-T_δ) U(γ))`, to which `-T_Γ` is applied as well
when `Γ ∈ F`. The recursion is over proper subgraphs of finite graphs; see
`forestTerm_of_forall_lt` and `forestTerm_of_mem`. -/
noncomputable def forestTerm (U : Graph α β → Set β → A) (T : Graph α β → A →+ A) (Γ : Graph α β)
    (F : Set (Graph α β)) : A :=
  (if Γ ∈ F then -T Γ else AddMonoidHom.id A)
    (U Γ (⋃ γ ∈ {γ | Maximal (· ∈ {δ ∈ F | δ < Γ}) γ}, E(γ)) *
      ∏ᶠ γ : {γ | Maximal (· ∈ {δ ∈ F | δ < Γ}) γ},
        -T γ (if _h : (γ : Graph α β) < Γ ∧ V(Γ).Finite ∧ E(Γ).Finite then
          forestTerm U T γ {δ ∈ F | δ < γ} else 0))
termination_by V(Γ).ncard + E(Γ).ncard
decreasing_by
  have := _h.2.1.to_subtype
  have := _h.2.2.to_subtype
  exact Graph.ncard_vertexSet_add_ncard_edgeSet_lt_of_lt _h.1

/-- The term of a set `F` of proper subgraphs of a finite graph `Γ`, such as a normal forest: the
cograph of `Γ` by the maximal elements of `F`, times `-T_γ` of the terms of these maximal elements
`γ`, each with the elements of `F` strictly inside it. -/
theorem forestTerm_of_forall_lt [Finite V(Γ)] [Finite E(Γ)] (hF : ∀ γ ∈ F, γ < Γ) :
    forestTerm U T Γ F = U Γ (⋃ γ ∈ {γ | Maximal (· ∈ F) γ}, E(γ)) *
      ∏ᶠ γ : {γ | Maximal (· ∈ F) γ}, -T γ (forestTerm U T γ {δ ∈ F | δ < γ}) := by
  have hF' : {δ ∈ F | δ < Γ} = F := sep_eq_self_iff_mem_true.mpr hF
  have hΓ : Γ ∉ F := fun h => (hF Γ h).false
  rw [forestTerm, hF']
  simp only [hΓ, ↓reduceIte, AddMonoidHom.id_apply]
  refine congrArg _ (finprod_congr fun γ => ?_)
  simp [hF γ γ.property.prop, toFinite]

/-- Adding `Γ` to a set of subgraphs not containing it, such as a normal forest of `Γ`, applies
`-T_Γ` to its term. -/
@[simp]
theorem forestTerm_insert_self (hΓ : Γ ∉ F) :
    forestTerm U T Γ (insert Γ F) = -T Γ (forestTerm U T Γ F) := by
  -- the two sets have the same elements strictly inside any `γ ≤ Γ`
  have hsub (γ : Graph α β) (hγ : γ ≤ Γ) : {δ ∈ insert Γ F | δ < γ} = {δ ∈ F | δ < γ} := by
    simpa only [inter_def, mem_Iio] using insert_inter_of_notMem (t := Iio γ) hγ.not_gt
  rw [forestTerm, forestTerm, hsub Γ le_rfl]
  simp only [mem_insert, hΓ, ↓reduceIte, AddMonoidHom.neg_apply, AddMonoidHom.id_apply]
  refine congrArg (fun x => -T Γ (_ * x)) (finprod_congr fun γ => ?_)
  simp only [hsub _ γ.property.prop.2.le]

/-- The term of a set `F` of subgraphs containing `Γ`, such as a full forest of `Γ`, is `-T_Γ` of
the term of `F \ {Γ}`. -/
theorem forestTerm_of_mem (hΓ : Γ ∈ F) :
    forestTerm U T Γ F = -T Γ (forestTerm U T Γ (F \ {Γ})) := by
  rw [← forestTerm_insert_self (notMem_sdiff_of_mem (mem_singleton Γ)),
    insert_sdiff_self_of_mem hΓ]

/-- The term of the empty forest is the unrenormalised value. -/
@[simp]
theorem forestTerm_empty : forestTerm U T Γ ∅ = U Γ ∅ := by
  rw [forestTerm]
  simp [finprod_of_isEmpty]

/-! ### The forest formula -/

/-- **Zimmermann's forest formula** for the prepared value: for a finite graph `Γ`, `R‾(Γ)` is
the sum of the terms `Π_{γ ∈ F} (-T_γ) U(Γ)` over the normal forests `F` of `Γ`. -/
theorem preparedValue_eq_finsum_forestTerm (Γ : Graph α β) [Finite V(Γ)] [Finite E(Γ)] :
    preparedValue ω U T Γ = ∑ᶠ F : {F // IsNormalForest ω Γ F}, forestTerm U T Γ F := by
  classical
  -- the counterterms of the proper renormalisation parts, by the forest formula for them
  have ih (γ : Graph α β) (hpart : IsRenormalizationPart ω Γ γ) (hγ : γ < Γ) :
      counterterm ω U T γ = ∑ᶠ F : {F // IsNormalForest ω γ F}, -T γ (forestTerm U T γ F) := by
    have : Finite V(γ) := Graph.finite_vertexSet_of_le hγ.le
    have : Finite E(γ) := Graph.finite_edgeSet_of_le hγ.le
    rw [counterterm_of_isRenormalizationPart hpart, preparedValue_eq_finsum_forestTerm γ,
      map_finsum (T γ) (toFinite _), finsum_neg_distrib]
  -- reindex the forest sum by the maximal elements and the forests inside them
  let g : (Σ M : {M // IsNormalForest ω Γ M ∧ M.PairwiseDisjoint id},
      (γ : M.val) → {F // IsNormalForest ω γ F}) → A := fun p =>
    U Γ (⋃ γ ∈ p.1.val, E(γ)) * ∏ᶠ γ : p.1.val, -T γ (forestTerm U T γ (p.2 γ).val)
  have hg (F : {F // IsNormalForest ω Γ F}) :
      forestTerm U T Γ F = g (normalForestEquivSigma F) := by
    simp only [g, coe_normalForestEquivSigma_apply_snd]
    rw [coe_normalForestEquivSigma_apply_fst, forestTerm_of_forall_lt fun _ => F.property.lt]
  rw [finsum_congr hg, finsum_comp_equiv, preparedValue_eq]
  -- expand the products of sums of forests of the maximal elements
  have : Fintype {M // IsNormalForest ω Γ M ∧ M.PairwiseDisjoint id} := Fintype.ofFinite _
  have (M : {M // IsNormalForest ω Γ M ∧ M.PairwiseDisjoint id}) : Fintype M.val :=
    have := M.property.1.isZimmermannForest.finite.to_subtype
    Fintype.ofFinite _
  have (M : {M // IsNormalForest ω Γ M ∧ M.PairwiseDisjoint id}) (γ : M.val) :
      Fintype {F // IsNormalForest ω γ F} :=
    (finite_setOf_isNormalForest_of_le (M.property.1.lt γ.property).le).fintype
  simp only [g, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [Finset.prod_congr rfl fun (γ : M.val) _ =>
    (ih γ (M.property.1.isZimmermannForest.isRenormalizationPart γ.property)
      (M.property.1.lt γ.property)).trans (finsum_eq_sum_of_fintype _),
    Fintype.prod_sum, Finset.mul_sum]
termination_by V(Γ).ncard + E(Γ).ncard
decreasing_by exact Graph.ncard_vertexSet_add_ncard_edgeSet_lt_of_lt hγ

/-- The counterterm as a sum over normal forests: for a finite graph `Γ`, `C(Γ)` is the sum of
`-S_Γ` of the terms `Π_{γ ∈ F} (-T_γ) U(Γ)` over the normal forests `F` of `Γ`. -/
theorem counterterm_eq_finsum_neg_map_forestTerm (Γ : Graph α β) [Finite V(Γ)] [Finite E(Γ)] :
    counterterm ω U T Γ =
      ∑ᶠ F : {F // IsNormalForest ω Γ F}, -overallSubtraction ω T Γ (forestTerm U T Γ F) := by
  rw [counterterm_def, preparedValue_eq_finsum_forestTerm,
    map_finsum (overallSubtraction ω T Γ) (toFinite _), finsum_neg_distrib]

/-- The renormalised value as a sum over normal forests: for a finite graph `Γ`, `R(Γ)` is the sum
of `1 - S_Γ` of the terms `Π_{γ ∈ F} (-T_γ) U(Γ)` over the normal forests `F` of `Γ`. -/
theorem renormalizedValue_eq_finsum_forestTerm_sub_map (Γ : Graph α β) [Finite V(Γ)]
    [Finite E(Γ)] :
    renormalizedValue ω U T Γ = ∑ᶠ F : {F // IsNormalForest ω Γ F},
      (forestTerm U T Γ F - overallSubtraction ω T Γ (forestTerm U T Γ F)) := by
  rw [renormalizedValue_eq_sub, preparedValue_eq_finsum_forestTerm,
    map_finsum (overallSubtraction ω T Γ) (toFinite _),
    finsum_sub_distrib (toFinite _) (toFinite _)]

/-- **Zimmermann's forest formula** for the counterterm: for a finite graph `Γ`, `C(Γ)` is the sum
of the terms `Π_{γ ∈ F} (-T_γ) U(Γ)` over the full forests `F` of `Γ`. If `Γ` is not a
renormalisation part of itself, it has no full forest and both sides are zero. -/
theorem counterterm_eq_finsum_forestTerm (Γ : Graph α β) [Finite V(Γ)] [Finite E(Γ)] :
    counterterm ω U T Γ = ∑ᶠ F : {F // IsFullForest ω Γ F}, forestTerm U T Γ F := by
  by_cases hΓ : IsRenormalizationPart ω Γ Γ
  · rw [counterterm_eq_finsum_neg_map_forestTerm,
      overallSubtraction_of_isRenormalizationPart hΓ,
      ← finsum_comp_equiv (normalForestEquivFullForest hΓ)]
    refine finsum_congr fun F => ?_
    rw [coe_normalForestEquivFullForest_apply, forestTerm_insert_self F.property.notMem]
  · -- `Γ` has no full forest
    have : IsEmpty {F // IsFullForest ω Γ F} :=
      ⟨fun F => hΓ (F.property.isZimmermannForest.isRenormalizationPart F.property.mem)⟩
    rw [counterterm_of_not_isRenormalizationPart hΓ, finsum_of_isEmpty]

/-- **Zimmermann's forest formula** for the renormalised value: for a finite graph `Γ`, `R(Γ)` is
the sum of the terms `Π_{γ ∈ F} (-T_γ) U(Γ)` over all forests `F` of `Γ`. -/
theorem renormalizedValue_eq_finsum_forestTerm (Γ : Graph α β) [Finite V(Γ)] [Finite E(Γ)] :
    renormalizedValue ω U T Γ = ∑ᶠ F : {F // IsZimmermannForest ω Γ F}, forestTerm U T Γ F := by
  -- a forest is full or normal, according to whether it contains `Γ`
  have hfull : {F | IsZimmermannForest ω Γ F} ∩ {F | Γ ∈ F} = {F | IsFullForest ω Γ F} := by
    ext
    simp only [mem_inter_iff, mem_ofPred_eq, isFullForest_iff]
  have hnormal : {F | IsZimmermannForest ω Γ F} \ {F | Γ ∈ F} = {F | IsNormalForest ω Γ F} := by
    ext
    simp only [mem_sdiff, mem_ofPred_eq, isNormalForest_iff]
  have hsplit := finsum_mem_inter_add_sdiff (f := forestTerm U T Γ) {F | Γ ∈ F}
    (finite_setOf_isZimmermannForest (ω := ω) (G := Γ))
  rw [hfull, hnormal, add_comm] at hsplit
  rw [renormalizedValue_def, preparedValue_eq_finsum_forestTerm,
    counterterm_eq_finsum_forestTerm, finsum_subtype_eq_finsum_cond,
    finsum_subtype_eq_finsum_cond, finsum_subtype_eq_finsum_cond]
  simpa only [mem_ofPred_eq] using hsplit

/-! ### Primitive graphs -/

/-- For a graph without proper renormalisation parts, `R‾(Γ) = U(Γ)`. -/
theorem preparedValue_of_forall_not_lt (h : ∀ γ, IsRenormalizationPart ω Γ γ → ¬ γ < Γ) :
    preparedValue ω U T Γ = U Γ ∅ := by
  have hM (M : {M // IsNormalForest ω Γ M ∧ M.PairwiseDisjoint id}) : M.val = ∅ :=
    eq_empty_of_forall_notMem fun γ hγ => h γ
      (M.property.1.isZimmermannForest.isRenormalizationPart hγ) (M.property.1.lt hγ)
  rw [preparedValue, finsum_eq_single _ ⟨∅, isNormalForest_empty, pairwiseDisjoint_empty⟩
    fun M hne => (hne (Subtype.ext (hM M))).elim]
  simp [finprod_of_isEmpty]

/-- For a graph without proper renormalisation parts, `R(Γ) = (1 - S_Γ) U(Γ)`. This is
`(1 - T_Γ) U(Γ)` if `Γ` is a renormalisation part of itself
(`overallSubtraction_of_isRenormalizationPart`), and `U(Γ)` otherwise. -/
theorem renormalizedValue_of_forall_not_lt (h : ∀ γ, IsRenormalizationPart ω Γ γ → ¬ γ < Γ) :
    renormalizedValue ω U T Γ = U Γ ∅ - overallSubtraction ω T Γ (U Γ ∅) := by
  rw [renormalizedValue_eq_sub, preparedValue_of_forall_not_lt h]

/-- For a finite graph with a single proper renormalisation part `γ`,
`R‾(Γ) = U(Γ) - T_γ(R‾(γ)) · U(Γ/γ)`. -/
theorem preparedValue_of_forall_lt_eq [Finite V(Γ)] [Finite E(Γ)] {γ : Graph α β}
    (hγ : IsRenormalizationPart ω Γ γ) (hlt : γ < Γ)
    (h : ∀ δ, IsRenormalizationPart ω Γ δ → δ < Γ → δ = γ) :
    preparedValue ω U T Γ = U Γ ∅ - T γ (preparedValue ω U T γ) * U Γ E(γ) := by
  -- `{γ}` is the only nonempty family of disjoint proper parts
  let _ : Unique {M // (IsNormalForest ω Γ M ∧ M.PairwiseDisjoint id) ∧ M.Nonempty} :=
    { default := ⟨{γ}, isNormalForest_and_pairwiseDisjoint_iff.mpr
        ⟨by rintro δ rfl; exact ⟨hγ, hlt⟩, pairwiseDisjoint_singleton _ _⟩, singleton_nonempty γ⟩
      uniq := fun M => Subtype.ext <| M.property.2.subset_singleton_iff.mp fun δ hδ =>
        h δ (M.property.1.1.isZimmermannForest.isRenormalizationPart hδ) (M.property.1.1.lt hδ) }
  have hdef : (default : {M // (IsNormalForest ω Γ M ∧ M.PairwiseDisjoint id) ∧ M.Nonempty}).val =
    {γ} := rfl
  rw [preparedValue_eq_add_finsum_nonempty, finsum_unique, hdef]
  simp [finprod_unique, counterterm_of_isRenormalizationPart hγ, sub_eq_add_neg, mul_comm]

end EpsilonEridani.QFT.PerturbationTheory.Renormalization
