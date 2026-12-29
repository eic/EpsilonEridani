/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling.Basic
public import TauCeti.Data.Sym.Sym2
import TauCeti.Data.Multiset.Fintype

/-!
# Isomorphisms of labelled Feynman graphs

An isomorphism preserves the interaction at each vertex, the field at each end of each line,
and the field and attachment of each external leg. In particular, parallel lines and external
legs retain their multiplicities. Such isomorphisms preserve vertex compatibility. They also
preserve the superficial degree of divergence used to select subgraphs in the renormalization
coproduct when each graph's numerator degree is the sum of its vertex interaction derivative
counts and corresponding propagators have equal powers. The powers agree when they satisfy the
canonical-dimension relation on both graphs.

For the use of graph isomorphism classes in the coproduct, see Connes and Kreimer,
*Commun. Math. Phys.* **210** (2000), §2.
-/

public section

open Finset
open scoped Graph

namespace EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling

variable {F α β L α' β' L' α'' β'' L'' : Type*} {T : TheoryDatum F}
  {G : Graph α β} {H : Graph α' β'} {K : Graph α'' β''}
  {g : GraphLabeling T G L} {h : GraphLabeling T H L'} {k : GraphLabeling T K L''}
  {attach : L → V(G)} {attach' : L' → V(H)} {attach'' : L'' → V(K)}

/-- An isomorphism of labelled graphs with external legs. The labelled API extends TauCeti's
`Graph.Iso` from `TauCeti.Combinatorics.Graph.Isomorphism.Basic`. The internal half-edge labels
are transported together with their attached vertices, as an unordered pair. -/
@[ext]
structure Iso (g : GraphLabeling T G L) (attach : L → V(G))
    (h : GraphLabeling T H L') (attach' : L' → V(H)) extends G.Iso H where
  /-- The bijection of external legs. -/
  legEquiv : L ≃ L'
  /-- The interaction is preserved at every vertex. -/
  vertexType_eq (v : V(G)) : h.vertexType (vertexEquiv v) = g.vertexType v
  /-- The field at each end of each internal line is preserved. -/
  endFields_eq (e : E(G)) :
    h.endFields (edgeEquiv e) =
      Sym2.equivCongr (vertexEquiv.prodCongr (Equiv.refl F)) (g.endFields e)
  /-- The field at each external leg is preserved. -/
  legField_eq (l : L) : h.legField (legEquiv l) = g.legField l
  /-- The attachment of each external leg is preserved. -/
  attach_eq (l : L) : attach' (legEquiv l) = vertexEquiv (attach l)

namespace Iso

attribute [simp] vertexType_eq endFields_eq legField_eq

/-- The identity labelled graph isomorphism. -/
def refl (g : GraphLabeling T G L) (attach : L → V(G)) : Iso g attach g attach where
  toIso := Graph.Iso.refl G
  legEquiv := Equiv.refl L
  vertexType_eq _ := by simp
  endFields_eq _ := by simp
  legField_eq _ := rfl
  attach_eq _ := by simp

/-- Compose two labelled graph isomorphisms. -/
def trans (f : Iso g attach h attach') (f' : Iso h attach' k attach'') :
    Iso g attach k attach'' where
  toIso := f.toIso.trans f'.toIso
  legEquiv := f.legEquiv.trans f'.legEquiv
  vertexType_eq _ := by simp
  endFields_eq e := by
    rw [Graph.Iso.trans_edgeEquiv, Equiv.trans_apply, f'.endFields_eq, f.endFields_eq]
    simp only [Sym2.equivCongr_apply, Sym2.map_map, Graph.Iso.trans_vertexEquiv]
    rw [← Equiv.coe_trans, Equiv.prodCongr_trans_prodCongr, Equiv.refl_trans]
  legField_eq _ := by simp
  attach_eq _ := by simp [f.attach_eq, f'.attach_eq]

/-- Reverse a labelled graph isomorphism. -/
def symm (f : Iso g attach h attach') : Iso h attach' g attach where
  toIso := f.toIso.symm
  legEquiv := f.legEquiv.symm
  vertexType_eq v := by
    simpa using (f.vertexType_eq (f.vertexEquiv.symm v)).symm
  endFields_eq e := by
    simp only [Graph.Iso.symm_edgeEquiv, Graph.Iso.symm_vertexEquiv]
    have he := f.endFields_eq (f.edgeEquiv.symm e)
    rw [Equiv.apply_symm_apply] at he
    simpa only [Sym2.equivCongr_apply, Sym2.equivCongr_symm_apply, Equiv.prodCongr_symm,
      Equiv.refl_symm] using
      (Equiv.eq_symm_apply (Sym2.equivCongr (f.vertexEquiv.prodCongr (Equiv.refl F)))).mpr he.symm
  legField_eq l := by
    simpa using (f.legField_eq (f.legEquiv.symm l)).symm
  attach_eq l := by
    simp only [Graph.Iso.symm_vertexEquiv, Equiv.eq_symm_apply]
    simpa using (f.attach_eq (f.legEquiv.symm l)).symm

@[simp]
theorem refl_toIso (g : GraphLabeling T G L) (attach : L → V(G)) :
    (refl g attach).toIso = Graph.Iso.refl G := (rfl)

@[simp]
theorem refl_legEquiv (g : GraphLabeling T G L) (attach : L → V(G)) :
    (refl g attach).legEquiv = Equiv.refl L := (rfl)

@[simp]
theorem trans_toIso (f : Iso g attach h attach') (f' : Iso h attach' k attach'') :
    (f.trans f').toIso = f.toIso.trans f'.toIso := (rfl)

@[simp]
theorem trans_legEquiv (f : Iso g attach h attach') (f' : Iso h attach' k attach'') :
    (f.trans f').legEquiv = f.legEquiv.trans f'.legEquiv := (rfl)

@[simp]
theorem symm_toIso (f : Iso g attach h attach') :
    f.symm.toIso = f.toIso.symm := (rfl)

@[simp]
theorem symm_legEquiv (f : Iso g attach h attach') :
    f.symm.legEquiv = f.legEquiv.symm := (rfl)

/-- Inverting a labelled graph isomorphism twice returns the original isomorphism. -/
@[simp]
theorem symm_symm (f : Iso g attach h attach') : f.symm.symm = f := by
  ext <;> simp

/-- The identity labelled graph isomorphism is self-inverse. -/
@[simp]
theorem refl_symm (g : GraphLabeling T G L) (attach : L → V(G)) :
    (refl g attach).symm = refl g attach := by
  ext <;> simp

/-- The identity is a left unit for composition of labelled graph isomorphisms. -/
@[simp]
theorem refl_trans (f : Iso g attach h attach') : (refl g attach).trans f = f := by
  ext <;> simp

/-- The identity is a right unit for composition of labelled graph isomorphisms. -/
@[simp]
theorem trans_refl (f : Iso g attach h attach') : f.trans (refl h attach') = f := by
  ext <;> simp

/-- Composition of labelled graph isomorphisms is associative. -/
@[simp]
theorem trans_assoc {α''' β''' L''' : Type*} {M : Graph α''' β'''}
    {m : GraphLabeling T M L'''} {attach''' : L''' → V(M)}
    (f : Iso g attach h attach') (f' : Iso h attach' k attach'')
    (f'' : Iso k attach'' m attach''') :
    (f.trans f').trans f'' = f.trans (f'.trans f'') := by
  ext <;> simp

/-- Inverting a composite of labelled graph isomorphisms reverses the order of composition. -/
@[simp]
theorem symm_trans (f : Iso g attach h attach') (f' : Iso h attach' k attach'') :
    (f.trans f').symm = f'.symm.trans f.symm := by
  ext <;> simp

/-- Composing a labelled graph isomorphism with its inverse gives the source identity. -/
@[simp]
theorem self_trans_symm (f : Iso g attach h attach') : f.trans f.symm = refl g attach := by
  ext <;> simp

/-- Composing the inverse with the original labelled graph isomorphism gives the target identity. -/
@[simp]
theorem symm_trans_self (f : Iso g attach h attach') : f.symm.trans f = refl h attach' := by
  ext <;> simp

variable (f : Iso g attach h attach')

include f

/-- Relabelling preserves the multiset of fields on external legs. -/
theorem externalFields_eq [Fintype L] [Fintype L'] :
    h.externalFields = g.externalFields := by
  simp only [externalFields_def]
  exact (Multiset.map_univ_val_eq_of_equiv f.legEquiv fun l => (f.legField_eq l).symm).symm

/-- Relabelling preserves the multiset of interaction types. -/
theorem vertexTypes_eq [Fintype V(G)] [Fintype V(H)] :
    h.vertexTypes = g.vertexTypes := by
  simp only [vertexTypes_def]
  exact (Multiset.map_univ_val_eq_of_equiv f.vertexEquiv fun v => (f.vertexType_eq v).symm).symm

private theorem endFields_toMultiset_eq (e : E(G)) :
    (h.endFields (f.edgeEquiv e)).toMultiset =
      (g.endFields e).toMultiset.map (f.vertexEquiv.prodCongr (Equiv.refl F)) := by
  rw [f.endFields_eq, Sym2.equivCongr_apply]
  induction g.endFields e using Sym2.ind with
  | mk a b =>
    simp only [Sym2.map_mk, Sym2.toMultiset, Sym2.lift_mk, Multiset.map_coe, List.map_cons,
      List.map_nil]

/-- The incident field multiset at a vertex is preserved under relabelling. -/
@[simp]
theorem incidentFields_eq [DecidableEq V(G)] [DecidableEq V(H)]
    [Fintype E(G)] [Fintype E(H)] [Fintype L] [Fintype L'] (v : V(G)) :
    h.incidentFields attach' (f.vertexEquiv v) = g.incidentFields attach v := by
  simp only [incidentFields_def]
  congr 1
  · rw [← Multiset.map_univ_val_equiv f.edgeEquiv]
    simp only [Multiset.bind_map]
    refine Multiset.bind_congr fun e _ => ?_
    simp only [f.endFields_toMultiset_eq, Multiset.filter_map, Multiset.map_map, Function.comp_def,
      Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply,
      f.vertexEquiv.injective.eq_iff]
  · rw [← map_univ_equiv f.legEquiv, Finset.filter_map]
    simp [Multiset.map_map, f.attach_eq, f.vertexEquiv.injective.eq_iff]

/-- Vertex compatibility is invariant under labelled graph isomorphism. -/
theorem isVertexCompatible_iff [DecidableEq V(G)] [DecidableEq V(H)]
    [Fintype E(G)] [Fintype E(H)] [Fintype L] [Fintype L'] :
    h.IsVertexCompatible attach' ↔ g.IsVertexCompatible attach := by
  simp only [GraphLabeling.isVertexCompatible_iff]
  exact (f.vertexEquiv.forall_congr fun v => by
    simp only [f.vertexType_eq, f.incidentFields_eq]).symm

variable {ν : β → ℝ} {ν' : β' → ℝ}

private theorem endFieldDimSum_eq (d : ℕ) (e : E(G)) :
    ((h.endFields (f.edgeEquiv e)).toMultiset.map fun p => (T.fieldDim d p.2 : ℝ)).sum =
      ((g.endFields e).toMultiset.map fun p => (T.fieldDim d p.2 : ℝ)).sum := by
  rw [f.endFields_toMultiset_eq, Multiset.map_map]
  apply congrArg Multiset.sum
  refine Multiset.map_congr rfl fun p _ => ?_
  simp only [Function.comp_apply, Equiv.prodCongr_apply, Prod.map_snd, Equiv.refl_apply]

/-- The canonical-dimension relation is preserved when the effective powers agree on
corresponding internal edges. -/
theorem hasPropagatorPowers_iff (d : ℕ) (hν : ∀ e : E(G), ν' (f.edgeEquiv e) = ν e) :
    h.HasPropagatorPowers d ν' ↔ g.HasPropagatorPowers d ν := by
  rw [h.hasPropagatorPowers_iff, g.hasPropagatorPowers_iff]
  exact (f.edgeEquiv.forall_congr fun e => by rw [hν e, f.endFieldDimSum_eq d e]).symm

/-- The canonical dimension relation forces corresponding internal propagators to have
the same effective power. -/
theorem propagatorPower_eq (d : ℕ) (hg : g.HasPropagatorPowers d ν)
    (hh : h.HasPropagatorPowers d ν') (e : E(G)) :
    ν' (f.edgeEquiv e) = ν e := by
  have hsource := (g.hasPropagatorPowers_iff d ν).mp hg e
  have htarget := (h.hasPropagatorPowers_iff d ν').mp hh (f.edgeEquiv e)
  rw [f.endFieldDimSum_eq d e, ← hsource] at htarget
  exact mul_left_cancel₀ two_ne_zero htarget

/-- The superficial degree of divergence is invariant under labelled graph isomorphism
when corresponding internal edges have equal propagator powers. Each graph's numerator degree
is the sum of its vertex interaction derivative counts. -/
theorem superficialDegree_eq [Fintype V(G)] [Fintype V(H)] (d : ℝ)
    (hν : ∀ e : E(G), ν e = ν' (f.edgeEquiv e)) :
    FeynmanIntegrals.superficialDegree d H ν' (∑ v, (h.vertexType v).val.derivatives) =
      FeynmanIntegrals.superficialDegree d G ν (∑ v, (g.vertexType v).val.derivatives) := by
  -- The vertex labels identify the numerator degrees for `Graph.Iso.superficialDegree_eq`.
  have hderiv : (∑ v, (h.vertexType v).val.derivatives) =
      ∑ v, (g.vertexType v).val.derivatives := by
    simpa only [sum_map_vertexTypes] using
      congrArg (fun ts : Multiset ↥T.vertices => (ts.map fun t => t.val.derivatives).sum)
        f.vertexTypes_eq
  rw [hderiv]
  exact f.toIso.superficialDegree_eq hν

/-- The superficial degree of divergence is invariant under labelled graph isomorphism when the
propagator powers on both graphs satisfy the canonical-dimension relation. Each graph's numerator
degree is the sum of its vertex interaction derivative counts. -/
theorem superficialDegree_eq_of_hasPropagatorPowers [Fintype V(G)] [Fintype V(H)] (d : ℕ)
    (hg : g.HasPropagatorPowers d ν) (hh : h.HasPropagatorPowers d ν') :
    FeynmanIntegrals.superficialDegree d H ν' (∑ v, (h.vertexType v).val.derivatives) =
      FeynmanIntegrals.superficialDegree d G ν (∑ v, (g.vertexType v).val.derivatives) :=
  f.superficialDegree_eq d fun e => (f.propagatorPower_eq d hg hh e).symm

end Iso

end EpsilonEridani.QFT.PerturbationTheory.Renormalization.GraphLabeling
