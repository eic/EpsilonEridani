/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Graph.Contract.Orientation
public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Landau.MomentumForm
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import TauCeti.Combinatorics.Network.Walk

/-!
# The Coleman–Norton theorem

A physical solution of the Landau equations describes a classical process in spacetime. Contract the
lines with vanishing multiplier. The vertices of the reduced graph can then be placed at points
`y v` of spacetime such that each remaining line `e`, with momentum `q e` and multiplier `x e > 0`,
is the displacement

`y (head e) - y (tail e) = x e • q e`

between its ends: a particle of momentum `q e` moves freely from one interaction to the next. The
loop equations state that the displacements sum to zero around every cycle, and a cochain with this
property is the differential of a vertex potential.

For fixed multipliers, the positions exist exactly when the loop equations hold, and on a connected
graph they are unique up to a common translation. Conversely, the positions determine the multiplier
of every line of nonzero momentum. If all lines of the reduced graph have nonzero momentum, physical
solutions therefore correspond bijectively to position assignments modulo translation. Without this
hypothesis the positions do not determine the solution: both ends of a line of zero momentum are at
the same point whatever its multiplier is. Existence and uniqueness of the positions for given
multipliers hold with or without lines of zero momentum.

If a linear functional `t`, such as the time component, is positive on the momentum of a line of the
reduced graph, then `t` increases from the tail to the head of the line. A directed walk of positive
length along such lines is therefore never closed, whatever the momenta of the other lines are.

## Main definitions

* `IsSpacetimePicture`: positions of the vertices of the reduced graph for given multipliers.
* `positionAssignments`: positions for which each line is a positive multiple of its momentum.
* `colemanNortonEquiv`: the Coleman–Norton correspondence.

## Main results

* `exists_isSpacetimePicture_iff`: positions exist exactly when the loop equations hold.
* `IsSpacetimePicture.setOf_eq_orbit`: positions are unique up to translation.
* `colemanNortonEquiv_apply_eq_iff`: the characterisation of the correspondence.
* `isSpacetimePicture_reverseOn_iff`: reversing a line negates its momentum and leaves the positions
  unchanged.
* `IsSpacetimePicture.map_tail_lt_map_head_iff`: lines propagate forward in time in the direction
  of their energy.
* `IsPhysicalLandauSolution.arrowWalk_length_eq_zero`: a closed directed walk in the reduced graph
  that traverses only lines of positive energy has length zero.

## References

* S. Coleman and R. E. Norton, *Singularities in the physical region*, Nuovo Cimento 38 (1965) 438.
* G. Sterman, *An Introduction to Quantum Field Theory*, Cambridge University Press (1993), §13.1.
-/

public section

open Finset Graph TauCeti

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

open FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} [AddCommGroup M] [Module ℝ M]
  {o : G.Orientation} {S : Set β} {x : E(G) → ℝ} {q : E(G) → M} {y : V(G.contract S) → M}

/-- An assignment `y` of points to the vertices of the reduced graph `G.contract S` is a spacetime
picture for the multipliers `x` and the line momenta `q` if each line `e` of the reduced graph is
the displacement `x e • q e` from the position of its tail to the position of its head. -/
def IsSpacetimePicture (o : G.Orientation) (S : Set β) (x : E(G) → ℝ) (q : E(G) → M)
    (y : V(G.contract S) → M) : Prop :=
  ∀ e : E(G.contract S), y ((o.contract S).head e) - y ((o.contract S).tail e) =
    x (G.contractEdgeEmbedding S e) • q (G.contractEdgeEmbedding S e)

theorem isSpacetimePicture_def : IsSpacetimePicture o S x q y ↔
    ∀ e : E(G.contract S), y ((o.contract S).head e) - y ((o.contract S).tail e) =
      x (G.contractEdgeEmbedding S e) • q (G.contractEdgeEmbedding S e) :=
  (Iff.rfl)

/-- A spacetime picture is a potential on the reduced graph for the reversed displacements. -/
theorem isSpacetimePicture_iff_edgeDifferential_eq : IsSpacetimePicture o S x q y ↔
    edgeDifferential (o.contract S).tail (o.contract S).head y =
      (fun e => -(x e • q e)) ∘ G.contractEdgeEmbedding S := by
  simp only [isSpacetimePicture_def, funext_iff, edgeDifferential_apply, Function.comp_apply,
    ← neg_sub (y ((o.contract S).head _)), neg_inj]

/-- A common translation of all positions gives another spacetime picture. -/
@[simp]
theorem isSpacetimePicture_vadd_iff (b : M) :
    IsSpacetimePicture o S x q (b +ᵥ y) ↔ IsSpacetimePicture o S x q y := by
  simp [isSpacetimePicture_def]

/-- Rescaling all multipliers by a common factor dilates the spacetime picture by that factor. -/
theorem IsSpacetimePicture.smul (hy : IsSpacetimePicture o S x q y) (t : ℝ) :
    IsSpacetimePicture o S (t • x) q (t • y) :=
  isSpacetimePicture_def.mpr fun e => by
    simp only [Pi.smul_apply, ← smul_sub, isSpacetimePicture_def.mp hy e, smul_assoc]

/-- Reversing the orientation of the lines selected by `r` corresponds to negating their momenta.
The positions and the multipliers do not change. -/
theorem isSpacetimePicture_reverseOn_iff (r : E(G) → Prop) [DecidablePred r] :
    IsSpacetimePicture (o.reverseOn r) S x q y ↔
      IsSpacetimePicture o S x (TauCeti.piSignChange ℝ r q) y := by
  simp only [isSpacetimePicture_def, Orientation.contract_reverseOn]
  refine forall_congr' fun e => ?_
  by_cases h : r (G.contractEdgeEmbedding S e) <;> simp [h, ← neg_eq_iff_eq_neg]

/-- **Existence of the spacetime picture.** For multipliers that vanish on the contracted lines, the
vertices of the reduced graph can be placed in spacetime exactly when the multiplier-weighted
momenta sum to zero around every cycle of the graph. -/
theorem exists_isSpacetimePicture_iff [Fintype E(G)] [DecidableEq V(G)]
    (hx : ∀ e : E(G), e.val ∈ S → x e = 0) :
    (∃ y, IsSpacetimePicture o S x q y) ↔
      ∀ c ∈ cycleSpace ℝ o, ∑ e, c e • x e • q e = 0 := by
  simp only [isSpacetimePicture_iff_edgeDifferential_eq]
  rw [← mem_exactCochains_iff ℝ, o.comp_contractEdgeEmbedding_mem_exactCochains_iff ℝ
    fun e he => by simp [hx e he], mem_exactCochains_iff_forall_mem_cycleSpace_sum_smul_eq_zero]
  simp only [smul_neg, sum_neg_distrib, neg_eq_zero]

/-- **Uniqueness of the spacetime picture.** On a connected graph, the spacetime pictures with given
multipliers and momenta are the translates of any one of them. -/
theorem IsSpacetimePicture.setOf_eq_orbit (hG : G.Connected) (hy : IsSpacetimePicture o S x q y) :
    {z | IsSpacetimePicture o S x q z} = AddAction.orbit M y := by
  ext z
  refine ⟨fun hz => ?_, ?_⟩
  · have hG' : (G.contract S).Connected := connected_contract_iff.mpr hG
    obtain ⟨v, hv⟩ := hG'.nonempty
    have hd : edgeDifferential (o.contract S).tail (o.contract S).head (z - y) = 0 := by
      rw [edgeDifferential_sub, isSpacetimePicture_iff_edgeDifferential_eq.mp hz,
        isSpacetimePicture_iff_edgeDifferential_eq.mp hy, sub_self]
    refine ⟨z ⟨v, hv⟩ - y ⟨v, hv⟩, funext fun w => ?_⟩
    have h := (edgeDifferential_eq_zero_iff _ _).mp hd ⟨v, hv⟩ w (hG'.reachable hv w.property)
    simp only [Pi.sub_apply] at h
    simp [h]
  · rintro ⟨b, rfl⟩
    exact (isSpacetimePicture_vadd_iff b).mpr hy

/-- The positions of the vertices of the reduced graph for which the displacement along every line
is a positive multiple of its momentum, with the action of `M` by common translations. -/
def positionAssignments (o : G.Orientation) (S : Set β) (q : E(G) → M) :
    SubAddAction M (V(G.contract S) → M) where
  carrier := {y | ∀ e : E(G.contract S), ∃ t : ℝ, 0 < t ∧
    y ((o.contract S).head e) - y ((o.contract S).tail e) = t • q (G.contractEdgeEmbedding S e)}
  vadd_mem' b y hy := by simpa using hy

@[simp]
theorem mem_positionAssignments_iff : y ∈ positionAssignments o S q ↔
    ∀ e : E(G.contract S), ∃ t : ℝ, 0 < t ∧ y ((o.contract S).head e) -
      y ((o.contract S).tail e) = t • q (G.contractEdgeEmbedding S e) :=
  (Iff.rfl)

/-- A spacetime picture with positive multipliers is a position assignment. -/
theorem IsSpacetimePicture.mem_positionAssignments (hy : IsSpacetimePicture o S x q y)
    (hx : ∀ e : E(G), e.val ∉ S → 0 < x e) : y ∈ positionAssignments o S q :=
  fun e => ⟨_, hx _ (G.contractEdgeEmbedding_notMem S e), hy e⟩

/-- Every position assignment is the spacetime picture of multipliers that vanish on the contracted
lines and are positive on the others. -/
theorem exists_isSpacetimePicture_of_mem_positionAssignments (hy : y ∈ positionAssignments o S q) :
    ∃ x : E(G) → ℝ, (∀ e, e.val ∈ S → x e = 0) ∧ (∀ e, e.val ∉ S → 0 < x e) ∧
      IsSpacetimePicture o S x q y := by
  choose t ht hyt using hy
  have hinj := (G.contractEdgeEmbedding S).injective
  refine ⟨Function.extend (G.contractEdgeEmbedding S) t 0, fun e he => ?_, fun e he => ?_,
    fun e => by rw [hinj.extend_apply, hyt]⟩
  · exact Function.extend_apply' _ _ _ fun h => (G.mem_range_contractEdgeEmbedding S e).mp h he
  · obtain ⟨d, rfl⟩ := (G.mem_range_contractEdgeEmbedding S e).mpr he
    rw [hinj.extend_apply]
    exact ht d

/-- Spacetime pictures with the same positions have the same multiplier on every line of the reduced
graph with nonzero momentum. -/
theorem IsSpacetimePicture.apply_eq_apply {x' : E(G) → ℝ} (hy : IsSpacetimePicture o S x q y)
    (hy' : IsSpacetimePicture o S x' q y) {e : E(G)} (he : e.val ∉ S) (hq : q e ≠ 0) :
    x e = x' e := by
  obtain ⟨d, rfl⟩ := (G.mem_range_contractEdgeEmbedding S e).mpr he
  exact smul_left_injective ℝ hq ((hy d).symm.trans (hy' d))

private theorem mk_eq_mk_iff (hG : G.Connected) {y z : positionAssignments o S q}
    (hy : IsSpacetimePicture o S x q y.val) :
    (Quotient.mk'' y : AddAction.orbitRel.Quotient M (positionAssignments o S q)) =
      Quotient.mk'' z ↔ IsSpacetimePicture o S x q z.val := by
  rw [eq_comm, Quotient.eq'', AddAction.orbitRel_apply, SubAddAction.mem_orbit_subAdd_iff]
  exact (Set.ext_iff.mp (hy.setOf_eq_orbit hG) z.val).symm

section Correspondence

variable [Fintype E(G)] [DecidableEq V(G)] [Fintype L] {Q : QuadraticForm ℝ M} {m : E(G) → ℝ}
  {a : L → V(G)} {p : L → M}

/-- The vertices of the reduced graph of a solution of the Landau equations can be placed in
spacetime. -/
theorem IsLandauSolution.exists_isSpacetimePicture (h : IsLandauSolution o Q m a p x q) :
    ∃ y, IsSpacetimePicture o (contractedLines x) x q y :=
  (exists_isSpacetimePicture_iff fun _ he => coe_mem_contractedLines.mp he).mpr h.sum_smul_eq_zero

/-- Conversely, let `q` conserve momentum and let `S` not be the whole set of lines. A spacetime
picture then gives a physical solution of the Landau equations if its multipliers vanish on the
lines in `S` and are positive on the others, which are on shell. -/
theorem IsSpacetimePicture.isPhysicalLandauSolution (hy : IsSpacetimePicture o S x q y)
    (hr : q ∈ momentumRoutings ℝ o a p) (hS : S ⊂ E(G))
    (hon : ∀ e : E(G), e.val ∉ S → Q (q e) = m e ^ 2) (hx₀ : ∀ e : E(G), e.val ∈ S → x e = 0)
    (hx : ∀ e : E(G), e.val ∉ S → 0 < x e) : IsPhysicalLandauSolution o Q m a p x q where
  mem_momentumRoutings := hr
  ne_zero := by
    obtain ⟨e, he, heS⟩ := Set.exists_of_ssubset hS
    exact fun h => (hx ⟨e, he⟩ heS).ne' (congrFun h _)
  mul_sub_sq_eq_zero e := by
    by_cases he : e.val ∈ S
    · rw [hx₀ e he, zero_mul]
    · rw [hon e he, sub_self, mul_zero]
  sum_smul_eq_zero := (exists_isSpacetimePicture_iff hx₀).mp ⟨y, hy⟩
  nonneg e := by
    by_cases he : e.val ∈ S
    exacts [(hx₀ e he).ge, (hx e he).le]

/-- The physical solutions with reduced graph `G.contract S` and line momenta `q`, given by their
multipliers. -/
abbrev PhysicalMultipliers (o : G.Orientation) (Q : QuadraticForm ℝ M) (m : E(G) → ℝ)
    (a : L → V(G)) (p : L → M) (S : Set β) (q : E(G) → M) :=
  {x : E(G) → ℝ // IsPhysicalLandauSolution o Q m a p x q ∧ contractedLines x = S}

private theorem exists_position (x : PhysicalMultipliers o Q m a p S q) :
    ∃ y : positionAssignments o S q, IsSpacetimePicture o S x.val q y.val := by
  obtain ⟨x, hx, rfl⟩ := x
  obtain ⟨y, hy⟩ := hx.exists_isSpacetimePicture
  exact ⟨⟨y, hy.mem_positionAssignments fun _ he => hx.pos he⟩, hy⟩

/-- **The Coleman–Norton theorem.** Let `G` be a connected graph with line momenta `q` that conserve
momentum. Let `S` be a set of lines that is not the whole graph, such that all lines outside `S` are
on shell with nonzero momentum. Then the physical solutions of the Landau equations with line
momenta `q` and reduced graph `G.contract S` correspond to the assignments of points to the vertices
of the reduced graph, modulo a common translation, for which the displacement along every line is a
positive multiple of its momentum. -/
noncomputable def colemanNortonEquiv (hG : G.Connected) (hr : q ∈ momentumRoutings ℝ o a p)
    (hS : S ⊂ E(G)) (hon : ∀ e : E(G), e.val ∉ S → Q (q e) = m e ^ 2)
    (hq : ∀ e : E(G), e.val ∉ S → q e ≠ 0) :
    PhysicalMultipliers o Q m a p S q ≃
      AddAction.orbitRel.Quotient M (positionAssignments o S q) :=
  Equiv.ofBijective (fun x => Quotient.mk'' (exists_position x).choose) <| by
    constructor
    · intro x x' h
      have h' := (mk_eq_mk_iff hG (exists_position x).choose_spec).mp h
      refine Subtype.ext (funext fun e => ?_)
      by_cases he : e.val ∈ S
      · rw [((contractedLines_eq_iff hS.subset).mp x.property.2 e).mpr he,
          ((contractedLines_eq_iff hS.subset).mp x'.property.2 e).mpr he]
      · exact h'.apply_eq_apply (exists_position x').choose_spec he (hq e he)
    · intro z
      induction z using Quotient.inductionOn with
      | h y =>
        obtain ⟨x, hx₀, hx, hy⟩ := exists_isSpacetimePicture_of_mem_positionAssignments y.property
        have hxS : contractedLines x = S := (contractedLines_eq_iff hS.subset).mpr fun e =>
          ⟨fun h => by_contra fun he => (hx e he).ne' h, hx₀ e⟩
        let x' : PhysicalMultipliers o Q m a p S q :=
          ⟨x, hy.isPhysicalLandauSolution hr hS hon hx₀ hx, hxS⟩
        exact ⟨x', (mk_eq_mk_iff hG (exists_position x').choose_spec).mpr hy⟩

/-- The Coleman–Norton correspondence sends the multipliers `x` to the class of the positions `y`
exactly when `y` is a spacetime picture for `x`. -/
theorem colemanNortonEquiv_apply_eq_iff (hG : G.Connected) (hr : q ∈ momentumRoutings ℝ o a p)
    (hS : S ⊂ E(G)) (hon : ∀ e : E(G), e.val ∉ S → Q (q e) = m e ^ 2)
    (hq : ∀ e : E(G), e.val ∉ S → q e ≠ 0) (x : PhysicalMultipliers o Q m a p S q)
    (y : positionAssignments o S q) :
    colemanNortonEquiv hG hr hS hon hq x = Quotient.mk'' y ↔
      IsSpacetimePicture o S x.val q y.val :=
  mk_eq_mk_iff hG (exists_position x).choose_spec

end Correspondence

section Time

variable (t : M →ₗ[ℝ] ℝ)

/-- **Propagation forward in time.** For a line with positive multiplier, a linear functional such
as the time component increases from the tail to the head of the line exactly when it is positive on
the momentum of the line. -/
theorem IsSpacetimePicture.map_tail_lt_map_head_iff (hy : IsSpacetimePicture o S x q y)
    {e : E(G.contract S)} (he : 0 < x (G.contractEdgeEmbedding S e)) :
    t (y ((o.contract S).tail e)) < t (y ((o.contract S).head e)) ↔
      0 < t (q (G.contractEdgeEmbedding S e)) := by
  rw [← sub_pos, ← map_sub, hy e, map_smul, smul_eq_mul, mul_pos_iff_of_pos_left he]

/-- If the multiplier and the value of the functional `t` on the momentum are positive for every
line traversed by a directed walk of positive length, then `t` increases along the walk. -/
theorem IsSpacetimePicture.map_lt_map_of_arrowWalk (hy : IsSpacetimePicture o S x q y)
    {v w : V(G.contract S)} (r : ArrowWalk (o.contract S).Hom v w)
    (hx : ∀ a ∈ r.arrows, 0 < x (G.contractEdgeEmbedding S a.2.2.edge))
    (hq : ∀ a ∈ r.arrows, 0 < t (q (G.contractEdgeEmbedding S a.2.2.edge)))
    (hr : r.length ≠ 0) : t (y v) < t (y w) := by
  induction r with
  | nil => exact (hr rfl).elim
  | @cons u w r e ih =>
    simp only [ArrowWalk.arrows_cons, List.forall_mem_append, List.forall_mem_singleton] at hx hq
    have he : t (y u) < t (y w) := by
      simpa only [e.tail_eq, e.head_eq] using (hy.map_tail_lt_map_head_iff t hx.2).mpr hq.2
    cases r with
    | nil => exact he
    | cons r e' => exact (ih hx.1 hq.1 (Nat.succ_ne_zero _)).trans he

/-- **No closed directed walk.** In the reduced graph of a physical solution, consider a closed
directed walk. If the functional `t`, such as the energy, is positive on the momentum of every line
that the walk traverses, then the walk has length zero. -/
theorem IsPhysicalLandauSolution.arrowWalk_length_eq_zero
    [Fintype E(G)] [DecidableEq V(G)] [Fintype L]
    {Q : QuadraticForm ℝ M} {m : E(G) → ℝ} {a : L → V(G)} {p : L → M}
    (h : IsPhysicalLandauSolution o Q m a p x q) {v : V(G.contract (contractedLines x))}
    (r : ArrowWalk (o.contract (contractedLines x)).Hom v v)
    (hq : ∀ a ∈ r.arrows, 0 < t (q (G.contractEdgeEmbedding (contractedLines x) a.2.2.edge))) :
    r.length = 0 := by
  obtain ⟨y, hy⟩ := h.exists_isSpacetimePicture
  by_contra hr
  exact lt_irrefl _ (hy.map_lt_map_of_arrowWalk t r
    (fun _ _ => h.pos (G.contractEdgeEmbedding_notMem _ _)) hq hr)

end Time

end EpsilonEridani.QFT.PerturbationTheory.Infrared
