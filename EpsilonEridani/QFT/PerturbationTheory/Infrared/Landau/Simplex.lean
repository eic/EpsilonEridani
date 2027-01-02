/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Landau.Equivalence
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.FirstSymanzik.Rescaling
import EpsilonEridani.QFT.PerturbationTheory.Infrared.Landau.Rescaling

/-!
# Landau solutions on the edge simplex

Positive rescaling gives a unique representative of each physical momentum-form solution
on the closed edge simplex and preserves zero multipliers. TauCeti's `normalizeWeights` gives
this representative. On a connected graph with conserved external momenta, the parametric
equations along a first-type positive ray characterize a unique physical momentum-form Landau
solution at its simplex weights.
-/

public section

open Graph MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

open FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} {o : G.Orientation}
  [Fintype L] [Fintype E(G)] [DecidableEq V(G)] [AddCommGroup M] [Module ℝ M]
  {Q : QuadraticForm ℝ M} {a : L → V(G)} {p : L → M}

/-- On a connected graph with conserved external momenta, the parametric equations at any positive
rescaling of first-type simplex weights `y` hold exactly when there is a unique physical
momentum-form Landau solution at `y`. -/
theorem isParametricLandauSolution_smul_iff_existsUnique_isPhysicalLandauSolution_of_mem_simplex
    (o : G.Orientation) (hG : G.Connected) (hp : ∑ l, p l = 0)
    {m y : E(G) → ℝ} (hy : y ∈ TauCeti.simplex E(G)) {t : ℝ} (ht : 0 < t)
    (hU : eval (Function.extend Subtype.val y 0) (symanzikU ℝ G) ≠ 0) :
    IsParametricLandauSolution Q (Function.extend Subtype.val m 0) a p
        (t • Function.extend Subtype.val y 0) ↔
      ∃! q, IsPhysicalLandauSolution o Q m a p y q :=
  (isParametricLandauSolution_smul_iff ht.ne').trans
    (isParametricLandauSolution_iff_existsUnique_isPhysicalLandauSolution o hG hp
      (TauCeti.mem_simplex_iff.mp hy).1 hU)

private theorem existsUnique_simplex_weights {ι : Type*} [Finite ι] {x : ι → ℝ}
    (hx : 0 ≤ x) (hne : x ≠ 0) :
    ∃! y : ι → ℝ, (∃ t : ℝ, 0 < t ∧ y = t • x) ∧ y ∈ TauCeti.simplex ι := by
  let := Fintype.ofFinite ι
  have hpos := (Fintype.sum_pos_iff_of_nonneg hx).2 (lt_of_le_of_ne hx hne.symm)
  have hnormalize : TauCeti.normalizeWeights x = (∑ e, x e)⁻¹ • x := by
    funext e
    simp only [TauCeti.normalizeWeights_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  refine ⟨TauCeti.normalizeWeights x, ⟨⟨_, inv_pos.mpr hpos, hnormalize⟩,
    TauCeti.normalizeWeights_mem_simplex hx hpos.ne'⟩, ?_⟩
  rintro y ⟨⟨s, hs, rfl⟩, hy⟩
  calc
    s • x = TauCeti.normalizeWeights (s • x) := by
      funext e
      simp only [TauCeti.normalizeWeights_apply, (TauCeti.mem_simplex_iff.mp hy).2, div_one]
    _ = TauCeti.normalizeWeights x := by
      simpa only [Pi.smul_def, smul_eq_mul] using
        TauCeti.normalizeWeights_const_mul (x := x) hs.ne'

omit [Fintype E(G)] [DecidableEq V(G)] in
/-- The nonnegative edge weights of a first-type parametric solution have a unique positive
rescaling on the simplex. Their zero extension satisfies the same parametric equations and
still has nonzero first Symanzik polynomial. -/
theorem IsParametricLandauSolution.existsUnique_simplex_rescaling
    {m x : β → ℝ} (h : IsParametricLandauSolution Q m a p x)
    (hx : 0 ≤ x ∘ (Subtype.val : E(G) → β)) (hU : eval x (symanzikU ℝ G) ≠ 0) :
    ∃! y : E(G) → ℝ, (∃ t : ℝ, 0 < t ∧ y = t • (x ∘ Subtype.val)) ∧ y ∈ TauCeti.simplex E(G) ∧
      IsParametricLandauSolution Q m a p (Function.extend Subtype.val y 0) ∧
      eval (Function.extend Subtype.val y 0) (symanzikU ℝ G) ≠ 0 := by
  let := h.finite_edgeSet
  obtain ⟨y, ⟨⟨t, ht, hty⟩, hy⟩, huniq⟩ := existsUnique_simplex_weights hx h.ne_zero
  have hedge : Set.EqOn (t • x) (Function.extend Subtype.val y 0) E(G) := by
    intro e he
    rw [Subtype.val_injective.extend_apply y 0 (⟨e, he⟩ : E(G)), hty]
    rfl
  have hparam := (isParametricLandauSolution_smul_iff ht.ne').2 h
  have hscaledU := mt (eval_symanzikU_smul_eq_zero_iff (G := G) (x := x) ht.ne').1 hU
  refine ⟨y, ⟨⟨t, ht, hty⟩, hy, (isParametricLandauSolution_congr
    (Set.eqOn_refl m E(G)) hedge).1 hparam, ?_⟩, ?_⟩
  · rw [← eval_symanzikU_congr hedge]
    exact hscaledU
  · rintro z ⟨hz, hzSimplex, _, _⟩
    exact huniq z ⟨hz, hzSimplex⟩

/-- The multipliers of a physical Landau solution have a unique positive rescaling on the edge
simplex, and the same routing solves the physical Landau equations at those weights. -/
theorem IsPhysicalLandauSolution.existsUnique_simplex_rescaling
    {m x : E(G) → ℝ} {q : E(G) → M} (h : IsPhysicalLandauSolution o Q m a p x q) :
    ∃! y : E(G) → ℝ, (∃ t : ℝ, 0 < t ∧ y = t • x) ∧ y ∈ TauCeti.simplex E(G) ∧
      IsPhysicalLandauSolution o Q m a p y q := by
  obtain ⟨y, ⟨⟨t, ht, rfl⟩, hy⟩, huniq⟩ :=
    existsUnique_simplex_weights h.nonneg h.toIsLandauSolution.ne_zero
  exact ⟨t • x, ⟨⟨t, ht, rfl⟩, hy, h.smul ht⟩, fun z hz => huniq z ⟨hz.1, hz.2.1⟩⟩

end EpsilonEridani.QFT.PerturbationTheory.Infrared
