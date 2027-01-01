/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SecondSymanzik.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# The parametric Landau equations

A projective solution has some nonzero edge weight, and the partial derivatives of the
second Symanzik polynomial vanish at every edge with nonzero weight. Homogeneity then
implies that the second Symanzik polynomial itself vanishes. The solution is of the
first type when the first Symanzik polynomial evaluates to a nonzero value at those weights.

For the Landau equations, see R. J. Eden, P. V. Landshoff, D. I. Olive and
J. C. Polkinghorne, *The Analytic S-Matrix*, Cambridge University Press (1966), §2.2.
-/

public section

open Finset Graph MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

open FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β}
  [Fintype L] [AddCommGroup M] [Module ℝ M]

/-- The projective parametric Landau equations on a finite edge set for the convention `Q`
(`q² - m²` in the inverse propagator). The second Symanzik polynomial uses `-Q` so that
its mass term has the same sign as in the Euclidean representation. The complementarity
equations are stated before simplex normalization. -/
structure IsParametricLandauSolution (Q : QuadraticForm ℝ M) (m : β → ℝ)
    (a : L → V(G)) (p : L → M) (x : β → ℝ) : Prop where
  /-- The graph has finitely many edges. -/
  finite_edgeSet : Finite E(G)
  /-- Some edge has nonzero weight. -/
  ne_zero : (x ∘ (Subtype.val : E(G) → β)) ≠ 0
  /-- On each edge, the product of the weight and the evaluated parameter derivative vanishes. -/
  mul_eval_pderiv_eq_zero (e : E(G)) : x e * eval x (pderiv e.val (symanzikF G (-Q) a p m)) = 0

/-- The projective equations require finitely many edges, some nonzero edge weight, and
vanishing of each weight times its parameter derivative. -/
theorem isParametricLandauSolution_def {Q : QuadraticForm ℝ M} {m : β → ℝ}
    {a : L → V(G)} {p : L → M} {x : β → ℝ} :
    IsParametricLandauSolution Q m a p x ↔
      Finite E(G) ∧ (x ∘ (Subtype.val : E(G) → β)) ≠ 0 ∧
        ∀ e : E(G), x e * eval x (pderiv e.val (symanzikF G (-Q) a p m)) = 0 :=
  ⟨fun h => ⟨h.finite_edgeSet, h.ne_zero, h.mul_eval_pderiv_eq_zero⟩,
    fun ⟨hfin, hne, hd⟩ => ⟨hfin, hne, hd⟩⟩

/-- The second Symanzik polynomial vanishes at a parametric Landau solution by Euler's
identity and the complementarity equations. -/
theorem IsParametricLandauSolution.eval_symanzikF_eq_zero {Q : QuadraticForm ℝ M} {m : β → ℝ}
    {a : L → V(G)} {p : L → M} {x : β → ℝ}
    (h : IsParametricLandauSolution Q m a p x) : eval x (symanzikF G (-Q) a p m) = 0 := by
  classical
  let := h.finite_edgeSet
  let := Fintype.ofFinite E(G)
  obtain ⟨T, hT⟩ := G.exists_isSpanningForest
  have hhom := symanzikF_isHomogeneous_of_isSpanningForest hT (-Q) a p m
  have hmem := mem_supported.mpr (vars_symanzikF_subset_edgeSet (-Q) a p m)
  rw [supported_eq_range_rename, AlgHom.mem_range] at hmem
  obtain ⟨P, hP⟩ := hmem
  have hdeg := (IsHomogeneous.rename_isHomogeneous_iff Subtype.val_injective).mp (hP.symm ▸ hhom)
  have heuler := congrArg (fun P => eval x (rename (Subtype.val : E(G) → β) P))
    hdeg.sum_X_mul_pderiv
  simp only [map_sum, map_mul, rename_X, eval_X, ← pderiv_rename Subtype.val_injective,
    hP, nsmul_eq_mul, map_natCast, h.mul_eval_pderiv_eq_zero, sum_const_zero] at heuler
  have hpos : (((E(G) \ T).ncard + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  exact (mul_eq_zero_iff_left hpos).mp heuler.symm

/-- At each edge of nonzero weight, the parameter derivative of the second Symanzik polynomial
vanishes. -/
theorem IsParametricLandauSolution.eval_pderiv_eq_zero {Q : QuadraticForm ℝ M} {m : β → ℝ}
    {a : L → V(G)} {p : L → M} {x : β → ℝ}
    (h : IsParametricLandauSolution Q m a p x) {e : E(G)} (he : x e ≠ 0) :
    eval x (pderiv e.val (symanzikF G (-Q) a p m)) = 0 :=
  (mul_eq_zero_iff_left he).mp (h.mul_eval_pderiv_eq_zero e)

/-- On a finite edge set, a nonzero edge-weight family satisfies the parametric equations when
the partial derivatives of `F` vanish on every edge of nonzero weight. -/
theorem isParametricLandauSolution_iff [Finite E(G)] {Q : QuadraticForm ℝ M} {m : β → ℝ}
    {a : L → V(G)} {p : L → M} {x : β → ℝ} :
    IsParametricLandauSolution Q m a p x ↔
      (x ∘ (Subtype.val : E(G) → β)) ≠ 0 ∧
        ∀ e : E(G), x e ≠ 0 → eval x (pderiv e.val (symanzikF G (-Q) a p m)) = 0 := by
  refine ⟨fun h => ⟨h.ne_zero, fun _ => h.eval_pderiv_eq_zero⟩, ?_⟩
  rintro ⟨hne, hd⟩
  exact ⟨inferInstance, hne, fun e => mul_eq_zero.mpr (or_iff_not_imp_left.mpr (hd e))⟩

variable {Q : QuadraticForm ℝ M} {m : β → ℝ} {a : L → V(G)} {p : L → M} {x : β → ℝ}

/-- The zero weight family does not solve the projective equations. -/
@[simp]
theorem not_isParametricLandauSolution_zero : ¬ IsParametricLandauSolution Q m a p 0 := by
  intro h
  apply h.ne_zero
  funext e
  simp only [Function.comp_apply, Pi.zero_apply]

/-- The parametric Landau equations depend only on the masses and weights on the edges of `G`. -/
theorem isParametricLandauSolution_congr {m' x' : β → ℝ}
    (hm : Set.EqOn m m' E(G)) (hx : Set.EqOn x x' E(G)) :
    IsParametricLandauSolution Q m a p x ↔ IsParametricLandauSolution Q m' a p x' := by
  rw [isParametricLandauSolution_def, isParametricLandauSolution_def]
  refine and_congr_right fun hfin => ?_
  let := hfin
  have hmF : symanzikF G (-Q) a p m = symanzikF G (-Q) a p m' := by
    rw [symanzikF_def, symanzikF_def]
    congr 2
    exact finsum_mem_congr rfl fun e he => by rw [hm he]
  have hxE : x ∘ (Subtype.val : E(G) → β) = x' ∘ Subtype.val :=
    Set.EqOn.comp_eq (Subtype.range_coe ▸ hx)
  have heval {P : MvPolynomial β ℝ} (hP : ↑P.vars ⊆ E(G)) : eval x P = eval x' P :=
    MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ => hx (hP hi)) rfl
  have hvars := vars_symanzikF_subset_edgeSet (-Q) a p m'
  have hderiv (e : E(G)) :
      eval x (pderiv e.val (symanzikF G (-Q) a p m')) =
        eval x' (pderiv e.val (symanzikF G (-Q) a p m')) :=
    heval fun _ hi => hvars (vars_pderiv_subset _ _ hi)
  simp only [hxE, hmF, hderiv,
    fun e : E(G) => hx e.property]

/-- The projective equations are invariant under a common nonzero rescaling
of the multipliers. A nonnegative solution can be normalized to the simplex by dividing
by the positive sum of its edge weights. -/
@[simp]
theorem isParametricLandauSolution_smul_iff {t : ℝ} (ht : t ≠ 0) :
    IsParametricLandauSolution Q m a p (t • x) ↔ IsParametricLandauSolution Q m a p x := by
  by_cases hfin : Finite E(G)
  · let := hfin
    obtain ⟨T, hT⟩ := G.exists_isSpanningForest
    have hF := symanzikF_isHomogeneous_of_isSpanningForest hT (-Q) a p m
    have hd (e : β) := hF.pderiv (i := e)
    have hderiv (e : E(G)) : eval (t • x) (pderiv e.val (symanzikF G (-Q) a p m)) = 0 ↔
        eval x (pderiv e.val (symanzikF G (-Q) a p m)) = 0 := by
      simpa only [ne_eq, not_not] using ((hd e.val).eval_smul_ne_zero_iff ht x).not
    simp only [isParametricLandauSolution_iff, Pi.smul_comp, smul_ne_zero_iff_right ht,
      hderiv, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff_left ht]
  · simp only [isParametricLandauSolution_def, hfin, false_and]

end EpsilonEridani.QFT.PerturbationTheory.Infrared
