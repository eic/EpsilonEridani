/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SecondSymanzik.Derivatives
import EpsilonEridani.Mathematics.RingTheory.MvPolynomial.EulerIdentityExtensions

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
the kinetic term changes sign, giving `m² - Q(q)`, the negative of the momentum-form denominator.
The complementarity equations are stated before simplex normalization. The weights and masses
are specified on the label type for polynomial evaluation and enter only through the edges. -/
structure IsParametricLandauSolution (Q : QuadraticForm ℝ M) (m : β → ℝ)
    (a : L → V(G)) (p : L → M) (x : β → ℝ) : Prop where
  /-- The graph has finitely many edges. -/
  finite_edgeSet : Finite E(G)
  /-- Some edge has nonzero weight. -/
  ne_zero : (x ∘ (Subtype.val : E(G) → β)) ≠ 0
  /-- On each edge, the product of the weight and the evaluated parameter derivative vanishes. -/
  mul_eval_pderiv_eq_zero (e : E(G)) : x e * eval x (pderiv e.val (symanzikF G (-Q) a p m)) = 0

attribute [simp] IsParametricLandauSolution.mul_eval_pderiv_eq_zero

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
@[simp]
theorem IsParametricLandauSolution.eval_symanzikF_eq_zero {Q : QuadraticForm ℝ M} {m : β → ℝ}
    {a : L → V(G)} {p : L → M} {x : β → ℝ}
    (h : IsParametricLandauSolution Q m a p x) : eval x (symanzikF G (-Q) a p m) = 0 := by
  classical
  let := h.finite_edgeSet
  let := Fintype.ofFinite E(G)
  obtain ⟨T, hT⟩ := G.exists_isSpanningForest
  have hhom := symanzikF_isHomogeneous_of_isSpanningForest hT (-Q) a p m
  have heuler := congrArg (eval x) (hhom.sum_X_mul_pderiv_eq_of_vars_subset
    (vars_symanzikF_subset_edgeSet (-Q) a p m))
  simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast,
    h.mul_eval_pderiv_eq_zero, sum_const_zero] at heuler
  have hpos : (((E(G) \ T).ncard + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  exact (mul_eq_zero_iff_left hpos).mp heuler.symm

/-- At each edge of nonzero weight, the parameter derivative of the second Symanzik polynomial
vanishes. -/
@[simp]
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
  have hxE : x ∘ (Subtype.val : E(G) → β) = x' ∘ Subtype.val :=
    Set.EqOn.comp_eq (Subtype.range_coe ▸ hx)
  simp only [hxE, symanzikF_congr_mass (-Q) a p hm,
    fun e : E(G) => eval_pderiv_symanzikF_congr (-Q) a p m' e hx,
    fun e : E(G) => hx e.property]

end EpsilonEridani.QFT.PerturbationTheory.Infrared
