/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Landau.MomentumForm
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SecondSymanzik.Stationary
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LineDeriv.QuadraticMap
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# The parametric Landau equations and their equivalence with the momentum form

When the first Symanzik polynomial is nonzero, the loop matrix is invertible, so each
momentum-conserving set of external momenta has a unique routing with vanishing weighted
cycle sums. For a nondegenerate momentum square, this is the unique critical routing
of the weighted quadratic in the loop momenta. At this routing, the completed square
identifies the parameter equations with the mass-shell equations of the momentum form.

For the Landau equations in both forms, see R. J. Eden, P. V. Landshoff, D. I. Olive and
J. C. Polkinghorne, *The Analytic S-Matrix*, Cambridge University Press (1966), §2.2.
-/

public section

open Finset Graph Matrix MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

open FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} {T : Set β} {o : G.Orientation}
  [Fintype L] [AddCommGroup M] [Module ℝ M]

/-- The projective parametric Landau equations on a finite edge set for the convention `Q`
(`q² - m²` in the inverse propagator). The second Symanzik polynomial uses `-Q` so that
its mass term has the same sign as in the Euclidean representation. The zero and
complementarity equations are stated before simplex normalization. -/
def IsParametricLandauSolution [Finite E(G)] (Q : QuadraticForm ℝ M) (m : β → ℝ)
    (a : L → V(G)) (p : L → M) (x : β → ℝ) : Prop :=
  (x ∘ (Subtype.val : E(G) → β)) ≠ 0 ∧ eval x (symanzikF G (-Q) a p m) = 0 ∧
    ∀ e : E(G), x e * eval x (pderiv e.val (symanzikF G (-Q) a p m)) = 0

/-- A nonzero edge-weight family satisfies the parametric equations exactly when
`F` vanishes and its partial derivatives vanish on every edge of nonzero weight. -/
theorem isParametricLandauSolution_iff [Finite E(G)] {Q : QuadraticForm ℝ M} {m : β → ℝ}
    {a : L → V(G)} {p : L → M} {x : β → ℝ} :
    IsParametricLandauSolution Q m a p x ↔
      (x ∘ (Subtype.val : E(G) → β)) ≠ 0 ∧ eval x (symanzikF G (-Q) a p m) = 0 ∧
        ∀ e : E(G), x e ≠ 0 → eval x (pderiv e.val (symanzikF G (-Q) a p m)) = 0 := by
  simp only [IsParametricLandauSolution, mul_eq_zero, or_iff_not_imp_left]

variable [Fintype E(G)] [DecidableEq V(G)]
  {a : L → V(G)} {p : L → M} {x : β → ℝ}

private theorem fundamentalCycle_sum_loopRouting [Fintype (E(G) \ T : Set β)]
    (hT : G.IsSpanningForest T)
    (ℓ : (E(G) \ T : Set β) → M) (i : (E(G) \ T : Set β)) :
    ∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • loopRouting ℝ M o hT ℓ e =
      ∑ j, loopMatrix (fundamentalCycleMatrix o hT) (x ∘ Subtype.val) i j • ℓ j := by
  simp only [loopRouting_apply, loopMatrix_apply, Function.comp_apply,
    ← Int.cast_smul_eq_zsmul ℝ, smul_sum, sum_smul, smul_smul]
  exact sum_comm

/-- When `U` is nonzero there is exactly one routing that satisfies the weighted
cycle conditions at fixed edge weights and conserved external momenta. -/
theorem existsUnique_momentumRouting_cycleSum_eq_zero (hT : G.IsSpanningForest T)
    (hp : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty)
    (hU : eval x (symanzikU ℝ G) ≠ 0) :
    ∃! q : E(G) → M, q ∈ momentumRoutings ℝ o a p ∧
      ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • q e = 0 := by
  classical
  let := Fintype.ofFinite (E(G) \ T : Set β)
  let A := loopMatrix (fundamentalCycleMatrix o hT) (x ∘ Subtype.val)
  have hA : IsUnit A.det :=
    (det_loopMatrix_eq_eval_symanzikU o hT x).symm ▸ hU.isUnit
  let q₀ := treeRouting ℝ M T o a p
  let b (i : (E(G) \ T : Set β)) := ∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • q₀ e
  let ℓ (i : (E(G) \ T : Set β)) := ∑ j, A⁻¹ i j • (-b j)
  have hmul (B D : Matrix (E(G) \ T : Set β) (E(G) \ T : Set β) ℝ)
      (v : (E(G) \ T : Set β) → M) (i : (E(G) \ T : Set β)) :
      ∑ j, B i j • (∑ k, D j k • v k) = ∑ k, (B * D) i k • v k := by
    simp only [smul_sum, smul_smul, Matrix.mul_apply, sum_smul]
    exact sum_comm
  have hone (i : (E(G) \ T : Set β)) (v : (E(G) \ T : Set β) → M) :
      ∑ j, (1 : Matrix _ _ ℝ) i j • v j = v i := by
    simp [Matrix.one_apply]
  have hb (v : (E(G) \ T : Set β) → M) (i : (E(G) \ T : Set β)) :
      ∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) •
        (loopRouting ℝ M o hT v + q₀) e = (∑ j, A i j • v j) + b i := by
    simp only [Pi.add_apply, smul_add, sum_add_distrib, fundamentalCycle_sum_loopRouting, A, b]
  refine ⟨loopRouting ℝ M o hT ℓ + q₀,
    ⟨loopRouting_add_treeRouting_mem_momentumRoutings hT hp ℓ, fun i => ?_⟩, ?_⟩
  · rw [hb]
    simp only [ℓ, hmul, Matrix.mul_nonsing_inv A hA, hone, neg_add_cancel]
  · rintro q ⟨hq, hcycle⟩
    rw [eq_loopRouting_add_treeRouting hT hq] at hcycle ⊢
    congr 2
    funext i
    have hc (j) : (∑ k, A j k • (q ∘ Set.inclusion Set.sdiff_subset) k) = -b j :=
      eq_neg_of_add_eq_zero_left ((hb _ j).symm.trans (hcycle j))
    simp only [ℓ, ← hc, hmul, Matrix.nonsing_inv_mul A hA, hone]

variable {Q : QuadraticForm ℝ M}

omit [Fintype L] in
/-- The weighted cycle equations are equivalent to stationarity of the weighted momentum
square along every independent loop, for every variation of that loop's momentum. -/
theorem forall_deriv_loop_eq_zero_iff_cycleSum_eq_zero (hT : G.IsSpanningForest T)
    (hQ : (QuadraticMap.associated Q).SeparatingLeft) (q : E(G) → M) :
    (∀ i : (E(G) \ T : Set β), ∀ v : M,
      lineDeriv ℝ (fun k : E(G) → M => ∑ e : E(G), x e * Q (k e)) q
        (fun e => fundamentalCycleMatrix o hT i e • v) = 0) ↔
      ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • q e = 0 := by
  have hderiv (i : (E(G) \ T : Set β)) (v : M) :
      lineDeriv ℝ (fun k : E(G) → M => ∑ e : E(G), x e * Q (k e)) q
        (fun e => fundamentalCycleMatrix o hT i e • v) =
        Q.polarBilin (∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • q e) v := by
    have hterm (e : E(G)) : HasDerivAt
        (fun t : ℝ => Q (q e + t • (fundamentalCycleMatrix o hT i e • v)))
        (Q.polarBilin (q e) (fundamentalCycleMatrix o hT i e • v)) 0 :=
      Q.hasLineDerivAt _ _
    have h := HasDerivAt.fun_sum (u := univ) fun e _ => (hterm e).const_mul (x e)
    simp only [lineDeriv, Pi.add_apply, Pi.smul_apply, h.deriv, map_sum, LinearMap.sum_apply]
    refine sum_congr rfl fun e _ => ?_
    simp only [← Int.cast_smul_eq_zsmul ℝ, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  simp only [hderiv, ← QuadraticMap.two_nsmul_associated ℝ Q, two_nsmul, LinearMap.add_apply,
    ← two_mul, mul_eq_zero, two_ne_zero, false_or]
  exact ⟨fun h i => hQ _ (h i), fun h i v => by rw [h i, map_zero, LinearMap.zero_apply]⟩

/-- For a nondegenerate momentum square and `U ≠ 0`, there is a unique routing at which
the weighted momentum quadratic has zero derivative in every loop momentum. -/
theorem existsUnique_momentumRouting_deriv_loop_eq_zero (hT : G.IsSpanningForest T)
    (hQ : (QuadraticMap.associated Q).SeparatingLeft)
    (hp : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty)
    (hU : eval x (symanzikU ℝ G) ≠ 0) :
    ∃! q : E(G) → M, q ∈ momentumRoutings ℝ o a p ∧
      ∀ i : (E(G) \ T : Set β), ∀ v : M,
        lineDeriv ℝ (fun k : E(G) → M => ∑ e : E(G), x e * Q (k e)) q
          (fun e => fundamentalCycleMatrix o hT i e • v) = 0 := by
  simpa only [forall_deriv_loop_eq_zero_iff_cycleSum_eq_zero hT hQ] using
    (existsUnique_momentumRouting_cycleSum_eq_zero (o := o) hT hp hU)

variable [Finite V(G)] {m : β → ℝ}

private theorem isParametricLandauSolution_iff_onShell (hG : G.Connected)
    (hT : G.IsSpanningForest T) (hU : eval x (symanzikU ℝ G) ≠ 0)
    {q : E(G) → M} (hq : q ∈ momentumRoutings ℝ o a p)
    (hcycle : ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • q e = 0) :
    IsParametricLandauSolution Q m a p x ↔
      (x ∘ (Subtype.val : E(G) → β)) ≠ 0 ∧
        ∀ e : E(G), x e * (Q (q e) - m e ^ 2) = 0 := by
  classical
  let P : MvPolynomial β ℝ := ∑ e : E(G), X e.val * C ((-Q) (q e) + m e ^ 2)
  let U := symanzikU ℝ G
  have ⟨hF, hFd⟩ := eval_symanzikF_and_pderiv_eq_of_cycleSum_eq_zero hG hT hq (-Q) m x hcycle
  have hval : eval x (symanzikF G (-Q) a p m) = eval x U * eval x P :=
    hF.trans (map_mul (eval x) U P)
  have hPd (e : E(G)) : eval x (pderiv e.val P) = m e ^ 2 - Q (q e) := by
    have hterm (f : E(G)) : eval x (pderiv e.val (X f.val * C ((-Q) (q f) + m f ^ 2))) =
        if e = f then m e ^ 2 - Q (q e) else 0 := by
      by_cases h : e = f
      · subst f
        simp [Derivation.leibniz, sub_eq_add_neg, add_comm]
      · have hv : f.val ≠ e.val := fun he => h (Subtype.ext he.symm)
        simp [h, Derivation.leibniz, pderiv_X_of_ne hv]
    simp only [P, map_sum, hterm, sum_ite_eq, mem_univ, ite_true]
  have hderiv (hP : eval x P = 0) (e : E(G)) :
      eval x (pderiv e.val (symanzikF G (-Q) a p m)) = eval x U * (m e ^ 2 - Q (q e)) := by
    have hright : eval x (pderiv e.val (symanzikF G (-Q) a p m)) =
        eval x (pderiv e.val (U * P)) := hFd e.val
    rw [hright]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hP, hPd, zero_mul, add_zero]
  have hPu : eval x U ≠ 0 := hU
  constructor
  · rintro ⟨hne, hz, hd⟩
    have hP : eval x P = 0 := (mul_eq_zero.mp (hval.symm.trans hz)).resolve_left hPu
    refine ⟨hne, fun e => ?_⟩
    have he := hd e
    rw [hderiv hP, mul_left_comm, mul_eq_zero, or_iff_right hPu, ← neg_sub, mul_neg,
      neg_eq_zero] at he
    exact he
  · rintro ⟨hne, hd⟩
    have hP : eval x P = 0 := by
      simp only [P, map_sum, map_mul, eval_X, eval_C]
      refine sum_eq_zero fun e _ => ?_
      calc
        x e * ((-Q) (q e) + m e ^ 2) = -(x e * (Q (q e) - m e ^ 2)) := by
          simp only [neg_apply]
          ring
        _ = 0 := by simp [hd e]
    refine ⟨hne, by rw [hval, hP, mul_zero], fun e => ?_⟩
    rw [hderiv hP, mul_left_comm, ← neg_sub, mul_neg, hd, neg_zero, mul_zero]

/-- **First-type Landau equivalence.** A parameter vector with `U ≠ 0` solves the
parametric equations if and only if it extends to a unique momentum-form solution
with the same multipliers. This includes the faces of the nonnegative simplex.
For a nondegenerate momentum square, the routing is the unique critical point described by
`existsUnique_momentumRouting_deriv_loop_eq_zero`. -/
theorem isParametricLandauSolution_iff_existsUnique_isLandauSolution (hG : G.Connected)
    (hT : G.IsSpanningForest T) (hp : ∑ l, p l = 0)
    (hU : eval x (symanzikU ℝ G) ≠ 0) :
    IsParametricLandauSolution Q m a p x ↔
      ∃! q, IsLandauSolution o Q (m ∘ Subtype.val) a p (x ∘ Subtype.val) q := by
  have hconserved : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty :=
    (nonempty_momentumRoutings_iff_of_connected hG).mpr hp
  obtain ⟨q, ⟨hq, hc⟩, huniq⟩ :=
    existsUnique_momentumRouting_cycleSum_eq_zero (o := o) hT
      hconserved hU
  have hloop (v : E(G) → M) (i : (E(G) \ T : Set β)) :
      (∑ e, fundamentalCycleMatrix o hT i e • x e • v e) =
        ∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • v e := by
    exact sum_congr rfl fun e _ => by rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul]
  constructor
  · intro h
    obtain ⟨hne, hon⟩ := (isParametricLandauSolution_iff_onShell hG hT hU hq hc).mp h
    refine ⟨q, (isLandauSolution_iff_fundamentalCycleMatrix hT).mpr
      ⟨hq, hne, hon, fun i => (hloop q i).trans (hc i)⟩, fun v hv => ?_⟩
    obtain ⟨hr, _, _, hl⟩ := (isLandauSolution_iff_fundamentalCycleMatrix hT).mp hv
    exact huniq v ⟨hr, fun i => (hloop v i).symm.trans (hl i)⟩
  · rintro ⟨v, hv, _⟩
    obtain ⟨hr, hn, ho, hl⟩ := (isLandauSolution_iff_fundamentalCycleMatrix hT).mp hv
    exact (isParametricLandauSolution_iff_onShell hG hT hU hr
      (fun i => (hloop v i).symm.trans (hl i))).mpr ⟨hn, ho⟩

omit [Fintype E(G)] [DecidableEq V(G)] in
/-- The projective equations are invariant under a common nonzero rescaling
of the multipliers. This allows normalization on the nonnegative simplex. -/
theorem isParametricLandauSolution_smul_iff [Finite E(G)] {t : ℝ} (ht : t ≠ 0) :
    IsParametricLandauSolution Q m a p (t • x) ↔ IsParametricLandauSolution Q m a p x := by
  have hF := symanzikF_isHomogeneous (-Q) a p m
  have hd (e : β) := hF.pderiv (i := e)
  have hrestriction : (t • x) ∘ (Subtype.val : E(G) → β) =
      t • (x ∘ Subtype.val) := rfl
  simp only [isParametricLandauSolution_iff, hrestriction, smul_ne_zero_iff_right ht,
    hF.eval_smul, (hd _).eval_smul, Pi.smul_apply, smul_eq_mul, mul_eq_zero,
    pow_ne_zero _ ht, false_or, mul_ne_zero_iff_left ht]

end EpsilonEridani.QFT.PerturbationTheory.Infrared
