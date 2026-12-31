/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Landau.MomentumForm
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanIntegrals.SecondSymanzik.Stationary
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.PDeriv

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

open Finset Graph MvPolynomial

namespace EpsilonEridani.QFT.PerturbationTheory.Infrared

open FeynmanIntegrals

variable {α β L M : Type*} {G : Graph α β} {T : Set β} {o : G.Orientation}
  [Fintype L] [AddCommGroup M] [Module ℝ M]

/-- The projective parametric Landau equations on a finite edge set for the convention `Q`
(`q² - m²` in the inverse propagator). The second Symanzik polynomial uses `-Q` so that
its mass term has the same sign as in the Euclidean representation. The zero and
complementarity equations are stated before simplex normalization. -/
def IsParametricLandauSolution (Q : QuadraticForm ℝ M) (m : β → ℝ)
    (a : L → V(G)) (p : L → M) (x : β → ℝ) : Prop :=
  Finite E(G) ∧ (x ∘ (Subtype.val : E(G) → β)) ≠ 0 ∧ eval x (symanzikF G (-Q) a p m) = 0 ∧
    ∀ e : E(G), x e * eval x (pderiv e.val (symanzikF G (-Q) a p m)) = 0

/-- On a finite edge set, a nonzero edge-weight family satisfies the parametric equations when
`F` vanishes and its partial derivatives vanish on every edge of nonzero weight. -/
theorem isParametricLandauSolution_iff [Finite E(G)] {Q : QuadraticForm ℝ M} {m : β → ℝ}
    {a : L → V(G)} {p : L → M} {x : β → ℝ} :
    IsParametricLandauSolution Q m a p x ↔
      (x ∘ (Subtype.val : E(G) → β)) ≠ 0 ∧ eval x (symanzikF G (-Q) a p m) = 0 ∧
        ∀ e : E(G), x e ≠ 0 → eval x (pderiv e.val (symanzikF G (-Q) a p m)) = 0 := by
  simp only [IsParametricLandauSolution, ‹Finite E(G)›, true_and, mul_eq_zero, or_iff_not_imp_left]

variable {Q : QuadraticForm ℝ M} {m : β → ℝ} {a : L → V(G)} {p : L → M} {x : β → ℝ}

/-- The parametric Landau equations depend only on the masses and weights on the edges of `G`. -/
theorem isParametricLandauSolution_congr [Finite E(G)] {m' x' : β → ℝ}
    (hm : Set.EqOn m m' E(G)) (hx : Set.EqOn x x' E(G)) :
    IsParametricLandauSolution Q m a p x ↔ IsParametricLandauSolution Q m' a p x' := by
  have hmF : symanzikF G (-Q) a p m = symanzikF G (-Q) a p m' := by
    rw [symanzikF_def, symanzikF_def]
    congr 2
    exact finsum_mem_congr rfl fun e he => by rw [hm he]
  have hxE : x ∘ (Subtype.val : E(G) → β) = x' ∘ Subtype.val :=
    funext fun e => hx e.property
  have heval {P : MvPolynomial β ℝ} (hP : ↑P.vars ⊆ E(G)) : eval x P = eval x' P :=
    eval₂Hom_congr' rfl (fun _ hi _ => hx (hP hi)) rfl
  have hvars := vars_symanzikF_subset_edgeSet (-Q) a p m'
  have hderiv (e : E(G)) :
      eval x (pderiv e.val (symanzikF G (-Q) a p m')) =
        eval x' (pderiv e.val (symanzikF G (-Q) a p m')) :=
    heval fun _ hi => hvars (vars_pderiv_subset _ _ hi)
  simp only [IsParametricLandauSolution, hxE, hmF, heval hvars, hderiv,
    fun e : E(G) => hx e.property]

variable [Fintype E(G)] [DecidableEq V(G)]

private theorem fundamentalCycle_sum_smul_eq_zero_iff (hT : G.IsSpanningForest T)
    (q : E(G) → M) :
    (∀ i, ∑ e, fundamentalCycleMatrix o hT i e • x e • q e = 0) ↔
      ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • q e = 0 := by
  simp only [← Int.cast_smul_eq_zsmul ℝ, smul_smul]

/-- At fixed weights with `U ≠ 0`, two momentum-form Landau solutions have the same routing. -/
theorem IsLandauSolution.eq_of_eval_symanzikU_ne_zero {mE : E(G) → ℝ} {q r : E(G) → M}
    (hq : IsLandauSolution o Q mE a p (x ∘ Subtype.val) q)
    (hr : IsLandauSolution o Q mE a p (x ∘ Subtype.val) r)
    (hU : eval x (symanzikU ℝ G) ≠ 0) : q = r := by
  obtain ⟨T, hT⟩ := G.exists_isSpanningForest
  have huniq := existsUnique_momentumRouting_sum_smul_eq_zero hT
    ⟨q, hq.mem_momentumRoutings⟩ hU
  have hstationary {v : E(G) → M} (h : IsLandauSolution o Q mE a p (x ∘ Subtype.val) v) :
      v ∈ momentumRoutings ℝ o a p ∧
        ∀ i, ∑ e, (fundamentalCycleMatrix o hT i e * x e : ℝ) • v e = 0 := by
    obtain ⟨hv, _, _, hl⟩ := (isLandauSolution_iff_fundamentalCycleMatrix hT).mp h
    exact ⟨hv, (fundamentalCycle_sum_smul_eq_zero_iff hT v).mp hl⟩
  exact huniq.unique (hstationary hq) (hstationary hr)

variable [Finite V(G)]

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
  have ⟨hF, hFd⟩ := eval_symanzikF_and_pderiv_eq_of_sum_smul_eq_zero hG hT hq (-Q) m x hcycle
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
  · rintro ⟨_, hne, hz, hd⟩
    have hP : eval x P = 0 := (mul_eq_zero.mp (hval.symm.trans hz)).resolve_left hPu
    refine ⟨hne, fun e => ?_⟩
    have he := hd e
    rw [hderiv hP] at he
    have hz : eval x U * (x e * (Q (q e) - m e ^ 2)) = 0 := by
      linear_combination -he
    exact (mul_eq_zero.mp hz).resolve_left hPu
  · rintro ⟨hne, hd⟩
    have hP : eval x P = 0 := by
      simp only [P, map_sum, map_mul, eval_X, eval_C]
      refine sum_eq_zero fun e _ => ?_
      calc
        x e * ((-Q) (q e) + m e ^ 2) = -(x e * (Q (q e) - m e ^ 2)) := by
          simp only [neg_apply]
          ring
        _ = 0 := by simp [hd e]
    refine ⟨inferInstance, hne, by rw [hval, hP, mul_zero], fun e => ?_⟩
    rw [hderiv hP]
    linear_combination -(eval x U) * hd e

/-- At weights with `U ≠ 0`, a momentum-form Landau solution on a connected graph
gives a parametric Landau solution at the same weights. -/
theorem IsLandauSolution.isParametricLandauSolution {q : E(G) → M}
    (h : IsLandauSolution o Q (m ∘ Subtype.val) a p (x ∘ Subtype.val) q)
    (hG : G.Connected) (hU : eval x (symanzikU ℝ G) ≠ 0) :
    IsParametricLandauSolution Q m a p x := by
  obtain ⟨T, hT⟩ := G.exists_isSpanningForest
  obtain ⟨hr, hn, ho, hl⟩ := (isLandauSolution_iff_fundamentalCycleMatrix hT).mp h
  exact (isParametricLandauSolution_iff_onShell hG hT hU hr
    ((fundamentalCycle_sum_smul_eq_zero_iff hT q).mp hl)).mpr ⟨hn, ho⟩

/-- **First-type Landau equivalence.** A parameter vector with `U ≠ 0` solves the
parametric equations if and only if it extends to a unique momentum-form solution
with the same multipliers. This includes the faces of the nonnegative simplex.
For a nondegenerate momentum square, the routing is the unique critical point described by
`existsUnique_momentumRouting_lineDeriv_loop_eq_zero`. -/
theorem isParametricLandauSolution_iff_existsUnique_isLandauSolution (hG : G.Connected)
    (hp : ∑ l, p l = 0) (hU : eval x (symanzikU ℝ G) ≠ 0) :
    IsParametricLandauSolution Q m a p x ↔
      ∃! q, IsLandauSolution o Q (m ∘ Subtype.val) a p (x ∘ Subtype.val) q := by
  constructor
  · intro h
    obtain ⟨T, hT⟩ := G.exists_isSpanningForest
    have hconserved : (momentumRoutings ℝ o a p : Set (E(G) → M)).Nonempty :=
      (nonempty_momentumRoutings_iff_of_connected hG).mpr hp
    obtain ⟨q, hq, hc⟩ :=
      (existsUnique_momentumRouting_sum_smul_eq_zero hT hconserved hU).exists
    obtain ⟨hne, hon⟩ := (isParametricLandauSolution_iff_onShell hG hT hU hq hc).mp h
    have hq' := (isLandauSolution_iff_fundamentalCycleMatrix hT).mpr
      ⟨hq, hne, hon, (fundamentalCycle_sum_smul_eq_zero_iff hT q).mpr hc⟩
    exact ⟨q, hq', fun _ hv => hv.eq_of_eval_symanzikU_ne_zero hq' hU⟩
  · rintro ⟨q, hq, _⟩
    exact hq.isParametricLandauSolution hG hU

omit [Fintype E(G)] [DecidableEq V(G)] in
/-- The projective equations are invariant under a common nonzero rescaling
of the multipliers. This allows normalization on the nonnegative simplex. -/
@[simp]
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
