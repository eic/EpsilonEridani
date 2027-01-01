/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Theorems.Framework.Collinear
import EpsilonEridani.QFT.Factorization.Convolution.Matrix

/-!
# The coefficient functionals determine the parton densities

Fix a family of observables `a : A` with coefficient series `C a k i Q`, for instance several
structure functions or the same structure function on several targets. The factorised
expression of observable `a` at order `n` is the Cauchy sum
`orderConvolution (C a) f n x Q = ∑_{k + l = n} ∑ᵢ (C a k i Q) ⊗ f l i`. This module proves that
these sums determine the densities `f l i`, given the coefficient functionals, as soon as the
leading-order map `v ↦ ((a, x) ↦ ∑ᵢ (C a 0 i Q) ⊗ vᵢ)` is injective on densities on `(0, 1]`.

The reason is again that the Cauchy sum is triangular in the order. At order `n` the density of
order `n` meets only the order-zero coefficient functionals, and every other term involves
densities of order `l < n` (`orderConvolution_eq_sum_add_sum_range`). By induction on the order
those agree, so the leading-order map takes the same value on the two order-`n` densities. No
linearity of the coefficient functionals is used: the lower-order terms are equal, not merely
close, and are cancelled additively. Conversely, determining every density series through
order `N` forces the leading-order map to be injective
(`forall_le_orderConvolution_eq_imp_eqOn_iff_leadingOrderInjective`): two flavour vectors with
the same leading-order image, placed at order `N`, give the same factorised expressions.

For the Born coefficient functionals `w a i δ(1 - z)` the leading-order map is pointwise in
`x`, and it is injective exactly when the matrix `w` of Born weights is injective on flavour
vectors (`leadingOrderInjective_deltaAtOne_iff`). For electromagnetic deep-inelastic scattering on
a proton and a neutron in a model with the two light flavours related by isospin, `w` is
`!![e_u², e_d²; e_d², e_u²]`, which is injective since `e_u² ≠ e_d²`
(`leadingOrderInjective_deltaAtOne_isospin_iff`). With equal Born weights the densities are not
determined: when only the Born term is present, injectivity of `w` is also necessary at all
orders (`forall_orderConvolution_deltaAtOne_eq_imp_eqOn_iff_mulVec_injective`), an instance of
the necessity of leading-order injectivity at all orders whenever the coefficient functionals of
positive order vanish (`forall_orderConvolution_eq_imp_eqOn_iff_leadingOrderInjective`). This is
why the down and strange quarks, of equal charge, are not separated by the Born term of inclusive
electromagnetic structure functions.

The injectivity in question is that of the map from densities to the whole continuum of
observables indexed by `(a, x)`. Finitely many bounded linear measurements of a density are never
injective on a space of densities of infinite dimension,
`EpsilonEridani.QFT.Scattering.DIS.Inference.Identifiability.not_finiteDimensional_blindSubspace`;
the uniqueness here is that of the densities as functions, given the factorised expressions at
every `x ∈ (0, 1]`.

## Main definitions

* `LeadingOrderInjective C₀`: the leading-order map of the order-zero coefficient functionals
  `C₀ a i` determines a flavour vector of densities on `(0, 1]`.

## Main results

* `forall_le_orderConvolution_eq_iff`: when the leading-order map is injective, two density
  series give the same factorised expressions of every observable through order `N` on `(0, 1]`
  exactly when they agree on `(0, 1]` through order `N`. `forall_orderConvolution_eq_iff` is the
  all-orders form.
* `leadingOrderInjective_deltaAtOne_iff`: for Born coefficient functionals the condition is
  injectivity of the matrix of Born weights; `leadingOrderInjective_deltaAtOne_isospin_iff` is the
  two-target, two-flavour case.
* `forall_le_orderConvolution_eq_imp_eqOn_iff_leadingOrderInjective`: the factorised expressions
  determine all density series through order `N` exactly when the leading-order map is injective.
  `forall_orderConvolution_eq_imp_eqOn_iff_leadingOrderInjective` is the all-orders form when the
  coefficient functionals of positive order vanish.
* `forall_orderConvolution_deltaAtOne_eq_imp_eqOn_iff_mulVec_injective`: when only the Born term
  is present, the factorised expressions determine the densities exactly when the matrix of Born
  weights is injective.

## Implementation notes

The statement is exact and at a fixed value of the scale `Q`: equal factorised expressions give
equal densities. It is not a statement about `FactorizesToAllOrders`, in which the factorised
expressions agree with the observables only up to a `PowerSuppressed` remainder. Uniqueness of
the densities up to such remainders needs bounds on the coefficient functionals of positive
order, which `CoefficientFunctional` does not carry.

## References

* J. C. Collins, D. E. Soper and G. Sterman, *Factorization of hard processes in QCD*,
  Adv. Ser. Direct. High Energy Phys. 5 (1989) 1, §§1–4.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 8.
-/

public section

noncomputable section

open Set Finset

namespace EpsilonEridani.QFT.Factorization

open CoefficientFunctional

variable {A Flavor : Type*} [Fintype Flavor]

/-- The leading-order map `v ↦ ((a, x) ↦ ∑ᵢ (C₀ a i) ⊗ vᵢ)` of the order-zero coefficient
functionals `C₀ a i` of a family of observables `a : A` is injective on flavour vectors of
densities on `(0, 1]`: two flavour vectors with the same image at every `x ∈ (0, 1]` agree on
`(0, 1]`. For Born coefficient functionals this is injectivity of the matrix of Born weights
(`leadingOrderInjective_deltaAtOne_iff`). -/
def LeadingOrderInjective (C₀ : A → Flavor → CoefficientFunctional) : Prop :=
  ∀ v v' : Flavor → ℝ → ℝ,
    (∀ a, ∀ x ∈ Ioc (0 : ℝ) 1, ∑ i, convolve (C₀ a i) (v i) x = ∑ i, convolve (C₀ a i) (v' i) x) →
      ∀ i, EqOn (v i) (v' i) (Ioc 0 1)

/-- Defining property of `LeadingOrderInjective`. -/
theorem leadingOrderInjective_iff {C₀ : A → Flavor → CoefficientFunctional} :
    LeadingOrderInjective C₀ ↔ ∀ v v' : Flavor → ℝ → ℝ,
      (∀ a, ∀ x ∈ Ioc (0 : ℝ) 1,
        ∑ i, convolve (C₀ a i) (v i) x = ∑ i, convolve (C₀ a i) (v' i) x) →
        ∀ i, EqOn (v i) (v' i) (Ioc 0 1) :=
  Iff.rfl

/-- **The leading order of the Born term.** For the Born coefficient functionals
`w a i δ(1 - z)`, the leading-order map is injective on densities exactly when the matrix `w` of
Born weights is injective on flavour vectors. -/
theorem leadingOrderInjective_deltaAtOne_iff (w : Matrix A Flavor ℝ) :
    LeadingOrderInjective (fun a i => deltaAtOne (w a i)) ↔ Function.Injective w.mulVec := by
  have hsum : ∀ (v : Flavor → ℝ → ℝ) {x : ℝ}, x ≤ 1 → ∀ a,
      ∑ i, convolve (deltaAtOne (w a i)) (v i) x = w.mulVec (fun i => v i x) a := fun v x hx a => by
    simpa only [convolveKernelMatrix_apply, Matrix.map_apply] using
      convolveKernelMatrix_map_deltaAtOne w v a hx
  constructor
  · intro h u u' huu'
    funext i
    refine h (fun i _ => u i) (fun i _ => u' i) (fun a x hx => ?_) i
      (right_mem_Ioc.mpr zero_lt_one)
    rw [hsum _ hx.2, hsum _ hx.2]
    exact congrFun huu' a
  · intro hw v v' hv i x hx
    have hvx : w.mulVec (fun j => v j x) = w.mulVec (fun j => v' j x) := funext fun a => by
      rw [← hsum _ hx.2, ← hsum _ hx.2]
      exact hv a x hx
    exact congrFun (hw hvx) i

/-- **Two targets related by isospin.** With Born weights `p, q` on the two flavours of the first
target and `q, p` on those of the second, the leading-order map is injective exactly when
`p ^ 2 ≠ q ^ 2`. For electromagnetic deep-inelastic scattering on a proton and a neutron with
the up and down quarks, `p = 4 / 9` and `q = 1 / 9`. -/
theorem leadingOrderInjective_deltaAtOne_isospin_iff (p q : ℝ) :
    LeadingOrderInjective (fun a i => deltaAtOne (!![p, q; q, p] a i)) ↔ p ^ 2 ≠ q ^ 2 := by
  rw [leadingOrderInjective_deltaAtOne_iff, Matrix.mulVec_injective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  simp [Matrix.det_fin_two_of, sub_eq_zero, sq]

/-- The proton and the neutron separate the up and down quark densities at leading order. -/
example : LeadingOrderInjective
    (fun a i => deltaAtOne (!![4 / 9, 1 / 9; 1 / 9, 4 / 9] a i : ℝ)) := by
  rw [leadingOrderInjective_deltaAtOne_isospin_iff]
  norm_num

variable {C : A → ℕ → Flavor → ℝ → CoefficientFunctional} {f g : ℕ → Flavor → ℝ → ℝ → ℝ}
  {Q : ℝ}

/-- **The coefficient functionals determine the densities through a given order.** When the
leading-order map of the order-zero coefficient functionals at scale `Q` is injective, two density
series give the same factorised expressions of every observable through order `N` at every
`x ∈ (0, 1]` exactly when they agree on `(0, 1]` through order `N`. -/
theorem forall_le_orderConvolution_eq_iff (hC : LeadingOrderInjective fun a i => C a 0 i Q)
    {N : ℕ} :
    (∀ a, ∀ n ≤ N, ∀ x ∈ Ioc (0 : ℝ) 1,
      orderConvolution (C a) f n x Q = orderConvolution (C a) g n x Q) ↔
      ∀ n ≤ N, ∀ i, EqOn (fun x => f n i x Q) (fun x => g n i x Q) (Ioc 0 1) := by
  constructor
  · intro h n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      refine hC _ _ fun a x hx => ?_
      have hlow : ∑ l ∈ range n, ∑ i, convolve (C a (n - l) i Q) (fun z => f l i z Q) x =
          ∑ l ∈ range n, ∑ i, convolve (C a (n - l) i Q) (fun z => g l i z Q) x :=
        sum_congr rfl fun l hl => sum_congr rfl fun i _ => convolve_congr_of_eqOn _
          (ih l (mem_range.mp hl) ((mem_range.mp hl).le.trans hn) i) hx.1
      have hn' := h a n hn x hx
      rw [orderConvolution_eq_sum_add_sum_range, orderConvolution_eq_sum_add_sum_range, hlow]
        at hn'
      exact add_right_cancel hn'
  · intro h a n hn x hx
    exact orderConvolution_congr_of_eqOn _ (fun l hl i => h l (hl.trans hn) i) hx.1

/-- **The coefficient functionals determine the densities.** When the leading-order map of the
order-zero coefficient functionals at scale `Q` is injective, two density series give the same
factorised expressions of every observable at every order and every `x ∈ (0, 1]` exactly when
they agree on `(0, 1]` at every order. -/
theorem forall_orderConvolution_eq_iff (hC : LeadingOrderInjective fun a i => C a 0 i Q) :
    (∀ a n, ∀ x ∈ Ioc (0 : ℝ) 1,
      orderConvolution (C a) f n x Q = orderConvolution (C a) g n x Q) ↔
      ∀ n i, EqOn (fun x => f n i x Q) (fun x => g n i x Q) (Ioc 0 1) := by
  refine ⟨fun h n => ?_, fun h a n => ?_⟩
  · exact (forall_le_orderConvolution_eq_iff hC (N := n)).mp (fun a m _ => h a m) n le_rfl
  · exact (forall_le_orderConvolution_eq_iff hC (N := n)).mpr (fun m _ => h m) a n le_rfl

/-- **Injectivity of the leading-order map is necessary.** The factorised expressions of the
observables through order `N` on `(0, 1]` determine every density series on `(0, 1]` through
order `N` exactly when the leading-order map of the order-zero coefficient functionals at scale
`Q` is injective. -/
theorem forall_le_orderConvolution_eq_imp_eqOn_iff_leadingOrderInjective {N : ℕ} :
    (∀ f g : ℕ → Flavor → ℝ → ℝ → ℝ,
      (∀ a, ∀ n ≤ N, ∀ x ∈ Ioc (0 : ℝ) 1,
        orderConvolution (C a) f n x Q = orderConvolution (C a) g n x Q) →
        ∀ n ≤ N, ∀ i, EqOn (fun x => f n i x Q) (fun x => g n i x Q) (Ioc 0 1)) ↔
      LeadingOrderInjective fun a i => C a 0 i Q := by
  refine ⟨fun h v v' hv => ?_, fun hC f g => (forall_le_orderConvolution_eq_iff hC).mp⟩
  have key := h (fun n i z _ => if n = N then v i z else 0)
    (fun n i z _ => if n = N then v' i z else 0) (fun a n hn x hx => ?_) N le_rfl
  · simpa using key
  rw [orderConvolution_eq_sum_add_sum_range, orderConvolution_eq_sum_add_sum_range]
  congr 1
  · rcases hn.eq_or_lt with rfl | hn
    · simpa using hv a x hx
    · simp [hn.ne]
  · exact sum_congr rfl fun l hl => by simp [((mem_range.mp hl).trans_le hn).ne]

/-- **Injectivity of the leading-order map is necessary at all orders.** When the coefficient
functionals of positive order vanish at scale `Q`, the factorised expressions of the observables
at every order on `(0, 1]` determine every density series on `(0, 1]` exactly when the
leading-order map of the order-zero coefficient functionals at scale `Q` is injective. -/
theorem forall_orderConvolution_eq_imp_eqOn_iff_leadingOrderInjective
    (hC : ∀ a k i, C a (k + 1) i Q = 0) :
    (∀ f g : ℕ → Flavor → ℝ → ℝ → ℝ,
      (∀ a n, ∀ x ∈ Ioc (0 : ℝ) 1,
        orderConvolution (C a) f n x Q = orderConvolution (C a) g n x Q) →
        ∀ n i, EqOn (fun x => f n i x Q) (fun x => g n i x Q) (Ioc 0 1)) ↔
      LeadingOrderInjective fun a i => C a 0 i Q := by
  refine ⟨fun h v v' hv => ?_, fun hC' f g => (forall_orderConvolution_eq_iff hC').mp⟩
  have key := h (fun n i z _ => if n = 0 then v i z else 0)
    (fun n i z _ => if n = 0 then v' i z else 0) (fun a n x hx => ?_) 0
  · simpa using key
  rw [orderConvolution_eq_sum_add_sum_range, orderConvolution_eq_sum_add_sum_range]
  congr 1
  · rcases n with _ | n
    · simpa using hv a x hx
    · simp
  · -- every coefficient functional meeting a density of order `l < n` has positive order
    refine sum_congr rfl fun l hl => sum_congr rfl fun i _ => ?_
    rw [show n - l = n - l - 1 + 1 by have := mem_range.mp hl; omega, hC, convolve_zero,
      convolve_zero]

/-- **The Born term alone.** When only the Born coefficient functionals `w a i δ(1 - z)` are
present, the factorised expressions of the observables on `(0, 1]` determine every density series
on `(0, 1]` exactly when the matrix `w` of Born weights is injective on flavour vectors. -/
theorem forall_orderConvolution_deltaAtOne_eq_imp_eqOn_iff_mulVec_injective
    (w : Matrix A Flavor ℝ) :
    (∀ (f g : ℕ → Flavor → ℝ → ℝ → ℝ) (Q : ℝ),
      (∀ a n, ∀ x ∈ Ioc (0 : ℝ) 1,
        orderConvolution (fun k i _ => if k = 0 then deltaAtOne (w a i) else 0) f n x Q =
          orderConvolution (fun k i _ => if k = 0 then deltaAtOne (w a i) else 0) g n x Q) →
        ∀ n i, EqOn (fun x => f n i x Q) (fun x => g n i x Q) (Ioc 0 1)) ↔
      Function.Injective w.mulVec := by
  have hiff := fun Q : ℝ => forall_orderConvolution_eq_imp_eqOn_iff_leadingOrderInjective
    (C := fun a k i _ => if k = 0 then deltaAtOne (w a i) else 0) (Q := Q) fun _ _ _ => by simp
  simp only [↓reduceIte, leadingOrderInjective_deltaAtOne_iff] at hiff
  exact ⟨fun h => (hiff 0).mp fun f g => h f g 0, fun hw f g Q => (hiff Q).mpr hw f g⟩

end EpsilonEridani.QFT.Factorization
