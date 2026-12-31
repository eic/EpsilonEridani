/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Theorems.Framework.Collinear
import EpsilonEridani.Mathematics.Logic.Function.DependsOn

/-!
# Partonic collinear factorisation and the uniqueness of coefficient functionals

In a partonic process the target is an on-shell parton `j`, and the density of a parton `i` in
it is not a function of the momentum fraction but a coefficient functional: at order zero it is
`δᵢⱼ δ(1 - z)`, and at higher orders it contains the plus distributions of the splitting
kernels, with coefficients fixed by the factorisation scheme. The partonic observable at order
`n` is then the Cauchy sum `∑_{k + l = n} ∑ᵢ Cₖ,ᵢ ⋆ Dₗ,ᵢⱼ`, with `⋆` the product
`CoefficientFunctional.conv` of two functionals. This module defines that sum,
`partonicOrderConvolution`, and proves that it determines the coefficient functionals.

The reason is that the sum is triangular in the order. Since the order-zero density is
`δᵢⱼ δ(1 - z)` and `δ(1 - z)` is the unit of `⋆`, the order-`n` sum is `Cₙ,ⱼ` plus terms
involving only `Cₖ` with `k < n`. The coefficient functionals are therefore obtained by
recursive subtraction of the partonic densities from the partonic observables,
`Cₙ,ⱼ = Fₙ,ⱼ - ∑_{k < n} ∑ᵢ Cₖ,ᵢ ⋆ Dₙ₋ₖ,ᵢⱼ`; this is `partonicCoefficient F D`. Every
coefficient series vanishing on the zero test function that reproduces `F` through order `N`
agrees with it through order `N`. In particular, once the scheme fixes the partonic densities,
two coefficient series vanishing on the zero test function that give the same partonic
observables are equal. At one loop the recursion is the familiar
`C₁,ⱼ = F₁,ⱼ - ∑ᵢ F₀,ᵢ ⋆ D₁,ᵢⱼ`.

The recursion alone constrains nothing: when the densities of positive order vanish on the zero
test function, every partonic series `F` vanishing there is reproduced by exactly one coefficient
series vanishing there. The physical content of a factorisation theorem is that these subtracted
coefficient functionals are finite at the physical dimension and are the same ones that appear
in the hadronic formula `FactorizesToAllOrders`. What is proved here is that no other choice is
possible.

The last section connects the partonic sum with the hadronic formula. Folded with a density `g` of
the parton `j`, which may be off shell, the partonic sum is the collinear sum `orderConvolution`
with the densities `D l i j ⊗ g`. Observables that are exactly partonic sums therefore factorise
uniformly in the target.

## Main definitions

* `partonicOrderConvolution C D n j`: the order-`n` Cauchy sum
  `∑_{(k, l) ∈ antidiagonal n} ∑ᵢ conv (C k i) (D l i j)` of coefficient functionals `C k i`
  with partonic densities `D l i j`, the density of parton `i` in parton `j`.
* `partonicCoefficient F D n j`: the order-`n` coefficient functional obtained from the
  partonic observables `F` by recursive subtraction of the densities `D`.

## Main results

* `partonicOrderConvolution_eq_add_sum_range`: when the order-zero density is
  `δᵢⱼ δ(1 - z)` and the order-`n` coefficient functionals vanish on the zero test function,
  the order-`n` sum is `C n j` plus the terms of lower order in `C`.
* `forall_le_partonicOrderConvolution_eq_iff`: a coefficient series vanishing on the zero test
  function reproduces `F` through order `N` if and only if it is `partonicCoefficient F D`
  through order `N`. `forall_partonicOrderConvolution_eq_iff` is the all-orders form.
* `eq_of_forall_le_partonicOrderConvolution_eq`, `eq_of_forall_partonicOrderConvolution_eq`:
  uniqueness of the coefficient functionals, through a given order and to all orders, given the
  partonic observables and the scheme.
* `partonicOrderConvolution_partonicCoefficient`: existence, when the observables and the
  densities of positive order vanish on the zero test function.
* `partonicCoefficient_induction`: an induction principle for the coefficient functionals, from
  which `partonicCoefficient_apply_zero` and `dependsOn_partonicCoefficient` (the coefficient
  functionals inherit the locality of the observables in the test function) follow.
* `convolve_partonicOrderConvolution`: the convolution of the partonic sum with a density `g` of the
  parton `j` is the collinear sum `orderConvolution` with the densities `D l i j ⊗ g`, under the
  support and homogeneity conditions of `CoefficientFunctional.convolve_conv`.
* `factorizesUniformly_partonicOrderConvolution`: under the same conditions, partonic observables
  that are exactly the partonic sums factorise uniformly in the target, without remainder.

## Implementation notes

`CoefficientFunctional` carries no linearity, so the normalisation `C k i 0 = 0` on the zero
test function is an explicit hypothesis. It holds for every linear functional, and in
particular for `ofRegular K`, `deltaAtOne c` and the plus distributions. It is needed for
uniqueness: the off-diagonal order-zero density is the zero functional, and `conv C 0` is the
constant functional with value `C 0` (`CoefficientFunctional.conv_zero_eq_const`). With two
flavours, the constant coefficient functionals with values `(a, b)` and `(b, a)` give the same
partonic sums. For the same reason `conv` is additive only in its left factor, so the
coefficient series do not form a power-series ring and the inversion of power series with
invertible constant term does not apply; the recursion is written out instead.

In the recursion and the uniqueness results only the order of the perturbative expansion is indexed.
The hard scale, the
factorisation scale and the kinematic variables are held fixed. A family depending on them, such
as the coefficient functionals `C k i Q` of `FactorizesToAllOrders`, is treated at each value of
them separately. The last section takes families depending on `Q`, with densities `D a` that may
also depend on the state `a` of the target, because `orderConvolution` and `FactorizesUniformly`
are statements about such families.

## References

* J. C. Collins, D. E. Soper and G. Sterman, *Factorization of hard processes in QCD*,
  Adv. Ser. Direct. High Energy Phys. 5 (1989) 1, §§1–4.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 8.
* G. Curci, W. Furmanski and R. Petronzio, *Evolution of parton densities beyond leading order:
  the non-singlet case*, Nucl. Phys. B 175 (1980) 27, §2.
-/

public section

noncomputable section

open Finset Finset.HasAntidiagonal

namespace EpsilonEridani.QFT.Factorization

open CoefficientFunctional

variable {Flavor : Type*} [Fintype Flavor]

/-- The order-`n` coefficient of the partonic collinear factorised expression for an incoming
parton `j`. `C k i` is the order-`k` coefficient functional of parton `i` and `D l i j` the
order-`l` density of parton `i` in parton `j`. Both are coefficient functionals, combined by the
product `CoefficientFunctional.conv`. -/
def partonicOrderConvolution (C : ℕ → Flavor → CoefficientFunctional)
    (D : ℕ → Flavor → Flavor → CoefficientFunctional) (n : ℕ) (j : Flavor) :
    CoefficientFunctional :=
  ∑ kl ∈ antidiagonal n, ∑ i, conv (C kl.1 i) (D kl.2 i j)

variable {C C' : ℕ → Flavor → CoefficientFunctional}
  {D : ℕ → Flavor → Flavor → CoefficientFunctional}

/-- The Cauchy sum defining `partonicOrderConvolution`. -/
theorem partonicOrderConvolution_def (C : ℕ → Flavor → CoefficientFunctional)
    (D : ℕ → Flavor → Flavor → CoefficientFunctional) (n : ℕ) (j : Flavor) :
    partonicOrderConvolution C D n j =
      ∑ kl ∈ antidiagonal n, ∑ i, conv (C kl.1 i) (D kl.2 i j) :=
  (rfl)

/-- At order zero the Cauchy sum reduces to the flavour sum of the order-zero coefficient
functionals times the order-zero densities. -/
@[simp]
theorem partonicOrderConvolution_zero_order (C : ℕ → Flavor → CoefficientFunctional)
    (D : ℕ → Flavor → Flavor → CoefficientFunctional) (j : Flavor) :
    partonicOrderConvolution C D 0 j = ∑ i, conv (C 0 i) (D 0 i j) := by
  simp [partonicOrderConvolution_def]

/-- A vanishing coefficient series gives vanishing partonic sums at every order. -/
@[simp]
theorem partonicOrderConvolution_zero_left (D : ℕ → Flavor → Flavor → CoefficientFunctional)
    (n : ℕ) (j : Flavor) : partonicOrderConvolution 0 D n j = 0 := by
  simp [partonicOrderConvolution_def]

/-- The partonic sum is additive in the coefficient series. -/
@[simp]
theorem partonicOrderConvolution_add_left (C C' : ℕ → Flavor → CoefficientFunctional)
    (D : ℕ → Flavor → Flavor → CoefficientFunctional) (n : ℕ) (j : Flavor) :
    partonicOrderConvolution (C + C') D n j =
      partonicOrderConvolution C D n j + partonicOrderConvolution C' D n j := by
  simp [partonicOrderConvolution_def, sum_add_distrib]

/-- Scaling the coefficient series scales the partonic sum at every order. -/
@[simp]
theorem partonicOrderConvolution_smul_left (a : ℝ) (C : ℕ → Flavor → CoefficientFunctional)
    (D : ℕ → Flavor → Flavor → CoefficientFunctional) (n : ℕ) (j : Flavor) :
    partonicOrderConvolution (a • C) D n j = a • partonicOrderConvolution C D n j := by
  simp [partonicOrderConvolution_def, smul_sum]

/-- Negating the coefficient series negates the partonic sum at every order. -/
@[simp]
theorem partonicOrderConvolution_neg_left (C : ℕ → Flavor → CoefficientFunctional)
    (D : ℕ → Flavor → Flavor → CoefficientFunctional) (n : ℕ) (j : Flavor) :
    partonicOrderConvolution (-C) D n j = -partonicOrderConvolution C D n j := by
  simp [partonicOrderConvolution_def]

/-- The partonic sum is subtractive in the coefficient series. -/
@[simp]
theorem partonicOrderConvolution_sub_left (C C' : ℕ → Flavor → CoefficientFunctional)
    (D : ℕ → Flavor → Flavor → CoefficientFunctional) (n : ℕ) (j : Flavor) :
    partonicOrderConvolution (C - C') D n j =
      partonicOrderConvolution C D n j - partonicOrderConvolution C' D n j := by
  simp [partonicOrderConvolution_def, sum_sub_distrib]

/-- If only the Born coefficient functionals `w i δ(1 - z)` are present, the order-`n` partonic
sum is the weighted sum `∑ᵢ w i • D n i j` of the order-`n` densities. In deep-inelastic
scattering the weights are squared partonic charges. -/
@[simp]
theorem partonicOrderConvolution_deltaAtOne (w : Flavor → ℝ)
    (D : ℕ → Flavor → Flavor → CoefficientFunctional) (n : ℕ) (j : Flavor) :
    partonicOrderConvolution (fun k i => if k = 0 then deltaAtOne (w i) else 0) D n j =
      ∑ i, w i • D n i j := by
  rw [partonicOrderConvolution_def, sum_eq_single_of_mem (0, n) (by simp)]
  · simp
  · intro kl hkl hne
    have hk : kl.1 ≠ 0 := fun h => hne (Prod.ext h (by have := mem_antidiagonal.mp hkl; omega))
    simp [hk]

/-- The order-`n` partonic sum depends on the coefficient series only through its terms of
order at most `n`. -/
theorem partonicOrderConvolution_congr_left {n : ℕ} (h : ∀ k ≤ n, C k = C' k)
    (D : ℕ → Flavor → Flavor → CoefficientFunctional) (j : Flavor) :
    partonicOrderConvolution C D n j = partonicOrderConvolution C' D n j :=
  sum_congr rfl fun kl hkl => by rw [h kl.1 (antidiagonal.fst_le hkl)]

/-- The order-`n` partonic sum splits into the term with the order-`n` coefficient functionals,
which meet the order-zero densities, and the terms with coefficient functionals of order
`k < n`. -/
theorem partonicOrderConvolution_eq_sum_add_sum_range
    (C : ℕ → Flavor → CoefficientFunctional) (D : ℕ → Flavor → Flavor → CoefficientFunctional)
    (n : ℕ) (j : Flavor) :
    partonicOrderConvolution C D n j =
      ∑ i, conv (C n i) (D 0 i j) + ∑ k ∈ range n, ∑ i, conv (C k i) (D (n - k) i j) := by
  rw [partonicOrderConvolution_def,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => ∑ i, conv (C k i) (D l i j)),
    sum_range_succ, Nat.sub_self, add_comm]

/-- **Triangularity.** When the order-zero density of parton `i` in parton `j` is
`δᵢⱼ δ(1 - z)` and the order-`n` coefficient functionals vanish on the zero test function, the
order-`n` partonic sum is the order-`n` coefficient functional `C n j` plus terms involving only
coefficient functionals of order `k < n`. -/
theorem partonicOrderConvolution_eq_add_sum_range [DecidableEq Flavor] {j : Flavor}
    (hD0 : ∀ i, D 0 i j = if i = j then deltaAtOne 1 else 0) {n : ℕ}
    (hC : ∀ i, C n i 0 = 0) :
    partonicOrderConvolution C D n j =
      C n j + ∑ k ∈ range n, ∑ i, conv (C k i) (D (n - k) i j) := by
  rw [partonicOrderConvolution_eq_sum_add_sum_range, sum_eq_single j]
  · simp [hD0]
  · intro i _ hij
    rw [hD0, ite_eq_right hij, conv_zero_of_apply_zero (hC i)]
  · simp

/-! ## The coefficient functionals determined by the partonic observables -/

/-- The coefficient functionals determined by partonic observables `F n j` and partonic
densities `D l i j`, obtained by recursive subtraction:
`C n j = F n j - ∑_{k < n} ∑ᵢ conv (C k i) (D (n - k) i j)`. When the order-zero density is
`δᵢⱼ δ(1 - z)`, every coefficient series vanishing on the zero test function whose partonic sums
are `F` equals it (`forall_partonicOrderConvolution_eq_iff`). When moreover `F` and the densities
of positive order vanish on the zero test function, it vanishes there itself
(`partonicCoefficient_apply_zero`) and its partonic sums are `F`
(`partonicOrderConvolution_partonicCoefficient`). -/
def partonicCoefficient (F : ℕ → Flavor → CoefficientFunctional)
    (D : ℕ → Flavor → Flavor → CoefficientFunctional) (n : ℕ) (j : Flavor) :
    CoefficientFunctional :=
  F n j - ∑ k : Fin n, ∑ i, conv (partonicCoefficient F D k i) (D (n - k) i j)
termination_by n
decreasing_by exact k.isLt

variable {F : ℕ → Flavor → CoefficientFunctional}

/-- The recursion defining `partonicCoefficient`. -/
theorem partonicCoefficient_def (F : ℕ → Flavor → CoefficientFunctional)
    (D : ℕ → Flavor → Flavor → CoefficientFunctional) (n : ℕ) (j : Flavor) :
    partonicCoefficient F D n j =
      F n j - ∑ k ∈ range n, ∑ i, conv (partonicCoefficient F D k i) (D (n - k) i j) := by
  rw [partonicCoefficient, Fin.sum_univ_eq_sum_range
    (fun k => ∑ i, conv (partonicCoefficient F D k i) (D (n - k) i j))]

/-- At order zero the coefficient functionals are the partonic observables. -/
@[simp]
theorem partonicCoefficient_zero_order (F : ℕ → Flavor → CoefficientFunctional)
    (D : ℕ → Flavor → Flavor → CoefficientFunctional) (j : Flavor) :
    partonicCoefficient F D 0 j = F 0 j := by
  simp [partonicCoefficient_def F D 0 j]

/-- At order one the coefficient functional is the order-one partonic observable minus the
order-zero observables times the order-one densities, `C₁,ⱼ = F₁,ⱼ - ∑ᵢ F₀,ᵢ ⋆ D₁,ᵢⱼ`. -/
theorem partonicCoefficient_one_order (F : ℕ → Flavor → CoefficientFunctional)
    (D : ℕ → Flavor → Flavor → CoefficientFunctional) (j : Flavor) :
    partonicCoefficient F D 1 j = F 1 j - ∑ i, conv (F 0 i) (D 1 i j) := by
  simp [partonicCoefficient_def F D 1 j]

/-- **Induction principle for `partonicCoefficient`.** A property of coefficient functionals
that holds for the partonic observables, is closed under subtraction, and passes from `C` to its
product `conv C (D (l + 1) i j)` with every density of positive order, holds for every coefficient
functional `partonicCoefficient F D n j`. Such a property holds for `0 = F 0 j - F 0 j` and is
closed under addition, `C + C' = C - (0 - C')`, so these need not be assumed. -/
theorem partonicCoefficient_induction (p : CoefficientFunctional → Prop) (hF : ∀ n j, p (F n j))
    (hsub : ∀ C C', p C → p C' → p (C - C'))
    (hconv : ∀ C l i j, p C → p (conv C (D (l + 1) i j))) (n : ℕ) (j : Flavor) :
    p (partonicCoefficient F D n j) := by
  have hzero : p 0 := by simpa only [sub_self] using hsub _ _ (hF 0 j) (hF 0 j)
  have hadd : ∀ C C', p C → p C' → p (C + C') := fun C C' hC hC' => by
    simpa only [zero_sub, sub_neg_eq_add] using hsub _ _ hC (hsub _ _ hzero hC')
  induction n using Nat.strong_induction_on generalizing j with
  | _ n ih =>
    rw [partonicCoefficient_def]
    refine hsub _ _ (hF n j) (sum_induction _ p hadd hzero fun k hk =>
      sum_induction _ p hadd hzero fun i _ => ?_)
    have hkn := mem_range.mp hk
    obtain ⟨l, hl⟩ : ∃ l, n - k = l + 1 := ⟨n - k - 1, by omega⟩
    rw [hl]
    exact hconv _ l i j (ih k hkn i)

/-- If the partonic observables and the partonic densities of positive order vanish on the zero
test function, so do the coefficient functionals they determine. -/
theorem partonicCoefficient_apply_zero (hF : ∀ n j, F n j 0 = 0)
    (hD : ∀ l i j, D (l + 1) i j 0 = 0) (n : ℕ) (j : Flavor) :
    partonicCoefficient F D n j 0 = 0 :=
  partonicCoefficient_induction (fun C => C 0 = 0) hF
    (fun _ _ hC hC' => by rw [Pi.sub_apply, hC, hC', sub_zero])
    (fun _ l i j hC => conv_apply_zero_of_apply_zero hC (hD l i j)) n j

/-- If the partonic observables depend only on the values of the test function on `s`, and the
partonic densities of positive order only on its values on `t`, where `z * w ∈ s` for `z ∈ s` and
`w ∈ t`, then the coefficient functionals they determine depend only on its values on `s`. For
instance `s = (0, ∞)` and `t = (0, 1]`, the support of `ofRegular K`, `deltaAtOne c` and the plus
distributions. -/
theorem dependsOn_partonicCoefficient {s t : Set ℝ} (hF : ∀ n j, DependsOn (F n j) s)
    (hD : ∀ l i j, DependsOn (D (l + 1) i j) t) (hst : ∀ z ∈ s, ∀ w ∈ t, z * w ∈ s) (n : ℕ)
    (j : Flavor) : DependsOn (partonicCoefficient F D n j) s :=
  partonicCoefficient_induction (fun C => DependsOn C s) hF
    (fun _ _ hC hC' => (hC.sub hC').mono (Set.union_self s).le)
    (fun _ l i j hC => dependsOn_conv hC (hD l i j) hst) n j

/-- **The partonic observables determine the coefficient functionals.** Let the order-zero
density of parton `i` in parton `j` be `δᵢⱼ δ(1 - z)`, and let the coefficient functionals of
order at most `N` vanish on the zero test function. Then the partonic sums of `C` are `F`
through order `N` exactly when `C` agrees with `partonicCoefficient F D` through order `N`. -/
theorem forall_le_partonicOrderConvolution_eq_iff [DecidableEq Flavor]
    (hD0 : ∀ i j, D 0 i j = if i = j then deltaAtOne 1 else 0) {N : ℕ}
    (hC : ∀ k ≤ N, ∀ i, C k i 0 = 0) :
    (∀ n ≤ N, ∀ j, partonicOrderConvolution C D n j = F n j) ↔
      ∀ n ≤ N, C n = partonicCoefficient F D n := by
  constructor
  · intro h n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      funext j
      have hlow : ∑ k ∈ range n, ∑ i, conv (C k i) (D (n - k) i j) =
          ∑ k ∈ range n, ∑ i, conv (partonicCoefficient F D k i) (D (n - k) i j) :=
        sum_congr rfl fun k hk => by
          rw [ih k (mem_range.mp hk) (by have := mem_range.mp hk; omega)]
      rw [partonicCoefficient_def, ← hlow, ← h n hn j,
        partonicOrderConvolution_eq_add_sum_range (fun i => hD0 i j) (hC n hn),
        add_sub_cancel_right]
  · intro h n hn j
    have hpc : ∀ i, partonicCoefficient F D n i 0 = 0 := fun i => by
      rw [← h n hn]
      exact hC n hn i
    rw [partonicOrderConvolution_congr_left fun k hk => h k (hk.trans hn),
      partonicOrderConvolution_eq_add_sum_range (fun i => hD0 i j) hpc, partonicCoefficient_def,
      sub_add_cancel]

/-- **The partonic observables determine the coefficient functionals, to all orders.** When the
order-zero density of parton `i` in parton `j` is `δᵢⱼ δ(1 - z)`, a coefficient series vanishing
on the zero test function has partonic sums `F` at every order exactly when it is
`partonicCoefficient F D`. -/
theorem forall_partonicOrderConvolution_eq_iff [DecidableEq Flavor]
    (hD0 : ∀ i j, D 0 i j = if i = j then deltaAtOne 1 else 0) (hC : ∀ k i, C k i 0 = 0) :
    (∀ n j, partonicOrderConvolution C D n j = F n j) ↔ C = partonicCoefficient F D := by
  refine ⟨fun h => funext fun n => ?_, fun h n => ?_⟩
  · exact (forall_le_partonicOrderConvolution_eq_iff hD0 (N := n) fun k _ => hC k).mp
      (fun m _ => h m) n le_rfl
  · exact (forall_le_partonicOrderConvolution_eq_iff hD0 (N := n) fun k _ => hC k).mpr
      (fun m _ => congrFun h m) n le_rfl

/-- **Uniqueness of the coefficient functionals through a given order.** Given the scheme,
through its partonic densities with order-zero term `δᵢⱼ δ(1 - z)`, two coefficient series
vanishing on the zero test function through order `N`, whose partonic sums agree through order
`N`, agree through order `N`. -/
theorem eq_of_forall_le_partonicOrderConvolution_eq [DecidableEq Flavor]
    (hD0 : ∀ i j, D 0 i j = if i = j then deltaAtOne 1 else 0) {N : ℕ}
    (hC : ∀ k ≤ N, ∀ i, C k i 0 = 0) (hC' : ∀ k ≤ N, ∀ i, C' k i 0 = 0)
    (h : ∀ n ≤ N, ∀ j, partonicOrderConvolution C D n j = partonicOrderConvolution C' D n j)
    {n : ℕ} (hn : n ≤ N) : C n = C' n := by
  rw [(forall_le_partonicOrderConvolution_eq_iff hD0 hC).mp h n hn,
    ← (forall_le_partonicOrderConvolution_eq_iff hD0 hC').mp (fun _ _ _ => rfl) n hn]

/-- **Uniqueness of the coefficient functionals.** Given the scheme, through its partonic
densities with order-zero term `δᵢⱼ δ(1 - z)`, two coefficient series vanishing on the zero test
function whose partonic sums agree at every order are equal. -/
theorem eq_of_forall_partonicOrderConvolution_eq [DecidableEq Flavor]
    (hD0 : ∀ i j, D 0 i j = if i = j then deltaAtOne 1 else 0) (hC : ∀ k i, C k i 0 = 0)
    (hC' : ∀ k i, C' k i 0 = 0)
    (h : ∀ n j, partonicOrderConvolution C D n j = partonicOrderConvolution C' D n j) :
    C = C' :=
  funext fun n => eq_of_forall_le_partonicOrderConvolution_eq hD0 (N := n) (fun k _ => hC k)
    (fun k _ => hC' k) (fun m _ => h m) le_rfl

/-- **Existence of the coefficient functionals.** When the order-zero density of parton `i` in
parton `j` is `δᵢⱼ δ(1 - z)` and the partonic observables and the densities of positive order
vanish on the zero test function, the subtracted coefficient functionals
`partonicCoefficient F D` reproduce the partonic observables at every order. -/
theorem partonicOrderConvolution_partonicCoefficient [DecidableEq Flavor]
    (hD0 : ∀ i j, D 0 i j = if i = j then deltaAtOne 1 else 0) (hF : ∀ n j, F n j 0 = 0)
    (hD : ∀ l i j, D (l + 1) i j 0 = 0) (n : ℕ) (j : Flavor) :
    partonicOrderConvolution (partonicCoefficient F D) D n j = F n j :=
  (forall_partonicOrderConvolution_eq_iff hD0 (partonicCoefficient_apply_zero hF hD)).mpr rfl n j

/-! ## Partonic factorisation with densities of a parton in a parton -/

section FoldedDensity

variable {κ : Type*} {C : ℕ → Flavor → ℝ → CoefficientFunctional}

/-- The convolution of the partonic Cauchy sum with a density `g` of the parton `j` is the collinear
sum with the densities `D l i j ⊗ g`: the density of `i` in `j`, folded with the density of `j`. The
hypotheses are those of `CoefficientFunctional.convolve_conv`. -/
theorem convolve_partonicOrderConvolution {D : ℕ → Flavor → Flavor → ℝ → CoefficientFunctional}
    {Q : ℝ} (hC : ∀ k i, DependsOn (C k i Q) (Set.Ioi 0))
    (hD : ∀ l i j, DependsOn (D l i j Q) (Set.Iic 1))
    (hDsmul : ∀ l i j, ∀ c : ℝ, 0 < c → ∀ φ, D l i j Q (c • φ) = c * D l i j Q φ)
    (g : ℝ → ℝ) (n : ℕ) (j : Flavor) (x : ℝ) :
    convolve (partonicOrderConvolution (fun k i => C k i Q) (fun l i j => D l i j Q) n j) g x =
      orderConvolution C (fun l i y Q => convolve (D l i j Q) g y) n x Q := by
  simp only [partonicOrderConvolution_def, orderConvolution_def, convolve_sum,
    convolve_conv (hC _ _) (hD _ _ _) (hDsmul _ _ _)]

/-- **Exact partonic factorisation is uniform.** Let the observable on the parton `j a` in the state
`a` be the partonic Cauchy sum of `C` with parton-in-parton densities `D a`, and let `g a` be the
momentum-fraction density of that parton. Suppose, as in `CoefficientFunctional.convolve_conv`, that
`C k i Q` depends only on the values of the test function on `(0, ∞)`, that `D a l i j Q` depends
only on its values on `(-∞, 1]`, and that `D a l i j Q` is positively homogeneous. Then the
observables folded with `g a` factorise uniformly, for every scale, weight and power. -/
theorem factorizesUniformly_partonicOrderConvolution
    {D : κ → ℕ → Flavor → Flavor → ℝ → CoefficientFunctional}
    (hC : ∀ k i Q, DependsOn (C k i Q) (Set.Ioi 0))
    (hD : ∀ a l i j Q, DependsOn (D a l i j Q) (Set.Iic 1))
    (hDsmul : ∀ a l i j Q, ∀ c : ℝ, 0 < c → ∀ φ, D a l i j Q (c • φ) = c * D a l i j Q φ)
    (j : κ → Flavor) (g : κ → ℝ → ℝ) (μ w : κ → ℝ) (p : ℝ) :
    FactorizesUniformly
      (fun a n x Q => convolve
        (partonicOrderConvolution (fun k i => C k i Q) (fun l i j => D a l i j Q) n (j a)) (g a) x)
      C (fun a l i y Q => convolve (D a l i (j a) Q) (g a) y) μ w p :=
  .of_eq fun a n x _ Q => convolve_partonicOrderConvolution (fun k i => hC k i Q)
    (fun l i j => hD a l i j Q) (fun l i j => hDsmul a l i j Q) (g a) n (j a) x

end FoldedDensity

end EpsilonEridani.QFT.Factorization
