/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Theorems.Framework.Collinear
public import EpsilonEridani.QFT.Factorization.Theorems.Framework.Partonic
import TauCeti.Algebra.BigOperators.NatAntidiagonal

/-!
# Finite changes of factorisation scheme

The parton densities of a collinear factorisation theorem are defined only up to a finite
change of scheme: a perturbative series `Z` of coefficient functionals, `Z a i j` being the
order-`a` term for parton `i` in parton `j`, acts on the densities by
`f'ᵢ = ∑ⱼ Zᵢⱼ ⊗ fⱼ`, order by order as a Cauchy sum. This is `densityOrderConvolution Z f`.
The coefficient functionals transform inversely, `Cⱼ = ∑ᵢ C'ᵢ ⋆ Zᵢⱼ`, which is the partonic sum
`partonicOrderConvolution C' Z` of the order-`n` coefficients `C'` against the scheme change.

The main result is that a factorisation statement is unchanged by such a change of scheme: the
order-`n` collinear sum of `C'` with the transformed densities is the order-`n` collinear sum of
`C` with the original ones (`orderConvolution_densityOrderConvolution`), so that
`FactorizesToAllOrders` holds for `(C', Z ⊗ f)` exactly when it holds for `(C, f)`
(`factorizesToAllOrders_densityOrderConvolution_iff`), with the same hadronic scale and
remainder power. The identity rests on the iterated convolution `(C ⋆ D) ⊗ f = C ⊗ (D ⊗ f)`
(`CoefficientFunctional.convolve_conv`) and on the associativity of the Cauchy sum over the
triples of orders. When the order-zero term of `Z` is `δᵢⱼ δ(1 - z)` and the `C` and the
higher-order terms of `Z` vanish on the zero test function, the coefficient functionals `C'` with
`partonicOrderConvolution C' Z = C` exist and are unique among the series vanishing there: they
are `partonicCoefficient C Z` (`partonicOrderConvolution_partonicCoefficient`,
`forall_partonicOrderConvolution_eq_iff`).

## Main definitions

* `densityOrderConvolution Z f l i x Q`: the order-`l` density of parton `i` after the change
  of scheme, `∑_{a + b = l} ∑ⱼ (Z a i j ⊗ f b j) (x)`.

## Main results

* `densityOrderConvolution_deltaAtOne`: the trivial change of scheme, `δᵢⱼ δ(1 - z)` at order
  zero and nothing beyond, leaves the densities unchanged on `x ≤ 1`.
* `orderConvolution_densityOrderConvolution`: the collinear sum of `C'` with the transformed
  densities is the collinear sum of `partonicOrderConvolution C' Z` with the original ones.
* `factorizesToAllOrders_densityOrderConvolution_iff`: invariance of `FactorizesToAllOrders`
  under a finite change of scheme.

## Implementation notes

A `CoefficientFunctional` is an arbitrary function on test functions, so the properties of the
functionals that the identity uses are explicit hypotheses. The functionals `C'` and `Z` only
have to depend on the values of the test function on `(0, ∞)` and on `(-∞, 1]` respectively, and
the `Z` to be positively homogeneous; `ofRegular K`, `deltaAtOne c` and the plus distributions
satisfy all of these (`CoefficientFunctional.dependsOn_ofRegular`,
`CoefficientFunctional.dependsOn_deltaAtOne`, `EpsilonEridani.dependsOn_plusFunctional`,
`CoefficientFunctional.ofRegular_apply_smul`, `CoefficientFunctional.deltaAtOne_apply_smul` and
`EpsilonEridani.plusFunctional_const_mul_right`). The remaining hypothesis is that
the convolution with each `C'` distributes over the finite sum that defines the transformed
density. It holds for every additive functional, and for `ofRegular K` or a plus distribution
when the integrals of the individual terms converge, so it is the linearity of the coefficient
functional in the density on the densities at hand.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 8.
* G. Curci, W. Furmanski and R. Petronzio, *Evolution of parton densities beyond leading order:
  the non-singlet case*, Nucl. Phys. B 175 (1980) 27, §2.
-/

public section

noncomputable section

open Finset Finset.HasAntidiagonal Set

namespace EpsilonEridani.QFT.Factorization

open CoefficientFunctional

variable {Flavor : Type*} [Fintype Flavor]

/-- The order-`l` density of parton `i` after a change of scheme `Z`, evaluated at momentum
fraction `x` and hard scale `Q`: the Cauchy sum `∑_{a + b = l} ∑ⱼ (Z a i j ⊗ f b j) (x)` of the
order-`a` term of the scheme change for parton `i` in parton `j` convolved with the order-`b`
density of parton `j`. -/
def densityOrderConvolution (Z : ℕ → Flavor → Flavor → ℝ → CoefficientFunctional)
    (f : ℕ → Flavor → ℝ → ℝ → ℝ) (l : ℕ) (i : Flavor) (x Q : ℝ) : ℝ :=
  ∑ ab ∈ antidiagonal l, ∑ j, convolve (Z ab.1 i j Q) (fun y => f ab.2 j y Q) x

/-- The Cauchy sum defining `densityOrderConvolution`. -/
theorem densityOrderConvolution_def (Z : ℕ → Flavor → Flavor → ℝ → CoefficientFunctional)
    (f : ℕ → Flavor → ℝ → ℝ → ℝ) (l : ℕ) (i : Flavor) (x Q : ℝ) :
    densityOrderConvolution Z f l i x Q =
      ∑ ab ∈ antidiagonal l, ∑ j, convolve (Z ab.1 i j Q) (fun y => f ab.2 j y Q) x :=
  (rfl)

/-- At order zero the transformed density is the order-zero scheme change convolved with the
order-zero densities. -/
@[simp]
theorem densityOrderConvolution_zero_order
    (Z : ℕ → Flavor → Flavor → ℝ → CoefficientFunctional) (f : ℕ → Flavor → ℝ → ℝ → ℝ)
    (i : Flavor) (x Q : ℝ) :
    densityOrderConvolution Z f 0 i x Q = ∑ j, convolve (Z 0 i j Q) (fun y => f 0 j y Q) x := by
  simp [densityOrderConvolution_def]

/-- The trivial change of scheme, `δᵢⱼ δ(1 - z)` at order zero and zero at every higher order,
leaves the densities unchanged at every `x ≤ 1`. -/
@[simp]
theorem densityOrderConvolution_deltaAtOne [DecidableEq Flavor] (f : ℕ → Flavor → ℝ → ℝ → ℝ)
    (l : ℕ) (i : Flavor) {x : ℝ} (hx : x ≤ 1) (Q : ℝ) :
    densityOrderConvolution
        (fun a i j _ => if a = 0 ∧ i = j then deltaAtOne 1 else 0) f l i x Q = f l i x Q := by
  rw [densityOrderConvolution_def, sum_eq_single_of_mem (0, l) (by simp)]
  · rw [sum_eq_single i (fun j _ hij => by simp [Ne.symm hij]) (by simp)]
    simp [hx]
  · intro ab _ hab
    have ha : ab.1 ≠ 0 := fun h => hab (Prod.ext h (by have := mem_antidiagonal.mp ‹_›; omega))
    simp [ha]

variable {C : ℕ → Flavor → ℝ → CoefficientFunctional}
  {Z : ℕ → Flavor → Flavor → ℝ → CoefficientFunctional} {f : ℕ → Flavor → ℝ → ℝ → ℝ}

/-- **The collinear sum is invariant under a change of scheme.** The order-`n` collinear sum of
coefficient functionals `C` with the densities transformed by `Z` is the order-`n` collinear sum
of the transformed coefficient functionals `partonicOrderConvolution C Z` with the original
densities, `∑ᵢ Cᵢ ⊗ (∑ⱼ Zᵢⱼ ⊗ fⱼ) = ∑ⱼ (∑ᵢ Cᵢ ⋆ Zᵢⱼ) ⊗ fⱼ` order by order.

The `C k i Q` depend only on the values of the test function at positive momentum fractions, the
`Z a i j Q` only on its values on `(-∞, 1]` and are positively homogeneous, and the convolution
with each `C k i Q` distributes over the finite sum that defines the transformed density. -/
theorem orderConvolution_densityOrderConvolution {n : ℕ} {x Q : ℝ}
    (hC : ∀ k i, DependsOn (C k i Q) (Ioi 0)) (hZ : ∀ a i j, DependsOn (Z a i j Q) (Iic 1))
    (hZsmul : ∀ a i j, ∀ c : ℝ, 0 < c → ∀ φ, Z a i j Q (c • φ) = c * Z a i j Q φ)
    (hadd : ∀ kl ∈ antidiagonal n, ∀ i,
      convolve (C kl.1 i Q) (fun z => densityOrderConvolution Z f kl.2 i z Q) x =
        ∑ ab ∈ antidiagonal kl.2, ∑ j,
          convolve (C kl.1 i Q) (convolve (Z ab.1 i j Q) fun y => f ab.2 j y Q) x) :
    orderConvolution C (densityOrderConvolution Z f) n x Q =
      orderConvolution
        (fun m j q => partonicOrderConvolution (fun k i => C k i q) (fun a i j => Z a i j q) m j)
        f n x Q := by
  -- Both sides are the sum over the triples `k + a + b = n` of
  -- `g k a b = ∑ᵢ ∑ⱼ C k i ⊗ (Z a i j ⊗ f b j)`, bracketed as `k + (a + b)` on the left and as
  -- `(k + a) + b` on the right.
  set g : ℕ → ℕ → ℕ → ℝ := fun k a b => ∑ i, ∑ j,
    convolve (C k i Q) (convolve (Z a i j Q) fun y => f b j y Q) x
  have hL : orderConvolution C (densityOrderConvolution Z f) n x Q =
      ∑ kl ∈ antidiagonal n, ∑ ab ∈ antidiagonal kl.2, g kl.1 ab.1 ab.2 := by
    rw [orderConvolution_def]
    refine sum_congr rfl fun kl hkl => ?_
    rw [sum_congr rfl fun i _ => hadd kl hkl i, sum_comm]
  have hR : orderConvolution
        (fun m j q => partonicOrderConvolution (fun k i => C k i q) (fun a i j => Z a i j q) m j)
        f n x Q = ∑ mb ∈ antidiagonal n, ∑ ka ∈ antidiagonal mb.1, g ka.1 ka.2 mb.2 := by
    rw [orderConvolution_def]
    refine sum_congr rfl fun mb _ => ?_
    simp only [partonicOrderConvolution_def, convolve_sum,
      convolve_conv (hC _ _) (hZ _ _ _) (hZsmul _ _ _), g]
    rw [sum_comm]
    exact sum_congr rfl fun ka _ => sum_comm
  rw [hL, hR, Nat.sum_antidiagonal_sum_antidiagonal_fst]

/-- **Factorisation is invariant under a finite change of scheme.** Let the coefficient
functionals transform inversely to the densities, `C = ∑ᵢ C'ᵢ ⋆ Zᵢⱼ` order by order. Then an
observable factorises with the coefficient functionals `C'` and the transformed densities
`densityOrderConvolution Z f` exactly when it factorises with `C` and `f`, with the same hadronic
scale and remainder power.

The hypotheses on `C'` and `Z` are those of `orderConvolution_densityOrderConvolution`, at every
order, physical momentum fraction and hard scale. When the order-zero term of `Z` is
`δᵢⱼ δ(1 - z)` and the `C` vanish on the zero test function, as the positively homogeneous
higher-order terms of `Z` do, such `C'` exist: `partonicCoefficient` of `C` and `Z`
(`partonicOrderConvolution_partonicCoefficient`). -/
theorem factorizesToAllOrders_densityOrderConvolution_iff
    {C' : ℕ → Flavor → ℝ → CoefficientFunctional} {F : ℕ → ℝ → ℝ → ℝ} {Λ p : ℝ}
    (hCZ : ∀ m j Q, partonicOrderConvolution (fun k i => C' k i Q) (fun a i j => Z a i j Q) m j =
      C m j Q)
    (hC' : ∀ k i Q, DependsOn (C' k i Q) (Ioi 0)) (hZ : ∀ a i j Q, DependsOn (Z a i j Q) (Iic 1))
    (hZsmul : ∀ a i j Q, ∀ c : ℝ, 0 < c → ∀ φ, Z a i j Q (c • φ) = c * Z a i j Q φ)
    (hadd : ∀ n : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ Q, ∀ kl ∈ antidiagonal n, ∀ i,
      convolve (C' kl.1 i Q) (fun z => densityOrderConvolution Z f kl.2 i z Q) x =
        ∑ ab ∈ antidiagonal kl.2, ∑ j,
          convolve (C' kl.1 i Q) (convolve (Z ab.1 i j Q) fun y => f ab.2 j y Q) x) :
    FactorizesToAllOrders F C' (densityOrderConvolution Z f) Λ p ↔
      FactorizesToAllOrders F C f Λ p := by
  have h : ∀ n, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ Q,
      orderConvolution C' (densityOrderConvolution Z f) n x Q = orderConvolution C f n x Q :=
    fun n x hx Q => by
      rw [orderConvolution_densityOrderConvolution (fun k i => hC' k i Q)
        (fun a i j => hZ a i j Q) (fun a i j => hZsmul a i j Q) (hadd n x hx Q)]
      simp only [hCZ]
  simp only [factorizesToAllOrders_iff]
  exact forall_congr' fun n => forall₂_congr fun x hx => by
    simp only [h n x hx]

end EpsilonEridani.QFT.Factorization
