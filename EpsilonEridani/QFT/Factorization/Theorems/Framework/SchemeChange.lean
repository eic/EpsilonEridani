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
`f'ᵢ = ∑ⱼ Zᵢⱼ ⊗ fⱼ`, order by order as a Cauchy sum. For each parton `i` this is the collinear
sum `orderConvolution (fun a j q => Z a i j q) f` of the row `i` of `Z` with the densities.
The coefficient functionals transform inversely, `Cⱼ = ∑ᵢ C'ᵢ ⋆ Zᵢⱼ`, which is the partonic sum
`partonicOrderConvolution C' Z` of the order-`n` coefficients `C'` against the scheme change.
The trivial change of scheme, `δᵢⱼ δ(1 - z)` at order zero and nothing beyond, leaves the
densities unchanged on `x ≤ 1`: this is `orderConvolution_deltaAtOne` with the weights
`fun j => if i = j then 1 else 0`.

The main result is that a factorisation statement is unchanged by such a change of scheme: the
order-`n` collinear sum of `C'` with the transformed densities is the order-`n` collinear sum of
`C` with the original ones (`orderConvolution_orderConvolution`), so that
`FactorizesToAllOrders` holds for `(C', Z ⊗ f)` exactly when it holds for `(C, f)`
(`factorizesToAllOrders_orderConvolution_iff`), with the same hadronic scale and
remainder power. The identity rests on the iterated convolution `(C ⋆ D) ⊗ f = C ⊗ (D ⊗ f)`
(`CoefficientFunctional.convolve_conv`) and on the associativity of the Cauchy sum over the
triples of orders.

When the order-zero term of `Z` is `δᵢⱼ δ(1 - z)` and the `C` and the higher-order terms of `Z`
vanish on the zero test function (as positively homogeneous functionals do,
`CoefficientFunctional.apply_zero_of_smul`), the coefficient functionals `C'` with
`partonicOrderConvolution C' Z = C` exist and are unique among the series vanishing there: they
are `partonicCoefficient C Z` (`partonicOrderConvolution_partonicCoefficient`,
`forall_partonicOrderConvolution_eq_iff`). If moreover the `C` depend only on the values of the
test function on `(0, ∞)` and the higher-order terms of `Z` only on `(0, 1]`, so does
`partonicCoefficient C Z` on `(0, ∞)` (`dependsOn_partonicCoefficient`).

## Main results

* `convolve_orderConvolution`: the convolution with an additive coefficient functional
  distributes over the collinear sum.
* `orderConvolution_orderConvolution`: the collinear sum of `C'` with the transformed
  densities is the collinear sum of `partonicOrderConvolution C' Z` with the original ones.
* `factorizesToAllOrders_orderConvolution_iff`: invariance of `FactorizesToAllOrders`
  under a finite change of scheme.

## Implementation notes

A `CoefficientFunctional` is an arbitrary function on test functions, so the properties of the
functionals that the identity uses are explicit hypotheses. The functionals `C'` and `Z` only
have to depend on the values of the test function on `(0, ∞)` and on `(-∞, 1]` respectively, and
the `Z` to be positively homogeneous; `ofRegular K`, `deltaAtOne c` and the plus distributions
satisfy all of these (`CoefficientFunctional.dependsOn_ofRegular`,
`CoefficientFunctional.dependsOn_deltaAtOne`, `EpsilonEridani.dependsOn_plusFunctional`,
`EpsilonEridani.dependsOn_plusOneMinus`, `EpsilonEridani.dependsOn_plusLogOneMinus`,
`CoefficientFunctional.ofRegular_apply_smul`, `CoefficientFunctional.deltaAtOne_apply_smul`,
`EpsilonEridani.plusFunctional_apply_smul`, `EpsilonEridani.plusOneMinus_apply_smul` and
`EpsilonEridani.plusLogOneMinus_apply_smul`),
and so do the splitting kernels in normal form (`Evolution.KernelForm.dependsOn_pairing`,
`Evolution.KernelForm.pairing_apply_smul`). Locality is preserved by sums, differences and scalar
multiples (`DependsOn.add`, `DependsOn.sub`, `DependsOn.smul`) and by the product of functionals
(`CoefficientFunctional.dependsOn_conv`). The remaining hypothesis is that the convolution with
each `C'` distributes over the finite sum that defines the transformed density. It holds for
every additive functional (`convolve_orderConvolution`), and for `ofRegular K` or a plus
distribution when the integrals of the individual terms converge, so it is the linearity of the
coefficient functional in the density on the densities at hand.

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

/-- The convolution with an additive coefficient functional `C` distributes over the order-`n`
collinear sum of coefficient functionals `D` with densities `f`. This supplies the distributivity
hypothesis of `orderConvolution_orderConvolution` for additive `C`. -/
theorem convolve_orderConvolution {C : CoefficientFunctional}
    (hC : ∀ φ ψ, C (φ + ψ) = C φ + C ψ) (D : ℕ → Flavor → ℝ → CoefficientFunctional)
    (f : ℕ → Flavor → ℝ → ℝ → ℝ) (n : ℕ) (Q x : ℝ) :
    convolve C (fun z => orderConvolution D f n z Q) x =
      ∑ kl ∈ antidiagonal n, ∑ i, convolve C (convolve (D kl.1 i Q) fun y => f kl.2 i y Q) x := by
  simp only [orderConvolution_def]
  rw [convolve_finset_sum_right hC]
  exact sum_congr rfl fun kl _ => convolve_finset_sum_right hC _ _ x

variable {C : ℕ → Flavor → ℝ → CoefficientFunctional}
  {Z : ℕ → Flavor → Flavor → ℝ → CoefficientFunctional} {f : ℕ → Flavor → ℝ → ℝ → ℝ}

/-- **The collinear sum is invariant under a change of scheme.** The order-`n` collinear sum of
coefficient functionals `C` with the densities transformed by `Z`, `∑ⱼ Zᵢⱼ ⊗ fⱼ`, is the
order-`n` collinear sum of the transformed coefficient functionals `partonicOrderConvolution C Z`
with the original densities, `∑ᵢ Cᵢ ⊗ (∑ⱼ Zᵢⱼ ⊗ fⱼ) = ∑ⱼ (∑ᵢ Cᵢ ⋆ Zᵢⱼ) ⊗ fⱼ` order by order.

The `C k i Q` depend only on the values of the test function at positive momentum fractions, the
`Z a i j Q` only on its values on `(-∞, 1]` and are positively homogeneous, and the convolution
with each `C k i Q` distributes over the finite sum that defines the transformed density, as it
does for additive `C k i Q` (`convolve_orderConvolution`). -/
theorem orderConvolution_orderConvolution {n : ℕ} {x Q : ℝ}
    (hC : ∀ k i, DependsOn (C k i Q) (Ioi 0)) (hZ : ∀ a i j, DependsOn (Z a i j Q) (Iic 1))
    (hZsmul : ∀ a i j, ∀ c : ℝ, 0 < c → ∀ φ, Z a i j Q (c • φ) = c * Z a i j Q φ)
    (hadd : ∀ kl ∈ antidiagonal n, ∀ i,
      convolve (C kl.1 i Q) (fun z => orderConvolution (fun a j q => Z a i j q) f kl.2 z Q) x =
        ∑ ab ∈ antidiagonal kl.2, ∑ j,
          convolve (C kl.1 i Q) (convolve (Z ab.1 i j Q) fun y => f ab.2 j y Q) x) :
    orderConvolution C (fun l i z q => orderConvolution (fun a j q' => Z a i j q') f l z q) n x Q =
      orderConvolution
        (fun m j q => partonicOrderConvolution (fun k i => C k i q) (fun a i j => Z a i j q) m j)
        f n x Q := by
  -- Both sides are the sum over the triples `k + a + b = n` of
  -- `g k a b = ∑ᵢ ∑ⱼ C k i ⊗ (Z a i j ⊗ f b j)`, bracketed as `k + (a + b)` on the left and as
  -- `(k + a) + b` on the right.
  set g : ℕ → ℕ → ℕ → ℝ := fun k a b => ∑ i, ∑ j,
    convolve (C k i Q) (convolve (Z a i j Q) fun y => f b j y Q) x
  have hL : orderConvolution C
        (fun l i z q => orderConvolution (fun a j q' => Z a i j q') f l z q) n x Q =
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
`∑ⱼ Zᵢⱼ ⊗ fⱼ` exactly when it factorises with `C` and `f`, with the same hadronic scale and
remainder power.

The hypotheses on `C'` and `Z` are those of `orderConvolution_orderConvolution`, at every
order, physical momentum fraction and hard scale. When the order-zero term of `Z` is
`δᵢⱼ δ(1 - z)` and the `C` and the higher-order terms of `Z` vanish on the zero test function
(as positively homogeneous functionals do, `CoefficientFunctional.apply_zero_of_smul`),
`C' = partonicCoefficient C Z` satisfies `hCZ` (`partonicOrderConvolution_partonicCoefficient`).
It satisfies `hC'` when the `C` depend only on `(0, ∞)` and the higher-order terms of `Z` only on
`(0, 1]` (`dependsOn_partonicCoefficient`), and `hadd` when each `C' k i Q` is additive
(`convolve_orderConvolution`); neither follows from `hCZ` alone. -/
theorem factorizesToAllOrders_orderConvolution_iff
    {C' : ℕ → Flavor → ℝ → CoefficientFunctional} {F : ℕ → ℝ → ℝ → ℝ} {Λ p : ℝ}
    (hCZ : ∀ m j Q, partonicOrderConvolution (fun k i => C' k i Q) (fun a i j => Z a i j Q) m j =
      C m j Q)
    (hC' : ∀ k i Q, DependsOn (C' k i Q) (Ioi 0)) (hZ : ∀ a i j Q, DependsOn (Z a i j Q) (Iic 1))
    (hZsmul : ∀ a i j Q, ∀ c : ℝ, 0 < c → ∀ φ, Z a i j Q (c • φ) = c * Z a i j Q φ)
    (hadd : ∀ n : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ Q, ∀ kl ∈ antidiagonal n, ∀ i,
      convolve (C' kl.1 i Q) (fun z => orderConvolution (fun a j q => Z a i j q) f kl.2 z Q) x =
        ∑ ab ∈ antidiagonal kl.2, ∑ j,
          convolve (C' kl.1 i Q) (convolve (Z ab.1 i j Q) fun y => f ab.2 j y Q) x) :
    FactorizesToAllOrders F C'
        (fun l i x Q => orderConvolution (fun a j q => Z a i j q) f l x Q) Λ p ↔
      FactorizesToAllOrders F C f Λ p := by
  have h : ∀ n, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ Q,
      orderConvolution C' (fun l i z q => orderConvolution (fun a j q' => Z a i j q') f l z q)
        n x Q = orderConvolution C f n x Q :=
    fun n x hx Q => by
      rw [orderConvolution_orderConvolution (fun k i => hC' k i Q)
        (fun a i j => hZ a i j Q) (fun a i j => hZsmul a i j Q) (hadd n x hx Q)]
      simp only [hCZ]
  simp only [factorizesToAllOrders_iff]
  exact forall_congr' fun n => forall₂_congr fun x hx => by
    simp only [h n x hx]

end EpsilonEridani.QFT.Factorization
