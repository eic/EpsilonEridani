/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.RingTheory.Derivation.Grading
public import TauCeti.Algebra.Coalgebra.Graded.Convolution
import EpsilonEridani.Mathematics.RingTheory.Coalgebra.Graded.Basic

/-!
# The grading derivation of a graded bialgebra is a coderivation

Let `H` be a commutative bialgebra over `R` graded by `𝒜 : ι → Submodule R H`, whose
comultiplication preserves degree, and let `w : ι →+ R` be additive. The derivation
`Y = Derivation.ofGrading 𝒜 w`, which multiplies an element of degree `i` by `w i`, is then also a
coderivation, `Δ ∘ Y = (Y ⊗ id + id ⊗ Y) ∘ Δ`, because `w` is additive on the degrees of the two
tensor factors. It follows that `Y` acts as a derivation of the convolution product of linear maps
out of `H`.

In perturbative renormalisation `H` is the Hopf algebra of Feynman graphs and `Y` multiplies a graph
by its loop number (`ι = ℕ` and `w` the cast `ℕ → R`). The beta function is obtained by composing
the residue of the counterterm with `Y` (Connes–Kreimer).

## Main statements

* `EpsilonEridani.comul_comp_ofGrading`: the grading derivation is a coderivation.
* `EpsilonEridani.counit_ofGrading`: the counit vanishes on its range.
* `EpsilonEridani.convMul_comp_ofGrading`: the Leibniz rule for the convolution product.

## References

* A. Connes and D. Kreimer, "Renormalization in quantum field theory and the Riemann–Hilbert
  problem II", *Commun. Math. Phys.* **216** (2001) 215.
* D. Manchon, "Hopf algebras in renormalisation", *Handbook of Algebra* **5** (2008) 365.
-/

public section

open scoped TensorProduct
open TauCeti WithConv Derivation

namespace EpsilonEridani

variable {R H ι : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H] [DecidableEq ι]
  [AddMonoid ι] {𝒜 : ι → Submodule R H} [GradedAlgebra 𝒜] (w : ι →+ R)
  (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := H)) 𝒜
    ((InternalGrading.ofDecomposition 𝒜).tensorProduct (InternalGrading.ofDecomposition 𝒜)).piece 0)

include hΔ

/-- **The grading derivation is a coderivation**: `Δ ∘ Y = (Y ⊗ id + id ⊗ Y) ∘ Δ`, for
`Y = ofGrading 𝒜 w` on a graded bialgebra whose comultiplication preserves degree. -/
theorem comul_comp_ofGrading :
    Coalgebra.comul (R := R) (A := H) ∘ₗ (ofGrading 𝒜 w).toLinearMap =
      ((ofGrading 𝒜 w).toLinearMap.rTensor H + (ofGrading 𝒜 w).toLinearMap.lTensor H) ∘ₗ
        Coalgebra.comul := by
  refine (InternalGrading.ofDecomposition 𝒜).linearMap_ext fun n x hx => ?_
  rw [InternalGrading.ofDecomposition_piece] at hx
  -- In total degree `n` the right-hand operator is multiplication by `w n`.
  have h := LinearMap.apply_comul_congr_of_mem hΔ
    (f := (ofGrading 𝒜 w).toLinearMap.rTensor H + (ofGrading 𝒜 w).toLinearMap.lTensor H)
    (g := w n • LinearMap.id) hx fun i j hij x hx y hy => by
      simp [ofGrading_of_mem w hx, ofGrading_of_mem w hy, ← hij, add_smul, TensorProduct.smul_tmul']
  simpa [ofGrading_of_mem w hx] using h.symm

/-- The counit vanishes on the range of the grading derivation. -/
@[simp]
theorem counit_ofGrading [IsRightCancelAdd ι] (x : H) :
    Coalgebra.counit (R := R) (ofGrading 𝒜 w x) = 0 := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | @homogeneous i x =>
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · simp [Coalgebra.counit_eq_zero_of_mem_of_ne_zero hΔ hi x.property]

/-- **The Leibniz rule for the convolution product**: on linear maps from a graded bialgebra to an
algebra, composition with the grading derivation `Y` satisfies
`(f * g) ∘ Y = (f ∘ Y) * g + f * (g ∘ Y)`. -/
theorem convMul_comp_ofGrading {S : Type*} [Semiring S] [Algebra R S]
    (f g : WithConv (H →ₗ[R] S)) :
    toConv ((f * g).ofConv ∘ₗ (ofGrading 𝒜 w).toLinearMap) =
      toConv (f.ofConv ∘ₗ (ofGrading 𝒜 w).toLinearMap) * g +
        f * toConv (g.ofConv ∘ₗ (ofGrading 𝒜 w).toLinearMap) := by
  simp only [LinearMap.convMul_def, ofConv_toConv, LinearMap.comp_assoc,
    comul_comp_ofGrading w hΔ, ← toConv_add]
  simp only [← LinearMap.comp_assoc, ← LinearMap.add_comp, LinearMap.comp_add,
    LinearMap.rTensor, LinearMap.lTensor, ← TensorProduct.map_comp, LinearMap.comp_id]

end EpsilonEridani
