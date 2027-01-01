/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.Algebra.Coalgebra.Graded.Convolution

/-!
# The convolution filtration of a graded coalgebra

Let `C` be an `R`-coalgebra with an internal `ℕ`-grading `G` for which the comultiplication is
homogeneous of degree zero, `Δ (C_n) ⊆ ⨁_{i + j = n} C_i ⊗ C_j`. In the convolution ring of linear
maps from `C` to an `R`-algebra `A`, the maps vanishing on `C_0, …, C_{p-1}` form a multiplicative
filtration: a product of a map vanishing below degree `p` and one vanishing below degree `q`
vanishes below degree `p + q`. In particular a product of `n` maps vanishing on `C_0` vanishes below
degree `n`.

## Main statements

* `EpsilonEridani.piece_le_ker_convMul`: the convolution filtration is multiplicative.
-/

public section

open TauCeti

namespace EpsilonEridani

/-- For a coalgebra whose comultiplication preserves an `ℕ`-grading, the convolution product of a
linear map vanishing on the pieces of degree `< p` and one vanishing on the pieces of degree `< q`
vanishes on the pieces of degree `< p + q`. -/
theorem piece_le_ker_convMul {R C A : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [Semiring A] [Algebra R A] (G : InternalGrading R C ℕ)
    (hΔ : LinearMap.IsHomogeneous (Coalgebra.comul (R := R) (A := C)) G.piece
      (G.tensorProduct G).piece 0)
    {f g : WithConv (C →ₗ[R] A)} {p q : ℕ}
    (hf : ∀ i < p, G.piece i ≤ LinearMap.ker f.ofConv)
    (hg : ∀ j < q, G.piece j ≤ LinearMap.ker g.ofConv) {n : ℕ} (hn : n < p + q) :
    G.piece n ≤ LinearMap.ker (f * g).ofConv := fun x hx => by
  refine LinearMap.mem_ker.mpr ((LinearMap.convMul_apply_congr_of_mem (𝒞 := G.piece)
    (by rwa [InternalGrading.ofDecomposition_piece_eq]) (f' := 0) (g' := 0) hx
    fun i j hij u hu v hv => ?_).trans (by simp))
  rcases lt_or_ge i p with hi | hi
  · simp [LinearMap.mem_ker.mp (hf i hi hu)]
  · simp [LinearMap.mem_ker.mp (hg j (by omega) hv)]

end EpsilonEridani
