/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import PhyslibAlpha.QuantumMechanics.AngularMomentum.SpinOrbit

/-!
# The centre of gravity of a spin-orbit multiplet

For two angular momenta `L` on `V` and `S` on `W`, the spin-orbit operator
`L · S = Lx ⊗ Sx + Ly ⊗ Sy + Lz ⊗ Sz` (`PhyslibAlpha.Sl2.AngularMomentumRepresentation.dot`)
splits the levels of a multiplet of fixed `l` and `s` according to the total angular momentum
`J`: on the states of total angular momentum `J` it acts by
`(J(J + 1) - l(l + 1) - s(s + 1)) / 2` (`PhyslibAlpha.Sl2.spinOrbitValue`,
`PhyslibAlpha.Sl2.dot_coupled_stringVec`). This module proves that these splittings leave the
centre of gravity of the multiplet unchanged, in two forms.

* **Operator form.** `L · S` is traceless on `V ⊗ W` (`trace_dot`). The reason is that each
  Cartesian component of an angular momentum is a commutator, `i Jz = [Jx, Jy]` and cyclically,
  so it is traceless (`trace_Jx`, `trace_Jy`, `trace_Jz`), and each term `Jᵢ ⊗ Jᵢ` of `L · S` is
  itself a commutator on `V ⊗ W`. The argument needs no finiteness hypothesis; the statements
  have content for finite-dimensional `V` and `W`, `LinearMap.trace` being zero by convention
  otherwise.
* **Level form.** The eigenvalues of `L · S` on the levels `J = l + s, l + s - 1, …, |l - s|`,
  weighted by the multiplicities `2J + 1`, sum to zero:
  `∑_J (2J + 1) (J(J + 1) - l(l + 1) - s(s + 1)) / 2 = 0` (`sum_mul_spinOrbitValue_eq_zero`).

With a spin-orbit interaction `ζ L · S`, first-order perturbation theory shifts each level `J` by
`ζ` times the value of `L · S` on it, and the level form says that the `(2J + 1)`-weighted mean of
these shifts, the centre of gravity of the multiplet, is not moved. The two forms express the same
fact, since by the Clebsch-Gordan decomposition `V(2l) ⊗ V(2s) ≅ ⨁_J V(2J)` the trace of `L · S`
is the weighted sum of its eigenvalues; that identification is not formalised here, and the two
forms are proved independently.

## Main results

* `PhyslibAlpha.Sl2.AngularMomentumRepresentation.trace_Jx`, `trace_Jy`, `trace_Jz`: the
  Cartesian components of an angular momentum are traceless.
* `PhyslibAlpha.Sl2.AngularMomentumRepresentation.trace_dot`: `tr (L · S) = 0`.
* `PhyslibAlpha.Sl2.spinOrbitValue_comm`: the spin-orbit eigenvalue is symmetric in `l` and `s`.
* `PhyslibAlpha.Sl2.sum_mul_spinOrbitValue_eq_zero`:
  `∑_J (2J + 1) (J(J + 1) - l(l + 1) - s(s + 1)) / 2 = 0`.
* `PhyslibAlpha.Sl2.spinOrbitValue_two_two_zero`, `spinOrbitValue_two_two_one`,
  `spinOrbitValue_two_two_two`: the values `1`, `-1`, `-2` of `L · S` on the levels
  `J = 2, 1, 0` of a `³P` triad (`l = s = 1`).

## References

* E. U. Condon and G. H. Shortley, *The Theory of Atomic Spectra*, Cambridge University Press
  (1935) (the spin-orbit interval rule and the centre of gravity of a multiplet).
* C. Quigg and J. L. Rosner, *Quantum mechanics with applications to quarkonium*, Phys. Rept. 56
  (1979) 167 (spin-dependent splittings of the quarkonium levels).
-/

@[expose] public section

namespace PhyslibAlpha.Sl2

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace AngularMomentumRepresentation

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The `z`-component of an angular momentum is traceless, being `-i [Jx, Jy]`. -/
@[simp]
theorem trace_Jz (ρ : AngularMomentumRepresentation V) : LinearMap.trace ℂ V ρ.Jz = 0 := by
  have h := LinearMap.trace_lie ρ.Jx ρ.Jy
  rw [ρ.comm_xy, map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero

/-- The `x`-component of an angular momentum is traceless, being `-i [Jy, Jz]`. -/
@[simp]
theorem trace_Jx (ρ : AngularMomentumRepresentation V) : LinearMap.trace ℂ V ρ.Jx = 0 := by
  have h := LinearMap.trace_lie ρ.Jy ρ.Jz
  rw [ρ.comm_yz, map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero

/-- The `y`-component of an angular momentum is traceless, being `-i [Jz, Jx]`. -/
@[simp]
theorem trace_Jy (ρ : AngularMomentumRepresentation V) : LinearMap.trace ℂ V ρ.Jy = 0 := by
  have h := LinearMap.trace_lie ρ.Jz ρ.Jx
  rw [ρ.comm_zx, map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero

/-- **The spin-orbit operator is traceless**: `tr (L · S) = 0` on `V ⊗ W`. Each term
`Jᵢ ⊗ Jᵢ` of `L · S` is `-i` times `[Jⱼ, Jₖ] ⊗ Jᵢ` for the cyclic successors `j`, `k` of `i`,
which is a commutator on `V ⊗ W`. -/
@[simp]
theorem trace_dot (ρ₁ : AngularMomentumRepresentation V) (ρ₂ : AngularMomentumRepresentation W) :
    LinearMap.trace ℂ (V ⊗[ℂ] W) (dot ρ₁ ρ₂) = 0 := by
  -- If `[a, b] = i c`, then `i (c ⊗ d) = [a, b] ⊗ d = [a ⊗ 1, b ⊗ d]` is a commutator.
  have key : ∀ (a b c : Module.End ℂ V) (d : Module.End ℂ W), ⁅a, b⁆ = Complex.I • c →
      LinearMap.trace ℂ (V ⊗[ℂ] W) (TensorProduct.map c d) = 0 := by
    intro a b c d hab
    have hlie : Complex.I • TensorProduct.map c d = ⁅a.rTensor W, TensorProduct.map b d⁆ := by
      rw [← TensorProduct.map_smul_left, ← hab]
      refine TensorProduct.ext' fun x y => ?_
      simp [Ring.lie_def, LinearMap.rTensor_tmul, TensorProduct.sub_tmul]
    have h := LinearMap.trace_lie (a.rTensor W) (TensorProduct.map b d)
    rw [← hlie, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero
  rw [dot, map_add, map_add, key _ _ _ ρ₂.Jx ρ₁.comm_yz, key _ _ _ ρ₂.Jy ρ₁.comm_zx,
    key _ _ _ ρ₂.Jz ρ₁.comm_xy, add_zero, add_zero]

end AngularMomentumRepresentation

/-- The spin-orbit eigenvalue `(J(J + 1) - l(l + 1) - s(s + 1)) / 2` is symmetric under the
exchange of `l = m/2` and `s = n/2`. -/
theorem spinOrbitValue_comm (m n k : ℕ) : spinOrbitValue m n k = spinOrbitValue n m k := by
  rw [spinOrbitValue, spinOrbitValue, Nat.add_comm m n]
  ring

/-- **The spin-orbit centre-of-gravity sum rule.** The eigenvalues of `L · S` on the levels
`J = (m + n)/2 - k`, `0 ≤ k ≤ min m n`, of the multiplet `V(m) ⊗ V(n)` (orbital angular momentum
`l = m/2`, spin `s = n/2`), weighted by their multiplicities `2J + 1`, sum to zero:
`∑_J (2J + 1) (J(J + 1) - l(l + 1) - s(s + 1)) / 2 = 0`. So a spin-orbit interaction does not move
the `(2J + 1)`-weighted centre of gravity of the multiplet at first order. -/
theorem sum_mul_spinOrbitValue_eq_zero (m n : ℕ) :
    ∑ k ∈ Finset.range (min m n + 1),
      (((m + n - 2 * k : ℕ) : ℂ) + 1) * spinOrbitValue m n k = 0 := by
  wlog hnm : n ≤ m generalizing m n
  · have h := this n m (by omega)
    simp only [Nat.add_comm n m, ← spinOrbitValue_comm m n] at h
    rwa [min_comm]
  rw [min_eq_right hnm]
  -- A primitive `F` of `(2x + 1)(x(x + 1) - l(l + 1) - s(s + 1))` for the unit step, so that the
  -- sum telescopes between the top level `l + s` and one step below the bottom level `l - s`.
  let F : ℂ → ℂ := fun x =>
    x * (x + 1) * (x * (x + 1) + 1) / 2 + x * (x + 1) * (2 * x + 1) / 2 -
      ((m : ℂ) / 2 * ((m : ℂ) / 2 + 1) + (n : ℂ) / 2 * ((n : ℂ) / 2 + 1)) * (x + 1) ^ 2
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (((m + n - 2 * k : ℕ) : ℂ) + 1) * spinOrbitValue m n k =
        (F ((m + n : ℂ) / 2 - k) - F ((m + n : ℂ) / 2 - (k + 1 : ℕ))) / 2 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [spinOrbitValue, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div,
    Finset.sum_range_sub' (fun i : ℕ => F ((m + n : ℂ) / 2 - i))]
  push_cast
  ring

/-! ### The `³P` triad -/

/-- In a multiplet with `l = s = 1`, such as the spin-triplet P-wave levels `³P_J` of a
quark-antiquark pair, `L · S = 1` on the level `J = 2`. -/
@[simp]
theorem spinOrbitValue_two_two_zero : spinOrbitValue 2 2 0 = 1 := by
  norm_num [spinOrbitValue]

/-- In a multiplet with `l = s = 1`, `L · S = -1` on the level `J = 1`. -/
@[simp]
theorem spinOrbitValue_two_two_one : spinOrbitValue 2 2 1 = -1 := by
  norm_num [spinOrbitValue]

/-- In a multiplet with `l = s = 1`, `L · S = -2` on the level `J = 0`. With the values `1` and
`-1` on the levels `J = 2` and `J = 1`, this is the case `l = s = 1` of
`sum_mul_spinOrbitValue_eq_zero`: `5 · 1 + 3 · (-1) + 1 · (-2) = 0`. -/
@[simp]
theorem spinOrbitValue_two_two_two : spinOrbitValue 2 2 2 = -2 := by
  norm_num [spinOrbitValue]

end PhyslibAlpha.Sl2
