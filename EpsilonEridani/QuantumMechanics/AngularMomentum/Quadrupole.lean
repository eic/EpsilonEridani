/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import PhyslibAlpha.QuantumMechanics.AngularMomentum.SpinOrbit
public import EpsilonEridani.QuantumMechanics.AngularMomentum.BasicExtensions
import EpsilonEridani.QuantumMechanics.AngularMomentum.Spin.OrbitExtensions

/-!
# The quadrupole coupling of two angular momenta

For an angular momentum `J` on `V` and two real three-vectors `a`, `b`, the quadrupole tensor

`Q(a, b) = ((J · a)(J · b) + (J · b)(J · a)) / 2 - (a · b) J² / 3`

(`PhyslibAlpha.Sl2.AngularMomentumRepresentation.quadrupole`) is the traceless symmetric part of
the products of two components of `J`: it is symmetric and real-bilinear in `a` and `b`, and its
trace over the standard basis `eₓ, e_y, e_z` vanishes, `Σᵢ Q(eᵢ, eᵢ) = 0`
(`sum_quadrupole_single_self`). It is the rank-two companion of the vector `J`.

For two angular momenta `L` on `V` and `S` on `W`, the full contraction of their quadrupole
tensors

`Q(L) : Q(S) = Σᵢⱼ Q_L(eᵢ, eⱼ) ⊗ Q_S(eᵢ, eⱼ)`

(`PhyslibAlpha.Sl2.AngularMomentumRepresentation.quadrupoleDot`) is the rank-two analogue of the
spin-orbit operator `L · S`. Within a multiplet of fixed `l` and `s` the angular part of a tensor
interaction, such as the tensor force between two spin-`1/2` particles or the electric quadrupole
hyperfine interaction, acts as a multiple of `Q(L) : Q(S)`. That is a consequence of the
Wigner–Eckart theorem which is not formalised here; between multiplets of different `l` a tensor
interaction also has matrix elements, whereas `Q(L) : Q(S)` has none. Of the tensor force only the
spin factor is treated: `S₁₂(a) = 6 Q_S(a, a)` for the total spin `S` of the two particles
(`EpsilonEridani.QuantumMechanics.SpinHalf.tensorForceOperatorAt_eq_smul_quadrupole`). This module
proves:

* **The Casimir form.** `Q(L) : Q(S) = (L · S)² + (L · S) / 2 - L² S² / 3`
  (`quadrupoleDot_eq`), from the commutation relations alone. Only the term `(L · S) / 2`
  remembers that the components do not commute.
* **The eigenvalues.** Hence on `V(m) ⊗ V(n)` (orbital angular momentum `l = m/2`, spin
  `s = n/2`) every vector of the `k`-th lowering string, a state of total angular momentum
  `J = (m + n)/2 - k`, is an eigenvector, with eigenvalue
  `X² + X / 2 - l(l + 1) s(s + 1) / 3`, where `X = (J(J + 1) - l(l + 1) - s(s + 1)) / 2` is the
  eigenvalue of `L · S` (`quadrupoleDotValue`, `quadrupoleDot_coupled_stringVec`).
* **The centre-of-gravity sum rule.** These eigenvalues, weighted by the multiplicities `2J + 1`,
  sum to zero (`sum_mul_quadrupoleDotValue_eq_zero`): an interaction acting on the multiplet as a
  multiple of `Q(L) : Q(S)` leaves its `(2J + 1)`-weighted centre of gravity unshifted at first
  order, as the spin-orbit interaction does (`PhyslibAlpha.Sl2.sum_mul_spinOrbitValue_eq_zero`).
  For the tensor operator `S₁₂(r̂)` this needs the identification described below, which is not
  formalised here. In operator form, `Q(L) : Q(S)` is traceless on `V ⊗ W` for any two angular
  momenta (`trace_quadrupoleDot`).
* **The `³P` triad.** For `l = s = 1` the eigenvalues on `J = 2, 1, 0` are `1/6`, `-5/6`, `5/3`
  (`quadrupoleDotValue_two_two_zero`, `quadrupoleDotValue_two_two_one`,
  `quadrupoleDotValue_two_two_two`), so `5 · 1/6 + 3 · (-5/6) + 1 · 5/3 = 0`.
* **Spin one half.** The coupling vanishes on every level when `s = 1/2`
  (`quadrupoleDotValue_one`), as it must: a spin `1/2` carries no quadrupole.

For a quark-antiquark pair in a multiplet of fixed orbital angular momentum `l ≥ 1` and spin
`s = 1`, the Wigner–Eckart theorem identifies the tensor operator `S₁₂(r̂)` with
`-12 / ((2l - 1)(2l + 3))` times `Q(L) : Q(S)`, which turns the eigenvalues above into the
familiar values `-4`, `2`, `-2/5` of `S₁₂` on the `³P₀`, `³P₁`, `³P₂` levels. That
identification of the orbital factor `r̂ᵢ r̂ⱼ - δᵢⱼ / 3` with a multiple of `Q_L(eᵢ, eⱼ)` is not
formalised here.

## Main definitions

* `PhyslibAlpha.Sl2.AngularMomentumRepresentation.quadrupole ρ a b`: the quadrupole tensor
  `Q(a, b)` of an angular momentum.
* `PhyslibAlpha.Sl2.AngularMomentumRepresentation.quadrupoleDot ρ₁ ρ₂`: the quadrupole coupling
  `Q(L) : Q(S)` on `V ⊗ W`.
* `PhyslibAlpha.Sl2.quadrupoleDotValue m n k`: its eigenvalue on the level
  `J = (m + n)/2 - k` of `V(m) ⊗ V(n)`.

## References

* H. B. G. Casimir, *On the interaction between atomic nuclei and electrons*, Teyler's Tweede
  Genootschap, Haarlem (1936) (the eigenvalues of the quadrupole coupling).
* A. Bohr and B. R. Mottelson, *Nuclear Structure*, vol. I, Benjamin (1969), Section 2-5 and
  Appendix 1A.
* W. Lucha, F. F. Schöberl and D. Gromes, *Bound states of quarks*, Phys. Rept. 200 (1991) 127
  (the tensor-operator expectation values in a quarkonium multiplet).
-/

public section

namespace PhyslibAlpha.Sl2

open scoped TensorProduct

open Matrix

namespace AngularMomentumRepresentation

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-! ### The quadrupole tensor of an angular momentum -/

/-- The quadrupole tensor `Q(a, b) = ((J · a)(J · b) + (J · b)(J · a)) / 2 - (a · b) J² / 3` of
an angular momentum `J` along two real three-vectors: the traceless symmetric part of the
products of two components of `J`. For an angular momentum given by spin matrices on
`EuclideanSpace ℂ n`, three times its components `Q(eᵢ, eⱼ)` are the matrices
`EpsilonEridani.Spin.spinTensorOperator` that define the tensor polarization of a spin density
matrix (`EpsilonEridani.Spin.toEuclideanLin_spinTensorOperator`). -/
noncomputable def quadrupole (ρ : AngularMomentumRepresentation V) (a b : Fin 3 → ℝ) :
    Module.End ℂ V :=
  (1 / 2 : ℂ) • (ρ.Jalong a * ρ.Jalong b + ρ.Jalong b * ρ.Jalong a) -
    ((a ⬝ᵥ b : ℝ) / 3 : ℂ) • ρ.Jsq

/-- The defining formula `Q(a, b) = ((J · a)(J · b) + (J · b)(J · a)) / 2 - (a · b) J² / 3`. -/
theorem quadrupole_def (ρ : AngularMomentumRepresentation V) (a b : Fin 3 → ℝ) :
    ρ.quadrupole a b = (1 / 2 : ℂ) • (ρ.Jalong a * ρ.Jalong b + ρ.Jalong b * ρ.Jalong a) -
      ((a ⬝ᵥ b : ℝ) / 3 : ℂ) • ρ.Jsq :=
  (rfl)

/-- The quadrupole tensor is symmetric: `Q(a, b) = Q(b, a)`. -/
theorem quadrupole_comm (ρ : AngularMomentumRepresentation V) (a b : Fin 3 → ℝ) :
    ρ.quadrupole a b = ρ.quadrupole b a := by
  rw [quadrupole_def, quadrupole_def, add_comm (ρ.Jalong b * ρ.Jalong a), dotProduct_comm]

/-- The diagonal of the quadrupole tensor: `Q(a, a) = (J · a)² - (a · a) J² / 3`. -/
theorem quadrupole_self (ρ : AngularMomentumRepresentation V) (a : Fin 3 → ℝ) :
    ρ.quadrupole a a = ρ.Jalong a * ρ.Jalong a - ((a ⬝ᵥ a : ℝ) / 3 : ℂ) • ρ.Jsq := by
  rw [quadrupole_def, ← two_smul ℂ (ρ.Jalong a * ρ.Jalong a), smul_smul]
  norm_num

/-- The quadrupole tensor is additive in its first vector. -/
@[simp]
theorem quadrupole_add_left (ρ : AngularMomentumRepresentation V) (a b c : Fin 3 → ℝ) :
    ρ.quadrupole (a + b) c = ρ.quadrupole a c + ρ.quadrupole b c := by
  simp only [quadrupole_def, Jalong_add, add_dotProduct, Complex.ofReal_add, add_mul, mul_add]
  module

/-- The quadrupole tensor is additive in its second vector. -/
@[simp]
theorem quadrupole_add_right (ρ : AngularMomentumRepresentation V) (a b c : Fin 3 → ℝ) :
    ρ.quadrupole a (b + c) = ρ.quadrupole a b + ρ.quadrupole a c := by
  rw [quadrupole_comm, quadrupole_add_left, quadrupole_comm ρ b, quadrupole_comm ρ c]

/-- The quadrupole tensor is homogeneous over `ℝ` in its first vector. -/
@[simp]
theorem quadrupole_smul_left (ρ : AngularMomentumRepresentation V) (t : ℝ) (a b : Fin 3 → ℝ) :
    ρ.quadrupole (t • a) b = (t : ℂ) • ρ.quadrupole a b := by
  simp only [quadrupole_def, Jalong_smul, smul_dotProduct, smul_eq_mul, Complex.ofReal_mul,
    smul_mul_assoc, mul_smul_comm]
  module

/-- The quadrupole tensor is homogeneous over `ℝ` in its second vector. -/
@[simp]
theorem quadrupole_smul_right (ρ : AngularMomentumRepresentation V) (t : ℝ) (a b : Fin 3 → ℝ) :
    ρ.quadrupole a (t • b) = (t : ℂ) • ρ.quadrupole a b := by
  rw [quadrupole_comm, quadrupole_smul_left, quadrupole_comm]

/-- The quadrupole tensor vanishes when its first vector does. -/
@[simp]
theorem quadrupole_zero_left (ρ : AngularMomentumRepresentation V) (b : Fin 3 → ℝ) :
    ρ.quadrupole 0 b = 0 := by
  simpa using ρ.quadrupole_smul_left 0 0 b

/-- The quadrupole tensor vanishes when its second vector does. -/
@[simp]
theorem quadrupole_zero_right (ρ : AngularMomentumRepresentation V) (a : Fin 3 → ℝ) :
    ρ.quadrupole a 0 = 0 := by
  rw [quadrupole_comm, quadrupole_zero_left]

/-- The quadrupole tensor changes sign with its first vector. -/
@[simp]
theorem quadrupole_neg_left (ρ : AngularMomentumRepresentation V) (a b : Fin 3 → ℝ) :
    ρ.quadrupole (-a) b = -ρ.quadrupole a b := by
  simpa using ρ.quadrupole_smul_left (-1) a b

/-- The quadrupole tensor changes sign with its second vector. -/
@[simp]
theorem quadrupole_neg_right (ρ : AngularMomentumRepresentation V) (a b : Fin 3 → ℝ) :
    ρ.quadrupole a (-b) = -ρ.quadrupole a b := by
  rw [quadrupole_comm, quadrupole_neg_left, quadrupole_comm]

/-- The quadrupole tensor respects subtraction in its first vector. -/
@[simp]
theorem quadrupole_sub_left (ρ : AngularMomentumRepresentation V) (a b c : Fin 3 → ℝ) :
    ρ.quadrupole (a - b) c = ρ.quadrupole a c - ρ.quadrupole b c := by
  simp only [sub_eq_add_neg, quadrupole_add_left, quadrupole_neg_left]

/-- The quadrupole tensor respects subtraction in its second vector. -/
@[simp]
theorem quadrupole_sub_right (ρ : AngularMomentumRepresentation V) (a b c : Fin 3 → ℝ) :
    ρ.quadrupole a (b - c) = ρ.quadrupole a b - ρ.quadrupole a c := by
  simp only [sub_eq_add_neg, quadrupole_add_right, quadrupole_neg_right]

/-- The quadrupole tensor is traceless: summed along the diagonal of the standard basis it
vanishes, `Q(eₓ, eₓ) + Q(e_y, e_y) + Q(e_z, e_z) = 0`. -/
@[simp]
theorem sum_quadrupole_single_self (ρ : AngularMomentumRepresentation V) :
    ∑ i : Fin 3, ρ.quadrupole (Pi.single i 1) (Pi.single i 1) = 0 := by
  simp only [quadrupole_self, Fin.sum_univ_three, Jalong_single_zero, Jalong_single_one,
    Jalong_single_two, single_dotProduct, Pi.single_eq_same, one_mul, Complex.ofReal_one, Jsq]
  module

section Trace

attribute [local instance 100] LieRing.ofAssociativeRing

/-- If `[x, z] = i y`, then `[x², z] = i (x y + y x)`. -/
private theorem lie_mul_self_of_lie {x y z : Module.End ℂ V} (h : ⁅x, z⁆ = Complex.I • y) :
    ⁅x * x, z⁆ = Complex.I • (x * y + y * x) := by
  rw [leibniz_end, h, mul_smul_comm, smul_mul_assoc, smul_add]

/-- If `[z, x] = i y` and `[x, y] = i z`, then `[y z, x] = i (y² - z²)`. -/
private theorem lie_mul_of_lie {x y z : Module.End ℂ V} (hzx : ⁅z, x⁆ = Complex.I • y)
    (hxy : ⁅x, y⁆ = Complex.I • z) : ⁅y * z, x⁆ = Complex.I • (y * y - z * z) := by
  rw [leibniz_end, hzx, ← lie_skew, hxy, mul_smul_comm, neg_mul, smul_mul_assoc, smul_sub,
    sub_eq_add_neg]

/-- The quadrupole tensor as a combination of the anticommutators of distinct components and the
differences of their squares, each of which is a multiple of a commutator. -/
private theorem quadrupole_eq_add (ρ : AngularMomentumRepresentation V) (a b : Fin 3 → ℝ) :
    ρ.quadrupole a b =
      ((a 0 * b 1 + a 1 * b 0) / 2 : ℂ) • (ρ.Jy * ρ.Jx + ρ.Jx * ρ.Jy) +
      ((a 1 * b 2 + a 2 * b 1) / 2 : ℂ) • (ρ.Jz * ρ.Jy + ρ.Jy * ρ.Jz) +
      ((a 2 * b 0 + a 0 * b 2) / 2 : ℂ) • (ρ.Jx * ρ.Jz + ρ.Jz * ρ.Jx) +
      ((a 1 * b 1 - a 2 * b 2) / 3 : ℂ) • (ρ.Jy * ρ.Jy - ρ.Jz * ρ.Jz) +
      ((a 2 * b 2 - a 0 * b 0) / 3 : ℂ) • (ρ.Jz * ρ.Jz - ρ.Jx * ρ.Jx) +
      ((a 0 * b 0 - a 1 * b 1) / 3 : ℂ) • (ρ.Jx * ρ.Jx - ρ.Jy * ρ.Jy) := by
  simp only [quadrupole_def, Jalong_def, Jsq, dotProduct, Fin.sum_univ_three, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, Complex.ofReal_add, Complex.ofReal_mul]
  module

/-- Every component of the quadrupole tensor is a traceless operator: `tr Q(a, b) = 0` (zero by
convention when `V` is infinite-dimensional). -/
@[simp]
theorem trace_quadrupole (ρ : AngularMomentumRepresentation V) (a b : Fin 3 → ℝ) :
    LinearMap.trace ℂ V (ρ.quadrupole a b) = 0 := by
  simp only [quadrupole_eq_add, map_add, map_smul, smul_zero, add_zero,
    LinearMap.trace_eq_zero_of_lie_eq_smul Complex.I_ne_zero
      (lie_mul_self_of_lie ρ.comm_yz),
    LinearMap.trace_eq_zero_of_lie_eq_smul Complex.I_ne_zero
      (lie_mul_self_of_lie ρ.comm_zx),
    LinearMap.trace_eq_zero_of_lie_eq_smul Complex.I_ne_zero
      (lie_mul_self_of_lie ρ.comm_xy),
    LinearMap.trace_eq_zero_of_lie_eq_smul Complex.I_ne_zero
      (lie_mul_of_lie ρ.comm_zx ρ.comm_xy),
    LinearMap.trace_eq_zero_of_lie_eq_smul Complex.I_ne_zero
      (lie_mul_of_lie ρ.comm_xy ρ.comm_yz),
    LinearMap.trace_eq_zero_of_lie_eq_smul Complex.I_ne_zero
      (lie_mul_of_lie ρ.comm_yz ρ.comm_zx)]

/-- Every component of the quadrupole tensor, acting on the left factor of `V ⊗ W`, is traceless
when tensored with an arbitrary endomorphism: `tr (Q(a, b) ⊗ d) = 0` for every
`d : Module.End ℂ W`. -/
@[simp]
theorem trace_tensorProduct_quadrupole_left (ρ : AngularMomentumRepresentation V)
    (a b : Fin 3 → ℝ) (d : Module.End ℂ W) :
    LinearMap.trace ℂ (V ⊗[ℂ] W) (TensorProduct.map (ρ.quadrupole a b) d) = 0 := by
  rw [quadrupole_eq_add]
  -- Distribute only the outer sum: `simp` would split the anticommutators as well.
  repeat rw [TensorProduct.map_add_left]
  simp only [TensorProduct.map_smul_left, map_add, map_smul, smul_zero, add_zero,
    LinearMap.trace_tensorProduct_eq_zero_of_lie_eq_smul Complex.I_ne_zero
      (lie_mul_self_of_lie ρ.comm_yz),
    LinearMap.trace_tensorProduct_eq_zero_of_lie_eq_smul Complex.I_ne_zero
      (lie_mul_self_of_lie ρ.comm_zx),
    LinearMap.trace_tensorProduct_eq_zero_of_lie_eq_smul Complex.I_ne_zero
      (lie_mul_self_of_lie ρ.comm_xy),
    LinearMap.trace_tensorProduct_eq_zero_of_lie_eq_smul Complex.I_ne_zero
      (lie_mul_of_lie ρ.comm_zx ρ.comm_xy),
    LinearMap.trace_tensorProduct_eq_zero_of_lie_eq_smul Complex.I_ne_zero
      (lie_mul_of_lie ρ.comm_xy ρ.comm_yz),
    LinearMap.trace_tensorProduct_eq_zero_of_lie_eq_smul Complex.I_ne_zero
      (lie_mul_of_lie ρ.comm_yz ρ.comm_zx)]

end Trace

/-! ### The quadrupole coupling of two angular momenta -/

/-- The quadrupole coupling `Q(L) : Q(S) = Σᵢⱼ Q_L(eᵢ, eⱼ) ⊗ Q_S(eᵢ, eⱼ)` of two angular momenta
on `V ⊗ W`: the full contraction of their quadrupole tensors, the rank-two analogue of the scalar
product `L · S` (`PhyslibAlpha.Sl2.AngularMomentumRepresentation.dot`). -/
noncomputable def quadrupoleDot (ρ₁ : AngularMomentumRepresentation V)
    (ρ₂ : AngularMomentumRepresentation W) : Module.End ℂ (V ⊗[ℂ] W) :=
  ∑ i : Fin 3, ∑ j : Fin 3, TensorProduct.map (ρ₁.quadrupole (Pi.single i 1) (Pi.single j 1))
    (ρ₂.quadrupole (Pi.single i 1) (Pi.single j 1))

/-- The defining formula `Q(L) : Q(S) = Σᵢⱼ Q_L(eᵢ, eⱼ) ⊗ Q_S(eᵢ, eⱼ)`. -/
theorem quadrupoleDot_def (ρ₁ : AngularMomentumRepresentation V)
    (ρ₂ : AngularMomentumRepresentation W) :
    quadrupoleDot ρ₁ ρ₂ = ∑ i : Fin 3, ∑ j : Fin 3,
      TensorProduct.map (ρ₁.quadrupole (Pi.single i 1) (Pi.single j 1))
        (ρ₂.quadrupole (Pi.single i 1) (Pi.single j 1)) :=
  (rfl)

/-- **The Casimir form of the quadrupole coupling.**
`Q(L) : Q(S) = (L · S)² + (L · S) / 2 - L² S² / 3`. The term `(L · S) / 2` comes from the
commutators of the components; the term `- L² S² / 3` from removing the traces. -/
theorem quadrupoleDot_eq (ρ₁ : AngularMomentumRepresentation V)
    (ρ₂ : AngularMomentumRepresentation W) :
    quadrupoleDot ρ₁ ρ₂ = dot ρ₁ ρ₂ * dot ρ₁ ρ₂ + (1 / 2 : ℂ) • dot ρ₁ ρ₂ -
      (1 / 3 : ℂ) • TensorProduct.map ρ₁.Jsq ρ₂.Jsq := by
  refine TensorProduct.ext' fun x y => ?_
  simp only [quadrupoleDot_def, quadrupole_def, dot, Jsq, Fin.sum_univ_three, Jalong_single_zero,
    Jalong_single_one, Jalong_single_two, single_dotProduct, Pi.single_apply, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, Complex.ofReal_one, Complex.ofReal_zero, zero_div,
    zero_smul, sub_zero, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, TensorProduct.map_tmul, map_add, Jy_Jx_apply, Jz_Jy_apply, Jz_Jx_apply]
  simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_sub,
    TensorProduct.sub_tmul, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
  -- Both sides are now combinations of the normally ordered products `Lᵢ Lⱼ x ⊗ Sₖ Sₗ y`
  -- (`i ≤ j`, `k ≤ l`) and their lower-order companions. Their coefficients agree once
  -- `i² = -1` is used, which `module` would treat as an atom, so compare them one by one.
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- **The quadrupole coupling is traceless**: `tr (Q(L) : Q(S)) = 0` on `V ⊗ W` for any two
angular momenta (zero by convention when `V ⊗ W` is infinite-dimensional). -/
@[simp]
theorem trace_quadrupoleDot (ρ₁ : AngularMomentumRepresentation V)
    (ρ₂ : AngularMomentumRepresentation W) :
    LinearMap.trace ℂ (V ⊗[ℂ] W) (quadrupoleDot ρ₁ ρ₂) = 0 := by
  simp only [quadrupoleDot_def, map_sum, trace_tensorProduct_quadrupole_left,
    Finset.sum_const_zero]

end AngularMomentumRepresentation

/-! ### The eigenvalues and the centre-of-gravity sum rule -/

open AngularMomentumRepresentation

variable {m n : ℕ}

/-- The eigenvalue `X² + X / 2 - l(l + 1) s(s + 1) / 3` of the quadrupole coupling `Q(L) : Q(S)`
on the level `J = (m + n)/2 - k` of `V(m) ⊗ V(n)`, with `l = m/2`, `s = n/2` and
`X = (J(J + 1) - l(l + 1) - s(s + 1)) / 2` the eigenvalue of `L · S` there
(`PhyslibAlpha.Sl2.spinOrbitValue`). -/
noncomputable def quadrupoleDotValue (m n k : ℕ) : ℂ :=
  spinOrbitValue m n k ^ 2 + spinOrbitValue m n k / 2 -
    (m : ℂ) / 2 * ((m : ℂ) / 2 + 1) * ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1)) / 3

/-- The defining formula of the eigenvalue of the quadrupole coupling in terms of the eigenvalue
`X` of `L · S`: `X² + X / 2 - l(l + 1) s(s + 1) / 3`. -/
theorem quadrupoleDotValue_def (m n k : ℕ) :
    quadrupoleDotValue m n k = spinOrbitValue m n k ^ 2 + spinOrbitValue m n k / 2 -
      (m : ℂ) / 2 * ((m : ℂ) / 2 + 1) * ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1)) / 3 :=
  (rfl)

/-- **The eigenvalues of the quadrupole coupling.** The `i`-th vector `stringVec m n k i` of the
`k`-th lowering string of `V(m) ⊗ V(n)`, a state of total angular momentum `J = (m + n)/2 - k`, is
an eigenvector of `Q(L) : Q(S)` with eigenvalue `X² + X / 2 - l(l + 1) s(s + 1) / 3`, where
`l = m/2`, `s = n/2` and `X = (J(J + 1) - l(l + 1) - s(s + 1)) / 2`. -/
theorem quadrupoleDot_coupled_stringVec {k : ℕ} (hmn : 0 < m + n) (hkm : k ≤ m) (hkn : k ≤ n)
    (i : ℕ) :
    quadrupoleDot (standard m) (standard n) (stringVec m n k i) =
      quadrupoleDotValue m n k • stringVec m n k i := by
  have hX := dot_coupled_stringVec hmn hkm hkn i
  rw [quadrupoleDot_eq, Jsq_standard, Jsq_standard, quadrupoleDotValue_def]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    hX, map_smul, TensorProduct.map_smul_left, TensorProduct.map_smul_right, Module.End.one_eq_id,
    TensorProduct.map_id, LinearMap.id_apply, smul_smul]
  module

/-- The eigenvalue of the quadrupole coupling is symmetric under the exchange of `l = m/2` and
`s = n/2`. -/
theorem quadrupoleDotValue_comm (m n k : ℕ) :
    quadrupoleDotValue m n k = quadrupoleDotValue n m k := by
  rw [quadrupoleDotValue_def, quadrupoleDotValue_def, spinOrbitValue_comm m n]
  ring

/-- **The centre-of-gravity sum rule for the quadrupole coupling.** The eigenvalues of
`Q(L) : Q(S)` on the levels `J = (m + n)/2 - k`, `0 ≤ k ≤ min m n`, of the multiplet
`V(m) ⊗ V(n)` (orbital angular momentum `l = m/2`, spin `s = n/2`), weighted by their
multiplicities `2J + 1`, sum to zero. So an interaction acting on the multiplet as a multiple of
`Q(L) : Q(S)` does not move its `(2J + 1)`-weighted centre of gravity at first order. -/
theorem sum_mul_quadrupoleDotValue_eq_zero (m n : ℕ) :
    ∑ k ∈ Finset.range (min m n + 1),
      (((m + n - 2 * k : ℕ) : ℂ) + 1) * quadrupoleDotValue m n k = 0 := by
  wlog hnm : n ≤ m generalizing m n
  · have h := this n m (by omega)
    simp only [Nat.add_comm n m, ← quadrupoleDotValue_comm m n] at h
    rwa [min_comm]
  rw [min_eq_right hnm]
  -- With `y = J + 1/2` the summand is `2y h(y²)` for a quadratic `h`, and a cubic `G` with
  -- `G((y + 1/2)²) - G((y - 1/2)²) = 2y h(y²)` gives the primitive `F J = G((J + 1)²)` for the
  -- unit step, so that the sum telescopes between the top level `l + s` and one step below the
  -- bottom level `l - s`.
  let d : ℂ := 1 / 4 + (m : ℂ) / 2 * ((m : ℂ) / 2 + 1) + (n : ℂ) / 2 * ((n : ℂ) / 2 + 1)
  let e : ℂ := (m : ℂ) / 2 * ((m : ℂ) / 2 + 1) * ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1))
  let G : ℂ → ℂ := fun z =>
    z ^ 3 / 12 + (1 / 48 - d / 4) * z ^ 2 + (d ^ 2 / 4 - d / 8 - e / 3 - 5 / 192) * z
  let F : ℂ → ℂ := fun x => G ((x + 1) ^ 2)
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (((m + n - 2 * k : ℕ) : ℂ) + 1) * quadrupoleDotValue m n k =
        F ((m + n : ℂ) / 2 - k) - F ((m + n : ℂ) / 2 - (k + 1 : ℕ)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [quadrupoleDotValue_def, spinOrbitValue, Nat.cast_sub (by omega)]
    simp only [F, G, d, e]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_range_sub' (fun i : ℕ => F ((m + n : ℂ) / 2 - i))]
  simp only [F, G, d, e]
  push_cast
  ring

/-! ### The `³P` triad and spin one half -/

/-- In a multiplet with `l = s = 1`, such as the spin-triplet P-wave levels `³P_J` of a
quark-antiquark pair, `Q(L) : Q(S) = 1/6` on the level `J = 2`. -/
@[simp]
theorem quadrupoleDotValue_two_two_zero : quadrupoleDotValue 2 2 0 = 1 / 6 := by
  norm_num [quadrupoleDotValue_def]

/-- In a multiplet with `l = s = 1`, `Q(L) : Q(S) = -5/6` on the level `J = 1`. -/
@[simp]
theorem quadrupoleDotValue_two_two_one : quadrupoleDotValue 2 2 1 = -5 / 6 := by
  norm_num [quadrupoleDotValue_def]

/-- In a multiplet with `l = s = 1`, `Q(L) : Q(S) = 5/3` on the level `J = 0`. With the values
`1/6` and `-5/6` on the levels `J = 2` and `J = 1`, this is the case `l = s = 1` of
`sum_mul_quadrupoleDotValue_eq_zero`: `5 · 1/6 + 3 · (-5/6) + 1 · 5/3 = 0`. -/
@[simp]
theorem quadrupoleDotValue_two_two_two : quadrupoleDotValue 2 2 2 = 5 / 3 := by
  norm_num [quadrupoleDotValue_def]

/-- The quadrupole coupling vanishes on both levels `J = l ± 1/2` when the spin is `s = 1/2`. -/
theorem quadrupoleDotValue_one {k : ℕ} (hk : k ≤ 1) (hkm : k ≤ m) :
    quadrupoleDotValue m 1 k = 0 := by
  rw [quadrupoleDotValue_def, spinOrbitValue]
  interval_cases k
  · simp only [Nat.mul_zero, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
    ring
  · rw [show m + 1 - 2 * 1 = m - 1 by omega, Nat.cast_sub (by omega)]
    push_cast
    ring

end PhyslibAlpha.Sl2
