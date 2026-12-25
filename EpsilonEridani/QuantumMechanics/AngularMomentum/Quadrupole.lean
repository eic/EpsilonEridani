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
trace over a basis vanishes, `Σᵢ Q(eᵢ, eᵢ) = 0`. It is the rank-two companion of the vector `J`.

For two angular momenta `L` on `V` and `S` on `W`, the full contraction of their quadrupole
tensors

`Q(L) : Q(S) = Σᵢⱼ Q_L(eᵢ, eⱼ) ⊗ Q_S(eᵢ, eⱼ)`

(`PhyslibAlpha.Sl2.AngularMomentumRepresentation.quadrupoleDot`) is the rank-two analogue of the
spin-orbit operator `L · S`. It is the angular part of the tensor interactions of quantum
mechanics: the spin factor of the tensor operator `S₁₂(a)` of two spin-`1/2` particles is
`6 Q_S(a, a)` for their total spin `S`, and the electric quadrupole hyperfine interaction of a
nucleus with its electron cloud has the same structure. This module proves:

* **The Casimir form.** `Q(L) : Q(S) = (L · S)² + (L · S) / 2 - L² S² / 3`
  (`quadrupoleDot_eq`), from the commutation relations alone. Only the term `(L · S) / 2`
  remembers that the components do not commute.
* **The eigenvalues.** Hence on `V(m) ⊗ V(n)` (orbital angular momentum `l = m/2`, spin
  `s = n/2`) every state of total angular momentum `J` is an eigenvector, with eigenvalue
  `X² + X / 2 - l(l + 1) s(s + 1) / 3`, where `X = (J(J + 1) - l(l + 1) - s(s + 1)) / 2` is the
  eigenvalue of `L · S` (`quadrupoleDotValue`, `quadrupoleDot_coupled_stringVec`).
* **The centre-of-gravity sum rule.** These eigenvalues, weighted by the multiplicities `2J + 1`,
  sum to zero (`sum_mul_quadrupoleDotValue_eq_zero`): a tensor interaction leaves the
  `(2J + 1)`-weighted centre of gravity of a multiplet unshifted at first order, as the spin-orbit
  interaction does (`PhyslibAlpha.Sl2.sum_mul_spinOrbitValue_eq_zero`).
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
products of two components of `J`. -/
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
theorem quadrupole_add_left (ρ : AngularMomentumRepresentation V) (a b c : Fin 3 → ℝ) :
    ρ.quadrupole (a + b) c = ρ.quadrupole a c + ρ.quadrupole b c := by
  simp only [quadrupole_def, Jalong_add, add_dotProduct, Complex.ofReal_add, add_mul, mul_add]
  module

/-- The quadrupole tensor is additive in its second vector. -/
theorem quadrupole_add_right (ρ : AngularMomentumRepresentation V) (a b c : Fin 3 → ℝ) :
    ρ.quadrupole a (b + c) = ρ.quadrupole a b + ρ.quadrupole a c := by
  rw [quadrupole_comm, quadrupole_add_left, quadrupole_comm ρ b, quadrupole_comm ρ c]

/-- The quadrupole tensor is homogeneous over `ℝ` in its first vector. -/
theorem quadrupole_smul_left (ρ : AngularMomentumRepresentation V) (t : ℝ) (a b : Fin 3 → ℝ) :
    ρ.quadrupole (t • a) b = (t : ℂ) • ρ.quadrupole a b := by
  simp only [quadrupole_def, Jalong_smul, smul_dotProduct, smul_eq_mul, Complex.ofReal_mul,
    smul_mul_assoc, mul_smul_comm]
  module

/-- The quadrupole tensor is homogeneous over `ℝ` in its second vector. -/
theorem quadrupole_smul_right (ρ : AngularMomentumRepresentation V) (t : ℝ) (a b : Fin 3 → ℝ) :
    ρ.quadrupole a (t • b) = (t : ℂ) • ρ.quadrupole a b := by
  rw [quadrupole_comm, quadrupole_smul_left, quadrupole_comm]

/-- The quadrupole tensor is traceless: summed along the diagonal of the standard basis it
vanishes, `Q(eₓ, eₓ) + Q(e_y, e_y) + Q(e_z, e_z) = 0`. -/
theorem sum_quadrupole_single_self (ρ : AngularMomentumRepresentation V) :
    ∑ i : Fin 3, ρ.quadrupole (Pi.single i 1) (Pi.single i 1) = 0 := by
  simp only [quadrupole_self, Fin.sum_univ_three, Jalong_single_zero, Jalong_single_one,
    Jalong_single_two, single_dotProduct, Pi.single_eq_same, one_mul, Complex.ofReal_one, Jsq]
  module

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

/-- **The eigenvalues of the quadrupole coupling.** Every vector of the `k`-th lowering string of
`V(m) ⊗ V(n)`, a state of total angular momentum `J = (m + n)/2 - k`, is an eigenvector of
`Q(L) : Q(S)` with eigenvalue `X² + X / 2 - l(l + 1) s(s + 1) / 3`, where `l = m/2`, `s = n/2` and
`X = (J(J + 1) - l(l + 1) - s(s + 1)) / 2`. -/
theorem quadrupoleDot_coupled_stringVec {k : ℕ} (hmn : 0 < m + n) (hkm : k ≤ m) (hkn : k ≤ n)
    (l : ℕ) :
    quadrupoleDot (standard m) (standard n) (stringVec m n k l) =
      quadrupoleDotValue m n k • stringVec m n k l := by
  have hX := dot_coupled_stringVec hmn hkm hkn l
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
multiplicities `2J + 1`, sum to zero. So a tensor interaction does not move the
`(2J + 1)`-weighted centre of gravity of the multiplet at first order. -/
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
