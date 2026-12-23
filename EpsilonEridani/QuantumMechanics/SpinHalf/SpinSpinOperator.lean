/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QuantumMechanics.AngularMomentum.Spin.HalfExtensions
import EpsilonEridani.Mathematics.InnerProductSpace.TensorProduct

/-!
# The spin-spin operator of two spin-`1/2` particles and the hyperfine ratio

The spin-spin (hyperfine) interaction of two spin-`1/2` particles couples their spins through the
scalar product `S(1) · S(2)`, multiplied by an operator on their relative motion:
`V_SS(r) S(1) · S(2)` for a spin-spin potential `V_SS`. This file treats the orbital factor as an
arbitrary linear operator `A` on an orbital space `E`, and defines the spin-spin operator

`spinSpinOperator A = A ⊗ S(1) · S(2)`

on the spin-orbital space `E ⊗ (ℂ² ⊗ ℂ²)`, with `S(1) · S(2)` the scalar product
`PhyslibAlpha.Sl2.AngularMomentumRepresentation.dot pauliSpinHalf pauliSpinHalf` of the spins of
`EpsilonEridani.QuantumMechanics.AngularMomentum.Spin.HalfExtensions`. It is `ℂ`-linear in `A`
(`spinSpinOperator_zero`, `spinSpinOperator_add`, `spinSpinOperator_smul`, `spinSpinOperator_neg`,
`spinSpinOperator_sub`), and symmetric when `A` is (`isSymmetric_spinSpinOperator`), since
`S(1) · S(2)` is symmetric
(`PhyslibAlpha.Sl2.AngularMomentumRepresentation.isSymmetric_dot_pauliSpinHalf_pauliSpinHalf`).

The contact (Fermi) interaction of an S-wave pair, `V_SS(r) ∝ δ³(r)`, is not of this form:
multiplication by `δ³(r)` is not a linear operator on a space of orbital wave functions. It enters
only through its expectation value `⟪φ, δ³ φ⟫ = |φ(0)|²`. The expectation values below depend on
`A` only through the number `⟪φ, A φ⟫`, so the same computation with `|φ(0)|²` in its place gives
the contact term the same `-3 : 1` ratio; that substitution is not formalised here.

The spin factor takes the value `-3/4` on the spin singlet (the antisymmetric tensors of
`ℂ² ⊗ ℂ²`) and `1/4` on the spin triplet (the symmetric tensors)
(`dot_pauliSpinHalf_pauliSpinHalf_apply_of_mem_antisymmetricTensors`,
`dot_pauliSpinHalf_pauliSpinHalf_apply_of_mem_symmetricTensors`, in the namespace
`PhyslibAlpha.Sl2.AngularMomentumRepresentation`). Consequently:

* on a spin-orbital state `φ ⊗ χ` whose spin part lies in one channel, the spin-spin operator acts
  as the orbital operator times `-3/4` or `1/4`
  (`spinSpinOperator_tmul_of_mem_antisymmetricTensors`,
  `spinSpinOperator_tmul_of_mem_symmetricTensors`);
* its matrix elements between the states `φ' ⊗ χ'` and `φ ⊗ χ` factorise as
  `c ⟪φ', A φ⟫ ⟪χ', χ⟫` with `c = -3/4` or `1/4` according to the channel of `χ`
  (`inner_tmul_spinSpinOperator_tmul_of_mem_antisymmetricTensors`,
  `inner_tmul_spinSpinOperator_tmul_of_mem_symmetricTensors`). On a level whose orbital state is
  a unit vector `φ` shared by all four spin states, as for the spin-singlet and spin-triplet S-wave
  states of a pair at leading order, the matrix elements of the spin-spin operator between states
  `φ ⊗ χ` with `χ` in either channel are therefore those of `⟪φ, A φ⟫ S(1) · S(2)`;
* **the hyperfine ratio**: the expectation values `⟪φ ⊗ χ, spinSpinOperator A (φ ⊗ χ)⟫` of a
  spin-singlet and a spin-triplet state with the same orbital state `φ` and spin parts of equal
  norm are in the ratio `-3 : 1`, whatever the orbital operator `A`
  (`inner_tmul_spinSpinOperator_tmul_eq_neg_three_mul`). When `φ` is the unit orbital state of an
  unperturbed level shared by its four spin states, the spin-spin operator is diagonal in the
  singlet–triplet basis of that level (previous item), and first-order perturbation theory, which
  is not formalised here, identifies these expectation values for unit spin parts with the shifts
  of the two levels.

The three triplet states weighted against the one singlet state leave the centre of gravity of the
level unshifted, `1 · (-3/4) + 3 · (1/4) = 0`; in operator form this is the tracelessness of
`S(1) · S(2)` (`PhyslibAlpha.Sl2.AngularMomentumRepresentation.trace_dot`).

## Main definitions

* `EpsilonEridani.QuantumMechanics.SpinHalf.spinSpinOperator A`: the spin-spin operator
  `A ⊗ S(1) · S(2)` with orbital factor `A`, on `E ⊗ (ℂ² ⊗ ℂ²)`.

## References

* E. Fermi, *Über die magnetischen Momente der Atomkerne*, Z. Phys. 60 (1930) 320 (the contact
  hyperfine interaction).
* A. De Rújula, H. Georgi and S. L. Glashow, *Hadron masses in a gauge theory*, Phys. Rev. D 12
  (1975) 147 (the colour-magnetic spin-spin interaction of quarks).
* E. Eichten and F. Feinberg, *Spin-dependent forces in quantum chromodynamics*, Phys. Rev. D 23
  (1981) 2724 (the spin-dependent quarkonium potential).
-/

public section

open TensorProduct PhyslibAlpha.Sl2.AngularMomentumRepresentation
open scoped InnerProductSpace

namespace EpsilonEridani.QuantumMechanics.SpinHalf

local notation "ℂ²" => EuclideanSpace ℂ (Fin 2)

variable {E : Type*}

section Module

variable [AddCommGroup E] [Module ℂ E]

/-- The spin-spin operator `A ⊗ S(1) · S(2)` of two spin-`1/2` particles with orbital factor `A`,
on the spin-orbital space `E ⊗ (ℂ² ⊗ ℂ²)`. For `A` the multiplication by a spin-spin potential
`V_SS(r)` this is the spin-spin (hyperfine) term `V_SS(r) S(1) · S(2)` of a spin-dependent
potential. -/
noncomputable def spinSpinOperator (A : Module.End ℂ E) : Module.End ℂ (E ⊗[ℂ] (ℂ² ⊗[ℂ] ℂ²)) :=
  map A (dot pauliSpinHalf pauliSpinHalf)

/-- The defining formula `spinSpinOperator A = A ⊗ S(1) · S(2)`. -/
theorem spinSpinOperator_def (A : Module.End ℂ E) :
    spinSpinOperator A = map A (dot pauliSpinHalf pauliSpinHalf) :=
  (rfl)

/-- The spin-spin operator on a spin-orbital product state:
`(A ⊗ S(1) · S(2)) (φ ⊗ χ) = A φ ⊗ S(1) · S(2) χ`. -/
@[simp]
theorem spinSpinOperator_tmul (A : Module.End ℂ E) (φ : E) (χ : ℂ² ⊗[ℂ] ℂ²) :
    spinSpinOperator A (φ ⊗ₜ χ) = A φ ⊗ₜ dot pauliSpinHalf pauliSpinHalf χ := by
  rw [spinSpinOperator_def, map_tmul]

/-- On a product state whose spin part lies in the singlet channel, the spin-spin operator acts as
`-3/4` times the orbital operator: `(A ⊗ S(1) · S(2)) (φ ⊗ χ) = -(3/4) (A φ ⊗ χ)`. -/
theorem spinSpinOperator_tmul_of_mem_antisymmetricTensors (A : Module.End ℂ E) (φ : E)
    {χ : ℂ² ⊗[ℂ] ℂ²} (hχ : χ ∈ TauCeti.antisymmetricTensors ℂ ℂ²) :
    spinSpinOperator A (φ ⊗ₜ χ) = (-3 / 4 : ℂ) • (A φ ⊗ₜ χ) := by
  rw [spinSpinOperator_tmul, dot_pauliSpinHalf_pauliSpinHalf_apply_of_mem_antisymmetricTensors hχ,
    tmul_smul]

/-- On a product state whose spin part lies in the triplet channel, the spin-spin operator acts as
`1/4` times the orbital operator: `(A ⊗ S(1) · S(2)) (φ ⊗ χ) = (1/4) (A φ ⊗ χ)`. -/
theorem spinSpinOperator_tmul_of_mem_symmetricTensors (A : Module.End ℂ E) (φ : E)
    {χ : ℂ² ⊗[ℂ] ℂ²} (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) :
    spinSpinOperator A (φ ⊗ₜ χ) = (1 / 4 : ℂ) • (A φ ⊗ₜ χ) := by
  rw [spinSpinOperator_tmul, dot_pauliSpinHalf_pauliSpinHalf_apply_of_mem_symmetricTensors hχ,
    tmul_smul]

/-- The spin-spin operator with zero orbital factor vanishes. -/
@[simp]
theorem spinSpinOperator_zero : spinSpinOperator (0 : Module.End ℂ E) = 0 := by
  rw [spinSpinOperator_def, map_zero_left]

/-- The spin-spin operator is additive in its orbital factor. -/
@[simp]
theorem spinSpinOperator_add (A B : Module.End ℂ E) :
    spinSpinOperator (A + B) = spinSpinOperator A + spinSpinOperator B := by
  simp only [spinSpinOperator_def, map_add_left]

/-- The spin-spin operator is homogeneous in its orbital factor. -/
@[simp]
theorem spinSpinOperator_smul (c : ℂ) (A : Module.End ℂ E) :
    spinSpinOperator (c • A) = c • spinSpinOperator A := by
  simp only [spinSpinOperator_def, map_smul_left]

/-- The spin-spin operator commutes with negating its orbital factor. -/
@[simp]
theorem spinSpinOperator_neg (A : Module.End ℂ E) :
    spinSpinOperator (-A) = -spinSpinOperator A := by
  rw [← neg_one_smul ℂ A, spinSpinOperator_smul, neg_one_smul ℂ (spinSpinOperator A)]

/-- The spin-spin operator commutes with subtracting orbital factors. -/
@[simp]
theorem spinSpinOperator_sub (A B : Module.End ℂ E) :
    spinSpinOperator (A - B) = spinSpinOperator A - spinSpinOperator B := by
  rw [sub_eq_add_neg, spinSpinOperator_add, spinSpinOperator_neg, ← sub_eq_add_neg]

end Module

section InnerProductSpace

variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The spin-spin operator is symmetric when its orbital factor is: it is the tensor product of
`A` with the symmetric operator `S(1) · S(2)`. -/
theorem isSymmetric_spinSpinOperator {A : Module.End ℂ E} (hA : A.IsSymmetric) :
    LinearMap.IsSymmetric (𝕜 := ℂ) (E := E ⊗[ℂ] (ℂ² ⊗[ℂ] ℂ²)) (spinSpinOperator A) := by
  rw [spinSpinOperator_def]
  exact hA.map isSymmetric_dot_pauliSpinHalf_pauliSpinHalf

/-- The matrix elements of the spin-spin operator into a state whose spin part lies in the singlet
channel: `⟪φ' ⊗ χ', (A ⊗ S(1) · S(2)) (φ ⊗ χ)⟫ = -(3/4) ⟪φ', A φ⟫ ⟪χ', χ⟫`. -/
theorem inner_tmul_spinSpinOperator_tmul_of_mem_antisymmetricTensors (A : Module.End ℂ E)
    (φ' φ : E) (χ' : ℂ² ⊗[ℂ] ℂ²) {χ : ℂ² ⊗[ℂ] ℂ²}
    (hχ : χ ∈ TauCeti.antisymmetricTensors ℂ ℂ²) :
    ⟪φ' ⊗ₜ χ', spinSpinOperator A (φ ⊗ₜ χ)⟫_ℂ = (-3 / 4 : ℂ) * ⟪φ', A φ⟫_ℂ * ⟪χ', χ⟫_ℂ := by
  rw [spinSpinOperator_tmul, dot_pauliSpinHalf_pauliSpinHalf_apply_of_mem_antisymmetricTensors hχ,
    inner_tmul, inner_smul_right (E := ℂ² ⊗[ℂ] ℂ²)]
  ring

/-- The matrix elements of the spin-spin operator into a state whose spin part lies in the triplet
channel: `⟪φ' ⊗ χ', (A ⊗ S(1) · S(2)) (φ ⊗ χ)⟫ = (1/4) ⟪φ', A φ⟫ ⟪χ', χ⟫`. -/
theorem inner_tmul_spinSpinOperator_tmul_of_mem_symmetricTensors (A : Module.End ℂ E)
    (φ' φ : E) (χ' : ℂ² ⊗[ℂ] ℂ²) {χ : ℂ² ⊗[ℂ] ℂ²}
    (hχ : χ ∈ TauCeti.symmetricTensors ℂ ℂ²) :
    ⟪φ' ⊗ₜ χ', spinSpinOperator A (φ ⊗ₜ χ)⟫_ℂ = (1 / 4 : ℂ) * ⟪φ', A φ⟫_ℂ * ⟪χ', χ⟫_ℂ := by
  rw [spinSpinOperator_tmul, dot_pauliSpinHalf_pauliSpinHalf_apply_of_mem_symmetricTensors hχ,
    inner_tmul, inner_smul_right (E := ℂ² ⊗[ℂ] ℂ²)]
  ring

/-- **The hyperfine ratio.** For a spin-singlet state `φ ⊗ χ₀` and a spin-triplet state `φ ⊗ χ₁`
with the same orbital state `φ` and spin parts of equal norm, the expectation values of the
spin-spin operator are in the ratio `-3 : 1`, for every orbital operator `A`. -/
theorem inner_tmul_spinSpinOperator_tmul_eq_neg_three_mul (A : Module.End ℂ E) (φ : E)
    {χ₀ χ₁ : ℂ² ⊗[ℂ] ℂ²} (hχ₀ : χ₀ ∈ TauCeti.antisymmetricTensors ℂ ℂ²)
    (hχ₁ : χ₁ ∈ TauCeti.symmetricTensors ℂ ℂ²) (hnorm : ‖χ₀‖ = ‖χ₁‖) :
    ⟪φ ⊗ₜ χ₀, spinSpinOperator A (φ ⊗ₜ χ₀)⟫_ℂ =
      -3 * ⟪φ ⊗ₜ χ₁, spinSpinOperator A (φ ⊗ₜ χ₁)⟫_ℂ := by
  rw [inner_tmul_spinSpinOperator_tmul_of_mem_antisymmetricTensors A φ φ χ₀ hχ₀,
    inner_tmul_spinSpinOperator_tmul_of_mem_symmetricTensors A φ φ χ₁ hχ₁,
    inner_self_eq_norm_sq_to_K (E := ℂ² ⊗[ℂ] ℂ²) χ₀,
    inner_self_eq_norm_sq_to_K (E := ℂ² ⊗[ℂ] ℂ²) χ₁, hnorm]
  ring

end InnerProductSpace

end EpsilonEridani.QuantumMechanics.SpinHalf
