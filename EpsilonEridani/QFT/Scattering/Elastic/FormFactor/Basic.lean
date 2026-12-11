/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.Orthogonal.Spanning
public import Mathlib.Basic.Real.Basic
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.PropertiesExtensions
import Mathlib.Tactic.Module

/-!
# The elastic electromagnetic form factor of a spin-zero state

The elastic matrix element `J^μ = ⟨h(p')| J^μ_em(0) |h(p)⟩` of the electromagnetic current
between two spin-zero states is a vector built from the two momenta alone. This file proves
that, at one transition `p → p'` between states of equal mass, covariance — in the form used
here, invariance under the full stabilizer of the two momenta, parity included, see
`FormFactor.IsLorentzCovariant` — and current conservation leave exactly one structure in it,

  `⟨h(p')| J^μ_em(0) |h(p)⟩ = A (p + p')^μ`,

with a unique real coefficient `A` (`FormFactor.IsLorentzCovariant.existsUnique_eq_smul`). The
form factor of a spin-zero hadron as a function of `t = (p' - p)²` over its elastic transitions
and its charge normalisation are in
`EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor.SpinZero`, next to the hadron
kinematics they are indexed by; the charge radius and the single-pole form factor are in
`EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor.Basic`.

## The setting

At one transition the vectors live in an abstract real vector space `V` with a symmetric
bilinear form `g` in the role of the metric, with the `+---` sign convention, so that the
invariant momentum transfer `t = g q q` of `q = p' - p` is negative in the spacelike region where
the form factor is measured; this is the bilinear-form model of
`EpsilonEridani.QFT.Scattering.DIS.Tensors.Basic`. Covariance at the transition `p → p'` is
`FormFactor.IsLorentzCovariant`: the matrix element is fixed by every element of the stabilizer
`LinearMap.BilinForm.IsPairStabilizer g p p'` of the two momenta. Its content comes from the
reflections `LinearMap.BilinForm.reflection` in the *spectator* directions, those `g`-orthogonal
to both momenta, each of which is such a stabilizer element
(`LinearMap.BilinForm.isPairStabilizer_reflection`). These reflections are improper isometries —
in finite dimension they have determinant `-1` (`LinearMap.BilinForm.det_reflection`) — so the
stabilizer includes parity, and `IsLorentzCovariant` assumes parity invariance of the matrix
element on top of proper Lorentz covariance; the uniqueness theorem below uses it. In three
dimensions, where the spectators form a line, the conclusion fails under proper covariance
alone: the stabilizer acts on that line only by `± 1`, so its determinant-one elements fix the
spectator direction, which is conserved, and proper covariance and conservation do not force
a multiple of `p + p'`; this three-dimensional failure is not proved here. In four dimensions
proper covariance does suffice, since the stabilizer then contains the rotations of the
two-dimensional spectator plane, but that statement is not proved here.

The linear algebra that turns covariance into the two-structure form takes two hypotheses on the
pair of momenta: every vector is a combination of the two momenta plus a spectator
(`LinearMap.BilinForm.IsSpanningWithOrthogonalCompl`), and no non-zero spectator is null
(`LinearMap.BilinForm.IsAnisotropicOrthogonalCompl`). These are statements about `g`, `p` and
`p'`, not about the matrix element. In Minkowski space they hold as soon as `p` is timelike: the
plane spanned by the momenta then contains a timelike vector, so its orthogonal complement is
spacelike and complementary to it. They are verified for an explicit transition on the `+--` form
of `Kinematics.Witness.gWit` in `EpsilonEridani.QFT.Scattering.Elastic.FormFactor.Witness`
(`FormFactor.Witness.isSpanningWithOrthogonalCompl_pWit`,
`FormFactor.Witness.isAnisotropicOrthogonalCompl_pWit`).

## The two steps

Covariance alone leaves the two momenta
(`FormFactor.isLorentzCovariant_iff_exists_eq_smul_add_smul`), equivalently the sum `P = p + p'`
and the difference `q = p' - p`
(`FormFactor.IsLorentzCovariant.exists_eq_smul_add_add_smul_sub`). Current conservation `g q J = 0`
then reads `A (g p' p' - g p p) + B t = 0` for the coefficients `A` of `P` and `B` of `q`
(`LinearMap.BilinForm.apply_sub_left_smul_add_add_smul_sub`). When the two states have equal mass
the first term vanishes, so a non-zero `t` forces `B = 0`
(`LinearMap.BilinForm.eq_zero_of_apply_sub_left_smul_add_add_smul_sub_eq_zero`); this equal-mass
hypothesis is exactly what fails for a transition between different states. The single surviving
coefficient is unique as soon as `P ≠ 0` (`FormFactor.IsLorentzCovariant.existsUnique_eq_smul`),
as at the witness transition of `EpsilonEridani.QFT.Scattering.Elastic.FormFactor.Witness`
(`FormFactor.Witness.existsUnique_eq_smul_pWit`). The witness transition also shows that neither
hypothesis is idle: the difference structure is covariant but not conserved
(`FormFactor.Witness.isLorentzCovariant_pWitPrime_sub_pWit`,
`FormFactor.Witness.gWit_pWitPrime_sub_pWit_self_eq_neg_twelve`), and the spectator direction is
conserved but not covariant (`FormFactor.Witness.not_isLorentzCovariant_spectatorWit`).

## References

* G. P. Lepage and S. J. Brodsky, *Exclusive processes in perturbative quantum chromodynamics*,
  Phys. Rev. D 22 (1980) 2157, section V: the form factor of a spin-zero hadron.
-/

public section

namespace EpsilonEridani.QFT.Scattering.Elastic.FormFactor

open LinearMap (BilinForm)

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-! ### Covariance at one transition -/

/-- Lorentz covariance of the matrix element `J` of a vector current at the transition `p → p'`
between two spin-zero states: `J` is built from `p`, `p'` and `g` alone, so it is fixed by every
`g`-isometry fixing both momenta. The stabilizer `LinearMap.BilinForm.IsPairStabilizer g p p'`
includes improper isometries — in finite dimension the reflections that supply its content have
determinant `-1` (`LinearMap.BilinForm.det_reflection`) — so the hypothesis encodes parity
invariance of the matrix element on top of proper Lorentz covariance, and the uniqueness theorem
below depends on it. In three dimensions, where the spectators form a line, the conclusion
fails under proper covariance alone: the stabilizer acts on that line only by `± 1`, so its
determinant-one elements fix the spectator direction, which is conserved, and proper
covariance and conservation do not force a multiple of `p + p'`; this three-dimensional
failure is not proved here. In four dimensions proper covariance does suffice, since the
stabilizer then contains the rotations of the two-dimensional spectator plane, but that
statement is not proved here. -/
def IsLorentzCovariant (g : BilinForm ℝ V) (p p' J : V) : Prop :=
  ∀ f : V →ₗ[ℝ] V, g.IsPairStabilizer p p' f → f J = J

/-- `IsLorentzCovariant g p p' J` unfolds to invariance of `J` under the stabilizer of
`(p, p')`. -/
theorem isLorentzCovariant_iff (g : BilinForm ℝ V) (p p' J : V) :
    IsLorentzCovariant g p p' J ↔ ∀ f : V →ₗ[ℝ] V, g.IsPairStabilizer p p' f → f J = J :=
  Iff.rfl

/-- The zero matrix element is covariant. -/
theorem isLorentzCovariant_zero (g : BilinForm ℝ V) (p p' : V) :
    IsLorentzCovariant g p p' 0 :=
  fun _ _ => map_zero _

/-- The sum of two covariant matrix elements is covariant. -/
theorem IsLorentzCovariant.add {g : BilinForm ℝ V} {p p' J J' : V}
    (hJ : IsLorentzCovariant g p p' J) (hJ' : IsLorentzCovariant g p p' J') :
    IsLorentzCovariant g p p' (J + J') :=
  fun f hf => by rw [map_add, hJ f hf, hJ' f hf]

/-- A scalar multiple of a covariant matrix element is covariant. -/
theorem IsLorentzCovariant.smul {g : BilinForm ℝ V} {p p' J : V}
    (hJ : IsLorentzCovariant g p p' J) (a : ℝ) : IsLorentzCovariant g p p' (a • J) :=
  fun f hf => by rw [map_smul, hJ f hf]

/-- The negative of a covariant matrix element is covariant. -/
theorem IsLorentzCovariant.neg {g : BilinForm ℝ V} {p p' J : V}
    (hJ : IsLorentzCovariant g p p' J) : IsLorentzCovariant g p p' (-J) :=
  fun f hf => by rw [map_neg, hJ f hf]

/-- Every combination of the two momenta is covariant. -/
theorem isLorentzCovariant_smul_add_smul (g : BilinForm ℝ V) (p p' : V) (a b : ℝ) :
    IsLorentzCovariant g p p' (a • p + b • p') :=
  fun _ hf => hf.apply_smul_add_smul a b

/-- Every multiple of the sum of the momenta is covariant. -/
theorem isLorentzCovariant_smul_add (g : BilinForm ℝ V) (p p' : V) (A : ℝ) :
    IsLorentzCovariant g p p' (A • (p + p')) := by
  rw [smul_add]
  exact isLorentzCovariant_smul_add_smul g p p' A A

/-- Every multiple of the difference of the momenta is covariant. -/
theorem isLorentzCovariant_smul_sub (g : BilinForm ℝ V) (p p' : V) (B : ℝ) :
    IsLorentzCovariant g p p' (B • (p' - p)) := by
  have h : B • (p' - p) = (-B) • p + B • p' := by module
  rw [h]
  exact isLorentzCovariant_smul_add_smul g p p' (-B) B

/-- **Covariance is combination in the two momenta.** If the momenta and their spectators span
`V` and no non-zero spectator is null, a matrix element is covariant exactly when it is a
combination of `p` and `p'`: every combination is covariant (`isLorentzCovariant_smul_add_smul`)
and a covariant element is a combination
(`LinearMap.BilinForm.IsSpanningWithOrthogonalCompl.exists_eq_smul_add_smul`). -/
theorem isLorentzCovariant_iff_exists_eq_smul_add_smul {g : BilinForm ℝ V} (hSymm : g.IsSymm)
    {p p' : V} (hS : g.IsSpanningWithOrthogonalCompl p p')
    (han : g.IsAnisotropicOrthogonalCompl p p') {J : V} :
    IsLorentzCovariant g p p' J ↔ ∃ a b : ℝ, J = a • p + b • p' := by
  refine ⟨fun hJ => hS.exists_eq_smul_add_smul han two_ne_zero hSymm hJ, ?_⟩
  rintro ⟨a, b, rfl⟩
  exact isLorentzCovariant_smul_add_smul g p p' a b

/-- If the momenta and their spectators span `V` and no non-zero spectator is null, covariance
leaves the sum and the difference of the momenta. -/
theorem IsLorentzCovariant.exists_eq_smul_add_add_smul_sub {g : BilinForm ℝ V} (hSymm : g.IsSymm)
    {p p' J : V} (hS : g.IsSpanningWithOrthogonalCompl p p')
    (han : g.IsAnisotropicOrthogonalCompl p p')
    (hJ : IsLorentzCovariant g p p' J) : ∃ A B : ℝ, J = A • (p + p') + B • (p' - p) := by
  obtain ⟨a, b, rfl⟩ := hS.exists_eq_smul_add_smul han two_ne_zero hSymm hJ
  refine ⟨(a + b) / 2, (b - a) / 2, ?_⟩
  module

/-! ### Covariance and conservation at one transition -/

/-- **One elastic form factor.** If the momenta and their spectators span `V` and no non-zero
spectator is null, at a transition between states of equal mass with non-zero momentum transfer
and `p + p' ≠ 0`, a covariant and conserved matrix element of a vector current is a multiple of
`p + p'`, by a unique coefficient. -/
theorem IsLorentzCovariant.existsUnique_eq_smul {g : BilinForm ℝ V} (hSymm : g.IsSymm) {p p' J : V}
    (hS : g.IsSpanningWithOrthogonalCompl p p') (han : g.IsAnisotropicOrthogonalCompl p p')
    (hm : g p p = g p' p')
    (ht : g (p' - p) (p' - p) ≠ 0) (hP : p + p' ≠ 0) (hJ : IsLorentzCovariant g p p' J)
    (hcons : g (p' - p) J = 0) : ∃! A : ℝ, J = A • (p + p') := by
  obtain ⟨A, B, rfl⟩ := hJ.exists_eq_smul_add_add_smul_sub hSymm hS han
  obtain rfl := g.eq_zero_of_apply_sub_left_smul_add_add_smul_sub_eq_zero hSymm hm ht hcons
  refine ⟨A, by rw [zero_smul, add_zero], fun A' hA' => ?_⟩
  rw [zero_smul, add_zero] at hA'
  exact (smul_left_injective ℝ hP hA').symm

end EpsilonEridani.QFT.Scattering.Elastic.FormFactor
