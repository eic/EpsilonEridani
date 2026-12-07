/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.OrthogonalSpanning
public import EpsilonEridani.QFT.Scattering.DIS.Kinematics.Witness
import EpsilonEridani.Mathematics.LinearAlgebra.BilinearForm.BasicExtensions

/-!
# The elastic electromagnetic form factor of a spin-zero state

The elastic matrix element `J^μ = ⟨h(p')| J^μ_em(0) |h(p)⟩` of the electromagnetic current
between two spin-zero states is a vector built from the two momenta alone. This file proves
that, at one transition `p → p'` between states of equal mass, Lorentz covariance and current
conservation leave exactly one structure in it,

  `⟨h(p')| J^μ_em(0) |h(p)⟩ = A (p + p')^μ`,

with a unique real coefficient `A` (`FormFactor.IsLorentzCovariant.existsUnique_eq_smul`). That
`A` depends on the transition only through `t = (p' - p)²`, so that it is the value `F(t)` of a
form factor, is *not* proved here: it is carried as part of what `FormFactor.HasFormFactor`
asserts. Under that assumption the file shows that `F(0)` is the charge when the forward matrix
element carries the charge, defines the charge radius, and works out the single-pole form factor.

## The setting

As in `EpsilonEridani.QFT.Scattering.DIS.Tensors.Basic`, vectors live in an abstract real vector
space `V` with a symmetric bilinear form `g` in the role of the metric, with the `+---` sign
convention, so that the invariant momentum transfer `t = g q q` of `q = p' - p` is negative in
the spacelike region where the form factor is measured. Covariance at the transition `p → p'` is
`FormFactor.IsLorentzCovariant`: the matrix element is fixed by every element of the stabilizer
`LinearMap.BilinForm.IsPairStabilizer g p p'` of the two momenta. Its content comes from the
reflections `LinearMap.BilinForm.reflection` in the *spectator* directions, those `g`-orthogonal
to both momenta, each of which is such a stabilizer element
(`LinearMap.BilinForm.isPairStabilizer_reflection`). The linear algebra that turns this into the
two-structure form takes two hypotheses on the pair of momenta: every vector is a combination of
the two momenta plus a spectator (`LinearMap.BilinForm.IsSpanningWithOrthogonalCompl`), and no
non-zero spectator is null (`LinearMap.BilinForm.IsAnisotropicOrthogonalCompl`). These are
statements about `g`, `p` and `p'`, not about the matrix element. In Minkowski space they hold as
soon as `p` is timelike: the plane spanned by the momenta then contains a timelike vector, so its
orthogonal complement is spacelike and complementary to it. They are verified below for an
explicit transition on the `+--` form of `Kinematics.Witness.gWit`
(`FormFactor.Witness.isSpanningWithOrthogonalCompl_pWit`,
`FormFactor.Witness.isAnisotropicOrthogonalCompl_pWit`).

## The two steps

Covariance alone leaves the two momenta (`FormFactor.IsLorentzCovariant.exists_eq_smul_add_smul`),
equivalently the sum `P = p + p'` and the difference `q = p' - p`
(`FormFactor.IsLorentzCovariant.exists_eq_smul_add_add_smul_sub`). Current conservation `g q J = 0`
then reads `A (g p' p' - g p p) + B t = 0` for the coefficients `A` of `P` and `B` of `q`
(`LinearMap.BilinForm.apply_sub_left_smul_add_add_smul_sub`). When the two states have equal mass
the first term vanishes, so a non-zero `t` forces `B = 0`
(`LinearMap.BilinForm.eq_zero_of_apply_sub_left_smul_add_add_smul_sub_eq_zero`); this equal-mass
hypothesis is exactly what fails for a transition between different states. The single surviving
coefficient is unique as soon as `P ≠ 0` (`FormFactor.IsLorentzCovariant.existsUnique_eq_smul`), as
at the witness transition (`FormFactor.Witness.existsUnique_eq_smul_pWit`). The witness transition
also shows that neither hypothesis is idle: the difference structure is covariant but not conserved
(`FormFactor.Witness.isLorentzCovariant_pWitPrime_sub_pWit`,
`FormFactor.Witness.gWit_pWitPrime_sub_pWit_self_eq_neg_twelve`), and the spectator direction is
conserved but not covariant (`FormFactor.Witness.not_isLorentzCovariant_spectatorWit`).

## The form factor as a function of `t`

`FormFactor.HasFormFactor g m2 J F` says that a family `J p p'` of matrix elements, indexed by the
momenta on the mass shell `g p p = m2`, is `F(t) (p + p')` at every transition with spacelike or
zero momentum transfer, `t ≤ 0`. In Minkowski space with `m2 > 0` this region contains the whole
physical region: two positive-energy momenta of equal mass have `t = 2 m² - 2 p·p' ≤ 0`. It is
strictly larger: two momenta both on the negative-energy sheet have `t ≤ 0` as well, and
`HasFormFactor` asserts the same `F(t) (p + p')` there; for `m2 ≤ 0` it quantifies over a mass
shell that is not that of a massive state. With `m2 > 0`, `t > 0` occurs only with exactly one
momentum on the negative-energy sheet, where the matrix element is a crossed amplitude whose
form factor is complex beyond threshold. That the coefficient of the pointwise theorem depends on
the transition only through `t` is not proved here, and `HasFormFactor` assumes it. Deriving it
would need two further inputs: that the family transforms under isometries,
`J (f p) (f p') = f (J p p')`, a physics assumption about the family, and that the isometries act
transitively on equal-mass transitions with equal `t`. The second is an instance of Witt's
extension theorem, which TauCeti proves as `QuadraticMap.IsometryEquiv.exists_extension` (with
Witt transitivity for single vectors, `QuadraticMap.exists_isometryEquiv_apply_eq_of_map_eq`); it
applies to a finite-dimensional `V` and a pair spanning a regular subspace, whereas this file
assumes neither, so it is not used here. Such a family is covariant and
conserved at every transition with `t ≤ 0` (`FormFactor.HasFormFactor.isLorentzCovariant`,
`FormFactor.HasFormFactor.conserved`), and its form factor is determined at every
momentum transfer `t ≤ 0` that a transition with `p + p' ≠ 0` realises
(`FormFactor.HasFormFactor.formFactor_eq_of_apply_eq_smul`).

The normalisation is the Ward identity for the electromagnetic current in matrix-element form:
the charge operator `Q = ∫ d³x J⁰` acts on the state as its charge `e`, which for covariantly
normalised states is the forward matrix element `⟨h(p)| J^μ_em(0) |h(p)⟩ = 2 e p^μ`. The
forward matrix element of a family with a form factor is `2 F(0) p`
(`FormFactor.HasFormFactor.apply_self`), so the form factor at `t = 0` is the
charge exactly when that hypothesis holds (`FormFactor.HasFormFactor.formFactor_zero_eq_iff`).

## The charge radius and the single-pole form factor

For a form factor normalised to unit charge, `F(0) = 1`, the squared charge radius is
`⟨r²⟩ = 6 dF/dt (0)` (`FormFactor.chargeRadiusSq`), with the sign fixed by `t` rather than
`Q² = -t`; for charge `e ≠ 0` the same quantity is `e ⟨r²⟩`, while for a neutral state, where
dividing by the charge is undefined, `6 dF/dt (0)` itself is by convention the squared charge
radius. The single-pole form factor
`F(t) = e Λ² / (Λ² - t)` (`FormFactor.singlePole`) has `F(0) = e` and
`6 dF/dt (0) = 6 e / Λ²` (`FormFactor.chargeRadiusSq_singlePole`), so for `e ≠ 0`, divided by the
charge, the squared charge radius is `6 / Λ²`, while for `e = 0` it is `6 dF/dt (0) = 0`; and
`t F(t) → -e Λ²` as `t → -∞` (`FormFactor.tendsto_mul_singlePole_atBot`): the single-pole form
factor falls like `1/t` at large spacelike momentum transfer.

## References

* G. P. Lepage and S. J. Brodsky, *Exclusive processes in perturbative quantum chromodynamics*,
  Phys. Rev. D 22 (1980) 2157, section V: the form factor of a spin-zero hadron.
* S. R. Amendolia et al. (NA7), *A measurement of the space-like pion electromagnetic form
  factor*, Nucl. Phys. B 277 (1986) 168: the charge radius as `6 dF/dt (0)` and the single-pole
  fit.
* R. J. Holt and C. D. Roberts, *Distribution functions of the nucleon and pion in the valence
  region*, Rev. Mod. Phys. 82 (2010) 2991.
-/

public section

namespace EpsilonEridani.QFT.Scattering.Elastic.FormFactor

open Filter Topology
open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-! ### Covariance at one transition -/

/-- Lorentz covariance of the matrix element `J` of a vector current at the transition `p → p'`
between two spin-zero states: `J` is built from `p`, `p'` and `g` alone, so it is fixed by every
`g`-isometry fixing both momenta. -/
def IsLorentzCovariant (g : Bilin V) (p p' J : V) : Prop :=
  ∀ f : V →ₗ[ℝ] V, g.IsPairStabilizer p p' f → f J = J

/-- `IsLorentzCovariant g p p' J` unfolds to invariance of `J` under the stabilizer of
`(p, p')`. -/
theorem isLorentzCovariant_iff (g : Bilin V) (p p' J : V) :
    IsLorentzCovariant g p p' J ↔ ∀ f : V →ₗ[ℝ] V, g.IsPairStabilizer p p' f → f J = J :=
  Iff.rfl

/-- Every combination of the two momenta is covariant. -/
theorem isLorentzCovariant_smul_add_smul (g : Bilin V) (p p' : V) (a b : ℝ) :
    IsLorentzCovariant g p p' (a • p + b • p') :=
  fun _ hf => hf.apply_smul_add_smul a b

/-- Every multiple of the sum of the momenta is covariant. -/
theorem isLorentzCovariant_smul_add (g : Bilin V) (p p' : V) (A : ℝ) :
    IsLorentzCovariant g p p' (A • (p + p')) := by
  rw [smul_add]
  exact isLorentzCovariant_smul_add_smul g p p' A A

/-- Every multiple of the difference of the momenta is covariant. -/
theorem isLorentzCovariant_smul_sub (g : Bilin V) (p p' : V) (B : ℝ) :
    IsLorentzCovariant g p p' (B • (p' - p)) := by
  have h : B • (p' - p) = (-B) • p + B • p' := by module
  rw [h]
  exact isLorentzCovariant_smul_add_smul g p p' (-B) B

/-- **Covariance has content.** A covariant matrix element has no component along a non-null
spectator direction: the reflection in that direction fixes both momenta and reverses it
(`LinearMap.BilinForm.apply_eq_zero_of_forall_isPairStabilizer`). -/
theorem IsLorentzCovariant.apply_spectator_eq_zero {g : Bilin V} (hSymm : g.IsSymm) {p p' J u : V}
    (hJ : IsLorentzCovariant g p p' J) (hu : g u u ≠ 0) (hpu : g p u = 0) (hp'u : g p' u = 0) :
    g u J = 0 :=
  g.apply_eq_zero_of_forall_isPairStabilizer two_ne_zero hSymm hJ hu hpu hp'u

/-- **Covariance leaves the two momenta.** If the momenta and their spectators span `V` and no
non-zero spectator is null, a covariant matrix element is a combination of `p` and `p'`
(`LinearMap.BilinForm.IsSpanningWithOrthogonalCompl.exists_eq_smul_add_smul`). -/
theorem IsLorentzCovariant.exists_eq_smul_add_smul {g : Bilin V} (hSymm : g.IsSymm) {p p' J : V}
    (hS : g.IsSpanningWithOrthogonalCompl p p') (han : g.IsAnisotropicOrthogonalCompl p p')
    (hJ : IsLorentzCovariant g p p' J) : ∃ a b : ℝ, J = a • p + b • p' :=
  hS.exists_eq_smul_add_smul han two_ne_zero hSymm hJ

/-- If the momenta and their spectators span `V` and no non-zero spectator is null, covariance
leaves the sum and the difference of the momenta. -/
theorem IsLorentzCovariant.exists_eq_smul_add_add_smul_sub {g : Bilin V} (hSymm : g.IsSymm)
    {p p' J : V} (hS : g.IsSpanningWithOrthogonalCompl p p')
    (han : g.IsAnisotropicOrthogonalCompl p p')
    (hJ : IsLorentzCovariant g p p' J) : ∃ A B : ℝ, J = A • (p + p') + B • (p' - p) := by
  obtain ⟨a, b, rfl⟩ := hJ.exists_eq_smul_add_smul hSymm hS han
  refine ⟨(a + b) / 2, (b - a) / 2, ?_⟩
  module

/-! ### Covariance and conservation at one transition -/

/-- **One elastic form factor.** If the momenta and their spectators span `V` and no non-zero
spectator is null, at a transition between states of equal mass with non-zero momentum transfer
and `p + p' ≠ 0`, a covariant and conserved matrix element of a vector current is a multiple of
`p + p'`, by a unique coefficient. -/
theorem IsLorentzCovariant.existsUnique_eq_smul {g : Bilin V} (hSymm : g.IsSymm) {p p' J : V}
    (hS : g.IsSpanningWithOrthogonalCompl p p') (han : g.IsAnisotropicOrthogonalCompl p p')
    (hm : g p p = g p' p')
    (ht : g (p' - p) (p' - p) ≠ 0) (hP : p + p' ≠ 0) (hJ : IsLorentzCovariant g p p' J)
    (hcons : g (p' - p) J = 0) : ∃! A : ℝ, J = A • (p + p') := by
  obtain ⟨A, B, rfl⟩ := hJ.exists_eq_smul_add_add_smul_sub hSymm hS han
  obtain rfl := g.eq_zero_of_apply_sub_left_smul_add_add_smul_sub_eq_zero hSymm hm ht hcons
  refine ⟨A, by rw [zero_smul, add_zero], fun A' hA' => ?_⟩
  rw [zero_smul, add_zero] at hA'
  exact (smul_left_injective ℝ hP hA').symm

/-! ### The witness transition

On the `+--` form `gWit` of `Kinematics.Witness`, the transition from `p = (3, 0, 0)` at rest to
`p' = (5, 4, 0)` is between momenta of equal mass squared `9`, with spacelike momentum transfer
`q = (2, 4, 0)`, `t = -12`, and the single spectator direction `spectatorWit = (0, 0, 1)`. -/

namespace Witness

open EpsilonEridani.QFT.Scattering.DIS.Kinematics.Witness (gWit gWit_apply gWit_isSymm)

/-- The incoming momentum of the witness transition, at rest with mass `3`. -/
def pWit : ℝ × ℝ × ℝ := (3, 0, 0)

/-- The outgoing momentum of the witness transition, on the same mass shell. -/
def pWitPrime : ℝ × ℝ × ℝ := (5, 4, 0)

/-- The spectator direction of the witness transition, `g`-orthogonal to both momenta. -/
def spectatorWit : ℝ × ℝ × ℝ := (0, 0, 1)

/-- The components of the incoming witness momentum. -/
@[simp] theorem pWit_def : pWit = ((3, 0, 0) : ℝ × ℝ × ℝ) := (rfl)

/-- The components of the outgoing witness momentum. -/
@[simp] theorem pWitPrime_def : pWitPrime = ((5, 4, 0) : ℝ × ℝ × ℝ) := (rfl)

/-- The components of the witness spectator direction. -/
@[simp] theorem spectatorWit_def : spectatorWit = ((0, 0, 1) : ℝ × ℝ × ℝ) := (rfl)

/-- The incoming witness momentum has mass squared `9`. -/
theorem gWit_pWit_self_eq_nine : gWit pWit pWit = 9 := by
  norm_num

/-- The outgoing witness momentum has mass squared `9`. -/
theorem gWit_pWitPrime_self_eq_nine : gWit pWitPrime pWitPrime = 9 := by
  norm_num

/-- The witness momentum transfer is spacelike, `t = -12`. In particular the difference
structure `p' - p` is not conserved: conservation, not covariance, is what removes it. -/
theorem gWit_pWitPrime_sub_pWit_self_eq_neg_twelve :
    gWit (pWitPrime - pWit) (pWitPrime - pWit) = -12 := by
  norm_num

/-- The sum of the witness momenta is non-zero. -/
theorem pWit_add_pWitPrime_ne_zero : pWit + pWitPrime ≠ 0 := by
  norm_num [Prod.ext_iff]

/-- The witness momenta and their spectators span the space: their Gram determinant is
`9 · 9 - 15 · 15 = -144 ≠ 0`. -/
theorem isSpanningWithOrthogonalCompl_pWit : gWit.IsSpanningWithOrthogonalCompl pWit pWitPrime :=
  gWit.isSpanningWithOrthogonalCompl_of_gramDet_ne_zero (by norm_num)

/-- No non-zero spectator of the witness transition is null: the spectators are the multiples of
`(0, 0, 1)`. -/
theorem isAnisotropicOrthogonalCompl_pWit : gWit.IsAnisotropicOrthogonalCompl pWit pWitPrime := by
  refine ⟨fun u hup hup' hu => ?_⟩
  obtain ⟨u₀, u₁, u₂⟩ := u
  simp only [gWit_apply, pWit_def, pWitPrime_def] at hup hup' ⊢
  have h₀ : u₀ = 0 := by linarith
  have h₁ : u₁ = 0 := by subst h₀; linarith
  subst h₀ h₁
  have h₂ : u₂ ≠ 0 := fun h => hu (by simp [h])
  simpa using h₂

/-- **One elastic form factor at the witness transition.** A covariant and conserved matrix
element at the witness transition is a unique multiple of `pWit + pWitPrime`. -/
theorem existsUnique_eq_smul_pWit {J : ℝ × ℝ × ℝ}
    (hJ : IsLorentzCovariant gWit pWit pWitPrime J) (hcons : gWit (pWitPrime - pWit) J = 0) :
    ∃! A : ℝ, J = A • (pWit + pWitPrime) :=
  hJ.existsUnique_eq_smul gWit_isSymm isSpanningWithOrthogonalCompl_pWit
    isAnisotropicOrthogonalCompl_pWit
    (gWit_pWit_self_eq_nine.trans gWit_pWitPrime_self_eq_nine.symm)
    (by rw [gWit_pWitPrime_sub_pWit_self_eq_neg_twelve]; norm_num) pWit_add_pWitPrime_ne_zero hcons

/-- The difference structure is covariant at the witness transition. -/
theorem isLorentzCovariant_pWitPrime_sub_pWit :
    IsLorentzCovariant gWit pWit pWitPrime (pWitPrime - pWit) := by
  simpa only [one_smul] using isLorentzCovariant_smul_sub gWit pWit pWitPrime 1

/-- The spectator direction is conserved at the witness transition. -/
theorem gWit_pWitPrime_sub_pWit_spectatorWit_eq_zero :
    gWit (pWitPrime - pWit) spectatorWit = 0 := by
  norm_num

/-- The spectator direction is not covariant at the witness transition: covariance, not
conservation, is what removes it. -/
theorem not_isLorentzCovariant_spectatorWit :
    ¬ IsLorentzCovariant gWit pWit pWitPrime spectatorWit := by
  intro h
  have := h.apply_spectator_eq_zero gWit_isSymm (u := spectatorWit) (by norm_num) (by norm_num)
    (by norm_num)
  norm_num at this

end Witness

/-! ### The form factor as a function of the momentum transfer -/

/-- A family `J p p'` of elastic matrix elements of a vector current between states on the mass
shell `g p p = m2` has the form factor `F` if `J p p' = F(t) (p + p')` for every such transition
with `t = g (p' - p) (p' - p) ≤ 0`, the invariant momentum transfer. In Minkowski space with
`m2 > 0` this region contains the physical region of two positive-energy momenta, and also the
pairs with both momenta at negative energy, where the same `F(t) (p + p')` is asserted; for
`m2 ≤ 0` it ranges over a mass shell that is not that of a massive state. Nothing is asserted at
`t > 0`, which in Minkowski space with `m2 > 0` is reached only with exactly one negative-energy
momentum, where the form factor is complex beyond threshold.

This is an assumption, not a consequence of covariance and conservation: the pointwise theorem
`IsLorentzCovariant.existsUnique_eq_smul` gives a coefficient at each transition separately, and
`HasFormFactor` additionally assumes that this coefficient depends on the transition only through
`t`. Deriving that would need the family to transform under isometries,
`J (f p) (f p') = f (J p p')`, and the isometries to act transitively on equal-mass transitions
with equal `t`; neither is assumed or proved here. For a finite-dimensional `V` and a pair spanning
a regular subspace the transitivity is Witt's extension theorem,
`QuadraticMap.IsometryEquiv.exists_extension` in TauCeti. -/
def HasFormFactor (g : Bilin V) (m2 : ℝ) (J : V → V → V) (F : ℝ → ℝ) : Prop :=
  ∀ p p' : V, g p p = m2 → g p' p' = m2 → g (p' - p) (p' - p) ≤ 0 →
    J p p' = F (g (p' - p) (p' - p)) • (p + p')

/-- `HasFormFactor g m2 J F` unfolds to `J p p' = F(t) (p + p')` on the mass shell at `t ≤ 0`. -/
theorem hasFormFactor_iff (g : Bilin V) (m2 : ℝ) (J : V → V → V) (F : ℝ → ℝ) :
    HasFormFactor g m2 J F ↔
      ∀ p p' : V, g p p = m2 → g p' p' = m2 → g (p' - p) (p' - p) ≤ 0 →
        J p p' = F (g (p' - p) (p' - p)) • (p + p') :=
  Iff.rfl

/-- Every function of the momentum transfer is the form factor of the family it defines. -/
theorem hasFormFactor_smul_add (g : Bilin V) (m2 : ℝ) (F : ℝ → ℝ) :
    HasFormFactor g m2 (fun p p' => F (g (p' - p) (p' - p)) • (p + p')) F :=
  fun _ _ _ _ _ => rfl

namespace HasFormFactor

variable {g : Bilin V} {m2 : ℝ} {J : V → V → V} {F : ℝ → ℝ}

/-- A family with a form factor is covariant at every transition on the mass shell with
`t ≤ 0`. -/
theorem isLorentzCovariant (hF : HasFormFactor g m2 J F) {p p' : V} (hp : g p p = m2)
    (hp' : g p' p' = m2) (ht : g (p' - p) (p' - p) ≤ 0) : IsLorentzCovariant g p p' (J p p') := by
  rw [hF p p' hp hp' ht]
  exact isLorentzCovariant_smul_add g p p' _

/-- A family with a form factor is conserved at every transition on the mass shell with
`t ≤ 0`. -/
theorem conserved (hF : HasFormFactor g m2 J F) (hSymm : g.IsSymm) {p p' : V}
    (hp : g p p = m2) (hp' : g p' p' = m2) (ht : g (p' - p) (p' - p) ≤ 0) :
    g (p' - p) (J p p') = 0 := by
  rw [hF p p' hp hp' ht, map_smul, g.apply_sub_left_add_right_eq_zero hSymm (hp.trans hp'.symm),
    smul_zero]

/-- The form factor is determined by the family at every momentum transfer `t ≤ 0` realised by a
transition with `p + p' ≠ 0`: if the matrix element there is `A (p + p')`, then `F(t) = A`. In
particular two form factors of one family agree at every such `t`. -/
theorem formFactor_eq_of_apply_eq_smul (hF : HasFormFactor g m2 J F) {p p' : V}
    (hp : g p p = m2) (hp' : g p' p' = m2) (ht : g (p' - p) (p' - p) ≤ 0) (hP : p + p' ≠ 0)
    {A : ℝ} (hJ : J p p' = A • (p + p')) : F (g (p' - p) (p' - p)) = A :=
  smul_left_injective ℝ hP ((hF p p' hp hp' ht).symm.trans hJ)

/-- The forward matrix element of a family with a form factor is `2 F(0) p`. -/
theorem apply_self (hF : HasFormFactor g m2 J F) {p : V} (hp : g p p = m2) :
    J p p = (2 * F 0) • p := by
  rw [hF p p hp hp (by simp), sub_self, map_zero]
  module

/-- **Charge normalisation.** The form factor at zero momentum transfer is `e` exactly when the
forward matrix element at a non-zero momentum `p` on the mass shell is `2 e p`. That forward
matrix element is the Ward identity for the electromagnetic current in matrix-element form: the
charge operator acts on the state as its charge `e`, and the states are covariantly normalised.
This file carries no charge operator, so the Ward identity enters as this equivalent condition. -/
theorem formFactor_zero_eq_iff (hF : HasFormFactor g m2 J F) {p : V} (hp : g p p = m2)
    (hp0 : p ≠ 0) {e : ℝ} : F 0 = e ↔ J p p = (2 * e) • p := by
  refine ⟨fun h => by rw [hF.apply_self hp, h], fun hJ => ?_⟩
  have := smul_left_injective ℝ hp0 ((hF.apply_self hp).symm.trans hJ)
  linarith

end HasFormFactor

/-! ### The charge radius -/

/-- Six times the slope at zero, `6 dF/dt (0)`, of a form factor `F` of the invariant momentum
transfer `t`. For a form factor normalised to unit charge, `F 0 = 1`, this is the squared charge
radius `⟨r²⟩`. For a form factor of charge `F 0 = e ≠ 0` the normalised squared radius is
`chargeRadiusSq F / e`. For a neutral state, `F 0 = 0`, that quotient is undefined, and the
convention names `6 dF/dt (0)` itself the squared charge radius (negative for the neutral kaon);
this is why the definition does not divide by the charge. For a form factor not differentiable
at zero this is `0` by the convention of `deriv`; the statements below carry the
differentiability as a hypothesis. -/
noncomputable def chargeRadiusSq (F : ℝ → ℝ) : ℝ := 6 * deriv F 0

/-- `chargeRadiusSq F` unfolds to `6 * deriv F 0`. -/
theorem chargeRadiusSq_def (F : ℝ → ℝ) : chargeRadiusSq F = 6 * deriv F 0 := (rfl)

/-- `chargeRadiusSq F = 6 F'` for a form factor with slope `F'` at zero; it is the squared charge
radius when `F 0 = 1`. -/
theorem chargeRadiusSq_eq {F : ℝ → ℝ} {F' : ℝ} (h : HasDerivAt F F' 0) :
    chargeRadiusSq F = 6 * F' := by
  rw [chargeRadiusSq_def, h.deriv]

/-! ### The single-pole form factor -/

/-- The single-pole form factor `F(t) = e Λ² / (Λ² - t)` of charge `e` and pole position
`t = Λ²`. -/
noncomputable def singlePole (e Λsq t : ℝ) : ℝ := e * Λsq / (Λsq - t)

/-- `singlePole e Λsq t` unfolds to `e * Λsq / (Λsq - t)`. -/
theorem singlePole_def (e Λsq t : ℝ) : singlePole e Λsq t = e * Λsq / (Λsq - t) := (rfl)

/-- The single-pole form factor is normalised to its charge. -/
@[simp]
theorem singlePole_zero (e : ℝ) {Λsq : ℝ} (hΛ : Λsq ≠ 0) : singlePole e Λsq 0 = e := by
  rw [singlePole_def, sub_zero, mul_div_cancel_right₀ _ hΛ]

/-- The derivative of the single-pole form factor away from the pole. -/
theorem hasDerivAt_singlePole (e : ℝ) {Λsq t : ℝ} (ht : t ≠ Λsq) :
    HasDerivAt (singlePole e Λsq) (e * Λsq / (Λsq - t) ^ 2) t := by
  have hne : Λsq - t ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [funext (singlePole_def e Λsq)]
  refine ((hasDerivAt_const t (e * Λsq)).div ((hasDerivAt_id' t).const_sub Λsq) hne).congr_deriv
    ?_
  ring

/-- **`chargeRadiusSq` of the single-pole form factor.** Six times the slope at zero of the
single-pole form factor of charge `e` is `6 e / Λ²`. For `e ≠ 0`, divided by the charge, the
squared charge radius is `6 / Λ²`; for `e = 0` it is, by the neutral-state convention of
`chargeRadiusSq`, `0`. -/
theorem chargeRadiusSq_singlePole (e : ℝ) {Λsq : ℝ} (hΛ : Λsq ≠ 0) :
    chargeRadiusSq (singlePole e Λsq) = 6 * e / Λsq := by
  rw [chargeRadiusSq_eq (hasDerivAt_singlePole e hΛ.symm), sub_zero]
  field_simp

/-- At large spacelike momentum transfer the single-pole form factor falls like `1 / t`:
`t F(t) → -e Λ²` as `t → -∞`. -/
theorem tendsto_mul_singlePole_atBot (e Λsq : ℝ) :
    Tendsto (fun t => t * singlePole e Λsq t) atBot (𝓝 (-(e * Λsq))) := by
  have hden : Tendsto (fun t : ℝ => Λsq - t) atBot atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_neg_atBot_atTop
  -- Partial fractions: `t F(t) = -e Λ² + e Λ² · Λ² / (Λ² - t)`, and the last term tends to `0`.
  have hlim : Tendsto (fun t : ℝ => -(e * Λsq) + e * Λsq * (Λsq / (Λsq - t))) atBot
      (𝓝 (-(e * Λsq))) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds (x := Λsq)).div_atTop hden).const_mul (e * Λsq) |>.const_add
        (-(e * Λsq))
  refine hlim.congr' ?_
  filter_upwards [hden.eventually_gt_atTop 0] with t ht
  have hne : Λsq - t ≠ 0 := ht.ne'
  rw [singlePole_def]
  field_simp
  ring

end EpsilonEridani.QFT.Scattering.Elastic.FormFactor
