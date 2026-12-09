/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.Elastic.FormFactor.Basic
public import EpsilonEridani.Particles.Hadron.GravitationalFormFactors.Kinematics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# The elastic electromagnetic form factor of a spin-zero hadron

At one transition `p → p'` between spin-zero states of equal mass, covariance and current
conservation leave a single structure `A (p + p')` in the matrix element of the electromagnetic
current, with a unique coefficient
(`EpsilonEridani.QFT.Scattering.Elastic.FormFactor.IsLorentzCovariant.existsUnique_eq_smul`, in
`EpsilonEridani.QFT.Scattering.Elastic.FormFactor.Basic`). This file states the family-level
form factor of a spin-zero hadron, a function of the invariant momentum transfer `t` over the
elastic transitions of the hadron, and its charge normalisation. The charge radius and the
single-pole form factor, which concern only the function `F`, are in
`EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor.Basic`.

## The form factor as a function of `t`

The family-level predicate is stated in Minkowski space, where the kinematics of an on-shell pair
already exists. `SpinZero.HasFormFactor J F` says that a family `J`, indexed by
the elastic transitions `K` of a target `T` — the `ElasticKinematics T d` of
`EpsilonEridani.Particles.Hadron.GravitationalFormFactors.Kinematics`, pairs of on-shell momenta
of `T` with positive energy — satisfies `J K = F(t) (K.p + K.pPrime)` at every one of them, with
`t = K.tMom`. Positive energy gives `t ≤ 0` (`ElasticKinematics.tMom_nonpos`), so the physical
region is all of the indexing set, and the average momentum is orthogonal to the transfer
(`OnShellPair.minkowskiProduct_delta_avgMomentum_eq_zero`), so such a family is covariant and
conserved (`SpinZero.HasFormFactor.isLorentzCovariant`,
`SpinZero.HasFormFactor.conserved`).

That the coefficient of the pointwise theorem depends on the transition only through `t` is not
proved here, and `HasFormFactor` assumes it. Deriving it would need two further inputs: that the
family transforms under isometries, `J K' = f (J K)` whenever a `g`-isometry `f` carries the
transition `K` to `K'`, a physics assumption about the family, and that the isometries act
transitively on transitions of equal `t`. The second is an instance of Witt's extension theorem,
which TauCeti proves as `QuadraticMap.IsometryEquiv.exists_extension` (with Witt transitivity
for single vectors, `QuadraticMap.exists_isometryEquiv_apply_eq_of_map_eq`); neither is assumed
or proved here. The form factor is determined by the family at every momentum transfer realised
by a transition with `K.p + K.pPrime ≠ 0`
(`SpinZero.HasFormFactor.formFactor_eq_of_apply_eq_smul`).

The normalisation is the Ward identity for the electromagnetic current in matrix-element form:
the charge operator `Q = ∫ d³x J⁰` acts on the state as its charge `e`, which for covariantly
normalised states is the forward matrix element `⟨h(p)| J^μ_em(0) |h(p)⟩ = 2 e p^μ`. The
forward matrix element of a family with a form factor is `2 F(0) p`
(`SpinZero.HasFormFactor.apply_self`), so the form factor at `t = 0` is the
charge exactly when that hypothesis holds
(`SpinZero.HasFormFactor.formFactor_zero_eq_iff`).

## References

* G. P. Lepage and S. J. Brodsky, *Exclusive processes in perturbative quantum chromodynamics*,
  Phys. Rev. D 22 (1980) 2157, section V: the form factor of a spin-zero hadron.
-/

public section

namespace EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor.SpinZero

open EpsilonEridani.Particles.Hadron.GravitationalFormFactors (Target ElasticKinematics)
open EpsilonEridani.QFT.Scattering.Elastic.FormFactor (IsLorentzCovariant
  isLorentzCovariant_smul_add)
open scoped Lorentz.Vector

/-! ### The form factor as a function of the momentum transfer -/

variable {T : Target} {d : ℕ}

/-- A family `J` of elastic matrix elements of a vector current between states of the target `T`
has the form factor `F` if at every elastic transition `K : ElasticKinematics T d` — every pair
of momenta of `T` on the mass shell with positive energy — the matrix element is
`J K = F(t) • (K.p + K.pPrime)`, where `t = K.tMom` is the invariant momentum transfer. Elastic
kinematics gives `t ≤ 0` (`ElasticKinematics.tMom_nonpos`), so the physical region is the whole
indexing set and nothing is asserted beyond it.

This is an assumption, not a consequence of covariance and conservation: the pointwise theorem
`QFT.Scattering.Elastic.FormFactor.IsLorentzCovariant.existsUnique_eq_smul` gives a coefficient
at each transition separately, and `HasFormFactor` additionally assumes that this coefficient
depends on the transition only through `t`. Deriving that would need two further inputs: that
the family transforms under isometries, `J K' = f (J K)` whenever a `g`-isometry `f` carries the
transition `K` to `K'`, a physics assumption about the family, and that the isometries act
transitively on transitions of equal `t`. The second is an instance of Witt's extension theorem,
which TauCeti proves as `QuadraticMap.IsometryEquiv.exists_extension` (with Witt transitivity for
single vectors, `QuadraticMap.exists_isometryEquiv_apply_eq_of_map_eq`); neither is assumed or
proved here. -/
def HasFormFactor (J : ElasticKinematics T d → Lorentz.Vector d) (F : ℝ → ℝ) : Prop :=
  ∀ K : ElasticKinematics T d, J K = F K.tMom • (K.p + K.pPrime)

/-- `HasFormFactor J F` unfolds to `J K = F(t) • (K.p + K.pPrime)` at every elastic
transition. -/
theorem hasFormFactor_iff (J : ElasticKinematics T d → Lorentz.Vector d) (F : ℝ → ℝ) :
    HasFormFactor J F ↔
      ∀ K : ElasticKinematics T d, J K = F K.tMom • (K.p + K.pPrime) :=
  Iff.rfl

/-- Every function of the momentum transfer is the form factor of the family it defines. -/
theorem hasFormFactor_smul_add (F : ℝ → ℝ) :
    HasFormFactor (fun K : ElasticKinematics T d => F K.tMom • (K.p + K.pPrime)) F :=
  fun _ => rfl

namespace HasFormFactor

variable {J : ElasticKinematics T d → Lorentz.Vector d} {F : ℝ → ℝ}

/-- A family with a form factor is covariant at every transition. -/
theorem isLorentzCovariant (hF : HasFormFactor J F) (K : ElasticKinematics T d) :
    IsLorentzCovariant (Lorentz.Vector.minkowskiProduct (d := d)).toBilinForm K.p K.pPrime
      (J K) := by
  rw [hF K]
  exact isLorentzCovariant_smul_add _ K.p K.pPrime _

/-- A family with a form factor is conserved at every transition: the momentum transfer is
Minkowski-orthogonal to the matrix element, as it is to the sum of the momenta
(`OnShellPair.minkowskiProduct_delta_avgMomentum_eq_zero`). -/
theorem conserved (hF : HasFormFactor J F) (K : ElasticKinematics T d) :
    ⟪K.delta, J K⟫ₘ = 0 := by
  have h2 : (2 : ℝ) • K.avgMomentum = K.p + K.pPrime := by
    rw [K.avgMomentum_def, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  rw [hF K, ← h2, map_smul, map_smul, K.minkowskiProduct_delta_avgMomentum_eq_zero,
    smul_zero, smul_zero]

/-- The form factor is determined by the family at every momentum transfer realised by a
transition with `p + p' ≠ 0`: if the matrix element there is `A (p + p')`, then `F(t) = A`. In
particular two form factors of one family agree at every such `t`. -/
theorem formFactor_eq_of_apply_eq_smul (hF : HasFormFactor J F) {K : ElasticKinematics T d}
    (hP : K.p + K.pPrime ≠ 0) {A : ℝ} (hJ : J K = A • (K.p + K.pPrime)) : F K.tMom = A :=
  smul_left_injective ℝ hP ((hF K).symm.trans hJ)

/-- The forward matrix element of a family with a form factor is `2 F(0) p`. -/
theorem apply_self (hF : HasFormFactor J F) {K : ElasticKinematics T d}
    (hfwd : K.p = K.pPrime) : J K = (2 * F 0) • K.p := by
  rw [hF K, K.tMom_eq_zero_iff.mpr hfwd, ← hfwd]
  module

/-- **Charge normalisation.** The form factor at zero momentum transfer is `e` exactly when the
forward matrix element is `2 e p`. That forward matrix element is the Ward identity for the
electromagnetic current in matrix-element form: the charge operator acts on the state as its
charge `e`, and the states are covariantly normalised. This file carries no charge operator, so
the Ward identity enters as this equivalent condition. -/
theorem formFactor_zero_eq_iff (hF : HasFormFactor J F) {K : ElasticKinematics T d}
    (hfwd : K.p = K.pPrime) {e : ℝ} : F 0 = e ↔ J K = (2 * e) • K.p := by
  refine ⟨fun h => by rw [hF.apply_self hfwd, h], fun hJ => ?_⟩
  -- pair the forward matrix element with the momentum: the mass shell makes the pairing non-zero
  have hm : T.mass ^ 2 ≠ 0 := pow_ne_zero 2 T.mass_pos.ne'
  have h := congrArg (fun v => ⟪K.p, v⟫ₘ) ((hF.apply_self hfwd).symm.trans hJ)
  simp only [map_smul, smul_eq_mul, K.minkowskiProduct_p_self] at h
  linarith [mul_right_cancel₀ hm h]

end HasFormFactor

end EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor.SpinZero
