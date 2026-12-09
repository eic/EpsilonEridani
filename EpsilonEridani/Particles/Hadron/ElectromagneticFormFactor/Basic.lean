/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.Elastic.FormFactor.Basic
public import EpsilonEridani.Particles.Hadron.GravitationalFormFactors.Kinematics
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The elastic electromagnetic form factor of a spin-zero hadron

At one transition `p → p'` between spin-zero states of equal mass, covariance and current
conservation leave a single structure `A (p + p')` in the matrix element of the electromagnetic
current, with a unique coefficient
(`EpsilonEridani.QFT.Scattering.Elastic.FormFactor.IsLorentzCovariant.existsUnique_eq_smul`, in
`EpsilonEridani.QFT.Scattering.Elastic.FormFactor.Basic`). This file states the family-level
form factor of a hadron, as a function of the invariant momentum transfer `t` over the elastic
transitions of the hadron, its charge normalisation, the charge radius, and the single-pole form
factor.

## The form factor as a function of `t`

The family-level predicate is stated in Minkowski space, where the kinematics of an on-shell pair
already exists. `ElectromagneticFormFactor.HasFormFactor J F` says that a family `J`, indexed by
the elastic transitions `K` of a target `T` — the `ElasticKinematics T d` of
`EpsilonEridani.Particles.Hadron.GravitationalFormFactors.Kinematics`, pairs of on-shell momenta
of `T` with positive energy — satisfies `J K = F(t) (K.p + K.pPrime)` at every one of them, with
`t = K.tMom`. Positive energy gives `t ≤ 0` (`ElasticKinematics.tMom_nonpos`), so the physical
region is all of the indexing set, and the average momentum is orthogonal to the transfer
(`OnShellPair.minkowskiProduct_delta_avgMomentum_eq_zero`), so such a family is covariant and
conserved (`ElectromagneticFormFactor.HasFormFactor.isLorentzCovariant`,
`ElectromagneticFormFactor.HasFormFactor.conserved`).

That the coefficient of the pointwise theorem depends on the transition only through `t` is not
proved here, and `HasFormFactor` assumes it. Deriving it would need two further inputs: that the
family transforms under isometries, `J K' = f (J K)` whenever a `g`-isometry `f` carries the
transition `K` to `K'`, a physics assumption about the family, and that the isometries act
transitively on transitions of equal `t`. The second is an instance of Witt's extension theorem,
which TauCeti proves as `QuadraticMap.IsometryEquiv.exists_extension` (with Witt transitivity
for single vectors, `QuadraticMap.exists_isometryEquiv_apply_eq_of_map_eq`); neither is assumed
or proved here. The form factor is determined by the family at every momentum transfer realised
by a transition with `K.p + K.pPrime ≠ 0`
(`ElectromagneticFormFactor.HasFormFactor.formFactor_eq_of_apply_eq_smul`).

The normalisation is the Ward identity for the electromagnetic current in matrix-element form:
the charge operator `Q = ∫ d³x J⁰` acts on the state as its charge `e`, which for covariantly
normalised states is the forward matrix element `⟨h(p)| J^μ_em(0) |h(p)⟩ = 2 e p^μ`. The
forward matrix element of a family with a form factor is `2 F(0) p`
(`ElectromagneticFormFactor.HasFormFactor.apply_self`), so the form factor at `t = 0` is the
charge exactly when that hypothesis holds
(`ElectromagneticFormFactor.HasFormFactor.formFactor_zero_eq_iff`).

## The charge radius and the single-pole form factor

For a form factor normalised to unit charge, `F(0) = 1`, the squared charge radius is
`⟨r²⟩ = 6 dF/dt (0)` (`ElectromagneticFormFactor.chargeRadiusSq`), the slope at zero read within
the physical region `t ≤ 0` — the only side on which a family with a form factor determines `F` —
with the sign fixed by `t` rather than `Q² = -t`. For charge `e ≠ 0` the same quantity is
`e ⟨r²⟩`, while for a neutral state, where dividing by the charge is undefined, `6 dF/dt (0)`
itself is by convention the squared charge radius. The single-pole form factor
`F(t) = e Λ² / (Λ² - t)` (`ElectromagneticFormFactor.singlePole`) has `F(0) = e` and
`6 dF/dt (0) = 6 e / Λ²` (`ElectromagneticFormFactor.chargeRadiusSq_singlePole`), so for `e ≠ 0`,
divided by the charge, the squared charge radius is `6 / Λ²`, while for `e = 0` it is
`6 dF/dt (0) = 0`; and `t F(t) → -e Λ²` as `t → -∞`
(`ElectromagneticFormFactor.tendsto_mul_singlePole_atBot`): the single-pole form factor falls
like `1/t` at large spacelike momentum transfer.

## References

* G. P. Lepage and S. J. Brodsky, *Exclusive processes in perturbative quantum chromodynamics*,
  Phys. Rev. D 22 (1980) 2157, section V: the form factor of a spin-zero hadron.
* S. R. Amendolia et al. (NA7), *A measurement of the space-like pion electromagnetic form
  factor*, Nucl. Phys. B 277 (1986) 168: the charge radius as `6 dF/dt (0)` and the single-pole
  fit.
-/

public section

namespace EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor

open Filter Topology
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

/-! ### The charge radius -/

/-- Six times the slope at zero of a form factor `F` of the invariant momentum transfer `t`,
read within the physical region `t ≤ 0` (`Set.Iic 0`): `6 dF/dt (0)` from the spacelike side, the
only side on which the elastic form factor is defined. A two-sided `deriv` would read values of
`F` at `t > 0`, which no family with a form factor determines, so the charge radius of a
family's form factor does not depend on how `F` is extended beyond the physical region. For a
form factor normalised to unit charge, `F 0 = 1`, this is the squared charge radius `⟨r²⟩`. For
a form factor of charge `F 0 = e ≠ 0` the normalised squared radius is `chargeRadiusSq F / e`.
For a neutral state, `F 0 = 0`, that quotient is undefined, and the convention names
`6 dF/dt (0)` itself the squared charge radius (negative for the neutral kaon); this is why the
definition does not divide by the charge. The dictionary to the `Q² = -t` variable in which the
gravitational form factors are written reads this slope as minus the `Q²`-slope at the origin
(`Particles.Hadron.GravitationalFormFactors.derivWithin_ofLiteratureT_toNNReal`). For a form
factor with no slope at zero within the physical region this is `0` by the convention of
`derivWithin`; the statements below carry the slope as a hypothesis. -/
noncomputable def chargeRadiusSq (F : ℝ → ℝ) : ℝ := 6 * derivWithin F (Set.Iic 0) 0

/-- `chargeRadiusSq F` unfolds to `6 * derivWithin F (Set.Iic 0) 0`. -/
theorem chargeRadiusSq_def (F : ℝ → ℝ) :
    chargeRadiusSq F = 6 * derivWithin F (Set.Iic 0) 0 := (rfl)

/-- `chargeRadiusSq F = 6 F'` for a form factor whose slope at zero within the physical region
`t ≤ 0` is `F'`; it is the squared charge radius when `F 0 = 1`. A two-sided slope
`HasDerivAt F F' 0` gives one, via `HasDerivAt.hasDerivWithinAt`. -/
theorem chargeRadiusSq_eq {F : ℝ → ℝ} {F' : ℝ}
    (h : HasDerivWithinAt F F' (Set.Iic 0) 0) : chargeRadiusSq F = 6 * F' := by
  rw [chargeRadiusSq_def, h.derivWithin (uniqueDiffWithinAt_Iic 0)]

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
  rw [chargeRadiusSq_eq ((hasDerivAt_singlePole e hΛ.symm).hasDerivWithinAt), sub_zero]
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

end EpsilonEridani.Particles.Hadron.ElectromagneticFormFactor
