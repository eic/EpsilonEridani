/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.BetaFunction
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

/-!
# The scheme dependence of an anomalous dimension

A quantity `O` renormalised multiplicatively — a field, a mass, a multiplicatively renormalised
operator — runs with the scale as `dO/dt = γ(a) O`, `t = log (μ² / μ₀²)`, where the anomalous
dimension `γ` is a formal power series in the coupling `a`, in perturbation theory

  `γ(a) = γ₀ a + γ₁ a² + ⋯`,

and the coupling runs as `da/dt = β(a)` with `β(a) = - β₀ a² - ⋯`.

A finite renormalisation passes to another scheme: the coupling is redefined as
`a' = F(a) = u a + c₁ a² + ⋯`, an element of the substitution group `EpsilonEridani.SubstGroup`,
and the quantity as `O' = ζ(a) O`, with `ζ` an invertible power series. By the product and chain
rules

  `d O' / dt = (β(a) ζ'(a) + ζ(a) γ(a)) O = (γ(a) + β(a) ζ'(a) / ζ(a)) O'`,

so the anomalous dimension of `O'` as a function of `a'` is the power series
`γ' = transformAnomalousDimension F ζ β γ` determined by

  `γ'(F(a)) ζ(a) = γ(a) ζ(a) + β(a) ζ'(a)`   (`transformAnomalousDimension_eq_iff`).

Comparing the coefficients of `a` and `a²` gives, for a change of scheme (`u = 1`) with
`ζ(a) = 1 + z₁ a + ⋯`,

  `γ₀' = γ₀`,  `γ₁' = γ₁ - c₁ γ₀ - β₀ z₁`:

the one-loop coefficient of an anomalous dimension is scheme independent, and the two-loop
coefficient is not, unless `γ₀ = β₀ = 0`. These are the companions, for anomalous dimensions, of
the transformation law of the first three coefficients of the beta function in
`EpsilonEridani.QFT.Factorization.Evolution.BetaFunction`.

## Main definitions

* `transformAnomalousDimension F ζ β γ`: the anomalous dimension of `O' = ζ(a) O` as a function of
  the coupling `a' = F(a)`.

## Main statements

* `transformAnomalousDimension_eq_iff`: `transformAnomalousDimension F ζ β γ` is the unique `γ'`
  with `γ'(F(a)) ζ(a) = γ(a) ζ(a) + β(a) ζ'(a)`.
* `transformAnomalousDimension_one_left`, `transformAnomalousDimension_one_right`: an unchanged
  coupling or an unchanged quantity.
* `transformAnomalousDimension_mul`: successive finite renormalisations compose, and
  `transformAnomalousDimension_inv_transformAnomalousDimension` undoes one.
* `coeff_zero_transformAnomalousDimension`, `X_pow_dvd_transformAnomalousDimension`: the constant
  term is unchanged, so an anomalous dimension without constant term stays one.
* `coeff_one_transformAnomalousDimension`, `coeff_two_transformAnomalousDimension`: the
  transformation of `γ₀` and `γ₁` under any finite renormalisation.
* `coeff_one_transformAnomalousDimension_of_coeff_one_eq_one`: `γ₀` is invariant under a change of
  scheme.
* `coeff_two_transformAnomalousDimension_of_coeff_one_eq_one_of_constantCoeff_eq_one`:
  `γ₁' = γ₁ - c₁ γ₀ - β₀ z₁`.
* `forall_coeff_one_eq_one_constantCoeff_eq_one_coeff_two_transformAnomalousDimension_eq_iff`:
  `γ₁` is invariant under every change of scheme exactly when `γ₀ = β₀ = 0`.
* `coeff_transformAnomalousDimension_substGroupRescale`: under a change of normalisation `a' = u a`
  of the coupling the coefficients scale as `[aⁿ] γ' = u⁻ⁿ [aⁿ] γ`.

## References

* J. C. Collins, *Renormalization*, Cambridge University Press (1984), ch. 7.
-/

public section

noncomputable section

open PowerSeries EpsilonEridani.QFT.Factorization.Evolution

namespace EpsilonEridani.QFT.PerturbationTheory.Renormalization

variable {R : Type*} [CommRing R]

/-- The anomalous dimension of the quantity `O' = ζ(a) O` as a function of the coupling
`a' = F(a)`, given the anomalous dimension `γ` of `O` and the beta function `β` of `a`:
`γ'(a') = γ(a) + β(a) ζ'(a) / ζ(a)` at `a = F⁻¹(a')`. -/
def transformAnomalousDimension (F : SubstGroup R) (ζ : R⟦X⟧ˣ) (β γ : R⟦X⟧) : R⟦X⟧ :=
  (γ + β * d⁄dX (ζ : R⟦X⟧) * ↑ζ⁻¹).subst F⁻¹.toPowerSeries

lemma transformAnomalousDimension_def (F : SubstGroup R) (ζ : R⟦X⟧ˣ) (β γ : R⟦X⟧) :
    transformAnomalousDimension F ζ β γ =
      (γ + β * d⁄dX (ζ : R⟦X⟧) * ↑ζ⁻¹).subst F⁻¹.toPowerSeries :=
  (rfl)

/-- The anomalous dimension of `O' = ζ(a) O` at `a' = F(a)` is `γ(a) + β(a) ζ'(a) / ζ(a)`. -/
theorem subst_transformAnomalousDimension (F : SubstGroup R) (ζ : R⟦X⟧ˣ) (β γ : R⟦X⟧) :
    (transformAnomalousDimension F ζ β γ).subst F.toPowerSeries =
      γ + β * d⁄dX (ζ : R⟦X⟧) * ↑ζ⁻¹ := by
  rw [transformAnomalousDimension_def, SubstGroup.subst_subst_inv]

/-- `transformAnomalousDimension F ζ β γ` is the unique power series `γ'` with
`γ'(F(a)) ζ(a) = γ(a) ζ(a) + β(a) ζ'(a)`, the product and chain rules for `d(ζ(a) O)/dt`. -/
theorem transformAnomalousDimension_eq_iff {F : SubstGroup R} {ζ : R⟦X⟧ˣ} {β γ γ' : R⟦X⟧} :
    transformAnomalousDimension F ζ β γ = γ' ↔
      γ'.subst F.toPowerSeries * ζ = γ * ζ + β * d⁄dX (ζ : R⟦X⟧) := by
  have key : γ + β * d⁄dX (ζ : R⟦X⟧) * ↑ζ⁻¹ = (γ * ζ + β * d⁄dX (ζ : R⟦X⟧)) * ↑ζ⁻¹ := by
    rw [add_mul, mul_assoc γ, Units.mul_inv, mul_one]
  rw [← Units.eq_mul_inv_iff_mul_eq, ← key]
  refine ⟨fun h => h ▸ subst_transformAnomalousDimension F ζ β γ, fun h => ?_⟩
  rw [transformAnomalousDimension_def, ← h, SubstGroup.subst_inv_subst]

/-- The defining identity `γ'(F(a)) ζ(a) = γ(a) ζ(a) + β(a) ζ'(a)` of the transformed anomalous
dimension. -/
theorem subst_transformAnomalousDimension_mul (F : SubstGroup R) (ζ : R⟦X⟧ˣ) (β γ : R⟦X⟧) :
    (transformAnomalousDimension F ζ β γ).subst F.toPowerSeries * ζ =
      γ * ζ + β * d⁄dX (ζ : R⟦X⟧) :=
  transformAnomalousDimension_eq_iff.mp rfl

/-- Leaving the coupling unchanged, the anomalous dimension of `O' = ζ(a) O` is
`γ + β ζ' / ζ`. -/
@[simp]
theorem transformAnomalousDimension_one_left (ζ : R⟦X⟧ˣ) (β γ : R⟦X⟧) :
    transformAnomalousDimension 1 ζ β γ = γ + β * d⁄dX (ζ : R⟦X⟧) * ↑ζ⁻¹ := by
  rw [← X_subst (transformAnomalousDimension 1 ζ β γ), ← SubstGroup.toPowerSeries_one,
    subst_transformAnomalousDimension]

/-- Leaving the quantity unchanged, the anomalous dimension as a function of the redefined coupling
`a' = F(a)` is `γ'(a') = γ(F⁻¹(a'))`, whatever the beta function. -/
@[simp]
theorem transformAnomalousDimension_one_right (F : SubstGroup R) (β γ : R⟦X⟧) :
    transformAnomalousDimension F 1 β γ = γ.subst F⁻¹.toPowerSeries := by
  simp [transformAnomalousDimension_def]

/-- Leaving the coupling and the quantity unchanged leaves the anomalous dimension unchanged. -/
theorem transformAnomalousDimension_one_one (β γ : R⟦X⟧) :
    transformAnomalousDimension 1 1 β γ = γ := by
  simp

/-- Redefining the coupling by `G` and the quantity by `ζ₁`, and then the coupling by `F` and the
quantity by `ζ₂`, is redefining the coupling by `F * G`, `a ↦ F(G(a))`, and the quantity by
`ζ₂(G(a)) ζ₁(a)`. -/
theorem transformAnomalousDimension_mul (F G : SubstGroup R) (ζ₂ ζ₁ : R⟦X⟧ˣ) (β γ : R⟦X⟧) :
    transformAnomalousDimension (F * G)
        (Units.map (substAlgHom (R := R) G.hasSubst : R⟦X⟧ →* R⟦X⟧) ζ₂ * ζ₁) β γ =
      transformAnomalousDimension F ζ₂ (transformBeta G β)
        (transformAnomalousDimension G ζ₁ β γ) := by
  have hF := subst_transformAnomalousDimension_mul F ζ₂ (transformBeta G β)
    (transformAnomalousDimension G ζ₁ β γ)
  have hG := subst_transformAnomalousDimension_mul G ζ₁ β γ
  have hFG := congrArg (subst G.toPowerSeries) hF
  simp only [subst_mul G.hasSubst, subst_add G.hasSubst, subst_transformBeta] at hFG
  rw [transformAnomalousDimension_eq_iff, Units.val_mul, coe_map_substAlgHom,
    SubstGroup.toPowerSeries_mul, ← subst_comp_subst_apply F.hasSubst G.hasSubst,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_subst G.hasSubst]
  linear_combination (↑ζ₁ : R⟦X⟧) * hFG + (ζ₂ : R⟦X⟧).subst G.toPowerSeries * hG

/-- Redefining the coupling by `F` and the quantity by `ζ`, and then back by `F⁻¹` and by
`1 / ζ(F⁻¹(a'))`, recovers the original anomalous dimension. -/
@[simp]
theorem transformAnomalousDimension_inv_transformAnomalousDimension (F : SubstGroup R)
    (ζ : R⟦X⟧ˣ) (β γ : R⟦X⟧) :
    transformAnomalousDimension F⁻¹
        (Units.map (substAlgHom (R := R) F⁻¹.hasSubst : R⟦X⟧ →* R⟦X⟧) ζ)⁻¹
        (transformBeta F β) (transformAnomalousDimension F ζ β γ) = γ := by
  have hζ : Units.map (substAlgHom (R := R) F.hasSubst : R⟦X⟧ →* R⟦X⟧)
      (Units.map (substAlgHom (R := R) F⁻¹.hasSubst : R⟦X⟧ →* R⟦X⟧) ζ)⁻¹ * ζ = 1 := by
    rw [← map_inv]
    ext1
    rw [Units.val_mul, coe_map_substAlgHom, coe_map_substAlgHom, SubstGroup.subst_subst_inv,
      Units.inv_mul, Units.val_one]
  rw [← transformAnomalousDimension_mul, inv_mul_cancel, hζ, transformAnomalousDimension_one_one]

/-- Redefining the coupling by `F⁻¹` and the quantity by `ζ`, and then back by `F` and by
`1 / ζ(F(a'))`, recovers the original anomalous dimension. -/
@[simp]
theorem transformAnomalousDimension_transformAnomalousDimension_inv (F : SubstGroup R)
    (ζ : R⟦X⟧ˣ) (β γ : R⟦X⟧) :
    transformAnomalousDimension F
        (Units.map (substAlgHom (R := R) F.hasSubst : R⟦X⟧ →* R⟦X⟧) ζ)⁻¹
        (transformBeta F⁻¹ β) (transformAnomalousDimension F⁻¹ ζ β γ) = γ := by
  simpa using transformAnomalousDimension_inv_transformAnomalousDimension F⁻¹ ζ β γ

/-- A finite renormalisation determines the original anomalous dimension from the new one. -/
theorem transformAnomalousDimension_injective (F : SubstGroup R) (ζ : R⟦X⟧ˣ) (β : R⟦X⟧) :
    Function.Injective (transformAnomalousDimension F ζ β) :=
  fun γ γ' h => by
    rw [← transformAnomalousDimension_inv_transformAnomalousDimension F ζ β γ, h,
      transformAnomalousDimension_inv_transformAnomalousDimension]

/-- A power series divisible by `X ^ n` stays so under a finite renormalisation when the beta
function is divisible by `X ^ n`. In particular an anomalous dimension without constant term stays
one. -/
theorem X_pow_dvd_transformAnomalousDimension (F : SubstGroup R) (ζ : R⟦X⟧ˣ) {β γ : R⟦X⟧}
    (n : ℕ) (hβ : X ^ n ∣ β) (hγ : X ^ n ∣ γ) :
    X ^ n ∣ transformAnomalousDimension F ζ β γ := by
  obtain ⟨g, hg⟩ := dvd_add hγ ((hβ.mul_right (d⁄dX (ζ : R⟦X⟧))).mul_right (↑ζ⁻¹ : R⟦X⟧))
  rw [transformAnomalousDimension_def, hg, subst_mul F⁻¹.hasSubst, subst_pow F⁻¹.hasSubst,
    subst_X F⁻¹.hasSubst]
  exact (pow_dvd_pow_of_dvd (X_dvd_iff.mpr F⁻¹.constantCoeff_toPowerSeries) n).mul_right _

/-! ### The first three coefficients -/

/-- The constant term of an anomalous dimension is unchanged by a finite renormalisation when the
beta function has no constant term. -/
theorem coeff_zero_transformAnomalousDimension (F : SubstGroup R) (ζ : R⟦X⟧ˣ) {β : R⟦X⟧}
    (γ : R⟦X⟧) (hβ : coeff 0 β = 0) :
    coeff 0 (transformAnomalousDimension F ζ β γ) = coeff 0 γ := by
  rw [transformAnomalousDimension_def, coeff_subst_eq_sum_range _ F⁻¹.constantCoeff_toPowerSeries]
  rw [coeff_zero_eq_constantCoeff_apply] at hβ
  simp [mul_assoc, hβ]

/-- The coefficients of `a` and `a²` of the defining identity
`γ'(F(a)) ζ(a) = γ(a) ζ(a) + β(a) ζ'(a)`, for `β` without constant or linear term. -/
private theorem coeff_transformAnomalousDimension_aux (F : SubstGroup R) (ζ : R⟦X⟧ˣ)
    {β γ : R⟦X⟧} (hβ : X ^ 2 ∣ β) :
    coeff 1 F.toPowerSeries * coeff 1 (transformAnomalousDimension F ζ β γ) *
        constantCoeff (ζ : R⟦X⟧) = coeff 1 γ * constantCoeff (ζ : R⟦X⟧) ∧
      coeff 1 (transformAnomalousDimension F ζ β γ) * coeff 1 F.toPowerSeries *
          coeff 1 (ζ : R⟦X⟧) +
        (coeff 1 (transformAnomalousDimension F ζ β γ) * coeff 2 F.toPowerSeries +
          coeff 2 (transformAnomalousDimension F ζ β γ) * coeff 1 F.toPowerSeries ^ 2) *
          constantCoeff (ζ : R⟦X⟧) =
        coeff 1 γ * coeff 1 (ζ : R⟦X⟧) + coeff 2 γ * constantCoeff (ζ : R⟦X⟧) -
          betaCoeff β 0 * coeff 1 (ζ : R⟦X⟧) := by
  have hβ₀ := X_pow_dvd_iff.mp hβ 0 (by norm_num)
  have hβ₁ := X_pow_dvd_iff.mp hβ 1 (by norm_num)
  have hc₀ :
      coeff 0 ((transformAnomalousDimension F ζ β γ).subst F.toPowerSeries) = coeff 0 γ := by
    rw [coeff_subst_eq_sum_range _ F.constantCoeff_toPowerSeries]
    simp [coeff_zero_transformAnomalousDimension F ζ γ hβ₀]
  have h := subst_transformAnomalousDimension_mul F ζ β γ
  have h₁ := congrArg (coeff 1) h
  have h₂ := congrArg (coeff 2) h
  simp only [map_add, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton,
    coeff_one_subst F.constantCoeff_toPowerSeries, coeff_two_subst F.constantCoeff_toPowerSeries,
    hc₀, coeff_derivative, Algebra.algebraMap_self_apply, smul_eq_mul, hβ₀, hβ₁, zero_add,
    Nat.reduceAdd, zero_mul, add_zero] at h₁ h₂
  rw [betaCoeff_def, ← coeff_zero_eq_constantCoeff_apply]
  constructor
  · linear_combination h₁
  · linear_combination h₂

/-- The one-loop coefficient under a finite renormalisation: `u γ₀' = γ₀`, where `u = F'(0)`. -/
private theorem coeff_one_toPowerSeries_mul_coeff_one_transformAnomalousDimension
    (F : SubstGroup R) (ζ : R⟦X⟧ˣ) {β γ : R⟦X⟧} (hβ : X ^ 2 ∣ β) :
    coeff 1 F.toPowerSeries * coeff 1 (transformAnomalousDimension F ζ β γ) = coeff 1 γ := by
  have h := (coeff_transformAnomalousDimension_aux F ζ (γ := γ) hβ).1
  have hu : constantCoeff (ζ : R⟦X⟧) * constantCoeff (↑ζ⁻¹ : R⟦X⟧) = 1 :=
    (Units.map (constantCoeff (R := R) : R⟦X⟧ →* R) ζ).mul_inv
  linear_combination constantCoeff (↑ζ⁻¹ : R⟦X⟧) * h -
    (coeff 1 F.toPowerSeries * coeff 1 (transformAnomalousDimension F ζ β γ) - coeff 1 γ) * hu

/-- The two-loop coefficient under a finite renormalisation `F(a) = u a + c₁ a² + ⋯`,
`ζ(a) = z₀ + z₁ a + ⋯`: `u³ γ₁' = u γ₁ - c₁ γ₀ - u β₀ z₁ / z₀`. -/
private theorem coeff_one_toPowerSeries_pow_mul_coeff_two_transformAnomalousDimension
    (F : SubstGroup R) (ζ : R⟦X⟧ˣ) {β γ : R⟦X⟧} (hβ : X ^ 2 ∣ β) :
    coeff 1 F.toPowerSeries ^ 3 * coeff 2 (transformAnomalousDimension F ζ β γ) =
      coeff 1 F.toPowerSeries * coeff 2 γ - coeff 2 F.toPowerSeries * coeff 1 γ -
        coeff 1 F.toPowerSeries * betaCoeff β 0 * coeff 1 (ζ : R⟦X⟧) *
          constantCoeff (↑ζ⁻¹ : R⟦X⟧) := by
  have h := (coeff_transformAnomalousDimension_aux F ζ (γ := γ) hβ).2
  have h₁ := coeff_one_toPowerSeries_mul_coeff_one_transformAnomalousDimension F ζ (γ := γ) hβ
  have hu : constantCoeff (ζ : R⟦X⟧) * constantCoeff (↑ζ⁻¹ : R⟦X⟧) = 1 :=
    (Units.map (constantCoeff (R := R) : R⟦X⟧ →* R) ζ).mul_inv
  -- Multiply the `a²` comparison `h` by `u / z₀`, then eliminate the one-loop unknown `γ₀'`
  -- with `h₁`.
  linear_combination coeff 1 F.toPowerSeries * constantCoeff (↑ζ⁻¹ : R⟦X⟧) * h -
    (coeff 1 F.toPowerSeries * constantCoeff (↑ζ⁻¹ : R⟦X⟧) * coeff 1 (ζ : R⟦X⟧) +
      coeff 2 F.toPowerSeries) * h₁ -
    (coeff 1 F.toPowerSeries * coeff 2 F.toPowerSeries *
        coeff 1 (transformAnomalousDimension F ζ β γ) +
      coeff 1 F.toPowerSeries ^ 3 * coeff 2 (transformAnomalousDimension F ζ β γ) -
      coeff 1 F.toPowerSeries * coeff 2 γ) * hu

/-- The one-loop coefficient of an anomalous dimension under a finite renormalisation:
`γ₀' = u⁻¹ γ₀`, where `u = F'(0)`, whatever the rescaling `ζ` of the quantity. -/
theorem coeff_one_transformAnomalousDimension (F : SubstGroup R) (ζ : R⟦X⟧ˣ) {β γ : R⟦X⟧}
    (hβ : X ^ 2 ∣ β) :
    coeff 1 (transformAnomalousDimension F ζ β γ) =
      ↑(SubstGroup.linearCoeff F)⁻¹ * coeff 1 γ :=
  (Units.eq_inv_mul_iff_mul_eq _).mpr <| by
    rw [SubstGroup.coe_linearCoeff]
    exact coeff_one_toPowerSeries_mul_coeff_one_transformAnomalousDimension F ζ hβ

/-- The two-loop coefficient of an anomalous dimension under a finite renormalisation
`F(a) = u a + c₁ a² + ⋯`, `ζ(a) = z₀ + z₁ a + ⋯`:
`γ₁' = u⁻³ (u γ₁ - c₁ γ₀ - u β₀ z₁ / z₀)`. -/
theorem coeff_two_transformAnomalousDimension (F : SubstGroup R) (ζ : R⟦X⟧ˣ) {β γ : R⟦X⟧}
    (hβ : X ^ 2 ∣ β) :
    coeff 2 (transformAnomalousDimension F ζ β γ) = ↑(SubstGroup.linearCoeff F ^ 3)⁻¹ *
      (coeff 1 F.toPowerSeries * coeff 2 γ - coeff 2 F.toPowerSeries * coeff 1 γ -
        coeff 1 F.toPowerSeries * betaCoeff β 0 * coeff 1 (ζ : R⟦X⟧) *
          constantCoeff (↑ζ⁻¹ : R⟦X⟧)) :=
  (Units.eq_inv_mul_iff_mul_eq _).mpr <| by
    simpa using coeff_one_toPowerSeries_pow_mul_coeff_two_transformAnomalousDimension F ζ hβ

/-! ### Scheme dependence -/

/-- **`γ₀` is scheme independent**: a change of renormalisation scheme, `F'(0) = 1`, leaves the
one-loop coefficient of an anomalous dimension unchanged, whatever the finite renormalisation `ζ`
of the quantity. -/
theorem coeff_one_transformAnomalousDimension_of_coeff_one_eq_one {F : SubstGroup R}
    (hF : coeff 1 F.toPowerSeries = 1) (ζ : R⟦X⟧ˣ) {β γ : R⟦X⟧} (hβ : X ^ 2 ∣ β) :
    coeff 1 (transformAnomalousDimension F ζ β γ) = coeff 1 γ := by
  simpa [hF] using coeff_one_toPowerSeries_mul_coeff_one_transformAnomalousDimension F ζ hβ

/-- The two-loop coefficient of an anomalous dimension under the change of scheme
`a ↦ a + c₁ a² + ⋯`, `O ↦ (1 + z₁ a + ⋯) O`: `γ₁' = γ₁ - c₁ γ₀ - β₀ z₁`. -/
theorem coeff_two_transformAnomalousDimension_of_coeff_one_eq_one_of_constantCoeff_eq_one
    {F : SubstGroup R} (hF : coeff 1 F.toPowerSeries = 1) {ζ : R⟦X⟧ˣ}
    (hζ : constantCoeff (ζ : R⟦X⟧) = 1)
    {β γ : R⟦X⟧} (hβ : X ^ 2 ∣ β) :
    coeff 2 (transformAnomalousDimension F ζ β γ) =
      coeff 2 γ - coeff 2 F.toPowerSeries * coeff 1 γ - betaCoeff β 0 * coeff 1 (ζ : R⟦X⟧) := by
  have hζ' : constantCoeff (↑ζ⁻¹ : R⟦X⟧) = 1 := by
    simpa [hζ] using (Units.map (constantCoeff (R := R) : R⟦X⟧ →* R) ζ).mul_inv
  simpa [hF, hζ'] using
    coeff_one_toPowerSeries_pow_mul_coeff_two_transformAnomalousDimension F ζ hβ

/-- **`γ₁` is scheme dependent**: the two-loop coefficient of an anomalous dimension is invariant
under every change of renormalisation scheme exactly when the one-loop coefficients `γ₀` of the
anomalous dimension and `β₀` of the beta function vanish. -/
theorem forall_coeff_one_eq_one_constantCoeff_eq_one_coeff_two_transformAnomalousDimension_eq_iff
    {β γ : R⟦X⟧} (hβ : X ^ 2 ∣ β) :
    (∀ (F : SubstGroup R) (ζ : R⟦X⟧ˣ), coeff 1 F.toPowerSeries = 1 →
        constantCoeff (ζ : R⟦X⟧) = 1 → coeff 2 (transformAnomalousDimension F ζ β γ) = coeff 2 γ) ↔
      coeff 1 γ = 0 ∧ betaCoeff β 0 = 0 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h₀, h₁⟩ F ζ hF hζ => ?_⟩
  · have h₀ := h (cubicSchemeChange 1 0) 1 (by simp) (by simp)
    rw [coeff_two_transformAnomalousDimension_of_coeff_one_eq_one_of_constantCoeff_eq_one (by simp)
      (by simp) hβ] at h₀
    simpa [coeff_one] using h₀
  · have hX : IsUnit (1 + X : R⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simp)
    have h₁ := h (cubicSchemeChange 0 0) hX.unit (by simp) (by simp)
    rw [coeff_two_transformAnomalousDimension_of_coeff_one_eq_one_of_constantCoeff_eq_one (by simp)
      (by simp) hβ] at h₁
    simpa [coeff_one, coeff_X] using h₁
  · rw [coeff_two_transformAnomalousDimension_of_coeff_one_eq_one_of_constantCoeff_eq_one hF hζ
      hβ, h₀, h₁]
    ring

/-! ### Changes of normalisation -/

/-- Under the change of normalisation `a' = u a` of the coupling, with the quantity unchanged, the
anomalous dimension becomes `γ'(a') = γ(a' / u)`. -/
theorem transformAnomalousDimension_substGroupRescale (u : Rˣ) (β γ : R⟦X⟧) :
    transformAnomalousDimension (SubstGroup.rescale u) 1 β γ = rescale (↑u⁻¹ : R) γ := by
  rw [transformAnomalousDimension_one_right, ← map_inv, SubstGroup.subst_toPowerSeries_rescale]

/-- Under the change of normalisation `a' = u a` of the coupling the coefficients of an anomalous
dimension scale as `[aⁿ] γ' = u⁻ⁿ [aⁿ] γ`; for `a = α_s/(4π)` and `a' = α_s/(2π)`, `u = 2`. -/
theorem coeff_transformAnomalousDimension_substGroupRescale (u : Rˣ) (β γ : R⟦X⟧) (n : ℕ) :
    coeff n (transformAnomalousDimension (SubstGroup.rescale u) 1 β γ) =
      ↑(u ^ n)⁻¹ * coeff n γ := by
  rw [transformAnomalousDimension_substGroupRescale, coeff_rescale]
  simp

end EpsilonEridani.QFT.PerturbationTheory.Renormalization
