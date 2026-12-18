/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.BetaFunction
import EpsilonEridani.Mathematics.RingTheory.PowerSeries.Basic
import EpsilonEridani.Mathematics.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination

/-!
# The residue formula and the pole equations of the renormalisation group

In minimal subtraction a renormalisation constant is a series of pure poles in the regulator
`eps` (with `d = 4 - 2 eps`), whose coefficients are formal power series in the coupling `a`:

  `Z(a, eps) = 1 + ∑_{k ≥ 1} Z⁽ᵏ⁾(a) / epsᵏ`.

We record it by its pole coefficients `z : ℕ → R⟦X⟧`, `z k = Z⁽ᵏ⁾`, with `z 0 = 1`; equivalently
`Z` is the power series `∑ₖ z k uᵏ` in `u = 1/eps` with coefficients in `R⟦X⟧`.

Let the coupling run as `d a / d log μ² = - eps a + β(a)`, with `β` a power series in `a`
independent of `eps`. A quantity renormalised as `[O] = Z O_bare` with `O_bare` independent of
`μ` has anomalous dimension `γ = d log Z / d log μ²`, that is `(- eps a + β) ∂ₐZ = γ Z`;
multiplied by `u` this is the identity `(u β - a) ∂ₐZ = u γ Z` of power series in `u`
(`HasAnomalousDimension`). Comparing the coefficients of `uᵏ` gives

* **the residue formula** `γ = - a dZ⁽¹⁾/da`: the anomalous dimension is determined by the simple
  pole alone (`HasAnomalousDimension.eq_neg_X_mul_derivative`);
* **the pole equations** `a dZ⁽ᵏ⁺¹⁾/da = β dZ⁽ᵏ⁾/da - γ Z⁽ᵏ⁾`, so every higher pole is determined
  by `β` and the simple pole up to its constant term in `a`; once those constant terms are fixed
  (in minimal subtraction they vanish), the higher poles are unique
  (`hasAnomalousDimension_iff`, `HasAnomalousDimension.eq_of_apply_one_eq`).

The coupling itself is renormalised by `a₀ = μ^{2 eps} a Z_a(a, eps)`, and the bare coupling `a₀`
is independent of `μ` exactly when `eps a Z_a + (- eps a + β) ∂ₐ(a Z_a) = 0`
(`IsBareCouplingScaleIndependent`). Its coefficients give

* **the residue formula for the beta function** `β = a² dZ_a⁽¹⁾/da`
  (`IsBareCouplingScaleIndependent.eq_X_sq_mul_derivative`), so that `βₙ = -(n + 1) [aⁿ⁺¹] Z_a⁽¹⁾`
  (`IsBareCouplingScaleIndependent.betaCoeff_eq`);
* **the pole equations** `a² dZ_a⁽ᵏ⁺¹⁾/da = β d(a Z_a⁽ᵏ⁾)/da`
  (`isBareCouplingScaleIndependent_iff`).

The two systems are one: `Z_a` renormalises multiplicatively with anomalous dimension `-β/a`
(`isBareCouplingScaleIndependent_iff_hasAnomalousDimension`), and the consequences for the coupling
are drawn from the general case. Over a ring without additive torsion, when the beta function has
order at least two in the coupling and the higher poles have no constant term, `Z⁽ᵏ⁾` has order
at least `k` in the coupling (`HasAnomalousDimension.X_pow_dvd`); the leading coefficients
`[aᵏ] Z⁽ᵏ⁾` obey a first-order recursion fixed by the one-loop coefficients
(`HasAnomalousDimension.coeff_succ_apply_succ`), and
for the coupling `[aᵏ] Z_a⁽ᵏ⁾ = (-β₀)ᵏ` (`IsBareCouplingScaleIndependent.coeff_apply_self`): the
leading poles resum to `Z_a = 1 / (1 + β₀ a / eps)`, which with `β = -β₀ a²` is an exact solution
(`isBareCouplingScaleIndependent_geometric`).

The coupling is normalised as `a = α_s / (4π)`, and the beta function as
`β(a) = d a / d log μ² = - β₀ a² - β₁ a³ - ⋯`, with
`βₙ = EpsilonEridani.QFT.Factorization.Evolution.betaCoeff β n`.

## Main definitions

* `HasAnomalousDimension β γ z`: the constant with pole coefficients `z` renormalises a quantity of
  anomalous dimension `γ` when the coupling has beta function `β`.
* `IsBareCouplingScaleIndependent β z`: the bare coupling `μ^{2 eps} a Z_a` is independent of `μ`.

## Main statements

* `hasAnomalousDimension_iff`, `isBareCouplingScaleIndependent_iff`: the pole equations.
* `HasAnomalousDimension.eq_neg_X_mul_derivative`,
  `IsBareCouplingScaleIndependent.eq_X_sq_mul_derivative`: the residue formulas.
* `HasAnomalousDimension.eq_of_apply_one_eq`, `IsBareCouplingScaleIndependent.eq_of_apply_one_eq`:
  the higher poles are determined by the simple pole and their constant terms
  (`HasAnomalousDimension.unique` with the anomalous dimension in place of the simple pole).
* `HasAnomalousDimension.X_pow_dvd`, `IsBareCouplingScaleIndependent.coeff_apply_self`: the order
  of the poles in the coupling and the leading poles.

## References

* G. 't Hooft, "Dimensional regularization and the renormalization group", *Nucl. Phys. B* **61**
  (1973) 455. The residue formula and the pole equations.
* J. C. Collins, *Renormalization*, Cambridge University Press (1984), chapter 7.
-/

public section

open PowerSeries
open EpsilonEridani.QFT.Factorization.Evolution (betaCoeff betaCoeff_def)

namespace EpsilonEridani.QFT.PerturbationTheory.Renormalization

variable {R : Type*} [CommRing R]

/-! ### Multiplicative renormalisation constants -/

/-- The renormalisation constant `Z = ∑ₖ z k / epsᵏ` renormalises a quantity of anomalous
dimension `γ`, `[O] = Z O_bare` with `d log Z / d log μ² = γ`, when the coupling runs with
`d a / d log μ² = - eps a + β(a)`. This is the identity `(- eps a + β) ∂ₐZ = γ Z`, multiplied by
`u = 1/eps` and written as an identity of power series in `u` with coefficients in `R⟦X⟧`:
`(u β - a) ∂ₐZ = u γ Z`. -/
def HasAnomalousDimension (β γ : R⟦X⟧) (z : ℕ → R⟦X⟧) : Prop :=
  (X * C β - C X) * mk (fun k => d⁄dX (z k)) = X * C γ * mk z

variable {β γ : R⟦X⟧} {z : ℕ → R⟦X⟧}

/-- The coefficient of `uᵏ⁺¹` in `(u β - a) F`, for `F = ∑ₖ f k uᵏ`: the step shared by both
systems of pole equations. -/
private theorem coeff_succ_X_mul_C_sub_C_X_mul_mk (β : R⟦X⟧) (f : ℕ → R⟦X⟧) (k : ℕ) :
    coeff (k + 1) ((X * C β - C X) * mk f) = β * f k - X * f (k + 1) := by
  simp only [sub_mul, map_sub, mul_assoc, coeff_succ_X_mul, coeff_C_mul, coeff_mk]

/-- The coefficient of `u⁰` in `(u β - a) F`, for `F = ∑ₖ f k uᵏ`. -/
private theorem coeff_zero_X_mul_C_sub_C_X_mul_mk (β : R⟦X⟧) (f : ℕ → R⟦X⟧) :
    coeff 0 ((X * C β - C X) * mk f) = -(X * f 0) := by
  simp only [sub_mul, map_sub, mul_assoc, coeff_zero_X_mul, coeff_C_mul, coeff_mk, zero_sub]

/-- The defining identity `(u β - a) ∂ₐZ = u γ Z` of `HasAnomalousDimension`, with no normalisation
of the leading term `z 0`. -/
theorem hasAnomalousDimension_def :
    HasAnomalousDimension β γ z ↔ (X * C β - C X) * mk (fun k => d⁄dX (z k)) = X * C γ * mk z :=
  Iff.rfl

/-- **The pole equations** for a multiplicative renormalisation constant:
`a dZ⁽ᵏ⁺¹⁾/da = β dZ⁽ᵏ⁾/da - γ Z⁽ᵏ⁾` for every `k`. -/
theorem hasAnomalousDimension_iff (hz : z 0 = 1) :
    HasAnomalousDimension β γ z ↔
      ∀ k, X * d⁄dX (z (k + 1)) = β * d⁄dX (z k) - γ * z k := by
  rw [hasAnomalousDimension_def, PowerSeries.ext_iff]
  refine ⟨fun h k => ?_, fun h k => ?_⟩
  · have hk := h (k + 1)
    simp only [coeff_succ_X_mul_C_sub_C_X_mul_mk, mul_assoc, coeff_succ_X_mul, coeff_C_mul,
      coeff_mk] at hk
    linear_combination -hk
  · cases k with
    | zero => simp [coeff_zero_X_mul_C_sub_C_X_mul_mk, hz]
    | succ k =>
      simp only [coeff_succ_X_mul_C_sub_C_X_mul_mk, mul_assoc, coeff_succ_X_mul, coeff_C_mul,
        coeff_mk]
      linear_combination -h k

namespace HasAnomalousDimension

/-- **The residue formula** for an anomalous dimension: `γ = - a dZ⁽¹⁾/da`. -/
theorem eq_neg_X_mul_derivative (h : HasAnomalousDimension β γ z) (hz : z 0 = 1) :
    γ = -(X * d⁄dX (z 1)) := by
  have h0 := (hasAnomalousDimension_iff hz).mp h 0
  simp only [hz, derivative_one, mul_zero, mul_one, zero_sub] at h0
  rw [h0, neg_neg]

/-- The residue formula coefficient by coefficient: `[aⁿ] γ = - n [aⁿ] Z⁽¹⁾`. -/
theorem coeff_eq (h : HasAnomalousDimension β γ z) (hz : z 0 = 1) (n : ℕ) :
    coeff n γ = -(coeff n (z 1) * n) := by
  rw [h.eq_neg_X_mul_derivative hz, map_neg, coeff_X_mul_derivative]

/-- The pole equations with the anomalous dimension eliminated by the residue formula:
`a dZ⁽ᵏ⁺¹⁾/da = β dZ⁽ᵏ⁾/da + a dZ⁽¹⁾/da Z⁽ᵏ⁾`. -/
theorem X_mul_derivative_apply_succ (h : HasAnomalousDimension β γ z) (hz : z 0 = 1) (k : ℕ) :
    X * d⁄dX (z (k + 1)) = β * d⁄dX (z k) + X * d⁄dX (z 1) * z k := by
  rw [(hasAnomalousDimension_iff hz).mp h k, h.eq_neg_X_mul_derivative hz]
  ring

/-- The higher poles are determined by the beta function and the anomalous dimension: two
renormalisation constants with the same anomalous dimension, the same unit leading term and
higher poles with the same constant terms coincide. By the residue formula the anomalous
dimension is in turn determined by the simple pole; for the coupling see
`IsBareCouplingScaleIndependent.eq_of_apply_one_eq`. -/
theorem unique [HasUniqueDiv R] {z' : ℕ → R⟦X⟧} (h : HasAnomalousDimension β γ z)
    (h' : HasAnomalousDimension β γ z') (hz : z 0 = 1) (hz' : z' 0 = 1)
    (hc : ∀ k, constantCoeff (z (k + 1)) = constantCoeff (z' (k + 1))) : z = z' := by
  funext k
  induction k with
  | zero => rw [hz, hz']
  | succ k ih =>
    refine derivative.ext (X_mul_cancel ?_) (hc k)
    rw [(hasAnomalousDimension_iff hz).mp h k, (hasAnomalousDimension_iff hz').mp h' k, ih]

/-- **The higher poles are determined by the simple pole.** Two renormalisation constants for the
same beta function with the same simple pole, the same unit leading term and higher poles with the
same constant terms coincide: by the residue formula their anomalous dimensions agree, and then
`HasAnomalousDimension.unique` applies. -/
theorem eq_of_apply_one_eq [HasUniqueDiv R] {γ' : R⟦X⟧} {z' : ℕ → R⟦X⟧}
    (h : HasAnomalousDimension β γ z) (h' : HasAnomalousDimension β γ' z') (hz : z 0 = 1)
    (hz' : z' 0 = 1) (hc : ∀ k, constantCoeff (z (k + 1)) = constantCoeff (z' (k + 1)))
    (h1 : z 1 = z' 1) : z = z' := by
  have hγ : γ = γ' := by
    rw [h.eq_neg_X_mul_derivative hz, h'.eq_neg_X_mul_derivative hz', h1]
  rw [← hγ] at h'
  exact h.unique h' hz hz' hc

/-- **The order of the poles.** Over a ring without additive torsion, if the beta function has
order at least two and the higher poles have no constant term, then the pole of order `k` has
order at least `k` in the coupling: `Z⁽ᵏ⁾ = O(aᵏ)`. -/
theorem X_pow_dvd [HasUniqueDiv R] (h : HasAnomalousDimension β γ z) (hz : z 0 = 1)
    (hβ : X ^ 2 ∣ β) (hc : ∀ k, constantCoeff (z (k + 1)) = 0) (k : ℕ) : X ^ k ∣ z k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← X_pow_dvd_X_mul_derivative_iff (hc k), h.X_mul_derivative_apply_succ hz k]
    obtain ⟨b, rfl⟩ := hβ
    have hX : X ^ (k + 1) ∣ X * b * (X * d⁄dX (z k)) := by
      rw [pow_succ']
      exact mul_dvd_mul (dvd_mul_right X b) (X_pow_dvd_X_mul_derivative ih)
    have hX' : X ^ (k + 1) ∣ X * (d⁄dX (z 1) * z k) := by
      rw [pow_succ']
      exact mul_dvd_mul_left X (dvd_mul_of_dvd_right ih _)
    convert dvd_add hX hX' using 1
    ring

/-- **The leading poles.** Under the hypotheses of `HasAnomalousDimension.X_pow_dvd`, the
leading coefficients `cₖ = [aᵏ] Z⁽ᵏ⁾` obey `(k + 1) cₖ₊₁ = (c₁ - k β₀) cₖ`: they are fixed by the
leading coefficient `c₁` of the simple pole, which is minus the one-loop coefficient `[a] γ` of the
anomalous dimension (`HasAnomalousDimension.coeff_eq`), and the one-loop coefficient `β₀` of the
beta function. -/
theorem coeff_succ_apply_succ [HasUniqueDiv R] (h : HasAnomalousDimension β γ z) (hz : z 0 = 1)
    (hβ : X ^ 2 ∣ β) (hc : ∀ k, constantCoeff (z (k + 1)) = 0) (k : ℕ) :
    coeff (k + 1) (z (k + 1)) * (k + 1) =
      (coeff 1 (z 1) - k * betaCoeff β 0) * coeff k (z k) := by
  have hk := congrArg (coeff (k + 1)) (h.X_mul_derivative_apply_succ hz k)
  have hzk := h.X_pow_dvd hz hβ hc k
  -- The coefficient of `aᵏ⁺¹` in `β dZ⁽ᵏ⁾/da` is that of `aᵏ⁺²` in `β (a dZ⁽ᵏ⁾/da)`, and only
  -- `[a²] β` contributes to it, since `X ^ 2 ∣ β` and `X ^ k ∣ a dZ⁽ᵏ⁾/da`.
  have hβk : coeff (k + 1) (β * d⁄dX (z k)) = coeff 2 β * (coeff k (z k) * k) := by
    -- `coeff_mul_of_X_pow_dvd` reads off the coefficient of index `n + k`, here with `n = 2`.
    have hidx : k + 1 + 1 = 2 + k := by omega
    rw [← coeff_succ_X_mul (k + 1), mul_left_comm X β, hidx,
      coeff_mul_of_X_pow_dvd (X_pow_dvd_X_mul_derivative hzk)]
    simp [Finset.Nat.sum_antidiagonal_succ, coeff_X_mul_derivative,
      X_pow_dvd_iff.mp hβ 0 (by omega), X_pow_dvd_iff.mp hβ 1 (by omega)]
  have h1k : coeff (k + 1) (X * d⁄dX (z 1) * z k) = coeff 1 (z 1) * coeff k (z k) := by
    have h0 := coeff_mul_of_X_pow_dvd hzk (d⁄dX (z 1)) 0
    rw [zero_add] at h0
    rw [mul_assoc, coeff_succ_X_mul, h0]
    simp [coeff_derivative]
  rw [coeff_X_mul_derivative, map_add, hβk, h1k, Nat.cast_succ] at hk
  rw [hk, betaCoeff_def]
  ring

end HasAnomalousDimension

/-! ### The coupling -/

/-- The bare coupling `a₀ = μ^{2 eps} a Z_a(a, eps)`, with `Z_a = ∑ₖ z k / epsᵏ`, is independent
of `μ` when the coupling runs with `d a / d log μ² = - eps a + β(a)`. Since
`d a₀ / d log μ² = μ^{2 eps} (eps a Z_a + (- eps a + β) ∂ₐ(a Z_a))`, this is the identity
`eps a Z_a + (- eps a + β) ∂ₐ(a Z_a) = 0`, multiplied by `u = 1/eps` and written as an identity of
power series in `u` with coefficients in `R⟦X⟧`: `a Z_a + (u β - a) ∂ₐ(a Z_a) = 0`. -/
def IsBareCouplingScaleIndependent (β : R⟦X⟧) (z : ℕ → R⟦X⟧) : Prop :=
  C X * mk z + (X * C β - C X) * mk (fun k => d⁄dX (X * z k)) = 0

/-- The defining identity `a Z_a + (u β - a) ∂ₐ(a Z_a) = 0` of `IsBareCouplingScaleIndependent`,
with no normalisation of the leading term `z 0`. -/
theorem isBareCouplingScaleIndependent_def :
    IsBareCouplingScaleIndependent β z ↔
      C X * mk z + (X * C β - C X) * mk (fun k => d⁄dX (X * z k)) = 0 :=
  Iff.rfl

/-- **The pole equations** for the coupling: `a² dZ_a⁽ᵏ⁺¹⁾/da = β d(a Z_a⁽ᵏ⁾)/da` for every
`k`. -/
theorem isBareCouplingScaleIndependent_iff (hz : z 0 = 1) :
    IsBareCouplingScaleIndependent β z ↔
      ∀ k, X ^ 2 * d⁄dX (z (k + 1)) = β * d⁄dX (X * z k) := by
  rw [isBareCouplingScaleIndependent_def, PowerSeries.ext_iff]
  refine ⟨fun h k => ?_, fun h k => ?_⟩
  · have hk := h (k + 1)
    simp only [map_add, coeff_C_mul, coeff_mk, coeff_succ_X_mul_C_sub_C_X_mul_mk, map_zero,
      Derivation.leibniz, derivative_X, smul_eq_mul, mul_one] at hk ⊢
    linear_combination -hk
  · cases k with
    | zero => simp [hz]
    | succ k =>
      simp only [map_add, coeff_C_mul, coeff_mk, coeff_succ_X_mul_C_sub_C_X_mul_mk, map_zero,
        Derivation.leibniz, derivative_X, smul_eq_mul, mul_one] at h ⊢
      linear_combination -h k

namespace IsBareCouplingScaleIndependent

/-- **The residue formula** for the beta function: `β = a² dZ_a⁽¹⁾/da`. -/
theorem eq_X_sq_mul_derivative (h : IsBareCouplingScaleIndependent β z) (hz : z 0 = 1) :
    β = X ^ 2 * d⁄dX (z 1) := by
  simpa [hz] using ((isBareCouplingScaleIndependent_iff hz).mp h 0).symm

/-- The residue formula coefficient by coefficient: `βₙ = -(n + 1) [aⁿ⁺¹] Z_a⁽¹⁾`. In
particular `β₀ = -[a] Z_a⁽¹⁾` and `β₁ = -2 [a²] Z_a⁽¹⁾`. -/
theorem betaCoeff_eq (h : IsBareCouplingScaleIndependent β z) (hz : z 0 = 1) (n : ℕ) :
    betaCoeff β n = -(coeff (n + 1) (z 1) * (n + 1)) := by
  rw [betaCoeff_def, h.eq_X_sq_mul_derivative hz, coeff_X_pow_mul, coeff_derivative]

end IsBareCouplingScaleIndependent

/-- The coupling constant renormalises multiplicatively: the bare coupling is independent of `μ`
exactly when the residue formula `β = a² dZ_a⁽¹⁾/da` holds and `Z_a` has anomalous dimension
`-β/a = - a dZ_a⁽¹⁾/da`. -/
theorem isBareCouplingScaleIndependent_iff_hasAnomalousDimension (hz : z 0 = 1) :
    IsBareCouplingScaleIndependent β z ↔
      β = X ^ 2 * d⁄dX (z 1) ∧ HasAnomalousDimension β (-(X * d⁄dX (z 1))) z := by
  refine ⟨fun h => ⟨h.eq_X_sq_mul_derivative hz, ?_⟩, fun ⟨hβ, h⟩ => ?_⟩
  · have hk := (isBareCouplingScaleIndependent_iff hz).mp h
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one] at hk
    refine (hasAnomalousDimension_iff hz).mpr fun k => X_mul_cancel ?_
    linear_combination hk k + z k * h.eq_X_sq_mul_derivative hz
  · have hk := (hasAnomalousDimension_iff hz).mp h
    refine (isBareCouplingScaleIndependent_iff hz).mpr fun k => ?_
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one]
    linear_combination X * hk k - z k * hβ

namespace IsBareCouplingScaleIndependent

/-- `Z_a` has anomalous dimension `- a dZ_a⁽¹⁾/da = -β/a`. -/
theorem hasAnomalousDimension (h : IsBareCouplingScaleIndependent β z) (hz : z 0 = 1) :
    HasAnomalousDimension β (-(X * d⁄dX (z 1))) z :=
  ((isBareCouplingScaleIndependent_iff_hasAnomalousDimension hz).mp h).2

/-- The beta function has order at least two in the coupling. -/
theorem X_sq_dvd (h : IsBareCouplingScaleIndependent β z) (hz : z 0 = 1) : X ^ 2 ∣ β :=
  ⟨_, h.eq_X_sq_mul_derivative hz⟩

/-- The coupling renormalisation constant is determined by its simple pole: two solutions of the
pole equations with the same simple pole, the same unit leading term and higher poles with the
same constant terms coincide, and so do their beta functions (`eq_X_sq_mul_derivative`). -/
theorem eq_of_apply_one_eq [HasUniqueDiv R] {β' : R⟦X⟧} {z' : ℕ → R⟦X⟧}
    (h : IsBareCouplingScaleIndependent β z) (h' : IsBareCouplingScaleIndependent β' z')
    (hz : z 0 = 1) (hz' : z' 0 = 1)
    (hc : ∀ k, constantCoeff (z (k + 1)) = constantCoeff (z' (k + 1))) (h1 : z 1 = z' 1) :
    z = z' := by
  have hβ : β = β' := by rw [h.eq_X_sq_mul_derivative hz, h'.eq_X_sq_mul_derivative hz', h1]
  have h'' := h'.hasAnomalousDimension hz'
  rw [← hβ] at h''
  exact (h.hasAnomalousDimension hz).eq_of_apply_one_eq h'' hz hz' hc h1

/-- The pole of order `k` of the coupling renormalisation constant has order at least `k` in the
coupling, when the higher poles have no constant term. -/
theorem X_pow_dvd [HasUniqueDiv R] (h : IsBareCouplingScaleIndependent β z) (hz : z 0 = 1)
    (hc : ∀ k, constantCoeff (z (k + 1)) = 0) (k : ℕ) : X ^ k ∣ z k :=
  (h.hasAnomalousDimension hz).X_pow_dvd hz (h.X_sq_dvd hz) hc k

/-- **The leading poles** of the coupling renormalisation constant are fixed by the one-loop
beta coefficient: `[aᵏ] Z_a⁽ᵏ⁾ = (-β₀)ᵏ`, when the higher poles have no constant term. -/
theorem coeff_apply_self [HasUniqueDiv R] (h : IsBareCouplingScaleIndependent β z)
    (hz : z 0 = 1) (hc : ∀ k, constantCoeff (z (k + 1)) = 0) (k : ℕ) :
    coeff k (z k) = (-betaCoeff β 0) ^ k := by
  have hc₁ : coeff 1 (z 1) = -betaCoeff β 0 := by simp [h.betaCoeff_eq hz]
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    have hk := (h.hasAnomalousDimension hz).coeff_succ_apply_succ hz (h.X_sq_dvd hz) hc k
    rw [hc₁, ih] at hk
    rw [pow_succ]
    refine nsmul_right_injective k.succ_ne_zero ?_
    simp only [nsmul_eq_mul, Nat.cast_succ]
    linear_combination hk

end IsBareCouplingScaleIndependent

/-- **Pure one-loop running.** For `β = c a²`, the coupling renormalisation constant
`Z_a = ∑ₖ (c a / eps)ᵏ = 1 / (1 - c a / eps)` makes the bare coupling independent of `μ`. With
`c = -β₀` this is the resummation of the leading poles of
`IsBareCouplingScaleIndependent.coeff_apply_self`. -/
theorem isBareCouplingScaleIndependent_geometric (c : R) :
    IsBareCouplingScaleIndependent (C c * X ^ 2) fun k => (C c * X) ^ k := by
  rw [isBareCouplingScaleIndependent_iff (pow_zero _)]
  intro k
  simp only [pow_succ', mul_assoc, Derivation.leibniz, derivative_C, smul_eq_mul]
  ring

end EpsilonEridani.QFT.PerturbationTheory.Renormalization
