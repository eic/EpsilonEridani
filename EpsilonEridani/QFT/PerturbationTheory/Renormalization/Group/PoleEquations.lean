/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
import EpsilonEridani.Mathematics.RingTheory.PowerSeries.Basic
import EpsilonEridani.Mathematics.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.PowerSeries.Derivative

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
  by `β` and the simple pole up to its constant term in `a`; over a ring without additive torsion,
  once those constant terms are fixed (in minimal subtraction they vanish), the higher poles are
  unique (`hasAnomalousDimension_iff`, `HasAnomalousDimension.eq_of_apply_one_eq`).

The predicates are linear in `z` and do not impose `z 0 = 1`: the coefficient of `u⁰` only
requires the leading term `z 0` to have zero derivative in `a` (over a ring without additive
torsion this says that it is constant), and the residue formulas are stated under the
normalisation `z 0 = 1`. They are the cleared formal identities, and deliberately extend to the
degenerate case `z = 0`, where `Z = 0`, the logarithmic equation `d log Z / d log μ² = γ` is not
defined and the bare coupling vanishes; the theorems that need a normalised leading term take it
as a hypothesis.

The coupling itself is renormalised by `a₀ = μ^{2 eps} a Z_a(a, eps)`, and the bare coupling `a₀`
is independent of `μ` exactly when `eps a Z_a + (- eps a + β) ∂ₐ(a Z_a) = 0`
(`IsBareCouplingScaleIndependent`). Its coefficients give

* **the residue formula for the beta function** `β = a² dZ_a⁽¹⁾/da`
  (`IsBareCouplingScaleIndependent.eq_X_sq_mul_derivative`), so that `[aⁿ⁺¹] β = n [aⁿ] Z_a⁽¹⁾`
  and `βₙ = -(n + 1) [aⁿ⁺¹] Z_a⁽¹⁾` (`IsBareCouplingScaleIndependent.coeff_succ_eq`);
* **the pole equations** `a² dZ_a⁽ᵏ⁺¹⁾/da = β d(a Z_a⁽ᵏ⁾)/da`
  (`isBareCouplingScaleIndependent_iff`).

The two systems are one: `Z_a` renormalises multiplicatively with anomalous dimension `-β/a`
(`isBareCouplingScaleIndependent_iff_eq_X_sq_mul_derivative_and_hasAnomalousDimension`),
and the consequences for the coupling are drawn from the general case. Over a ring without
additive torsion, when the beta function has order at least two in the coupling and the higher
poles have no constant term, `Z⁽ᵏ⁾` has order at least `k` in the coupling
(`HasAnomalousDimension.X_pow_dvd`); the leading coefficients `[aᵏ] Z⁽ᵏ⁾` obey a first-order
recursion fixed by the one-loop coefficients (`HasAnomalousDimension.coeff_succ_apply_succ`), and
for the coupling `[aᵏ] Z_a⁽ᵏ⁾ = (-β₀)ᵏ = ([a²] β)ᵏ`
(`IsBareCouplingScaleIndependent.coeff_apply_self`): the
leading poles resum to `Z_a = 1 / (1 + β₀ a / eps)`, which with `β = -β₀ a²` is an exact solution
(`isBareCouplingScaleIndependent_geometric`).

The coupling is normalised as `a = α_s / (4π)`, and the beta function as
`β(a) = d a / d log μ² = - β₀ a² - β₁ a³ - ⋯`, so `βₙ = -[aⁿ⁺²] β`, the convention of
`EpsilonEridani.QFT.Factorization.Evolution.betaCoeff`. The statements are written with `coeff`
directly, so this module does not depend on the factorization evolution theory.

## Main definitions

* `HasAnomalousDimension β γ z`: the constant with pole coefficients `z` renormalises a quantity of
  anomalous dimension `γ` when the coupling has beta function `β`.
* `IsBareCouplingScaleIndependent β z`: the bare coupling `μ^{2 eps} a Z_a` is independent of `μ`.

## Main statements

* `hasAnomalousDimension_iff`, `isBareCouplingScaleIndependent_iff`: the pole equations, with the
  zero derivative of the leading term; `hasAnomalousDimension_iff_of_apply_zero_eq_one`,
  `isBareCouplingScaleIndependent_iff_of_apply_zero_eq_one` for a unit leading term.
* `HasAnomalousDimension.eq_neg_X_mul_derivative`,
  `IsBareCouplingScaleIndependent.eq_X_sq_mul_derivative`: the residue formulas.
* `HasAnomalousDimension.eq_of_apply_one_eq`, `IsBareCouplingScaleIndependent.eq_of_apply_one_eq`:
  over a ring without additive torsion, the higher poles are determined by the simple pole and
  their constant terms (`HasAnomalousDimension.unique` with the anomalous dimension in place of
  the simple pole).
* `HasAnomalousDimension.X_pow_dvd`, `IsBareCouplingScaleIndependent.coeff_apply_self`: the order
  of the poles in the coupling and the leading poles.

## References

* G. 't Hooft, "Dimensional regularization and the renormalization group", *Nucl. Phys. B* **61**
  (1973) 455. The residue formula and the pole equations.
* J. C. Collins, *Renormalization*, Cambridge University Press (1984), chapter 7.
-/

public section

open PowerSeries

namespace EpsilonEridani.QFT.PerturbationTheory.Renormalization

variable {R : Type*} [CommRing R]

/-! ### Multiplicative renormalisation constants -/

/-- The renormalisation constant `Z = ∑ₖ z k / epsᵏ` renormalises a quantity of anomalous
dimension `γ`, `[O] = Z O_bare` with `d log Z / d log μ² = γ`, when the coupling runs with
`d a / d log μ² = - eps a + β(a)`. This is the identity `(- eps a + β) ∂ₐZ = γ Z`, multiplied by
`u = 1/eps` and written as an identity of power series in `u` with coefficients in `R⟦X⟧`:
`(u β - a) ∂ₐZ = u γ Z`. The identity is linear in `z` and does not fix the leading term `z 0`
(it holds for `z = 0`); the theorems that need the normalisation `z 0 = 1` assume it. -/
def HasAnomalousDimension (β γ : R⟦X⟧) (z : ℕ → R⟦X⟧) : Prop :=
  (X * C β - C X) * mk (fun k => d⁄dX (z k)) = X * C γ * mk z

variable {β γ : R⟦X⟧} {z : ℕ → R⟦X⟧}

/-- The defining identity `(u β - a) ∂ₐZ = u γ Z` of `HasAnomalousDimension`, with no normalisation
of the leading term `z 0`. -/
theorem hasAnomalousDimension_def :
    HasAnomalousDimension β γ z ↔ (X * C β - C X) * mk (fun k => d⁄dX (z k)) = X * C γ * mk z :=
  Iff.rfl

/-- **The pole equations** for a multiplicative renormalisation constant: the leading term `z 0`
has zero derivative in the coupling (so it is constant over a ring without additive torsion), and
`a dZ⁽ᵏ⁺¹⁾/da = β dZ⁽ᵏ⁾/da - γ Z⁽ᵏ⁾` for every `k`. These are the coefficients of `u⁰` and of
`uᵏ⁺¹` in the defining identity. -/
theorem hasAnomalousDimension_iff :
    HasAnomalousDimension β γ z ↔
      d⁄dX (z 0) = 0 ∧ ∀ k, X * d⁄dX (z (k + 1)) = β * d⁄dX (z k) - γ * z k := by
  rw [hasAnomalousDimension_def, PowerSeries.ext_iff]
  have h0 : coeff 0 ((X * C β - C X) * mk fun k => d⁄dX (z k)) = coeff 0 (X * C γ * mk z) ↔
      d⁄dX (z 0) = 0 := by
    simp only [sub_mul, map_sub, mul_assoc, coeff_zero_X_mul, coeff_C_mul, coeff_mk, zero_sub,
      neg_eq_zero]
    exact ⟨fun h => X_mul_cancel (h.trans (mul_zero X).symm), fun h => by rw [h, mul_zero]⟩
  have hs (k : ℕ) :
      coeff (k + 1) ((X * C β - C X) * mk fun k => d⁄dX (z k)) =
          coeff (k + 1) (X * C γ * mk z) ↔
        X * d⁄dX (z (k + 1)) = β * d⁄dX (z k) - γ * z k := by
    simp only [sub_mul, map_sub, mul_assoc, coeff_succ_X_mul, coeff_C_mul, coeff_mk]
    constructor <;> intro h <;> linear_combination -h
  constructor
  · intro h
    exact ⟨h0.mp (h 0), fun k => (hs k).mp (h (k + 1))⟩
  · rintro ⟨h₀, h⟩ (_ | k)
    · exact h0.mpr h₀
    · exact (hs k).mpr (h k)

/-- The pole equations `a dZ⁽ᵏ⁺¹⁾/da = β dZ⁽ᵏ⁾/da - γ Z⁽ᵏ⁾` for a renormalisation constant with
unit leading term `z 0 = 1`. -/
theorem hasAnomalousDimension_iff_of_apply_zero_eq_one (hz : z 0 = 1) :
    HasAnomalousDimension β γ z ↔
      ∀ k, X * d⁄dX (z (k + 1)) = β * d⁄dX (z k) - γ * z k := by
  simp [hasAnomalousDimension_iff, hz]

namespace HasAnomalousDimension

/-- **The residue formula** for an anomalous dimension: `γ = - a dZ⁽¹⁾/da`, for a renormalisation
constant with unit leading term `z 0 = 1`. -/
theorem eq_neg_X_mul_derivative (h : HasAnomalousDimension β γ z) (hz : z 0 = 1) :
    γ = -(X * d⁄dX (z 1)) := by
  have h0 := (hasAnomalousDimension_iff_of_apply_zero_eq_one hz).mp h 0
  simp only [hz, derivative_one, mul_zero, mul_one, zero_sub] at h0
  rw [h0, neg_neg]

/-- The residue formula coefficient by coefficient: `[aⁿ] γ = - n [aⁿ] Z⁽¹⁾`, for a renormalisation
constant with unit leading term `z 0 = 1`. -/
theorem coeff_eq (h : HasAnomalousDimension β γ z) (hz : z 0 = 1) (n : ℕ) :
    coeff n γ = -(coeff n (z 1) * n) := by
  rw [h.eq_neg_X_mul_derivative hz, map_neg, neg_inj]
  simpa [mul_comm] using coeff_X_pow_mul_iterate_derivative (z 1) 1 n

/-- The pole equations with the anomalous dimension eliminated by the residue formula:
`a dZ⁽ᵏ⁺¹⁾/da = β dZ⁽ᵏ⁾/da + a dZ⁽¹⁾/da Z⁽ᵏ⁾`, for a renormalisation constant with unit leading
term `z 0 = 1`. -/
theorem X_mul_derivative_apply_succ (h : HasAnomalousDimension β γ z) (hz : z 0 = 1) (k : ℕ) :
    X * d⁄dX (z (k + 1)) = β * d⁄dX (z k) + X * d⁄dX (z 1) * z k := by
  rw [(hasAnomalousDimension_iff_of_apply_zero_eq_one hz).mp h k, h.eq_neg_X_mul_derivative hz]
  ring

/-- The higher poles are determined by the beta function and the anomalous dimension: over a ring
without additive torsion, two renormalisation constants with the same anomalous dimension, the same
leading term and higher poles with the same constant terms coincide. By the residue formula the
anomalous dimension is in turn determined by the simple pole; for the coupling see
`IsBareCouplingScaleIndependent.eq_of_apply_one_eq`. -/
theorem unique [HasUniqueDiv R] {z' : ℕ → R⟦X⟧} (h : HasAnomalousDimension β γ z)
    (h' : HasAnomalousDimension β γ z') (h0 : z 0 = z' 0)
    (hc : ∀ k, constantCoeff (z (k + 1)) = constantCoeff (z' (k + 1))) : z = z' := by
  funext k
  induction k with
  | zero => exact h0
  | succ k ih =>
    refine derivative.ext (X_mul_cancel ?_) (hc k)
    rw [(hasAnomalousDimension_iff.mp h).2 k, (hasAnomalousDimension_iff.mp h').2 k, ih]

/-- **The higher poles are determined by the simple pole.** Over a ring without additive torsion,
two renormalisation constants for the same beta function with unit leading terms, the same simple
pole and poles of order at least two with the same constant terms coincide: by the residue formula
their anomalous dimensions agree, and then `HasAnomalousDimension.unique` applies. -/
theorem eq_of_apply_one_eq [HasUniqueDiv R] {γ' : R⟦X⟧} {z' : ℕ → R⟦X⟧}
    (h : HasAnomalousDimension β γ z) (h' : HasAnomalousDimension β γ' z') (hz : z 0 = 1)
    (hz' : z' 0 = 1) (hc : ∀ k, constantCoeff (z (k + 2)) = constantCoeff (z' (k + 2)))
    (h1 : z 1 = z' 1) : z = z' := by
  have hγ : γ = γ' := by
    rw [h.eq_neg_X_mul_derivative hz, h'.eq_neg_X_mul_derivative hz', h1]
  rw [← hγ] at h'
  refine h.unique h' (hz.trans hz'.symm) fun k => ?_
  cases k with
  | zero => rw [h1]
  | succ k => exact hc k

/-- **The order of the poles.** Over a ring without additive torsion, if the beta function has
order at least two and the higher poles have no constant term, then the pole of order `k` of a
renormalisation constant with unit leading term `z 0 = 1` has order at least `k` in the coupling:
`Z⁽ᵏ⁾ = O(aᵏ)`. -/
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
leading coefficients `cₖ = [aᵏ] Z⁽ᵏ⁾` obey `(k + 1) cₖ₊₁ = (c₁ + k [a²] β) cₖ`, that is
`(k + 1) cₖ₊₁ = (c₁ - k β₀) cₖ`: they are fixed by the leading coefficient `c₁` of the simple pole,
which is minus the one-loop coefficient `[a] γ` of the anomalous dimension
(`HasAnomalousDimension.coeff_eq`), and the one-loop coefficient `β₀ = -[a²] β` of the beta
function. -/
theorem coeff_succ_apply_succ [HasUniqueDiv R] (h : HasAnomalousDimension β γ z) (hz : z 0 = 1)
    (hβ : X ^ 2 ∣ β) (hc : ∀ k, constantCoeff (z (k + 1)) = 0) (k : ℕ) :
    coeff (k + 1) (z (k + 1)) * (k + 1) = (coeff 1 (z 1) + k * coeff 2 β) * coeff k (z k) := by
  -- The Euler operator `a d/da` multiplies `[aⁿ]` by `n` (TauCeti's formula with `i = 1`).
  have hE (f : R⟦X⟧) (n : ℕ) : coeff n (X * d⁄dX f) = n * coeff n f := by
    simpa using coeff_X_pow_mul_iterate_derivative f 1 n
  have hk := congrArg (coeff (k + 1)) (h.X_mul_derivative_apply_succ hz k)
  have hzk := h.X_pow_dvd hz hβ hc k
  -- The coefficient of `aᵏ⁺¹` in `β dZ⁽ᵏ⁾/da` is that of `aᵏ⁺²` in `β (a dZ⁽ᵏ⁾/da)`, and only
  -- `[a²] β` contributes to it, since `X ^ 2 ∣ β` and `X ^ k ∣ a dZ⁽ᵏ⁾/da`.
  have hβk : coeff (k + 1) (β * d⁄dX (z k)) = coeff 2 β * (k * coeff k (z k)) := by
    -- `coeff_mul_of_X_pow_dvd` reads off the coefficient of index `n + k`, here with `n = 2`.
    have hidx : k + 1 + 1 = 2 + k := by omega
    rw [← coeff_succ_X_mul (k + 1), mul_left_comm X β, hidx,
      coeff_mul_of_X_pow_dvd (X_pow_dvd_X_mul_derivative hzk)]
    simp [Finset.Nat.sum_antidiagonal_succ, hE,
      X_pow_dvd_iff.mp hβ 0 (by omega), X_pow_dvd_iff.mp hβ 1 (by omega)]
  have h1k : coeff (k + 1) (X * d⁄dX (z 1) * z k) = coeff 1 (z 1) * coeff k (z k) := by
    have h0 := coeff_mul_of_X_pow_dvd hzk (d⁄dX (z 1)) 0
    rw [zero_add] at h0
    rw [mul_assoc, coeff_succ_X_mul, h0]
    simp [coeff_derivative]
  rw [hE, map_add, hβk, h1k, Nat.cast_succ] at hk
  linear_combination hk

end HasAnomalousDimension

/-! ### The coupling -/

/-- The bare coupling `a₀ = μ^{2 eps} a Z_a(a, eps)`, with `Z_a = ∑ₖ z k / epsᵏ`, is independent
of `μ` when the coupling runs with `d a / d log μ² = - eps a + β(a)`. Since
`d a₀ / d log μ² = μ^{2 eps} (eps a Z_a + (- eps a + β) ∂ₐ(a Z_a))`, this is the identity
`eps a Z_a + (- eps a + β) ∂ₐ(a Z_a) = 0`, multiplied by `u = 1/eps` and written as an identity of
power series in `u` with coefficients in `R⟦X⟧`: `a Z_a + (u β - a) ∂ₐ(a Z_a) = 0`. The identity is
linear in `z` and does not fix the leading term `z 0` (it holds for `z = 0`, a vanishing bare
coupling); the theorems that need the normalisation `z 0 = 1` assume it. -/
def IsBareCouplingScaleIndependent (β : R⟦X⟧) (z : ℕ → R⟦X⟧) : Prop :=
  C X * mk z + (X * C β - C X) * mk (fun k => d⁄dX (X * z k)) = 0

/-- The defining identity `a Z_a + (u β - a) ∂ₐ(a Z_a) = 0` of `IsBareCouplingScaleIndependent`,
with no normalisation of the leading term `z 0`. -/
theorem isBareCouplingScaleIndependent_def :
    IsBareCouplingScaleIndependent β z ↔
      C X * mk z + (X * C β - C X) * mk (fun k => d⁄dX (X * z k)) = 0 :=
  Iff.rfl

/-- **The pole equations** for the coupling: the leading term `z 0` has zero derivative in the
coupling (so it is constant over a ring without additive torsion), and
`a² dZ_a⁽ᵏ⁺¹⁾/da = β d(a Z_a⁽ᵏ⁾)/da` for every `k`. These are the coefficients of `u⁰` and of
`uᵏ⁺¹` in the defining identity. -/
theorem isBareCouplingScaleIndependent_iff :
    IsBareCouplingScaleIndependent β z ↔
      d⁄dX (z 0) = 0 ∧ ∀ k, X ^ 2 * d⁄dX (z (k + 1)) = β * d⁄dX (X * z k) := by
  rw [isBareCouplingScaleIndependent_def, PowerSeries.ext_iff]
  have h0 : coeff 0 (C X * mk z + (X * C β - C X) * mk fun k => d⁄dX (X * z k)) = coeff 0 0 ↔
      d⁄dX (z 0) = 0 := by
    simp only [map_add, sub_mul, map_sub, mul_assoc, coeff_zero_X_mul, coeff_C_mul, coeff_mk,
      zero_sub, derivative_X_mul, map_zero]
    refine ⟨fun h => X_pow_mul_cancel (k := 2) ?_, fun h => ?_⟩
    · linear_combination -h
    · rw [h]
      ring
  have hs (k : ℕ) :
      coeff (k + 1) (C X * mk z + (X * C β - C X) * mk fun k => d⁄dX (X * z k)) =
          coeff (k + 1) 0 ↔
        X ^ 2 * d⁄dX (z (k + 1)) = β * d⁄dX (X * z k) := by
    simp only [map_add, sub_mul, map_sub, mul_assoc, coeff_succ_X_mul, coeff_C_mul, coeff_mk,
      map_zero, derivative_X_mul]
    constructor <;> intro h <;> linear_combination -h
  constructor
  · intro h
    exact ⟨h0.mp (h 0), fun k => (hs k).mp (h (k + 1))⟩
  · rintro ⟨h₀, h⟩ (_ | k)
    · exact h0.mpr h₀
    · exact (hs k).mpr (h k)

/-- The pole equations `a² dZ_a⁽ᵏ⁺¹⁾/da = β d(a Z_a⁽ᵏ⁾)/da` for a coupling renormalisation constant
with unit leading term `z 0 = 1`. -/
theorem isBareCouplingScaleIndependent_iff_of_apply_zero_eq_one (hz : z 0 = 1) :
    IsBareCouplingScaleIndependent β z ↔
      ∀ k, X ^ 2 * d⁄dX (z (k + 1)) = β * d⁄dX (X * z k) := by
  simp only [isBareCouplingScaleIndependent_iff, hz, derivative_one, true_and]

namespace IsBareCouplingScaleIndependent

/-- **The residue formula** for the beta function: `β = a² dZ_a⁽¹⁾/da`, for a coupling
renormalisation constant with unit leading term `z 0 = 1`. -/
theorem eq_X_sq_mul_derivative (h : IsBareCouplingScaleIndependent β z) (hz : z 0 = 1) :
    β = X ^ 2 * d⁄dX (z 1) := by
  simpa [hz] using ((isBareCouplingScaleIndependent_iff_of_apply_zero_eq_one hz).mp h 0).symm

/-- The residue formula coefficient by coefficient: `[aⁿ⁺¹] β = n [aⁿ] Z_a⁽¹⁾`, for a coupling
renormalisation constant with unit leading term `z 0 = 1`. With `βₙ = -[aⁿ⁺²] β` this is
`βₙ = -(n + 1) [aⁿ⁺¹] Z_a⁽¹⁾`; in particular `β₀ = -[a] Z_a⁽¹⁾` and `β₁ = -2 [a²] Z_a⁽¹⁾`. -/
theorem coeff_succ_eq (h : IsBareCouplingScaleIndependent β z) (hz : z 0 = 1) (n : ℕ) :
    coeff (n + 1) β = coeff n (z 1) * n := by
  rw [h.eq_X_sq_mul_derivative hz, pow_two, mul_assoc, coeff_succ_X_mul]
  simpa [mul_comm] using coeff_X_pow_mul_iterate_derivative (z 1) 1 n

end IsBareCouplingScaleIndependent

/-- The coupling constant renormalises multiplicatively: for a coupling renormalisation constant
with unit leading term `z 0 = 1`, the bare coupling is independent of `μ` exactly when the residue
formula `β = a² dZ_a⁽¹⁾/da` holds and `Z_a` has anomalous dimension `-β/a = - a dZ_a⁽¹⁾/da`. -/
theorem isBareCouplingScaleIndependent_iff_eq_X_sq_mul_derivative_and_hasAnomalousDimension
    (hz : z 0 = 1) :
    IsBareCouplingScaleIndependent β z ↔
      β = X ^ 2 * d⁄dX (z 1) ∧ HasAnomalousDimension β (-(X * d⁄dX (z 1))) z := by
  refine ⟨fun h => ⟨h.eq_X_sq_mul_derivative hz, ?_⟩, fun ⟨hβ, h⟩ => ?_⟩
  · have hk := (isBareCouplingScaleIndependent_iff_of_apply_zero_eq_one hz).mp h
    simp only [derivative_X_mul] at hk
    refine (hasAnomalousDimension_iff_of_apply_zero_eq_one hz).mpr fun k => X_mul_cancel ?_
    linear_combination hk k + z k * h.eq_X_sq_mul_derivative hz
  · have hk := (hasAnomalousDimension_iff_of_apply_zero_eq_one hz).mp h
    refine (isBareCouplingScaleIndependent_iff_of_apply_zero_eq_one hz).mpr fun k => ?_
    rw [derivative_X_mul]
    linear_combination X * hk k - z k * hβ

namespace IsBareCouplingScaleIndependent

/-- `Z_a` has anomalous dimension `- a dZ_a⁽¹⁾/da = -β/a`, for a coupling renormalisation constant
with unit leading term `z 0 = 1`. -/
theorem hasAnomalousDimension (h : IsBareCouplingScaleIndependent β z) (hz : z 0 = 1) :
    HasAnomalousDimension β (-(X * d⁄dX (z 1))) z :=
  ((isBareCouplingScaleIndependent_iff_eq_X_sq_mul_derivative_and_hasAnomalousDimension hz).mp h).2

/-- The beta function has order at least two in the coupling, when the coupling renormalisation
constant has unit leading term `z 0 = 1`. -/
theorem X_sq_dvd (h : IsBareCouplingScaleIndependent β z) (hz : z 0 = 1) : X ^ 2 ∣ β :=
  ⟨_, h.eq_X_sq_mul_derivative hz⟩

/-- The coupling renormalisation constant is determined by its simple pole: over a ring without
additive torsion, two solutions of the pole equations with unit leading terms, the same simple pole
and poles of order at least two with the same constant terms coincide. -/
theorem eq_of_apply_one_eq [HasUniqueDiv R] {β' : R⟦X⟧} {z' : ℕ → R⟦X⟧}
    (h : IsBareCouplingScaleIndependent β z) (h' : IsBareCouplingScaleIndependent β' z')
    (hz : z 0 = 1) (hz' : z' 0 = 1)
    (hc : ∀ k, constantCoeff (z (k + 2)) = constantCoeff (z' (k + 2))) (h1 : z 1 = z' 1) :
    z = z' := by
  have hβ : β = β' := by rw [h.eq_X_sq_mul_derivative hz, h'.eq_X_sq_mul_derivative hz', h1]
  have h'' := h'.hasAnomalousDimension hz'
  rw [← hβ] at h''
  exact (h.hasAnomalousDimension hz).eq_of_apply_one_eq h'' hz hz' hc h1

/-- The pole of order `k` of the coupling renormalisation constant has order at least `k` in the
coupling, over a ring without additive torsion, when the leading term is `z 0 = 1` and the higher
poles have no constant term. -/
theorem X_pow_dvd [HasUniqueDiv R] (h : IsBareCouplingScaleIndependent β z) (hz : z 0 = 1)
    (hc : ∀ k, constantCoeff (z (k + 1)) = 0) (k : ℕ) : X ^ k ∣ z k :=
  (h.hasAnomalousDimension hz).X_pow_dvd hz (h.X_sq_dvd hz) hc k

/-- **The leading poles** of the coupling renormalisation constant are fixed by the one-loop
beta coefficient: over a ring without additive torsion, `[aᵏ] Z_a⁽ᵏ⁾ = ([a²] β)ᵏ = (-β₀)ᵏ`, when
the leading term is `z 0 = 1` and the higher poles have no constant term. -/
theorem coeff_apply_self [HasUniqueDiv R] (h : IsBareCouplingScaleIndependent β z)
    (hz : z 0 = 1) (hc : ∀ k, constantCoeff (z (k + 1)) = 0) (k : ℕ) :
    coeff k (z k) = coeff 2 β ^ k := by
  have hc₁ : coeff 1 (z 1) = coeff 2 β := by simpa using (h.coeff_succ_eq hz 1).symm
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
  rw [isBareCouplingScaleIndependent_iff_of_apply_zero_eq_one (pow_zero _)]
  intro k
  -- `d⁄dX` is `R`-linear, so the constant `C c` passes through it as the scalar `c`.
  rw [pow_succ' (C c * X) k, mul_assoc (C c) X, ← smul_eq_C_mul (X * (C c * X) ^ k) c,
    Derivation.map_smul, smul_eq_C_mul, derivative_X_mul]
  ring

end EpsilonEridani.QFT.PerturbationTheory.Renormalization
