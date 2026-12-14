/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Analysis.Analytic.TaylorSeries
public import EpsilonEridani.Mathematics.RingTheory.LaurentSeries.PolePart
public import TauCeti.Analysis.Meromorphic.Derivation
public import TauCeti.Analysis.Meromorphic.LaurentSeries
public import TauCeti.Analysis.Meromorphic.OrderFiltration
public import TauCeti.RingTheory.LaurentSeries.Derivative

/-!
# Order, derivative and pole part of the Laurent expansion of a meromorphic germ

The Laurent expansion `TauCeti.meromorphicGerms.laurentSeries a` is an injective homomorphism of
`𝕜`-algebras from the field of meromorphic germs at `a` to the formal Laurent series `𝕜⸨X⸩`. This
file shows that it is compatible with the three further structures on the two sides that are used
when a function of a regulator is expanded about the point where the regulator is removed.

* **Order.** The order `orderTop` of the Laurent series is the order of the germ, that is, the
  `meromorphicOrderAt` of any representative: the expansion of a germ of order `n` starts at
  `Xⁿ`, and the zero germ, of order `⊤`, expands to `0`.
* **Differentiation.** Over a complete field, the expansion of the derivative of a germ is the
  formal derivative of its expansion. On germs of analytic functions this is termwise
  differentiation of the Taylor series (`TauCeti.taylorSeries_deriv`); it extends to all
  meromorphic germs, which are quotients of analytic ones, because both sides obey the Leibniz
  rule.
* **Pole part.** The pole part `LaurentSeries.polePart` of the expansion, the subtraction of
  minimal subtraction, is the expansion of the principal part
  `TauCeti.meromorphicGerms.principalPart` of the germ: the projection keeping the terms of
  negative degree may equally be taken on germs or on series.

For a germ written `f(z) = ((z - a) ^ N)⁻¹ • g(z)` with `g` analytic, the file also reads the
Laurent coefficients of `f` off the Taylor coefficients of `g`. For a pole of order at most one the
coefficients of `X⁻¹` and `X⁰` are `g(a)` and `g'(a)`: the residue and the finite part of a
quantity with at most a simple pole in the regulator. Rescaling the variable, `w ↦ f (c * w)`,
multiplies the coefficient of `Xⁿ` by `cⁿ`, at every order of the pole.

## Main statements

* `TauCeti.meromorphicGerms.orderTop_laurentSeries`: the Laurent expansion preserves the order.
* `TauCeti.meromorphicGerms.laurentSeries_derivation`: the Laurent expansion commutes with
  differentiation.
* `TauCeti.meromorphicGerms.polePart_laurentSeries`: the pole part of the Laurent expansion is
  the Laurent expansion of the principal part.
* `TauCeti.meromorphicGerms.coeff_laurentSeries_mk_natCast_sub`: for
  `f(z) = ((z - a) ^ N)⁻¹ • g(z)` with `g` analytic, the Laurent coefficients of `f` are the Taylor
  coefficients of `g`, shifted by `N`; for `N = 1` the coefficient of `X⁻¹` is `g(a)`
  (`coeff_laurentSeries_mk_neg_one`) and the constant one is `g'(a)`
  (`coeff_laurentSeries_mk_zero`).
* `TauCeti.meromorphicGerms.coeff_laurentSeries_mk_comp_mul_left`: the Laurent coefficients of
  `w ↦ f (c * w)` at `0` are those of `f`, multiplied by powers of `c`.

## References

* Lars V. Ahlfors, *Complex Analysis*, 3rd edition, McGraw-Hill, 1979, Chapter 5, §1.3.
-/

public section

open Filter HahnSeries Topology
open scoped LaurentSeries

namespace TauCeti.meromorphicGerms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {a : 𝕜}

/-- A meromorphic germ of order `0` has a Laurent expansion of order `0`: it is the germ of an
analytic function not vanishing at `a`, whose Taylor series has nonzero constant coefficient. -/
private theorem orderTop_laurentSeries_of_order_eq_zero {ψ : meromorphicGerms 𝕜 a}
    (hψ : order ψ = 0) : (laurentSeries a ψ).orderTop = 0 := by
  obtain ⟨f, hf, rfl⟩ := exists_mk ψ
  rw [order_mk] at hψ
  -- Near `a`, `f = (z - a) ^ 0 • g = g` with `g` analytic and `g a ≠ 0`.
  obtain ⟨g, hg, hga, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hψ
  have hfg' : mk f hf = mk g hg.meromorphicAt := by
    rw [mk_eq_mk_iff]
    filter_upwards [hfg] with z hz
    rw [hz, zpow_zero, one_smul]
  rw [hfg', laurentSeries_mk_of_analyticAt hg, PowerSeries.orderTop_coe,
    order_taylorSeries_eq_zero_iff.2 hga]
  simp

/-- **The Laurent expansion preserves the order.** The order of the Laurent expansion of a
meromorphic germ is the order of the germ: for a germ represented by `f`, it is
`meromorphicOrderAt f a`. -/
@[simp]
theorem orderTop_laurentSeries (φ : meromorphicGerms 𝕜 a) :
    (laurentSeries a φ).orderTop = order φ := by
  rcases eq_or_ne φ 0 with rfl | hφ
  · simp
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 ((order_eq_top_iff _).not.2 hφ)
  -- `φ = (z - a) ^ n * ψ` with `ψ` of order `0`.
  set ψ := coordinate a ^ (-n) * φ with hψ_def
  have hψ : order ψ = 0 := by
    rw [hψ_def, order_mul, order_coordinate_zpow, ← hn]
    simp
  have hφψ : φ = coordinate a ^ n * ψ := by
    rw [hψ_def, ← mul_assoc, ← zpow_add₀ (coordinate_ne_zero a)]
    simp
  rw [← hn, hφψ, map_mul, map_zpow₀, laurentSeries_coordinate, ← RatFunc.single_zpow,
    orderTop_mul, orderTop_single one_ne_zero, orderTop_laurentSeries_of_order_eq_zero hψ]
  simp

/-- **The pole part of the Laurent expansion.** The pole part of the Laurent expansion of a
meromorphic germ is the Laurent expansion of its principal part, the polynomial `P` in
`(z - a)⁻¹` without constant term for which `φ - P((z - a)⁻¹)` is analytic at `a`. -/
theorem polePart_laurentSeries (φ : meromorphicGerms 𝕜 a) :
    LaurentSeries.polePart 𝕜 (laurentSeries a φ) =
      laurentSeries a (evalInvSub a (principalPart φ)) := by
  ext n
  rw [LaurentSeries.coeff_polePart]
  split_ifs with hn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨n.natAbs, by omega⟩
    rw [coeff_laurentSeries_neg φ (by omega), coeff_laurentSeries_evalInvSub]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.natAbs, by omega⟩
    rcases k.eq_zero_or_pos with rfl | hk
    · have h0 := coeff_laurentSeries_evalInvSub (a := a) (principalPart φ) 0
      rw [Nat.cast_zero, neg_zero, coeff_zero_principalPart] at h0
      rw [Nat.cast_zero, h0]
    · rw [coeff_laurentSeries_evalInvSub_of_pos _ (by exact_mod_cast hk)]

section Representation

variable {f g : 𝕜 → 𝕜}

/-- **The Laurent coefficients through a representation.** If `f(z) = ((z - a) ^ N)⁻¹ • g(z)`
near `a` with `g` analytic at `a`, then the coefficient of `X ^ (n - N)` in the Laurent expansion of
`f` at `a` is the `n`-th Taylor coefficient of `g` at `a`. -/
theorem coeff_laurentSeries_mk_natCast_sub {N : ℕ} (hf : MeromorphicAt f a)
    (hg : AnalyticAt 𝕜 g a) (hfg : ∀ᶠ z in 𝓝[≠] a, f z = ((z - a) ^ N)⁻¹ • g z) (n : ℕ) :
    (laurentSeries a (mk f hf)).coeff (n - N) = PowerSeries.coeff n (taylorSeries g a) := by
  have hrep : ((mk f hf : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) =
      (fun z ↦ ((z - a) ^ N)⁻¹ * g z : 𝕜 → 𝕜) := by
    rw [coe_mk]
    exact Germ.coe_eq.2 (hfg.mono fun z hz ↦ by simp [hz])
  rw [laurentSeries_eq hg hrep, sub_eq_add_neg, coeff_single_mul_add, one_mul,
    ofPowerSeries_apply_coeff]

/-- **The residue at a pole of order at most one.** If `f(z) = (z - a)⁻¹ • g(z)` near `a` with `g`
analytic at `a`, then the coefficient of `X⁻¹` in the Laurent expansion of `f` at `a` is `g(a)`. -/
theorem coeff_laurentSeries_mk_neg_one (hf : MeromorphicAt f a) (hg : AnalyticAt 𝕜 g a)
    (hfg : ∀ᶠ z in 𝓝[≠] a, f z = (z - a)⁻¹ • g z) :
    (laurentSeries a (mk f hf)).coeff (-1) = g a := by
  simpa using coeff_laurentSeries_mk_natCast_sub (N := 1) hf hg (by simpa using hfg) 0

/-- **The finite part at a pole of order at most one.** If `f(z) = (z - a)⁻¹ • g(z)` near `a` with
`g` analytic at `a`, then the constant coefficient of the Laurent expansion of `f` at `a` is
`g'(a)`. -/
theorem coeff_laurentSeries_mk_zero (hf : MeromorphicAt f a) (hg : AnalyticAt 𝕜 g a)
    (hfg : ∀ᶠ z in 𝓝[≠] a, f z = (z - a)⁻¹ • g z) :
    (laurentSeries a (mk f hf)).coeff 0 = deriv g a := by
  simpa [dslope_same] using
    coeff_laurentSeries_mk_natCast_sub (N := 1) hf hg (by simpa using hfg) 1

/-- **Laurent coefficients of a rescaled function.** For `c ≠ 0`, the coefficient of `X ^ n` in the
Laurent expansion at `0` of `w ↦ f (c * w)` is `cⁿ` times the coefficient of `X ^ n` in the Laurent
expansion of `f` at `0`, at every order of the pole. -/
theorem coeff_laurentSeries_mk_comp_mul_left {c : 𝕜} (hc : c ≠ 0) (hf : MeromorphicAt f 0)
    (hfc : MeromorphicAt (fun w ↦ f (c * w)) 0) (n : ℤ) :
    (laurentSeries 0 (mk (fun w ↦ f (c * w)) hfc)).coeff n =
      c ^ n * (laurentSeries 0 (mk f hf)).coeff n := by
  -- Present `f(z) = (z ^ K)⁻¹ • g(z)` with `K` large enough that `n = m - K` for some `m : ℕ`.
  obtain ⟨N, hN⟩ := id hf
  set K := N + n.natAbs
  set g : 𝕜 → 𝕜 := fun z ↦ (z - 0) ^ K • f z
  have hg : AnalyticAt 𝕜 g 0 := by
    have hg' : g = fun z ↦ (z - 0) ^ n.natAbs • ((z - 0) ^ N • f z) := by
      funext z
      simp only [g, K, smul_smul, ← pow_add, add_comm]
    rw [hg']
    exact ((analyticAt_id.sub analyticAt_const).pow _).smul hN
  have hfg : ∀ᶠ z in 𝓝[≠] (0 : 𝕜), f z = ((z - 0) ^ K)⁻¹ • g z := by
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    rw [inv_smul_smul₀ (pow_ne_zero _ (sub_ne_zero.2 hz))]
  -- Then `f(c * w) = (w ^ K)⁻¹ • ((c ^ K)⁻¹ * g(c * w))`.
  have hgc' : AnalyticAt 𝕜 (fun w ↦ g (c * w)) 0 := hg.comp_of_eq (by fun_prop) (mul_zero c)
  have hgc : AnalyticAt 𝕜 (fun w ↦ (c ^ K)⁻¹ * g (c * w)) 0 := analyticAt_const.mul hgc'
  have hfgc : ∀ᶠ w in 𝓝[≠] (0 : 𝕜), f (c * w) = ((w - 0) ^ K)⁻¹ • ((c ^ K)⁻¹ * g (c * w)) := by
    have ht : Tendsto (fun w ↦ c * w) (𝓝[≠] 0) (𝓝[≠] 0) := by
      simpa using ((hasDerivAt_id (0 : 𝕜)).const_mul c).tendsto_nhdsNE (by simpa using hc)
    filter_upwards [ht.eventually hfg] with w hw
    rw [hw, smul_eq_mul, smul_eq_mul, sub_zero, sub_zero, mul_pow, mul_inv]
    ring
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m - K := ⟨(n + K).toNat, by omega⟩
  rw [hm, coeff_laurentSeries_mk_natCast_sub hfc hgc hfgc,
    coeff_laurentSeries_mk_natCast_sub hf hg hfg,
    show (fun w ↦ (c ^ K)⁻¹ * g (c * w)) = (fun _ ↦ (c ^ K)⁻¹) * fun w ↦ g (c * w) from rfl,
    taylorSeries_mul analyticAt_const hgc',
    taylorSeries_const, PowerSeries.coeff_C_mul, coeff_taylorSeries_comp_mul_left, mul_zero,
    smul_eq_mul, zpow_sub₀ hc, zpow_natCast, zpow_natCast]
  ring

end Representation

section Derivation

variable [CompleteSpace 𝕜]

/-- On the germ of an analytic function, Laurent expansion commutes with differentiation: this is
termwise differentiation of the Taylor series. -/
private theorem laurentSeries_derivation_mk_of_analyticAt {f : 𝕜 → 𝕜} (hf : AnalyticAt 𝕜 f a) :
    laurentSeries a (derivation (mk f hf.meromorphicAt)) =
      LaurentSeries.derivative 𝕜 (laurentSeries a (mk f hf.meromorphicAt)) := by
  rw [derivation_mk, laurentSeries_mk_of_analyticAt hf.deriv, laurentSeries_mk_of_analyticAt hf,
    taylorSeries_deriv hf, PowerSeries.coe_derivative]

/-- **The Laurent expansion commutes with differentiation.** The Laurent expansion of the
derivative of a meromorphic germ is the formal derivative of its Laurent expansion. -/
@[simp]
theorem laurentSeries_derivation (φ : meromorphicGerms 𝕜 a) :
    laurentSeries a (derivation φ) = LaurentSeries.derivative 𝕜 (laurentSeries a φ) := by
  -- Both sides satisfy the Leibniz rule, so the germs on which they agree are closed under
  -- products and inverses. On the side of series the rule is that of `laurentSeriesDerivation`.
  have hmul {ψ χ : meromorphicGerms 𝕜 a}
      (hψ : laurentSeries a (derivation ψ) = LaurentSeries.derivative 𝕜 (laurentSeries a ψ))
      (hχ : laurentSeries a (derivation χ) = LaurentSeries.derivative 𝕜 (laurentSeries a χ)) :
      laurentSeries a (derivation (ψ * χ)) =
        LaurentSeries.derivative 𝕜 (laurentSeries a (ψ * χ)) := by
    rw [← laurentSeriesDerivation_apply] at hψ hχ ⊢
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hψ, hχ]
  have hinv {ψ : meromorphicGerms 𝕜 a}
      (hψ : laurentSeries a (derivation ψ) = LaurentSeries.derivative 𝕜 (laurentSeries a ψ)) :
      laurentSeries a (derivation ψ⁻¹) = LaurentSeries.derivative 𝕜 (laurentSeries a ψ⁻¹) := by
    rw [← laurentSeriesDerivation_apply] at hψ ⊢
    simp only [Derivation.leibniz_inv, smul_eq_mul, map_neg, map_mul, map_pow, map_inv₀, hψ]
  -- Every meromorphic germ is the quotient of the germs of `(z - a) ^ N • f z` and `(z - a) ^ N`,
  -- both analytic at `a`.
  obtain ⟨f, hf, rfl⟩ := exists_mk φ
  obtain ⟨N, hN⟩ := id hf
  have hc : AnalyticAt 𝕜 (fun z : 𝕜 ↦ (z - a) ^ N) a := by fun_prop
  have hφ : mk f hf = (mk _ hc.meromorphicAt)⁻¹ * mk _ hN.meromorphicAt := by
    rw [← mk_inv, ← mk_mul, mk_eq_mk_iff]
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ a)
    rw [Pi.mul_apply, Pi.inv_apply, smul_eq_mul,
      inv_mul_cancel_left₀ (pow_ne_zero N (sub_ne_zero.2 hz))]
  rw [hφ]
  exact hmul (hinv (laurentSeries_derivation_mk_of_analyticAt hc))
    (laurentSeries_derivation_mk_of_analyticAt hN)

end Derivation

end TauCeti.meromorphicGerms
