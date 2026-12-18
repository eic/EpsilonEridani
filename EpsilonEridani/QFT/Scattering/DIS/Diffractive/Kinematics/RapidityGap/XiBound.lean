/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.LightCone
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.RapidityGap.Basic
public import EpsilonEridani.Relativity.LightConeBasis

/-!
# The rapidity gap bounded by `ln(1/ξ)`

In a diffractive event `e(k) + p(P) → e(k') + X + Y(P')` the rapidity gap `Δη` between the
diffractive system `X` and the target-side system `Y` is of order `ln(1/ξ)`, where `ξ` is the
fraction of its momentum lost by the target. This file proves two exact inequalities with named
error terms, a lower bound `ln(1/ξ) - c₁ ≤ Δη` and an upper bound `Δη ≤ ln(1/ξ) + c₂`. They use
two different momentum fractions: the lower bound the light-cone fraction `ξ = Δ⁺/P⁺` (`xiLC`),
the upper bound the invariant fraction `ξ = Δ·q / P·q` (`xi`). A two-sided bound with a single
`ξ` is therefore not established here.

## The lower bound

The final state is a finite family of momenta `p : ι → Lorentz.Vector d`, split by a finset `s`
into the particles of `X` (`pX K = ∑ j ∈ s, p j`) and those of `Y`
(`K.pPrime = ∑ j ∈ sᶜ, p j`). Rapidities, light-cone components `v^±` and the momentum fraction
`ξ = Δ⁺/P⁺` (`xiLC`) are taken along a coordinate axis `i`, through the standard light-cone basis
`LightConeBasis.minkowskiAxis i`, in which `2 v⁺ v⁻ = (v⁰)² - (vⁱ)²` is the squared transverse
mass of `v`. This `ξ` is the light-cone fraction that is also the argument of the boundary `tMin`
in `t`; it is distinct from the invariant fraction `xi g K = Δ·q / P·q`. The axis is oriented
along the incoming target, in the sense that the photon has no positive plus momentum,
`q⁺ ≤ 0`; in the hadronic centre-of-mass frame with the target moving along the axis this holds
strictly: there `q · q = -Q² < 0` gives `q⁺ q⁻ < 0`
(`LinearMap.BilinForm.LightConeBasis.plus_mul_minus_neg_of_transverseProj_eq_zero`), and `q⁻ > 0`.

The argument is the light-cone one, and its core uses no DIS kinematics. For any final state
split by `s` into parts with momenta `p_X = ∑ j ∈ s, p j` and `p_Y = ∑ j ∈ sᶜ, p j`, a particle
of `X` has plus momentum at most `p_X⁺` and a particle of `Y` minus momentum at most `p_Y⁻`. Since
`y = ½ log (v⁺ / v⁻)`, a small plus momentum of `u` and a small minus momentum of `v` separate
them in rapidity (`Lorentz.Vector.log_div_le_rapidity_sub_rapidity_single_minkowskiAxis`), so
every particle of `Y` lies at least `log (m_X m_Y / (2 p_X⁺ p_Y⁻))` higher in rapidity than every
particle of `X`, where `m_X` and `m_Y` bound the transverse masses of the particles of `X` and of
`Y` from below, and so does the gap (`log_div_le_rapidityGap`). In a diffractive event
`p_Y = P'` and `p_X⁺ = q⁺ + Δ⁺ ≤ Δ⁺`, since `q⁺ ≤ 0`; writing `Δ⁺ = ξ P⁺` and
`P'⁺ = (1 - ξ) P⁺` turns this into the stated form
(`log_inv_xiLC_sub_rapidityGapLowerError_le_rapidityGap`), with error term
`c₁ = log (M_{Y,T}² / ((1 - ξ) m_X m_Y))` (`rapidityGapLowerError`), where `M_{Y,T}² = 2 P'⁺ P'⁻`
is the squared transverse mass of the target-side system, `M_Y²` plus its squared transverse
momentum (`LinearMap.BilinForm.LightConeBasis.minkowskiProduct_self_eq_two_mul_plus_mul_minus_add`).

No high-energy approximation is made: the bound holds for every event with these properties.
The transverse-mass bounds cannot be dropped, since a massless particle of `X` moving almost
along the axis has arbitrarily large rapidity. For particles of invariant mass at least `m`,
`m² ≤ 2 v⁺ v⁻` holds by
`LinearMap.BilinForm.LightConeBasis.minkowskiProduct_self_le_two_mul_plus_mul_minus`.

## The upper bound

The upper bound needs no split of the final state: the gap is at most the rapidity range of the
whole final state. A particle with transverse mass at least `m` has rapidity at most
`log (√2 v⁺ / m)` and at least `-log (√2 v⁻ / m)`, so two particles are at most
`log (2 v⁺ u⁻ / m²)` apart (`Lorentz.Vector.rapidity_sub_rapidity_single_minkowskiAxis_le_log_div`),
and the gap is at most `log (2 P_tot⁺ P_tot⁻ / m²)` for the total momentum `P_tot`
(`rapidityGap_le_log_div`). In a deep-inelastic event `P_tot = P + q`, and in a frame where the
hadronic final state has no transverse momentum, such as its centre-of-mass frame with the target
along the axis, `2 P_tot⁺ P_tot⁻ = W²` (`W2_eq_two_mul_plus_mul_minus_of_transverseProj_eq_zero`),
so the gap is at most `log (W² / m²)` (`rapidityGap_le_log_W2_div`). Here `ξ` is the invariant
fraction `xi g K = Δ·q / P·q`, and the exact relation `ξ = (Q² + M_X² - t) / (Q² + W² - M²)`
(`xi_eq_Q2_add_MX2_sub_tMom_div`) splits `log (W² / m²)` as `ln(1/ξ) + c₂`
(`log_inv_div_add_rapidityGapUpperError`,
`rapidityGap_le_log_inv_xi_add_rapidityGapUpperError`), with
error term `c₂ = log ((Q² + M_X² - t) W² / ((Q² + W² - M²) m²))` (`rapidityGapUpperError`). It is
at most `log ((Q² + M_X² - t) / m²)` when `M² ≤ Q²` (`rapidityGapUpperError_le_log_div`), a bound
that does not involve `W`.

## Main declarations

* `rapidityGapLowerError`: the error term `c₁` of the lower bound.
* `log_div_le_rapidityGap`: for any final state split into two parts, the gap is at least
  `log (m_X m_Y / (2 p_X⁺ p_Y⁻))`.
* `log_inv_xiLC_sub_rapidityGapLowerError_le_rapidityGap`: in a diffractive event the gap is at
  least `ln(1/ξ_LC) - c₁`, for the light-cone fraction `ξ_LC = Δ⁺/P⁺` (`xiLC`).
* `rapidityGapUpperError`: the error term `c₂` of the upper bound.
* `log_inv_div_add_rapidityGapUpperError`: `ln(1/ξ) + c₂ = log (W² / m²)` for
  `ξ = (Q² + M_X² - t) / (Q² + W² - M²)`.
* `rapidityGap_le_log_div`: for any final state the gap is at most `log (2 P_tot⁺ P_tot⁻ / m²)`.
* `rapidityGap_le_log_W2_div`: in the hadronic centre-of-mass frame of a deep-inelastic event the
  gap is at most `log (W² / m²)`.
* `W2_eq_two_mul_plus_mul_minus_of_transverseProj_eq_zero`: `W² = 2 (P + q)⁺ (P + q)⁻` when the
  hadronic final state has no transverse momentum.
* `rapidityGap_le_log_inv_xi_add_rapidityGapUpperError`: the gap is at most `ln(1/ξ) + c₂`, for
  the invariant fraction `ξ = Δ·q / P·q` (`xi`).

## References

* G. Wolf, *Review of high energy diffraction in real and virtual photon proton scattering at
  HERA*, Rept. Prog. Phys. **73** (2010) 116202, §2.
* V. Barone and E. Predazzi, *High-Energy Particle Diffraction*, Springer (2002), ch. 1–2.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Diffractive
namespace Kinematics

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin DisKinematics)
open LinearMap.BilinForm (LightConeBasis)
open LinearMap.BilinForm.LightConeBasis (minkowskiAxis)
open Lorentz
open Lorentz.Vector (minkowskiProduct)

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The error term `c₁ = log (M_{Y,T}² / ((1 - ξ) m_X m_Y))` of the lower bound
`ln(1/ξ) - c₁ ≤ Δη` on the rapidity gap
(`log_inv_xiLC_sub_rapidityGapLowerError_le_rapidityGap`). Here `mYT2` is the squared transverse
mass `M_{Y,T}²` of the target-side system, `xi` the light-cone momentum fraction `ξ` lost by the
target, and `mX`, `mY` lower bounds on the transverse masses of the particles of the diffractive
and of the target-side system. -/
def rapidityGapLowerError (mYT2 xi mX mY : ℝ) : ℝ :=
  Real.log (mYT2 / ((1 - xi) * mX * mY))

/-- Defining expression for `rapidityGapLowerError`. -/
theorem rapidityGapLowerError_def (mYT2 xi mX mY : ℝ) :
    rapidityGapLowerError mYT2 xi mX mY = Real.log (mYT2 / ((1 - xi) * mX * mY)) :=
  (rfl)

/-- **The rapidity gap is bounded below by the light-cone momenta.** Split a finite final state
`p` by `s` into two nonempty parts, `X` (the particles in `s`) and `Y` (those in `sᶜ`). Along the
axis `i`, let the particles of `X` have positive plus momentum and transverse mass at least
`m_X > 0`, and the particles of `Y` positive minus momentum and transverse mass at least
`m_Y > 0`. Then the rapidity gap along the axis is at least
`log (m_X m_Y / (2 p_X⁺ p_Y⁻))`, with `p_X = ∑ j ∈ s, p j` and `p_Y = ∑ j ∈ sᶜ, p j`. -/
theorem log_div_le_rapidityGap (i : Fin d) (p : ι → Vector d) {s : Finset ι} (hs : s.Nonempty)
    (hsc : sᶜ.Nonempty) (hplus : ∀ j ∈ s, 0 < (minkowskiAxis i).plus (p j))
    (hminus : ∀ j ∉ s, 0 < (minkowskiAxis i).minus (p j)) {mX mY : ℝ} (hmX : 0 < mX)
    (hmY : 0 < mY)
    (hmXs : ∀ j ∈ s, mX ^ 2 ≤ 2 * (minkowskiAxis i).plus (p j) * (minkowskiAxis i).minus (p j))
    (hmYs : ∀ j ∉ s, mY ^ 2 ≤ 2 * (minkowskiAxis i).plus (p j) * (minkowskiAxis i).minus (p j)) :
    Real.log (mX * mY / (2 * (minkowskiAxis i).plus (∑ j ∈ s, p j) *
        (minkowskiAxis i).minus (∑ j ∈ sᶜ, p j))) ≤
      rapidityGap p 1 (EuclideanSpace.single i 1) := by
  set L := minkowskiAxis i
  -- each particle of `X` carries at most the plus momentum of `X`
  have hplusX : ∀ j ∈ s, L.plus (p j) ≤ L.plus (∑ l ∈ s, p l) := fun j hj => by
    rw [map_sum]
    exact Finset.single_le_sum (fun l hl => (hplus l hl).le) hj
  -- each particle of `Y` carries at most the minus momentum of `Y`
  have hminusY : ∀ j ∉ s, L.minus (p j) ≤ L.minus (∑ l ∈ sᶜ, p l) := fun j hj => by
    rw [map_sum]
    exact Finset.single_le_sum (fun l hl => (hminus l (Finset.mem_compl.1 hl)).le)
      (Finset.mem_compl.2 hj)
  refine le_rapidityGap_of_forall_le_sub (s := (s : Set ι)) hs
    (by rw [← Finset.coe_compl]; exact Finset.coe_nonempty.2 hsc)
    fun j hj k hk => ?_
  rw [Finset.mem_coe] at hj hk
  rw [one_smul, one_smul]
  refine le_trans ?_ (Lorentz.Vector.log_div_le_rapidity_sub_rapidity_single_minkowskiAxis i hmX hmY
    (hplus j hj) (hminus k hk) (hmXs j hj) (hmYs k hk))
  have hj' := hplus j hj
  have hk' := hminus k hk
  have hjX := hplusX j hj
  have hkY := hminusY k hk
  have hX' : 0 < L.plus (∑ l ∈ s, p l) := hj'.trans_le hjX
  have hY' : 0 < L.minus (∑ l ∈ sᶜ, p l) := hk'.trans_le hkY
  gcongr

/-- **The lower gap–`ξ` bound.** Split a finite final state `p` by `s` into the diffractive system
`X`, `pX K = ∑ j ∈ s, p j`, and the target-side system `Y`, `K.pPrime = ∑ j ∈ sᶜ, p j`, both
nonempty. Along the axis `i`, let the photon have `q⁺ ≤ 0`, the particles of `X` positive plus
momentum and transverse mass at least `m_X > 0`, and the particles of `Y` positive minus momentum
and transverse mass at least `m_Y > 0`. Then the rapidity gap along the axis is at least
`ln(1/ξ) - c₁`, where `ξ = Δ⁺/P⁺` is the light-cone momentum fraction lost by the target
(`xiLC`) and `c₁ = log (M_{Y,T}² / ((1 - ξ) m_X m_Y))` (`rapidityGapLowerError`) with
`M_{Y,T}² = 2 P'⁺ P'⁻` the squared transverse mass of the target-side system. The bound is exact:
no high-energy approximation is made. -/
theorem log_inv_xiLC_sub_rapidityGapLowerError_le_rapidityGap (i : Fin d)
    (K : DisKinematics (Vector d)) (p : ι → Vector d) {s : Finset ι} (hX : pX K = ∑ j ∈ s, p j)
    (hY : K.pPrime = ∑ j ∈ sᶜ, p j) (hs : s.Nonempty) (hsc : sᶜ.Nonempty)
    (hq : (minkowskiAxis i).plus K.q ≤ 0) (hplus : ∀ j ∈ s, 0 < (minkowskiAxis i).plus (p j))
    (hminus : ∀ j ∉ s, 0 < (minkowskiAxis i).minus (p j)) {mX mY : ℝ} (hmX : 0 < mX)
    (hmY : 0 < mY)
    (hmXs : ∀ j ∈ s, mX ^ 2 ≤ 2 * (minkowskiAxis i).plus (p j) * (minkowskiAxis i).minus (p j))
    (hmYs : ∀ j ∉ s, mY ^ 2 ≤ 2 * (minkowskiAxis i).plus (p j) * (minkowskiAxis i).minus (p j)) :
    Real.log (xiLC (minkowskiAxis i) K)⁻¹ -
        rapidityGapLowerError
          (2 * (minkowskiAxis i).plus K.pPrime * (minkowskiAxis i).minus K.pPrime)
          (xiLC (minkowskiAxis i) K) mX mY ≤
      rapidityGap p 1 (EuclideanSpace.single i 1) := by
  have hgap := log_div_le_rapidityGap i p hs hsc hplus hminus hmX hmY hmXs hmYs
  set L := minkowskiAxis i
  rw [← hX, ← hY] at hgap
  -- the light-cone momenta entering `ξ` and `c₁` are positive
  have hYp : 0 < L.plus K.pPrime := by
    rw [hY, map_sum]
    refine Finset.sum_pos (fun j hj => ?_) hsc
    have hjs := Finset.mem_compl.1 hj
    exact (L.plus_pos_iff_minus_pos_of_sq_le hmY.ne' (hmYs j hjs)).2 (hminus j hjs)
  have hYm : 0 < L.minus K.pPrime := by
    rw [hY, map_sum]
    exact Finset.sum_pos (fun j hj => hminus j (Finset.mem_compl.1 hj)) hsc
  have hpX : 0 < L.plus (pX K) := by
    rw [hX, map_sum]
    exact Finset.sum_pos hplus hs
  -- the diffractive system carries at most the plus momentum `Δ⁺ = p_X⁺ - q⁺` of the exchange
  have hpXΔ : L.plus (pX K) ≤ L.plus (deltaLost K) := by
    rw [plus_pX_eq_plus_q_add_plus_deltaLost]
    linarith
  have hΔ : 0 < L.plus (deltaLost K) := hpX.trans_le hpXΔ
  have hP₀ : 0 < L.plus K.p := by
    rw [plus_p_eq_plus_pPrime_add_plus_deltaLost]
    positivity
  calc Real.log (xiLC L K)⁻¹ -
          rapidityGapLowerError (2 * L.plus K.pPrime * L.minus K.pPrime) (xiLC L K) mX mY
        = Real.log (mX * mY / (2 * L.plus (deltaLost K) * L.minus K.pPrime)) := by
          rw [rapidityGapLowerError_def, one_sub_xiLC L K hP₀.ne', xiLC_def,
            ← Real.log_div (by positivity) (by positivity)]
          congr 1
          field_simp
    _ ≤ Real.log (mX * mY / (2 * L.plus (pX K) * L.minus K.pPrime)) := by gcongr
    _ ≤ rapidityGap p 1 (EuclideanSpace.single i 1) := hgap

/-! ### The upper bound -/

/-- The error term `c₂` of the upper bound `Δη ≤ ln(1/ξ) + c₂` on the rapidity gap
(`rapidityGap_le_log_inv_xi_add_rapidityGapUpperError`):
`c₂ = log ((Q² + M_X² - t) W² / ((Q² + W² - M²) m²))`. Here `Q2` is the photon virtuality, `MX2`
the squared mass `M_X²` of the diffractive system, `t` the momentum transfer to the target, `W2`
the squared mass `W² = (P + q)²` of the hadronic final state, `M2` the squared target mass, and `m`
a lower bound on the transverse masses of the final-state particles. Since
`ξ = (Q² + M_X² - t) / (Q² + W² - M²)` (`xi_eq_Q2_add_MX2_sub_tMom_div`), for `ξ ≠ 0`,
`W² ≠ 0` and `m ≠ 0` the sum `ln(1/ξ) + c₂` is the rapidity range `log (W² / m²)` of the hadronic
final state (`log_inv_div_add_rapidityGapUpperError`), and `c₂` is at most
`log ((Q² + M_X² - t) / m²)` once `M² ≤ Q²` (`rapidityGapUpperError_le_log_div`). -/
def rapidityGapUpperError (Q2 MX2 t W2 M2 m : ℝ) : ℝ :=
  Real.log ((Q2 + MX2 - t) * W2 / ((Q2 + W2 - M2) * m ^ 2))

/-- Defining expression for `rapidityGapUpperError`. -/
theorem rapidityGapUpperError_def (Q2 MX2 t W2 M2 m : ℝ) :
    rapidityGapUpperError Q2 MX2 t W2 M2 m =
      Real.log ((Q2 + MX2 - t) * W2 / ((Q2 + W2 - M2) * m ^ 2)) :=
  (rfl)

/-- **`ln(1/ξ) + c₂` is the rapidity range `log (W² / m²)`.** With
`ξ = (Q² + M_X² - t) / (Q² + W² - M²)` (`xi_eq_Q2_add_MX2_sub_tMom_div`), the sum of `ln(1/ξ)` and
the error term `c₂` (`rapidityGapUpperError`) is `log (W² / m²)`, provided `Q² + M_X² - t`,
`Q² + W² - M²`, `W²` and `m` are non-zero. -/
theorem log_inv_div_add_rapidityGapUpperError {Q2 MX2 t W2 M2 m : ℝ} (hN : Q2 + MX2 - t ≠ 0)
    (hD : Q2 + W2 - M2 ≠ 0) (hW2 : W2 ≠ 0) (hm : m ≠ 0) :
    Real.log ((Q2 + MX2 - t) / (Q2 + W2 - M2))⁻¹ + rapidityGapUpperError Q2 MX2 t W2 M2 m =
      Real.log (W2 / m ^ 2) := by
  rw [rapidityGapUpperError_def, ← Real.log_mul (inv_ne_zero (div_ne_zero hN hD))
    (div_ne_zero (mul_ne_zero hN hW2) (mul_ne_zero hD (pow_ne_zero 2 hm)))]
  congr 1
  field_simp

/-- **A bound on the error term `c₂` that does not involve `W`.** For `W² > 0` and a target mass
at most the photon virtuality, `M² ≤ Q²`, the error term is at most `log ((Q² + M_X² - t) / m²)`:
when `Q² + M_X² - t` and `m` are non-zero it differs from that by `log (W² / (Q² + W² - M²))`,
which is non-positive. The rapidity gap therefore exceeds `ln(1/ξ)` by at most
`log ((Q² + M_X² - t) / m²)`, however large `W` is. -/
theorem rapidityGapUpperError_le_log_div {Q2 MX2 t W2 M2 m : ℝ} (hW2 : 0 < W2) (hM2 : M2 ≤ Q2) :
    rapidityGapUpperError Q2 MX2 t W2 M2 m ≤ Real.log ((Q2 + MX2 - t) / m ^ 2) := by
  have hD : 0 < Q2 + W2 - M2 := by linarith
  have hsplit : (Q2 + MX2 - t) * W2 / ((Q2 + W2 - M2) * m ^ 2) =
      W2 / (Q2 + W2 - M2) * ((Q2 + MX2 - t) / m ^ 2) := by
    rw [div_mul_div_comm, mul_comm W2 (Q2 + MX2 - t)]
  rw [rapidityGapUpperError_def, hsplit]
  rcases eq_or_ne ((Q2 + MX2 - t) / m ^ 2) 0 with h | h
  · simp [h]
  -- the factor `W² / (Q² + W² - M²)` lies in `(0, 1]`
  rw [Real.log_mul (div_pos hW2 hD).ne' h, add_le_iff_nonpos_left]
  exact Real.log_nonpos (div_pos hW2 hD).le ((div_le_one hD).2 (by linarith))

omit [DecidableEq ι] in
/-- **The rapidity gap is bounded above by the light-cone momenta.** Along the axis `i`, let
every particle of a finite final state `p` have positive plus momentum and transverse mass at
least `m > 0`, in the form `m² ≤ 2 p⁺ p⁻`. Then the rapidity gap along the axis is at most
`log (2 P_tot⁺ P_tot⁻ / m²)`, with `P_tot = ∑ j, p j` the total momentum: every particle lies
within the rapidity range of the whole final state. -/
theorem rapidityGap_le_log_div (i : Fin d) (p : ι → Vector d)
    (hplus : ∀ j, 0 < (minkowskiAxis i).plus (p j)) {m : ℝ} (hm : 0 < m)
    (hms : ∀ j, m ^ 2 ≤ 2 * (minkowskiAxis i).plus (p j) * (minkowskiAxis i).minus (p j)) :
    rapidityGap p 1 (EuclideanSpace.single i 1) ≤
      Real.log (2 * (minkowskiAxis i).plus (∑ j, p j) *
        (minkowskiAxis i).minus (∑ j, p j) / m ^ 2) := by
  set L := minkowskiAxis i
  have hminus : ∀ j, 0 < L.minus (p j) := fun j =>
    (L.plus_pos_iff_minus_pos_of_sq_le hm.ne' (hms j)).1 (hplus j)
  -- each particle carries at most the total plus and minus momentum
  have hplusP : ∀ j, L.plus (p j) ≤ L.plus (∑ l, p l) := fun j => by
    rw [map_sum]
    exact Finset.single_le_sum (fun l _ => (hplus l).le) (Finset.mem_univ j)
  have hminusP : ∀ j, L.minus (p j) ≤ L.minus (∑ l, p l) := fun j => by
    rw [map_sum]
    exact Finset.single_le_sum (fun l _ => (hminus l).le) (Finset.mem_univ j)
  refine rapidityGap_le (fun j k _ _ => ?_) ?_
  · rw [one_smul, one_smul]
    refine (Lorentz.Vector.rapidity_sub_rapidity_single_minkowskiAxis_le_log_div i hm hm
      (hminus j) (hplus k) (hms j) (hms k)).trans ?_
    rw [← sq]
    have hk := hplus k
    have hj := hminus j
    refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul (by linarith [hplusP k]) (hminusP j) hj.le (by linarith [hplusP k])
  · rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
    · simp
    · exact Real.log_nonneg ((one_le_div (by positivity)).2
        (L.sq_le_two_mul_plus_sum_mul_minus_sum hm.ne' ⟨j, Finset.mem_univ j⟩
          (fun l _ => hplus l) (fun l _ => hms l)))

/-- For a reflexive form, if the hadronic final state of a deep-inelastic event has no momentum
transverse to a light-cone basis, `(P + q)_T = 0`, its squared invariant mass is twice the product
of its light-cone components, `W² = 2 (P + q)⁺ (P + q)⁻`. -/
theorem W2_eq_two_mul_plus_mul_minus_of_transverseProj_eq_zero {V : Type} [AddCommGroup V]
    [Module ℝ V] {g : Bilin V} (hg : g.IsRefl) (L : LightConeBasis g) (K : DisKinematics V)
    (hT : L.transverseProj (K.p + K.q) = 0) :
    K.W2 g = 2 * L.plus (K.p + K.q) * L.minus (K.p + K.q) := by
  rw [DisKinematics.W2, L.bilinForm_self_eq_two_mul_plus_mul_minus_add hg, hT, map_zero,
    add_zero]

omit [DecidableEq ι] in
/-- **The rapidity gap is at most the rapidity range `log (W² / m²)`.** Let a finite final state
`p` carry the hadronic momentum of a deep-inelastic event, `∑ j, p j = P + q`, observed in a
frame in which the hadronic final state has no momentum transverse to the axis `i`, as in its
centre-of-mass frame with the target along the axis. If every particle has positive plus momentum
and transverse mass at least `m > 0`, in the form `m² ≤ 2 p⁺ p⁻`, the rapidity gap along the axis
is at most `log (W² / m²)`, where `W² = (P + q)²`. -/
theorem rapidityGap_le_log_W2_div (i : Fin d) (K : DisKinematics (Vector d)) (p : ι → Vector d)
    (hp : ∑ j, p j = K.p + K.q) (hT : (minkowskiAxis i).transverseProj (K.p + K.q) = 0)
    (hplus : ∀ j, 0 < (minkowskiAxis i).plus (p j)) {m : ℝ} (hm : 0 < m)
    (hms : ∀ j, m ^ 2 ≤ 2 * (minkowskiAxis i).plus (p j) * (minkowskiAxis i).minus (p j)) :
    rapidityGap p 1 (EuclideanSpace.single i 1) ≤
      Real.log (K.W2 (minkowskiProduct (d := d)).toBilinForm / m ^ 2) := by
  have h := rapidityGap_le_log_div i p hplus hm hms
  rwa [hp, ← W2_eq_two_mul_plus_mul_minus_of_transverseProj_eq_zero
    isSymm_toBilinForm_minkowskiProduct.isRefl (minkowskiAxis i) K hT] at h

omit [DecidableEq ι] in
/-- **The upper gap–`ξ` bound.** Let a finite nonempty final state `p` carry the hadronic momentum
of a deep-inelastic event, `∑ j, p j = P + q`, observed in a frame in which the hadronic final
state has no momentum transverse to the axis `i`, as in its centre-of-mass frame with the target
along the axis. Let every particle have positive plus momentum and transverse mass at least
`m > 0`, in the form `m² ≤ 2 p⁺ p⁻`, and let the momentum fraction `ξ = Δ·q / P·q` lost by the
target (`xi`) be non-zero, as it is positive on the physical region
(`xi_pos_of_mem_physicalRegion`). Then the rapidity gap along the axis is at most
`ln(1/ξ) + c₂`, with `c₂ = log ((Q² + M_X² - t) W² / ((Q² + W² - M²) m²))`
(`rapidityGapUpperError`). The bound is exact: no high-energy approximation is made. -/
theorem rapidityGap_le_log_inv_xi_add_rapidityGapUpperError [Nonempty ι] (i : Fin d)
    (K : DisKinematics (Vector d)) (p : ι → Vector d) (hp : ∑ j, p j = K.p + K.q)
    (hT : (minkowskiAxis i).transverseProj (K.p + K.q) = 0)
    (hplus : ∀ j, 0 < (minkowskiAxis i).plus (p j)) {m : ℝ} (hm : 0 < m)
    (hms : ∀ j, m ^ 2 ≤ 2 * (minkowskiAxis i).plus (p j) * (minkowskiAxis i).minus (p j))
    (hξ : xi (minkowskiProduct (d := d)).toBilinForm K ≠ 0) :
    rapidityGap p 1 (EuclideanSpace.single i 1) ≤
      Real.log (xi (minkowskiProduct (d := d)).toBilinForm K)⁻¹ +
        rapidityGapUpperError (K.Q2 (minkowskiProduct (d := d)).toBilinForm)
          (MX2 (minkowskiProduct (d := d)).toBilinForm K)
          (tMom (minkowskiProduct (d := d)).toBilinForm K)
          (K.W2 (minkowskiProduct (d := d)).toBilinForm)
          ((minkowskiProduct (d := d)).toBilinForm K.p K.p) m := by
  refine (rapidityGap_le_log_W2_div i K p hp hT hplus hm hms).trans_eq ?_
  set g := (minkowskiProduct (d := d)).toBilinForm
  set L := minkowskiAxis i
  -- `W² = 2 (P + q)⁺ (P + q)⁻ ≥ m²` is positive, the final state being nonempty
  have hW2 : 0 < K.W2 g := by
    rw [W2_eq_two_mul_plus_mul_minus_of_transverseProj_eq_zero
      isSymm_toBilinForm_minkowskiProduct.isRefl L K hT, ← hp]
    exact (pow_pos hm 2).trans_le (L.sq_le_two_mul_plus_sum_mul_minus_sum hm.ne'
      Finset.univ_nonempty (fun l _ => hplus l) (fun l _ => hms l))
  -- `ξ = N / D` with `N = Q² + M_X² - t` and `D = Q² + W² - M²`, both non-zero since `ξ ≠ 0`
  rw [xi_eq_Q2_add_MX2_sub_tMom_div g isSymm_toBilinForm_minkowskiProduct K] at hξ ⊢
  obtain ⟨hN, hD⟩ := div_ne_zero_iff.1 hξ
  exact (log_inv_div_add_rapidityGapUpperError hN hD hW2.ne' hm.ne').symm

end Kinematics
end Diffractive
end DIS
end Scattering
end QFT
end EpsilonEridani
