/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.LightCone
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.PhysicalRegion
public import EpsilonEridani.QFT.Scattering.DIS.Diffractive.Kinematics.RapidityGap.Basic
public import EpsilonEridani.Relativity.LightConeBasis
import EpsilonEridani.Mathematics.SpecialFunctions.Log.Basic

/-!
# The rapidity gap bounded by `ln(1/ξ)`

In a diffractive event `e(k) + p(P) → e(k') + X + Y(P')` the rapidity gap `Δη` between the
diffractive system `X` and the target-side system `Y` is of order `ln(1/ξ)`, where `ξ` is the
fraction of its momentum lost by the target. This file proves two exact inequalities with named
error terms, a lower bound `ln(1/ξ) - c₁ ≤ Δη` and an upper bound `Δη ≤ ln(1/ξ) + c₂`. They use
the invariant momentum fraction `ξ = Δ·q / P·q` (`xi`), with a separate lower bound using the
light-cone fraction `ξ_LC = Δ⁺/P⁺` (`xiLC`).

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

For the invariant fraction, take the axis along the incident target with the photon longitudinal,
`q_T = 0`, `q⁺ ≤ 0 < q⁻`. In the physical region `t ≤ M_X²`, so `Δ·q ≥ -q⁺ q⁻`.
The light-cone expansion gives
`p_X⁺ (q⁻)² = (Δ·q + q⁺ q⁻) q⁻ - q⁺ q⁻ Δ⁻`, a weighted sum whose nonnegative weights
sum to `Δ·q`. As `P'⁻ ≥ 0`, we have `Δ⁻ ≤ P⁻` and hence
`p_X⁺ (q⁻)² ≤ (Δ·q) max(q⁻, P⁻)` (`plus_pX_mul_sq_minus_q_le`).
Substituting this into the lower bound gives `ln(1/ξ) - c₁ ≤ Δη`, with
`c₁ = log (2 (P·q) max(q⁻, P⁻) P'⁻ / ((q⁻)² m_X m_Y))`
(`rapidityGapInvariantLowerError`). The factor `max(1, P⁻/q⁻)` accounts for the case in which
the target's minus momentum exceeds that of the photon.

## The upper bound

The upper bound needs no split of the final state: the gap is at most the rapidity range of the
whole final state. A particle with transverse mass at least `m` has rapidity at most
`log (√2 v⁺ / m)` and at least `-log (√2 v⁻ / m)`, so two particles are at most
`log (2 v⁺ u⁻ / m²)` apart (`Lorentz.Vector.rapidity_sub_rapidity_single_minkowskiAxis_le_log_div`),
and the gap is at most `log (2 P_tot⁺ P_tot⁻ / m²)` for the total momentum `P_tot`
(`rapidityGap_le_log_div`). In a deep-inelastic event `P_tot = P + q`, and in a frame where the
hadronic final state has no transverse momentum, such as its centre-of-mass frame with the target
along the axis, `2 P_tot⁺ P_tot⁻ = W²`
(`LightConeBasis.bilinForm_self_eq_two_mul_plus_mul_minus_of_transverseProj_eq_zero`),
so the gap is at most `log (W² / m²)` (`rapidityGap_le_log_W2_div`). Here `ξ` is the invariant
fraction `xi g K = Δ·q / P·q`, and the exact relation `ξ = (Q² + M_X² - t) / (Q² + W² - M²)`
(`xi_eq_Q2_add_MX2_sub_tMom_div`) splits `log (W² / m²)` as `ln(1/ξ) + c₂`
(`log_inv_div_add_rapidityGapUpperError`,
`rapidityGap_le_log_inv_xi_add_rapidityGapUpperError`), with
error term `c₂ = log ((Q² + M_X² - t) W² / ((Q² + W² - M²) m²))` (`rapidityGapUpperError`). It is
at most `log ((Q² + M_X² - t) / m²)` when `W² > 0` and `M² ≤ Q²`
(`rapidityGapUpperError_le_log_div`), a bound that does not involve `W`.

## Main declarations

* `rapidityGapLowerError`: the error term `c₁` of the lower bound.
* `log_div_le_rapidityGap`: for any final state split into two parts, the gap is at least
  `log (m_X m_Y / (2 p_X⁺ p_Y⁻))`.
* `log_inv_xiLC_sub_rapidityGapLowerError_le_rapidityGap`: in a diffractive event the gap is at
  least `ln(1/ξ_LC) - c₁`, for the light-cone fraction `ξ_LC = Δ⁺/P⁺` (`xiLC`).
* `log_inv_xi_sub_rapidityGapInvariantLowerError_le_rapidityGap`: the lower bound with the
  invariant fraction `ξ`, using `rapidityGapInvariantLowerError`.
* `rapidityGapUpperError`: the error term `c₂` of the upper bound.
* `log_inv_div_add_rapidityGapUpperError`: `ln(1/ξ) + c₂ = log (W² / m²)` for
  `ξ = (Q² + M_X² - t) / (Q² + W² - M²)`.
* `rapidityGap_le_log_div`: for any final state the gap is at most `log (2 P_tot⁺ P_tot⁻ / m²)`.
* `rapidityGap_le_log_W2_div`: in the hadronic centre-of-mass frame of a deep-inelastic event the
  gap is at most `log (W² / m²)`.
* `rapidityGap_le_log_inv_xi_add_rapidityGapUpperError`: the gap is at most `ln(1/ξ) + c₂`, for
  the invariant fraction `ξ = Δ·q / P·q` (`xi`).
* `rapidityGap_mem_Icc_log_inv_xi`: the two-sided bound with the invariant fraction, with
  `rapidityGap_mem_Icc_log_inv_xi_of_mem_physicalRegion` its physical-region corollary.
* `xi_mem_Icc_exp_of_mem_physicalRegion`: the allowed interval of invariant momentum fractions
  at a measured gap in the physical region.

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

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (DisKinematics)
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
  have hplusX : ∀ j ∈ s, L.plus (p j) ≤ L.plus (∑ l ∈ s, p l) := fun j hj =>
    L.plus_le_plus_sum (fun l hl => (hplus l hl).le) hj
  -- each particle of `Y` carries at most the minus momentum of `Y`
  have hminusY : ∀ j ∉ s, L.minus (p j) ≤ L.minus (∑ l ∈ sᶜ, p l) := fun j hj =>
    L.minus_le_minus_sum (fun l hl => (hminus l (Finset.mem_compl.1 hl)).le)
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

/-- The lower-bound error term for the invariant momentum fraction `ξ = Δ·q / P·q`.
In the light-cone basis `L` it is
`log (2 (P·q) max(q⁻, P⁻) P'⁻ / ((q⁻)² m_X m_Y))`, where `m_X` and `m_Y` bound the
transverse masses of particles in the two systems from below. -/
def rapidityGapInvariantLowerError {V : Type} [AddCommGroup V] [Module ℝ V]
    {g : LinearMap.BilinForm ℝ V} (L : LinearMap.BilinForm.LightConeBasis g)
    (K : DisKinematics V) (mX mY : ℝ) : ℝ :=
  Real.log (2 * (g K.p K.q * max (L.minus K.q) (L.minus K.p) / L.minus K.q ^ 2) *
    L.minus K.pPrime / (mX * mY))

/-- Defining expression for the error term of the invariant lower gap bound. -/
theorem rapidityGapInvariantLowerError_def {V : Type} [AddCommGroup V] [Module ℝ V]
    {g : LinearMap.BilinForm ℝ V} (L : LinearMap.BilinForm.LightConeBasis g)
    (K : DisKinematics V) (mX mY : ℝ) :
    rapidityGapInvariantLowerError L K mX mY =
      Real.log (2 * (g K.p K.q * max (L.minus K.q) (L.minus K.p) / L.minus K.q ^ 2) *
        L.minus K.pPrime / (mX * mY)) := (rfl)

/-- **The invariant lower gap–`ξ` bound.** The two nonempty systems `X` and `Y` have
positive light-cone momenta and transverse masses bounded below by `m_X` and `m_Y` respectively.
For a longitudinal photon with `q⁺ ≤ 0 < q⁻`, `P·q > 0` and `t ≤ M_X²`, the rapidity gap
along the axis is at least `ln(1/ξ) - c₁` for the invariant fraction `ξ = Δ·q / P·q`,
with the finite-kinematics error `rapidityGapInvariantLowerError`. -/
theorem log_inv_xi_sub_rapidityGapInvariantLowerError_le_rapidityGap (i : Fin d)
    (K : DisKinematics (Vector d)) (p : ι → Vector d) {s : Finset ι}
    (hX : pX K = ∑ j ∈ s, p j) (hY : K.pPrime = ∑ j ∈ sᶜ, p j)
    (hs : s.Nonempty) (hsc : sᶜ.Nonempty) (hqT : (minkowskiAxis i).transverseProj K.q = 0)
    (hqp : (minkowskiAxis i).plus K.q ≤ 0) (hqm : 0 < (minkowskiAxis i).minus K.q)
    (hpq : 0 < (minkowskiProduct (d := d)).toBilinForm K.p K.q)
    (ht : tMom (minkowskiProduct (d := d)).toBilinForm K ≤
      MX2 (minkowskiProduct (d := d)).toBilinForm K)
    (hplus : ∀ j ∈ s, 0 < (minkowskiAxis i).plus (p j))
    (hminus : ∀ j ∉ s, 0 < (minkowskiAxis i).minus (p j)) {mX mY : ℝ} (hmX : 0 < mX)
    (hmY : 0 < mY)
    (hmXs : ∀ j ∈ s, mX ^ 2 ≤ 2 * (minkowskiAxis i).plus (p j) * (minkowskiAxis i).minus (p j))
    (hmYs : ∀ j ∉ s, mY ^ 2 ≤ 2 * (minkowskiAxis i).plus (p j) * (minkowskiAxis i).minus (p j)) :
    Real.log (xi (minkowskiProduct (d := d)).toBilinForm K)⁻¹ -
        rapidityGapInvariantLowerError (minkowskiAxis i) K mX mY ≤
      rapidityGap p 1 (EuclideanSpace.single i 1) := by
  have hgap := log_div_le_rapidityGap i p hs hsc hplus hminus hmX hmY hmXs hmYs
  let g := (minkowskiProduct (d := d)).toBilinForm
  set L := minkowskiAxis i
  rw [← hX, ← hY] at hgap
  have hYm : 0 < L.minus K.pPrime := by
    rw [hY, map_sum]
    exact Finset.sum_pos (fun j hj => hminus j (Finset.mem_compl.1 hj)) hsc
  have hpX : 0 < L.plus (pX K) := by
    rw [hX, map_sum]
    exact Finset.sum_pos hplus hs
  have hmax : 0 < max (L.minus K.q) (L.minus K.p) := hqm.trans_le (le_max_left _ _)
  have hbound := plus_pX_mul_sq_minus_q_le isSymm_toBilinForm_minkowskiProduct L K
    hqT hqp hqm.le hYm.le ht
  have hΔ : 0 < g (deltaLost K) K.q :=
    pos_of_mul_pos_left ((mul_pos hpX (sq_pos_of_pos hqm)).trans_le hbound) hmax.le
  have hξ : 0 < xi g K := by
    rw [xi_def]
    exact div_pos hΔ hpq
  set A := g K.p K.q * max (L.minus K.q) (L.minus K.p) / L.minus K.q ^ 2 with hAdef
  have hA : 0 < A := div_pos (mul_pos hpq hmax) (sq_pos_of_pos hqm)
  have hmul : xi g K * A = g (deltaLost K) K.q * max (L.minus K.q) (L.minus K.p) /
      L.minus K.q ^ 2 := by
    rw [hAdef, xi_def]
    have hpq' : 0 < g K.p K.q := hpq
    field_simp [hpq'.ne']
  have hXA : L.plus (pX K) ≤ xi g K * A := by
    rw [hmul]
    exact (le_div_iff₀ (sq_pos_of_pos hqm)).2 hbound
  calc
    Real.log (xi g K)⁻¹ - rapidityGapInvariantLowerError L K mX mY =
        Real.log (mX * mY / (2 * (xi g K * A) * L.minus K.pPrime)) := by
      rw [rapidityGapInvariantLowerError_def, ← hAdef,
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
`log ((Q² + M_X² - t) / m²)` once `W² > 0` and `M² ≤ Q²` (`rapidityGapUpperError_le_log_div`). -/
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
  refine rapidityGap_le (fun j k _ _ => ?_) ?_
  · rw [one_smul, one_smul]
    refine (Lorentz.Vector.rapidity_sub_rapidity_single_minkowskiAxis_le_log_div i hm hm
      (hminus j) (hplus k) (hms j) (hms k)).trans ?_
    rw [← sq]
    have hk := hplus k
    have hj := hminus j
    -- the particles carry at most the total plus and minus momentum
    have hP := L.plus_mul_minus_le_plus_sum_mul_minus_sum (fun l _ => (hplus l).le)
      (fun l _ => (hminus l).le) (Finset.mem_univ k) (Finset.mem_univ j)
    refine Real.log_le_log (by positivity) (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith
  · rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
    · simp
    · exact Real.log_nonneg ((one_le_div (by positivity)).2
        (L.sq_le_two_mul_plus_sum_mul_minus_sum ⟨j, Finset.mem_univ j⟩
          (fun l _ => hplus l) (fun l _ => hms l)))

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
  rwa [hp, ← (minkowskiAxis i).bilinForm_self_eq_two_mul_plus_mul_minus_of_transverseProj_eq_zero
    isSymm_toBilinForm_minkowskiProduct.isRefl hT, ← DisKinematics.W2] at h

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
    rw [DisKinematics.W2, L.bilinForm_self_eq_two_mul_plus_mul_minus_of_transverseProj_eq_zero
      isSymm_toBilinForm_minkowskiProduct.isRefl hT, ← hp]
    exact (pow_pos hm 2).trans_le (L.sq_le_two_mul_plus_sum_mul_minus_sum
      Finset.univ_nonempty (fun l _ => hplus l) (fun l _ => hms l))
  -- `ξ = N / D` with `N = Q² + M_X² - t` and `D = Q² + W² - M²`, both non-zero since `ξ ≠ 0`
  rw [xi_eq_Q2_add_MX2_sub_tMom_div g isSymm_toBilinForm_minkowskiProduct K] at hξ ⊢
  obtain ⟨hN, hD⟩ := div_ne_zero_iff.1 hξ
  exact (log_inv_div_add_rapidityGapUpperError hN hD hW2.ne' hm.ne').symm

/-- **Two-sided invariant gap–`ξ` bound.** Assume `Q² > 0`, `P·q > 0` and `t ≤ M_X²`.
Consider an event with nonempty systems `X` and `Y` in a frame where the photon and the total
hadronic momentum are longitudinal, such as the hadronic centre-of-mass frame with the target
along the axis.
Orient the axis so that `q⁻ > 0`. With positive particle light-cone momenta and transverse-mass
bounds `m_X, m_Y > 0`, the gap
lies in `[ln(1/ξ) - c₁, ln(1/ξ) + c₂]`, where both occurrences of `ξ` are the invariant
fraction `Δ·q / P·q`. The upper error uses the common mass bound `min(m_X, m_Y)`. -/
theorem rapidityGap_mem_Icc_log_inv_xi (i : Fin d) (K : DisKinematics (Vector d))
    (p : ι → Vector d) (hQ2 : 0 < K.Q2 (minkowskiProduct (d := d)).toBilinForm)
    (hpq : 0 < (minkowskiProduct (d := d)).toBilinForm K.p K.q)
    (ht : tMom (minkowskiProduct (d := d)).toBilinForm K ≤
      MX2 (minkowskiProduct (d := d)).toBilinForm K) {s : Finset ι}
    (hX : pX K = ∑ j ∈ s, p j) (hY : K.pPrime = ∑ j ∈ sᶜ, p j)
    (hs : s.Nonempty) (hsc : sᶜ.Nonempty) (hqT : (minkowskiAxis i).transverseProj K.q = 0)
    (hT : (minkowskiAxis i).transverseProj (K.p + K.q) = 0)
    (hqm : 0 < (minkowskiAxis i).minus K.q)
    (hplus : ∀ j ∈ s, 0 < (minkowskiAxis i).plus (p j))
    (hminus : ∀ j ∉ s, 0 < (minkowskiAxis i).minus (p j)) {mX mY : ℝ} (hmX : 0 < mX)
    (hmY : 0 < mY)
    (hmXs : ∀ j ∈ s, mX ^ 2 ≤ 2 * (minkowskiAxis i).plus (p j) * (minkowskiAxis i).minus (p j))
    (hmYs : ∀ j ∉ s, mY ^ 2 ≤ 2 * (minkowskiAxis i).plus (p j) * (minkowskiAxis i).minus (p j)) :
    rapidityGap p 1 (EuclideanSpace.single i 1) ∈ Set.Icc
      (Real.log (xi (minkowskiProduct (d := d)).toBilinForm K)⁻¹ -
        rapidityGapInvariantLowerError (minkowskiAxis i) K mX mY)
      (Real.log (xi (minkowskiProduct (d := d)).toBilinForm K)⁻¹ +
        rapidityGapUpperError (K.Q2 (minkowskiProduct (d := d)).toBilinForm)
          (MX2 (minkowskiProduct (d := d)).toBilinForm K)
          (tMom (minkowskiProduct (d := d)).toBilinForm K)
          (K.W2 (minkowskiProduct (d := d)).toBilinForm)
          ((minkowskiProduct (d := d)).toBilinForm K.p K.p) (min mX mY)) := by
  set L := minkowskiAxis i
  have hg := isSymm_toBilinForm_minkowskiProduct (d := d)
  have hqp : L.plus K.q < 0 := by
    rw [DisKinematics.Q2_def] at hQ2
    exact neg_of_mul_neg_left
      (L.plus_mul_minus_neg_of_transverseProj_eq_zero hg.isRefl hqT (neg_pos.mp hQ2)) hqm.le
  have htotal : ∑ j, p j = K.p + K.q := by
    rw [← Finset.sum_add_sum_compl s, ← hX, ← hY, add_comm, ← p_add_q_eq_pPrime_add_pX]
  have hplusAll : ∀ j, 0 < L.plus (p j) := by
    intro j
    by_cases hj : j ∈ s
    · exact hplus j hj
    · exact (L.plus_pos_iff_minus_pos_of_sq_le hmY.ne' (hmYs j hj)).2 (hminus j hj)
  have hm : 0 < min mX mY := lt_min hmX hmY
  have hmass : ∀ j, (min mX mY) ^ 2 ≤ 2 * L.plus (p j) * L.minus (p j) := by
    intro j
    by_cases hj : j ∈ s
    · exact (pow_le_pow_left₀ hm.le (min_le_left _ _) 2).trans (hmXs j hj)
    · exact (pow_le_pow_left₀ hm.le (min_le_right _ _) 2).trans (hmYs j hj)
  have : Nonempty ι := ⟨hs.choose⟩
  refine ⟨log_inv_xi_sub_rapidityGapInvariantLowerError_le_rapidityGap i K p hX hY hs hsc
    hqT hqp.le hqm hpq ht hplus hminus hmX hmY hmXs hmYs,
    rapidityGap_le_log_inv_xi_add_rapidityGapUpperError i K p htotal hT hplusAll hm hmass
      (xi_pos hg K hQ2 hpq ht).ne'⟩

/-- On the physical region, the invariant gap lies between `ln(1/ξ) - c₁` and `ln(1/ξ) + c₂`
with the same frame and particle mass hypotheses as `rapidityGap_mem_Icc_log_inv_xi`. -/
theorem rapidityGap_mem_Icc_log_inv_xi_of_mem_physicalRegion (i : Fin d)
    (K : DisKinematics (Vector d)) (p : ι → Vector d) {M MY : ℝ}
    (hK : K ∈ physicalRegion (minkowskiProduct (d := d)).toBilinForm M MY) {s : Finset ι}
    (hX : pX K = ∑ j ∈ s, p j) (hY : K.pPrime = ∑ j ∈ sᶜ, p j)
    (hs : s.Nonempty) (hsc : sᶜ.Nonempty) (hqT : (minkowskiAxis i).transverseProj K.q = 0)
    (hT : (minkowskiAxis i).transverseProj (K.p + K.q) = 0)
    (hqm : 0 < (minkowskiAxis i).minus K.q)
    (hplus : ∀ j ∈ s, 0 < (minkowskiAxis i).plus (p j))
    (hminus : ∀ j ∉ s, 0 < (minkowskiAxis i).minus (p j)) {mX mY : ℝ} (hmX : 0 < mX)
    (hmY : 0 < mY)
    (hmXs : ∀ j ∈ s, mX ^ 2 ≤ 2 * (minkowskiAxis i).plus (p j) * (minkowskiAxis i).minus (p j))
    (hmYs : ∀ j ∉ s, mY ^ 2 ≤ 2 * (minkowskiAxis i).plus (p j) * (minkowskiAxis i).minus (p j)) :
    rapidityGap p 1 (EuclideanSpace.single i 1) ∈ Set.Icc
      (Real.log (xi (minkowskiProduct (d := d)).toBilinForm K)⁻¹ -
        rapidityGapInvariantLowerError (minkowskiAxis i) K mX mY)
      (Real.log (xi (minkowskiProduct (d := d)).toBilinForm K)⁻¹ +
        rapidityGapUpperError (K.Q2 (minkowskiProduct (d := d)).toBilinForm)
          (MX2 (minkowskiProduct (d := d)).toBilinForm K)
          (tMom (minkowskiProduct (d := d)).toBilinForm K)
          (K.W2 (minkowskiProduct (d := d)).toBilinForm)
          ((minkowskiProduct (d := d)).toBilinForm K.p K.p) (min mX mY)) :=
  rapidityGap_mem_Icc_log_inv_xi i K p (Q2_pos_of_mem_physicalRegion hK)
    (apply_p_q_pos_of_mem_physicalRegion hK)
    (tMom_le_MX2_of_mem_physicalRegion isSymm_toBilinForm_minkowskiProduct hK)
    hX hY hs hsc hqT hT hqm hplus hminus hmX hmY hmXs hmYs

/-- On the physical region, a measured rapidity gap `Δη` restricts the invariant momentum
fraction to `[exp(-Δη - c₁), exp(c₂ - Δη)]`, retaining both computed error terms.
For a gap of two units, this gives `[exp(-2 - c₁), exp(c₂ - 2)]`. -/
theorem xi_mem_Icc_exp_of_mem_physicalRegion (i : Fin d) (K : DisKinematics (Vector d))
    (p : ι → Vector d) {M MY : ℝ}
    (hK : K ∈ physicalRegion (minkowskiProduct (d := d)).toBilinForm M MY) {s : Finset ι}
    (hX : pX K = ∑ j ∈ s, p j) (hY : K.pPrime = ∑ j ∈ sᶜ, p j)
    (hs : s.Nonempty) (hsc : sᶜ.Nonempty) (hqT : (minkowskiAxis i).transverseProj K.q = 0)
    (hT : (minkowskiAxis i).transverseProj (K.p + K.q) = 0)
    (hqm : 0 < (minkowskiAxis i).minus K.q)
    (hplus : ∀ j ∈ s, 0 < (minkowskiAxis i).plus (p j))
    (hminus : ∀ j ∉ s, 0 < (minkowskiAxis i).minus (p j)) {mX mY : ℝ} (hmX : 0 < mX)
    (hmY : 0 < mY)
    (hmXs : ∀ j ∈ s, mX ^ 2 ≤ 2 * (minkowskiAxis i).plus (p j) * (minkowskiAxis i).minus (p j))
    (hmYs : ∀ j ∉ s, mY ^ 2 ≤ 2 * (minkowskiAxis i).plus (p j) * (minkowskiAxis i).minus (p j)) :
    xi (minkowskiProduct (d := d)).toBilinForm K ∈ Set.Icc
      (Real.exp (-rapidityGap p 1 (EuclideanSpace.single i 1) -
        rapidityGapInvariantLowerError (minkowskiAxis i) K mX mY))
      (Real.exp (rapidityGapUpperError (K.Q2 (minkowskiProduct (d := d)).toBilinForm)
        (MX2 (minkowskiProduct (d := d)).toBilinForm K)
        (tMom (minkowskiProduct (d := d)).toBilinForm K)
        (K.W2 (minkowskiProduct (d := d)).toBilinForm)
        ((minkowskiProduct (d := d)).toBilinForm K.p K.p) (min mX mY) -
        rapidityGap p 1 (EuclideanSpace.single i 1))) := by
  have hξ := xi_pos_of_mem_physicalRegion isSymm_toBilinForm_minkowskiProduct hK
  exact (mem_Icc_log_inv_iff hξ _ _ _).1
    (rapidityGap_mem_Icc_log_inv_xi_of_mem_physicalRegion i K p hK hX hY hs hsc hqT hT hqm
      hplus hminus hmX hmY hmXs hmYs)

end Kinematics
end Diffractive
end DIS
end Scattering
end QFT
end EpsilonEridani
