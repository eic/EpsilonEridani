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
# The rapidity gap bounded below by `ln(1/ξ)`

In a diffractive event `e(k) + p(P) → e(k') + X + Y(P')` the rapidity gap `Δη` between the
diffractive system `X` and the target-side system `Y` is of order `ln(1/ξ)`, where `ξ` is the
fraction of its momentum lost by the target. This file proves the lower half of that relation as
an exact inequality with a named error term:
`ln(1/ξ) - c₁ ≤ Δη`.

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

## Main declarations

* `rapidityGapLowerError`: the error term `c₁` of the lower bound.
* `log_div_le_rapidityGap`: for any final state split into two parts, the gap is at least
  `log (m_X m_Y / (2 p_X⁺ p_Y⁻))`.
* `log_inv_xiLC_sub_rapidityGapLowerError_le_rapidityGap`: in a diffractive event the gap is at
  least `ln(1/ξ) - c₁`.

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
    have hpm : 0 < L.plus (p j) * L.minus (p j) := by linarith [pow_pos hmY 2, hmYs j hjs]
    exact (pos_iff_pos_of_mul_pos hpm).2 (hminus j hjs)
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

end Kinematics
end Diffractive
end DIS
end Scattering
end QFT
end EpsilonEridani
