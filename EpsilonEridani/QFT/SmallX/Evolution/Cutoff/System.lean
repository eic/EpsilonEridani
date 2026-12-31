/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.SmallX
public import EpsilonEridani.QFT.SmallX.Dipole.LargeDipoles
public import EpsilonEridani.QFT.SmallX.Dipole.Space
public import EpsilonEridani.QFT.SmallX.Evolution.Cutoff.Kernel

/-!
# The small-`x` evolution system of the cut-off dipole kernel

`Factorization.Evolution.SmallXSystem` is the abstract form of leading-order small-`x` evolution,
`∂N/∂Y = K N - B(N, N)` with `K` a bounded operator and `B` a bounded bilinear map on a Banach
space. This file constructs such a system on the dipole space `SmallX.dipoleSpace` from the dipole
kernel with a cut-off, `SmallX.cutoffDipoleKernel ε` with `ε > 0`. In terms of amplitudes its
right-hand side is that of the Balitsky-Kovchegov equation,

```
(αbar / (2 π)) ∫ d²z K_ε(x, y, z) (N x z + N z y - N x y - N x z N z y).
```

The cut-off cannot be dropped here. For the uncut kernel the virtual term `- N x y` alone has a
divergent integral (`SmallX.not_integrableOn_dipoleKernel_mul_const`), and the bracket compensates
it only for amplitudes that are regular at the endpoints, not for every element of the dipole
space. With the cut-off, both maps are bounded by multiples of the total emission rate
`SmallX.cutoffEmissionRate ε`, and they preserve uniform continuity and colour transparency. For an
amplitude on which the uncut operator converges, that operator is the limit `ε → 0⁺`.

The dipole space is complete, so the results for a general `SmallXSystem` apply:
`Factorization.Evolution.bk_exists_local` gives solutions of the cut-off Balitsky-Kovchegov
equation on a short rapidity interval, `Factorization.Evolution.bkSolution_unique_on_Icc` their
uniqueness, and `Factorization.Evolution.bfkl_exists_unique` global solutions of the linear
equation. For the non-linear equation with `αbar ≥ 0` and initial data with `0 ≤ N ≤ 1`, a solution
exists at all later rapidities and keeps this bound; this is proved in
`EpsilonEridani.QFT.SmallX.Evolution.Cutoff.Unitarity`.

See Mueller, *Nucl. Phys.* **B415** (1994) 373, for the dipole kernel with an ultraviolet cut-off,
Kovchegov, *Phys. Rev.* **D60** (1999) 034008, for the non-linear equation, and Kovchegov and
Levin, *Quantum Chromodynamics at High Energy*, CUP 2012, ch. 4.

## Main definitions

- `SmallX.cutoffSmallXSystem`: the evolution system of the cut-off kernel on the dipole space.

## Main results

- `SmallX.integrable_cutoffDipoleKernel_mul_bfklBracket`,
  `SmallX.integrable_cutoffDipoleKernel_mul_toAmplitude_mul` and
  `SmallX.integrable_cutoffDipoleKernel_mul_bfklBracket_sub_mul`: the integrands of both operators
  and of the Balitsky-Kovchegov right-hand side are integrable for every element of the dipole
  space.
- `SmallX.norm_cutoffSmallXSystem_bfklKernel_le` and
  `SmallX.norm_cutoffSmallXSystem_dipolePairing_le`: the explicit bounds on the BFKL operator and on
  the dipole pairing.
- `SmallX.norm_cutoffSmallXSystem_bfklKernel_add_smul_one_le`: the bound on the emission terms of
  the BFKL operator, without the virtual term.
- `SmallX.toAmplitude_bkRhs_cutoffSmallXSystem`: the Balitsky-Kovchegov right-hand side in terms of
  amplitudes.
- `SmallX.bkRhs_cutoffSmallXSystem_le_bfklKernel`: on non-negative amplitudes the
  Balitsky-Kovchegov right-hand side is at most that of the BFKL equation.
- `SmallX.tendsto_toAmplitude_cutoffSmallXSystem_bfklKernel`: convergence to the leading-order BFKL
  operator as the cut-off is removed.
- `SmallX.tendsto_toAmplitude_bfklKernel_largeDipoles`: the limit of the cut-off BFKL operator for
  large dipoles.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace SmallX

open MeasureTheory Set Filter Factorization.Evolution
open scoped Topology BoundedContinuousFunction

variable {ε : ℝ}

/-! ### The amplitudes of the daughter dipoles -/

private theorem uniformContinuous_daughter_left (N : dipoleSpace) :
    UniformContinuous fun p : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 2) ↦ toAmplitude N p.1.1 p.2 := by
  simp only [toAmplitude_apply]
  exact (uniformContinuous_coe_dipoleSpace N).comp
    ((uniformContinuous_fst.comp uniformContinuous_fst).prodMk uniformContinuous_snd)

private theorem uniformContinuous_daughter_right (N : dipoleSpace) :
    UniformContinuous fun p : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 2) ↦ toAmplitude N p.2 p.1.2 := by
  simp only [toAmplitude_apply]
  exact (uniformContinuous_coe_dipoleSpace N).comp
    (uniformContinuous_snd.prodMk (uniformContinuous_snd.comp uniformContinuous_fst))

/-- The bracket `N x z + N z y - N x y` of an element of the dipole space is uniformly continuous in
the endpoints and the emission point. -/
theorem uniformContinuous_bfklBracket_toAmplitude (N : dipoleSpace) :
    UniformContinuous fun p : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 2) ↦ bfklBracket (toAmplitude N) p.1.1 p.1.2 p.2 := by
  have h : UniformContinuous fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      toAmplitude N p.1 p.2 := by
    simpa only [toAmplitude_apply] using uniformContinuous_coe_dipoleSpace N
  simp only [bfklBracket_def]
  exact ((uniformContinuous_daughter_left N).add (uniformContinuous_daughter_right N)).sub
    (h.comp uniformContinuous_fst)

/-- The bracket `N x z + N z y - N x y` of an element of the dipole space is at most three times its
norm. -/
theorem norm_bfklBracket_toAmplitude_le (N : dipoleSpace) (x y z : EuclideanSpace ℝ (Fin 2)) :
    ‖bfklBracket (toAmplitude N) x y z‖ ≤ 3 * ‖N‖ :=
  abs_bfklBracket_le (norm_toAmplitude_apply_le N x) (fun w ↦ norm_toAmplitude_apply_le N w y) z

private theorem uniformContinuous_pair (N M : dipoleSpace) :
    UniformContinuous fun p : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 2) ↦ toAmplitude N p.1.1 p.2 * toAmplitude M p.2 p.1.2 := by
  -- Multiplication is uniformly continuous on the bounded set containing both amplitudes.
  have hs : Bornology.IsBounded (Metric.closedBall (0 : ℝ) ‖N‖ ×ˢ Metric.closedBall (0 : ℝ) ‖M‖) :=
    Metric.isBounded_closedBall.prod Metric.isBounded_closedBall
  refine uniformContinuousOn_univ.1 <| hs.uniformContinuousOn_smul.comp
    ((uniformContinuous_daughter_left N).prodMk
      (uniformContinuous_daughter_right M)).uniformContinuousOn fun p _ ↦ ?_
  exact ⟨mem_closedBall_zero_iff.2 (norm_toAmplitude_apply_le N _ _),
    mem_closedBall_zero_iff.2 (norm_toAmplitude_apply_le M _ _)⟩

private theorem norm_pair_le (N M : dipoleSpace) (x y z : EuclideanSpace ℝ (Fin 2)) :
    ‖toAmplitude N x z * toAmplitude M z y‖ ≤ ‖N‖ * ‖M‖ := by
  rw [norm_mul]
  gcongr <;> exact norm_toAmplitude_apply_le _ _ _

/-- With a positive cut-off, the integrand of the BFKL operator is integrable over the emission
point for every element of the dipole space. -/
theorem integrable_cutoffDipoleKernel_mul_bfklBracket (hε : 0 < ε) (N : dipoleSpace)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    Integrable fun z ↦ cutoffDipoleKernel ε x y z * bfklBracket (toAmplitude N) x y z :=
  (integrable_cutoffDipoleKernel hε x y).mul_bdd
    ((uniformContinuous_bfklBracket_toAmplitude N).continuous.comp
      (Continuous.prodMk_right (x, y))).aestronglyMeasurable
    (ae_of_all _ (norm_bfklBracket_toAmplitude_le N x y))

/-- With a positive cut-off, the integrand of the dipole pairing is integrable over the emission
point for all elements of the dipole space. -/
theorem integrable_cutoffDipoleKernel_mul_toAmplitude_mul (hε : 0 < ε) (N M : dipoleSpace)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    Integrable fun z ↦ cutoffDipoleKernel ε x y z * (toAmplitude N x z * toAmplitude M z y) :=
  (integrable_cutoffDipoleKernel hε x y).mul_bdd
    ((uniformContinuous_pair N M).continuous.comp
      (Continuous.prodMk_right (x, y))).aestronglyMeasurable (ae_of_all _ (norm_pair_le N M x y))

/-- With a positive cut-off, the integrand of the Balitsky-Kovchegov right-hand side is integrable
over the emission point for every element of the dipole space. -/
theorem integrable_cutoffDipoleKernel_mul_bfklBracket_sub_mul (hε : 0 < ε) (N : dipoleSpace)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    Integrable fun z ↦ cutoffDipoleKernel ε x y z *
      (bfklBracket (toAmplitude N) x y z - toAmplitude N x z * toAmplitude N z y) := by
  simp only [mul_sub]
  exact (integrable_cutoffDipoleKernel_mul_bfklBracket hε N x y).sub
    (integrable_cutoffDipoleKernel_mul_toAmplitude_mul hε N N x y)

/-! ### The cut-off operators on the dipole space -/

/-- The element of the dipole space with amplitude `αbar / (2 π) ∫ d²z K_ε(x, y, z) b x y z`. -/
private def cutoffAverage (αbar : ℝ) (hε : 0 < ε)
    (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hb : UniformContinuous fun p : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 2) ↦ b p.1.1 p.1.2 p.2) (C : ℝ)
    (hC : ∀ x y z, ‖b x y z‖ ≤ C) (h0 : ∀ x, b x x x = 0) : dipoleSpace :=
  (αbar / (2 * Real.pi)) • ofAmplitude (fun x y ↦ ∫ z, cutoffDipoleKernel ε x y z * b x y z)
    (uniformContinuous_integral_cutoffDipoleKernel_mul hε hb hC h0) (cutoffEmissionRate ε * C)
    (fun x y ↦ norm_integral_cutoffDipoleKernel_mul_le hε x y (hC x y)) (by simp)

private theorem toAmplitude_cutoffAverage (αbar : ℝ) (hε : 0 < ε)
    (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hb : UniformContinuous fun p : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 2) ↦ b p.1.1 p.1.2 p.2) (C : ℝ)
    (hC : ∀ x y z, ‖b x y z‖ ≤ C) (h0 : ∀ x, b x x x = 0) (x y : EuclideanSpace ℝ (Fin 2)) :
    toAmplitude (cutoffAverage αbar hε b hb C hC h0) x y =
      αbar / (2 * Real.pi) * ∫ z, cutoffDipoleKernel ε x y z * b x y z := by
  rw [cutoffAverage, map_smul, toAmplitude_ofAmplitude, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]

private theorem norm_cutoffAverage_le (αbar : ℝ) (hε : 0 < ε)
    (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hb : UniformContinuous fun p : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 2) ↦ b p.1.1 p.1.2 p.2) (C : ℝ)
    (hC : ∀ x y z, ‖b x y z‖ ≤ C) (h0 : ∀ x, b x x x = 0) :
    ‖cutoffAverage αbar hε b hb C hC h0‖ ≤
      |αbar| / (2 * Real.pi) * (cutoffEmissionRate ε * C) := by
  refine dipoleSpace.norm_le_iff.2 fun x y ↦ ?_
  rw [toAmplitude_cutoffAverage, norm_mul, norm_div, Real.norm_eq_abs αbar,
    Real.norm_of_nonneg Real.two_pi_pos.le]
  gcongr
  exact norm_integral_cutoffDipoleKernel_mul_le hε x y (hC x y)

private theorem norm_cutoffAverage_bracket_le (αbar : ℝ) (hε : 0 < ε) (N : dipoleSpace) :
    ‖cutoffAverage αbar hε (bfklBracket (toAmplitude N))
        (uniformContinuous_bfklBracket_toAmplitude N) (3 * ‖N‖)
        (norm_bfklBracket_toAmplitude_le N) (by simp [bfklBracket_def])‖ ≤
      |αbar| / (2 * Real.pi) * (3 * cutoffEmissionRate ε) * ‖N‖ :=
  (norm_cutoffAverage_le ..).trans_eq (by ring)

private theorem norm_cutoffAverage_pair_le (αbar : ℝ) (hε : 0 < ε) (N M : dipoleSpace) :
    ‖cutoffAverage αbar hε (fun x y z ↦ toAmplitude N x z * toAmplitude M z y)
        (uniformContinuous_pair N M) (‖N‖ * ‖M‖) (norm_pair_le N M) (by simp)‖ ≤
      |αbar| / (2 * Real.pi) * cutoffEmissionRate ε * ‖N‖ * ‖M‖ :=
  (norm_cutoffAverage_le ..).trans_eq (by ring)

/-- The **small-`x` evolution system of the cut-off dipole kernel** `K_ε`
(`SmallX.cutoffDipoleKernel`) on the dipole space, at fixed coupling `αbar`:

* the BFKL operator `(K N) x y = (αbar / (2 π)) ∫ d²z K_ε(x, y, z) (N x z + N z y - N x y)`;
* the dipole pairing `B(N, M) x y = (αbar / (2 π)) ∫ d²z K_ε(x, y, z) N x z M z y`, the
  simultaneous scattering of the two daughter dipoles.

Both are bounded, by `SmallX.norm_cutoffSmallXSystem_bfklKernel_le` and
`SmallX.norm_cutoffSmallXSystem_dipolePairing_le`. -/
def cutoffSmallXSystem (αbar : ℝ) (hε : 0 < ε) : SmallXSystem dipoleSpace where
  bfklKernel := LinearMap.mkContinuous
    { toFun := fun N ↦ cutoffAverage αbar hε (bfklBracket (toAmplitude N))
        (uniformContinuous_bfklBracket_toAmplitude N) (3 * ‖N‖)
        (norm_bfklBracket_toAmplitude_le N) (by simp [bfklBracket_def])
      map_add' := fun N M ↦ by
        ext x y
        simp only [map_add, Pi.add_apply, toAmplitude_cutoffAverage, bfklBracket_add, mul_add,
          integral_add (integrable_cutoffDipoleKernel_mul_bfklBracket hε N x y)
            (integrable_cutoffDipoleKernel_mul_bfklBracket hε M x y)]
      map_smul' := fun c N ↦ by
        ext x y
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, toAmplitude_cutoffAverage,
          bfklBracket_smul, mul_left_comm _ c, integral_const_mul, RingHom.id_apply] }
    (|αbar| / (2 * Real.pi) * (3 * cutoffEmissionRate ε)) fun N ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      exact norm_cutoffAverage_bracket_le αbar hε N
  dipolePairing := LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ
      (fun N M ↦ cutoffAverage αbar hε (fun x y z ↦ toAmplitude N x z * toAmplitude M z y)
        (uniformContinuous_pair N M) (‖N‖ * ‖M‖) (norm_pair_le N M) (by simp))
      (fun N N' M ↦ by
        ext x y
        simp only [map_add, Pi.add_apply, toAmplitude_cutoffAverage, add_mul, mul_add,
          integral_add (integrable_cutoffDipoleKernel_mul_toAmplitude_mul hε N M x y)
            (integrable_cutoffDipoleKernel_mul_toAmplitude_mul hε N' M x y)])
      (fun c N M ↦ by
        ext x y
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, toAmplitude_cutoffAverage, mul_assoc,
          mul_left_comm _ c, integral_const_mul])
      (fun N M M' ↦ by
        ext x y
        simp only [map_add, Pi.add_apply, toAmplitude_cutoffAverage, mul_add,
          integral_add (integrable_cutoffDipoleKernel_mul_toAmplitude_mul hε N M x y)
            (integrable_cutoffDipoleKernel_mul_toAmplitude_mul hε N M' x y)])
      (fun c N M ↦ by
        ext x y
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, toAmplitude_cutoffAverage,
          mul_left_comm _ c, integral_const_mul]))
    (|αbar| / (2 * Real.pi) * cutoffEmissionRate ε) fun N M ↦ by
      rw [LinearMap.mk₂_apply]
      exact norm_cutoffAverage_pair_le αbar hε N M

/-- The amplitude of the cut-off BFKL operator applied to `N`. -/
@[simp]
theorem toAmplitude_cutoffSmallXSystem_bfklKernel (αbar : ℝ) (hε : 0 < ε) (N : dipoleSpace) :
    toAmplitude ((cutoffSmallXSystem αbar hε).bfklKernel N) = fun x y ↦
      αbar / (2 * Real.pi) *
        ∫ z, cutoffDipoleKernel ε x y z * bfklBracket (toAmplitude N) x y z := by
  ext x y
  simp only [cutoffSmallXSystem, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    toAmplitude_cutoffAverage]

/-- The values of the cut-off BFKL operator applied to `N`, as a bounded continuous function. -/
@[simp]
theorem coe_cutoffSmallXSystem_bfklKernel_apply (αbar : ℝ) (hε : 0 < ε) (N : dipoleSpace)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ((cutoffSmallXSystem αbar hε).bfklKernel N :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ᵇ ℝ) (x, y) =
      αbar / (2 * Real.pi) *
        ∫ z, cutoffDipoleKernel ε x y z * bfklBracket (toAmplitude N) x y z := by
  rw [← toAmplitude_apply, toAmplitude_cutoffSmallXSystem_bfklKernel]

/-- The amplitude of the cut-off dipole pairing of `N` and `M`. -/
@[simp]
theorem toAmplitude_cutoffSmallXSystem_dipolePairing (αbar : ℝ) (hε : 0 < ε) (N M : dipoleSpace) :
    toAmplitude ((cutoffSmallXSystem αbar hε).dipolePairing N M) = fun x y ↦
      αbar / (2 * Real.pi) *
        ∫ z, cutoffDipoleKernel ε x y z * (toAmplitude N x z * toAmplitude M z y) := by
  ext x y
  rw [cutoffSmallXSystem, LinearMap.mkContinuous₂_apply, LinearMap.mk₂_apply,
    toAmplitude_cutoffAverage]

/-- The values of the cut-off dipole pairing of `N` and `M`, as a bounded continuous function. -/
@[simp]
theorem coe_cutoffSmallXSystem_dipolePairing_apply (αbar : ℝ) (hε : 0 < ε) (N M : dipoleSpace)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ((cutoffSmallXSystem αbar hε).dipolePairing N M :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ᵇ ℝ) (x, y) =
      αbar / (2 * Real.pi) *
        ∫ z, cutoffDipoleKernel ε x y z * (toAmplitude N x z * toAmplitude M z y) := by
  rw [← toAmplitude_apply, toAmplitude_cutoffSmallXSystem_dipolePairing]

/-- The operator norm of the cut-off BFKL operator is at most `3 |αbar| / (2 π)` times the total
emission rate, the factor `3` counting the two real terms and the virtual term. With
`SmallX.cutoffEmissionRate_le` this is at most `12 |αbar| (1 + 2 log⁺ (1 / (2 ε)))`. -/
theorem norm_cutoffSmallXSystem_bfklKernel_le (αbar : ℝ) (hε : 0 < ε) :
    ‖(cutoffSmallXSystem αbar hε).bfklKernel‖ ≤
      |αbar| / (2 * Real.pi) * (3 * cutoffEmissionRate ε) := by
  simp only [cutoffSmallXSystem]
  exact LinearMap.mkContinuous_norm_le _
    (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (cutoffEmissionRate_nonneg ε))) _

/-- The emission terms of the cut-off BFKL operator, without the virtual term, have operator norm at
most `2 |αbar| / (2 π)` times the total emission rate, the factor `2` counting the two daughter
dipoles. -/
theorem norm_cutoffSmallXSystem_bfklKernel_add_smul_one_le (αbar : ℝ) (hε : 0 < ε) :
    ‖(cutoffSmallXSystem αbar hε).bfklKernel +
        (αbar / (2 * Real.pi) * cutoffEmissionRate ε) • (1 : dipoleSpace →L[ℝ] dipoleSpace)‖ ≤
      |αbar| / (2 * Real.pi) * (2 * cutoffEmissionRate ε) := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by positivity) (mul_nonneg two_pos.le (cutoffEmissionRate_nonneg ε))) fun N ↦ ?_
  have hN : ((cutoffSmallXSystem αbar hε).bfklKernel +
      (αbar / (2 * Real.pi) * cutoffEmissionRate ε) • (1 : dipoleSpace →L[ℝ] dipoleSpace)) N =
      cutoffAverage αbar hε (fun x y z ↦ toAmplitude N x z + toAmplitude N z y)
        ((uniformContinuous_daughter_left N).add (uniformContinuous_daughter_right N)) (2 * ‖N‖)
        (fun x y z ↦ (norm_add_le_of_le (norm_toAmplitude_apply_le N x z)
          (norm_toAmplitude_apply_le N z y)).trans_eq (two_mul _).symm) (by simp) := by
    ext x y
    rcases eq_or_ne x y with rfl | hxy
    · simp
    have hb (z : EuclideanSpace ℝ (Fin 2)) : toAmplitude N x z + toAmplitude N z y =
        bfklBracket (toAmplitude N) x y z + toAmplitude N x y := by
      rw [bfklBracket_def, sub_add_cancel]
    simp only [toAmplitude_cutoffAverage, hb, mul_add]
    rw [integral_add (integrable_cutoffDipoleKernel_mul_bfklBracket hε N x y)
      ((integrable_cutoffDipoleKernel hε x y).mul_const _), integral_mul_const,
      integral_cutoffDipoleKernel ε hxy]
    simp only [add_apply, smul_apply, one_apply_eq_self, map_add, map_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, toAmplitude_cutoffSmallXSystem_bfklKernel]
    ring
  rw [hN]
  exact (norm_cutoffAverage_le ..).trans_eq (by ring)

/-- The norm of the cut-off dipole pairing is at most `|αbar| / (2 π)` times the total emission
rate. With `SmallX.cutoffEmissionRate_le` this is at most
`4 |αbar| (1 + 2 log⁺ (1 / (2 ε)))`. -/
theorem norm_cutoffSmallXSystem_dipolePairing_le (αbar : ℝ) (hε : 0 < ε) :
    ‖(cutoffSmallXSystem αbar hε).dipolePairing‖ ≤
      |αbar| / (2 * Real.pi) * cutoffEmissionRate ε := by
  simp only [cutoffSmallXSystem]
  exact LinearMap.mkContinuous₂_norm_le _
    (mul_nonneg (by positivity) (cutoffEmissionRate_nonneg ε)) _

/-- **The Balitsky-Kovchegov right-hand side.** The abstract right-hand side of the cut-off system
is `αbar / (2 π)` times the integral of the cut-off kernel against the bracket
`N x z + N z y - N x y - N x z N z y`. -/
@[simp]
theorem toAmplitude_bkRhs_cutoffSmallXSystem (αbar : ℝ) (hε : 0 < ε) (N : dipoleSpace) :
    toAmplitude (bkRhs (cutoffSmallXSystem αbar hε) N) = fun x y ↦
      αbar / (2 * Real.pi) * ∫ z, cutoffDipoleKernel ε x y z *
        (bfklBracket (toAmplitude N) x y z - toAmplitude N x z * toAmplitude N z y) := by
  ext x y
  simp only [bkRhs, map_sub, Pi.sub_apply, toAmplitude_cutoffSmallXSystem_bfklKernel,
    toAmplitude_cutoffSmallXSystem_dipolePairing, mul_sub,
    integral_sub (integrable_cutoffDipoleKernel_mul_bfklBracket hε N x y)
      (integrable_cutoffDipoleKernel_mul_toAmplitude_mul hε N N x y)]

/-- The values of the cut-off Balitsky-Kovchegov right-hand side, as a bounded continuous
function. -/
@[simp]
theorem coe_bkRhs_cutoffSmallXSystem_apply (αbar : ℝ) (hε : 0 < ε) (N : dipoleSpace)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ((bkRhs (cutoffSmallXSystem αbar hε) N : dipoleSpace) :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) →ᵇ ℝ) (x, y) =
      αbar / (2 * Real.pi) * ∫ z, cutoffDipoleKernel ε x y z *
        (bfklBracket (toAmplitude N) x y z - toAmplitude N x z * toAmplitude N z y) := by
  rw [← toAmplitude_apply, toAmplitude_bkRhs_cutoffSmallXSystem]

/-- On non-negative amplitudes the Balitsky-Kovchegov right-hand side is at most that of the linear
BFKL equation: the simultaneous scattering of the two daughter dipoles slows the evolution. -/
theorem bkRhs_cutoffSmallXSystem_le_bfklKernel {αbar : ℝ} (hα : 0 ≤ αbar) (hε : 0 < ε)
    {N : dipoleSpace} (hN : 0 ≤ N) :
    bkRhs (cutoffSmallXSystem αbar hε) N ≤ (cutoffSmallXSystem αbar hε).bfklKernel N := by
  rw [dipoleSpace.nonneg_iff] at hN
  refine sub_le_self _ (dipoleSpace.nonneg_iff.2 fun x y ↦ ?_)
  rw [toAmplitude_cutoffSmallXSystem_dipolePairing]
  exact mul_nonneg (by positivity) (integral_nonneg fun z ↦
    mul_nonneg (cutoffDipoleKernel_nonneg ε x y z) (mul_nonneg (hN x z) (hN z y)))

/-- **Removal of the cut-off.** At every pair of endpoints where the BFKL integrand of `N` is
integrable, the cut-off BFKL operator converges to the leading-order operator
`SmallX.bfklOperator` as `ε → 0⁺`. Integrability holds, for instance, when `N` is Hölder continuous
near the endpoints (`SmallX.integrable_dipoleKernel_mul_bfklBracket`). -/
theorem tendsto_toAmplitude_cutoffSmallXSystem_bfklKernel (αbar : ℝ) (N : dipoleSpace)
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hN : Integrable fun z ↦ dipoleKernel x y z * bfklBracket (toAmplitude N) x y z) :
    Tendsto
      (fun ε : Ioi (0 : ℝ) ↦ toAmplitude ((cutoffSmallXSystem αbar ε.property).bfklKernel N) x y)
      (comap (↑) (𝓝 (0 : ℝ))) (𝓝 (bfklOperator αbar (toAmplitude N) x y)) := by
  simp only [toAmplitude_cutoffSmallXSystem_bfklKernel, bfklOperator_def]
  exact ((tendsto_integral_cutoffDipoleKernel_mul hN).const_mul _).comp tendsto_comap

/-- **The BFKL operator on large dipoles.** If the amplitude `N` tends to `c` for large dipoles, the
cut-off BFKL operator applied to `N` tends to `Γ c`, with `Γ` the emission rate of the parent
dipole. -/
theorem tendsto_toAmplitude_bfklKernel_largeDipoles (αbar : ℝ) (hε : 0 < ε) {N : dipoleSpace}
    {c : ℝ} (hN : Tendsto (fun p ↦ toAmplitude N p.1 p.2) largeDipoles (𝓝 c)) :
    Tendsto (fun p ↦ toAmplitude ((cutoffSmallXSystem αbar hε).bfklKernel N) p.1 p.2)
      largeDipoles (𝓝 (αbar / (2 * Real.pi) * cutoffEmissionRate ε * c)) := by
  have hcoord (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
      toAmplitude ((cutoffSmallXSystem αbar hε).bfklKernel N) p.1 p.2 = αbar / (2 * Real.pi) *
        ∫ u, emissionProfile ε u *
          bfklBracket (toAmplitude N) p.1 p.2 (emissionPoint p.1 p.2 u) := by
    simp only [toAmplitude_cutoffSmallXSystem_bfklKernel]
    rw [integral_cutoffDipoleKernel_mul]
    intro h
    simp [bfklBracket_def, ← h]
  simp only [hcoord, mul_assoc, cutoffEmissionRate_def, ← integral_mul_const]
  refine (tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ emissionProfile ε u * (3 * ‖N‖)) (.of_forall fun p ↦ ?_)
    (.of_forall fun p ↦ .of_forall fun u ↦ ?_) ((integrable_emissionProfile hε).mul_const _)
    ?_).const_mul _
  · exact (measurable_emissionProfile ε).aestronglyMeasurable.mul
      ((uniformContinuous_bfklBracket_toAmplitude N).continuous.comp
        ((Continuous.prodMk_right p).comp (continuous_emissionPoint p.1 p.2))).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (emissionProfile_nonneg ε u)]
    exact mul_le_mul_of_nonneg_left (norm_bfklBracket_toAmplitude_le N _ _ _)
      (emissionProfile_nonneg ε u)
  · have hsize : Tendsto (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖p.1 - p.2‖) largeDipoles atTop := tendsto_largeDipoles_iff.1 tendsto_id
    filter_upwards [Measure.ae_ne volume (0 : ℂ), Measure.ae_ne volume (1 : ℂ)] with u h₀ h₁
    have hl : Tendsto (fun p ↦ (p.1, emissionPoint p.1 p.2 u)) largeDipoles largeDipoles :=
      tendsto_largeDipoles_iff.2 (tendsto_norm_sub_emissionPoint_atTop hsize h₀)
    have hr : Tendsto (fun p ↦ (emissionPoint p.1 p.2 u, p.2)) largeDipoles largeDipoles :=
      tendsto_largeDipoles_iff.2 (tendsto_norm_emissionPoint_sub_atTop hsize h₁)
    simpa [bfklBracket_def] using
      (((hN.comp hl).add (hN.comp hr)).sub hN).const_mul (emissionProfile ε u)

end SmallX
end QFT
end EpsilonEridani
