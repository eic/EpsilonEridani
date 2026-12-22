/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Regions.Scaling
public import EpsilonEridani.Relativity.LightConeBasis
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Pow.AsymptoticsExtensions

/-!
# Longitudinal boosts of a scaling

A boost of rapidity `ψ` along the axis of a light-cone basis multiplies the plus component of a
momentum by `e^ψ`, its minus component by `e^{-ψ}`, and leaves its transverse part unchanged. A
boost of fixed rapidity therefore preserves every scaling: the constants `e^{±ψ}` are absorbed in
the constants of the order relations. A boost whose rapidity grows like `r log (1 / lam)` as the
power-counting parameter `lam` tends to zero, so that `e^ψ ≍ lam ^ (-r)`, does not: it maps a
momentum of scaling `(a, b, c)` to one of scaling `(a - r, b + r, c)`, the *boost* `s.boost r` of
the scaling. In this sense the collinear scalings are frame dependent: the collinear scaling
`(0, 2, 1)` is the boost by `1` of the soft scaling `(1, 1, 1)`, so a collinear momentum boosted
by the rapidity `log lam` has soft components, while the boost by `-log lam` does not make it soft.
The sum `a + b` and the transverse exponent `c` are invariant, hence so are the virtuality exponent
`min (a + b) (2 c)`, the measure exponent `a + b + (d - 2) * c`, and membership of the Glauber set
`{(a, b, 1) | a + b > 2}`; in particular no boost of the soft scaling is a Glauber scaling,
however large its rapidity.

The transport of a scaling is stated for any family of momenta whose light-cone components are
related to those of the original family as above (`hasScaling_boost_iff`), and specialised to the
rescaling `LinearMap.BilinForm.LightConeBasis.rescaleMap` of an abstract light-cone basis and to
the Lorentz boosts along a coordinate axis of Minkowski space.

## Main definitions

* `Scaling.boost r s`: the scaling `(a - r, b + r, c)` of the boost of a momentum of scaling
  `s = (a, b, c)` by a rapidity `r log (1 / lam)`.

## Main results

* `Scaling.virtExp_boost`, `Scaling.measureExp_boost`, `Scaling.boost_mem_glauber_iff`: the
  virtuality exponent, measure exponent and Glauber set are boost invariant;
  `Scaling.soft_boost_notMem_glauber`: no boost of the soft scaling is Glauber.
* `Scaling.boost_injective`, `Scaling.boost_inj`, `Scaling.boost_le_boost_iff`,
  `Scaling.boost_inf`, `Scaling.boost_sup`: a boost is injective and preserves the order and the
  lattice operations on scalings.
* `Scaling.boost_eq_self_iff`: no scaling is invariant under a boost by `r ≠ 0`.
* `Scaling.soft_boost_one`, `Scaling.soft_boost_neg_one`: the two collinear scalings are boosts of
  the soft scaling.
* `hasScalingLE_boost_iff`, `hasScaling_boost_iff`: a family of momenta whose plus and minus
  components are rescaled by `ρ lam ≍ lam ^ (-r)` and `(ρ lam)⁻¹` has the boosted scaling exactly
  when the original family has the original one; `hasScalingLE_boost_rescaleMap_iff`,
  `hasScaling_boost_rescaleMap_iff` for the rescaling of a light-cone basis, and
  `hasScalingLE_rescaleMap_iff`, `hasScaling_rescaleMap_iff` for a fixed rescaling, which
  preserves every scaling.
* `HasScaling.hasScaling_iff_eq_boost`, `HasScaling.not_hasScaling_of_boost_of_ne_zero`: for
  `Q ≠ 0` the boosted family has no scaling other than the boosted one, so a boost by `r ≠ 0`
  preserves no scaling.
* `hasScalingLE_boost_minkowskiAxis_boost_iff`, `hasScaling_boost_minkowskiAxis_boost_iff`: the
  same for the Lorentz boosts with speed `β lam` along a coordinate axis of Minkowski space, with
  `e^{-artanh (β lam)} ≍ lam ^ (-r)`; `hasScalingLE_boost_minkowskiAxis_inv_boost_tanh_iff`,
  `hasScaling_boost_minkowskiAxis_inv_boost_tanh_iff` for the inverse boosts of rapidity `ψ lam`
  with `e^{ψ lam} ≍ lam ^ (-r)`; `hasScalingLE_minkowskiAxis_boost_iff`,
  `hasScaling_minkowskiAxis_boost_iff`, `hasScalingLE_minkowskiAxis_inv_boost_iff` and
  `hasScaling_minkowskiAxis_inv_boost_iff`: a fixed boost, or its inverse, preserves every scaling.
* `hasScaling_soft_minkowskiAxis_inv_boost_tanh_log_iff` and
  `not_hasScaling_soft_minkowskiAxis_inv_boost_tanh_neg_log`: boosting a collinear momentum by the
  rapidity `log lam` gives a soft momentum, and boosting it by `-log lam` does not.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), §5.5 and
  §5.8.
-/

public section

open Filter Topology Asymptotics LinearMap.BilinForm

namespace EpsilonEridani
namespace QFT
namespace PerturbationTheory
namespace Infrared

namespace Scaling

/-- The *boost* of the scaling `s = (a, b, c)` by `r`, the scaling `(a - r, b + r, c)`. A boost
along the light-cone axis of rapidity `ψ` with `e^ψ ≍ lam ^ (-r)`, for instance
`ψ = r log (1 / lam)`, multiplies the plus component by `e^ψ` and the minus component by
`e^{-ψ}`, so it maps a momentum of scaling `s` to one of scaling `s.boost r`
(`hasScaling_boost_iff`). -/
def boost (r : ℝ) (s : Scaling) : Scaling := ⟨s.plus - r, s.minus + r, s.transverse⟩

@[simp] theorem boost_plus (r : ℝ) (s : Scaling) : (s.boost r).plus = s.plus - r := (rfl)
@[simp] theorem boost_minus (r : ℝ) (s : Scaling) : (s.boost r).minus = s.minus + r := (rfl)
@[simp] theorem boost_transverse (r : ℝ) (s : Scaling) :
    (s.boost r).transverse = s.transverse := (rfl)

@[simp]
theorem boost_zero (s : Scaling) : s.boost 0 = s := by
  ext <;> simp

/-- Boosts compose by adding their parameters. -/
@[simp]
theorem boost_boost (s : Scaling) (r r' : ℝ) : (s.boost r).boost r' = s.boost (r + r') := by
  ext <;> simp [sub_sub, add_assoc]

/-- No scaling is invariant under a boost whose rapidity grows like `r log (1 / lam)` with
`r ≠ 0`. -/
@[simp]
theorem boost_eq_self_iff {s : Scaling} {r : ℝ} : s.boost r = s ↔ r = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ s.boost_zero⟩
  simpa using congrArg Scaling.plus h

/-- A boost by `r` is injective: it is undone by the boost by `-r`. -/
theorem boost_injective (r : ℝ) : Function.Injective (boost r) := fun s t h => by
  simpa using congrArg (boost (-r)) h

/-- Two scalings have the same boost by `r` exactly when they are equal. -/
@[simp]
theorem boost_inj {s t : Scaling} {r : ℝ} : s.boost r = t.boost r ↔ s = t :=
  (boost_injective r).eq_iff

/-- **A boost preserves the order on scalings**: `s.boost r ≤ t.boost r` exactly when `s ≤ t`. -/
@[simp]
theorem boost_le_boost_iff {s t : Scaling} {r : ℝ} : s.boost r ≤ t.boost r ↔ s ≤ t := by
  simp only [le_def, boost_plus, boost_minus, boost_transverse, sub_le_sub_iff_right,
    add_le_add_iff_right]

/-- A boost commutes with the componentwise minimum of scalings. -/
@[simp]
theorem boost_inf (s t : Scaling) (r : ℝ) : (s ⊓ t).boost r = s.boost r ⊓ t.boost r := by
  ext <;> simp [min_sub_sub_right, min_add_add_right]

/-- A boost commutes with the componentwise maximum of scalings. -/
@[simp]
theorem boost_sup (s t : Scaling) (r : ℝ) : (s ⊔ t).boost r = s.boost r ⊔ t.boost r := by
  ext <;> simp [max_sub_sub_right, max_add_add_right]

/-- **The virtuality exponent is boost invariant**, since a boost preserves the sum `a + b` of the
longitudinal exponents and the transverse exponent `c`. -/
@[simp]
theorem virtExp_boost (s : Scaling) (r : ℝ) : (s.boost r).virtExp = s.virtExp := by
  simp only [virtExp_def, boost_plus, boost_minus, boost_transverse, sub_add_add_cancel]

/-- The measure exponent is boost invariant in every spacetime dimension. -/
@[simp]
theorem measureExp_boost (s : Scaling) (r d : ℝ) :
    (s.boost r).measureExp d = s.measureExp d := by
  simp only [measureExp_def, boost_plus, boost_minus, boost_transverse, sub_add_add_cancel]

/-- **The Glauber set is boost invariant.** -/
theorem boost_mem_glauber_iff {s : Scaling} {r : ℝ} : s.boost r ∈ glauber ↔ s ∈ glauber := by
  simp only [mem_glauber, boost_plus, boost_minus, boost_transverse, sub_add_add_cancel]

/-- **No boost of the soft scaling is a Glauber scaling**: the boosts of `(1, 1, 1)` all have
`a + b = 2`. -/
theorem soft_boost_notMem_glauber (r : ℝ) : soft.boost r ∉ glauber := by
  rw [boost_mem_glauber_iff]
  exact soft_notMem_glauber

/-- The collinear scaling `(0, 2, 1)` is the boost of the soft scaling `(1, 1, 1)` by `1`. -/
@[simp]
theorem soft_boost_one : soft.boost 1 = collinearPlus := by
  ext <;> norm_num

/-- The collinear scaling `(2, 0, 1)` is the boost of the soft scaling `(1, 1, 1)` by `-1`. -/
@[simp]
theorem soft_boost_neg_one : soft.boost (-1) = collinearMinus := by
  ext <;> norm_num

/-- The boost of the collinear scaling `(0, 2, 1)` by `-1` is the soft scaling. -/
@[simp]
theorem collinearPlus_boost_neg_one : collinearPlus.boost (-1) = soft := by
  ext <;> norm_num

/-- The boost of the collinear scaling `(2, 0, 1)` by `1` is the soft scaling. -/
@[simp]
theorem collinearMinus_boost_one : collinearMinus.boost 1 = soft := by
  ext <;> norm_num

end Scaling

section Boost

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
  {L : LightConeBasis B} {s t : Scaling} {Q r : ℝ} {k k' : ℝ → V} {ρ : ℝ → ℝ}

/-- The boost relations between the light-cone components of `k'` and of `k`, with factor `ρ`,
can be inverted: those of `k` are obtained from those of `k'` with the factor `ρ⁻¹`. -/
private theorem boost_relations_symm (hρ : ρ =Θ[𝓝[>] 0] fun lam => lam ^ (-r))
    (hplus : ∀ᶠ lam in 𝓝[>] 0, L.plus (k' lam) = ρ lam * L.plus (k lam))
    (hminus : ∀ᶠ lam in 𝓝[>] 0, L.minus (k' lam) = (ρ lam)⁻¹ * L.minus (k lam)) :
    (fun lam => (ρ lam)⁻¹) =Θ[𝓝[>] 0] (fun lam => lam ^ (-(-r))) ∧
      (∀ᶠ lam in 𝓝[>] 0, L.plus (k lam) = (ρ lam)⁻¹ * L.plus (k' lam)) ∧
      ∀ᶠ lam in 𝓝[>] 0, L.minus (k lam) = (ρ lam)⁻¹⁻¹ * L.minus (k' lam) := by
  have hne : ∀ᶠ lam in 𝓝[>] 0, ρ lam ≠ 0 := by
    filter_upwards [hρ.eq_zero_iff, self_mem_nhdsWithin] with lam h (hlam : 0 < lam)
    exact fun h0 => (Real.rpow_pos_of_pos hlam (-r)).ne' (h.1 h0)
  refine ⟨by simpa only [neg_neg] using hρ.inv_rpow_neg_nhdsGT_zero, ?_, ?_⟩
  · filter_upwards [hplus, hne] with lam h h0
    rw [h, inv_mul_cancel_left₀ h0]
  · filter_upwards [hminus, hne] with lam h h0
    rw [h, inv_inv, mul_inv_cancel_left₀ h0]

/-- One direction of `hasScalingLE_boost_iff`. -/
private theorem HasScalingLE.boost (h : HasScalingLE L s Q k)
    (hρ : ρ =Θ[𝓝[>] 0] fun lam => lam ^ (-r))
    (hplus : ∀ᶠ lam in 𝓝[>] 0, L.plus (k' lam) = ρ lam * L.plus (k lam))
    (hminus : ∀ᶠ lam in 𝓝[>] 0, L.minus (k' lam) = (ρ lam)⁻¹ * L.minus (k lam))
    (htr : ∀ᶠ lam in 𝓝[>] 0, B (L.transverseProj (k' lam)) (L.transverseProj (k' lam)) =
      B (L.transverseProj (k lam)) (L.transverseProj (k lam))) :
    HasScalingLE L (s.boost r) Q k' where
  plus := by
    rw [Scaling.boost_plus, sub_eq_add_neg, add_comm s.plus]
    exact (hρ.isBigO.mul h.plus).congr' (hplus.mono fun _ h => h.symm)
      (Real.rpow_mul_const_mul_rpow_eventuallyEq_nhdsGT_zero _ _ _)
  minus := by
    rw [Scaling.boost_minus, add_comm s.minus]
    exact (hρ.inv_rpow_neg_nhdsGT_zero.isBigO.mul h.minus).congr' (hminus.mono fun _ h => h.symm)
      (Real.rpow_mul_const_mul_rpow_eventuallyEq_nhdsGT_zero _ _ _)
  transverse := h.transverse.congr' (htr.mono fun _ h => h.symm) .rfl

/-- One direction of `hasScaling_boost_iff`. -/
private theorem HasScaling.boost (h : HasScaling L s Q k)
    (hρ : ρ =Θ[𝓝[>] 0] fun lam => lam ^ (-r))
    (hplus : ∀ᶠ lam in 𝓝[>] 0, L.plus (k' lam) = ρ lam * L.plus (k lam))
    (hminus : ∀ᶠ lam in 𝓝[>] 0, L.minus (k' lam) = (ρ lam)⁻¹ * L.minus (k lam))
    (htr : ∀ᶠ lam in 𝓝[>] 0, B (L.transverseProj (k' lam)) (L.transverseProj (k' lam)) =
      B (L.transverseProj (k lam)) (L.transverseProj (k lam))) :
    HasScaling L (s.boost r) Q k' where
  plus := by
    rw [Scaling.boost_plus, sub_eq_add_neg, add_comm s.plus]
    exact EventuallyEq.trans_isTheta hplus <| (hρ.mul h.plus).trans_eventuallyEq
      (Real.rpow_mul_const_mul_rpow_eventuallyEq_nhdsGT_zero _ _ _)
  minus := by
    rw [Scaling.boost_minus, add_comm s.minus]
    exact EventuallyEq.trans_isTheta hminus <|
      (hρ.inv_rpow_neg_nhdsGT_zero.mul h.minus).trans_eventuallyEq
        (Real.rpow_mul_const_mul_rpow_eventuallyEq_nhdsGT_zero _ _ _)
  transverse := EventuallyEq.trans_isTheta htr h.transverse

/-- **A boost maps a bound by the scaling `s` to a bound by its boost.** Let the momenta `k' lam`
have plus components `ρ lam` times, and minus components `(ρ lam)⁻¹` times, those of `k lam`, and
the same transverse squares `k_T · k_T`, where `ρ lam ≍ lam ^ (-r)` as `lam → 0⁺`: for instance
`k' lam` is the boost of `k lam` along the axis with rapidity `r log (1 / lam)`, possibly followed
by a rotation about the axis. Then `k'` is bounded by `s.boost r = (a - r, b + r, c)` exactly when
`k` is bounded by `s = (a, b, c)`. -/
theorem hasScalingLE_boost_iff (hρ : ρ =Θ[𝓝[>] 0] fun lam => lam ^ (-r))
    (hplus : ∀ᶠ lam in 𝓝[>] 0, L.plus (k' lam) = ρ lam * L.plus (k lam))
    (hminus : ∀ᶠ lam in 𝓝[>] 0, L.minus (k' lam) = (ρ lam)⁻¹ * L.minus (k lam))
    (htr : ∀ᶠ lam in 𝓝[>] 0, B (L.transverseProj (k' lam)) (L.transverseProj (k' lam)) =
      B (L.transverseProj (k lam)) (L.transverseProj (k lam))) :
    HasScalingLE L (s.boost r) Q k' ↔ HasScalingLE L s Q k := by
  refine ⟨fun h => ?_, fun h => h.boost hρ hplus hminus htr⟩
  obtain ⟨hρ', hplus', hminus'⟩ := boost_relations_symm hρ hplus hminus
  simpa using h.boost hρ' hplus' hminus' (htr.mono fun _ h => h.symm)

/-- **A boost maps a momentum of scaling `s` to one of the boosted scaling.** Let the momenta
`k' lam` have plus components `ρ lam` times, and minus components `(ρ lam)⁻¹` times, those of
`k lam`, and the same transverse squares `k_T · k_T`, where `ρ lam ≍ lam ^ (-r)` as `lam → 0⁺`:
for instance `k' lam` is the boost of `k lam` along the axis with rapidity `r log (1 / lam)`,
possibly followed by a rotation about the axis. Then `k'` has scaling
`s.boost r = (a - r, b + r, c)` exactly when `k` has scaling `s = (a, b, c)`. -/
theorem hasScaling_boost_iff (hρ : ρ =Θ[𝓝[>] 0] fun lam => lam ^ (-r))
    (hplus : ∀ᶠ lam in 𝓝[>] 0, L.plus (k' lam) = ρ lam * L.plus (k lam))
    (hminus : ∀ᶠ lam in 𝓝[>] 0, L.minus (k' lam) = (ρ lam)⁻¹ * L.minus (k lam))
    (htr : ∀ᶠ lam in 𝓝[>] 0, B (L.transverseProj (k' lam)) (L.transverseProj (k' lam)) =
      B (L.transverseProj (k lam)) (L.transverseProj (k lam))) :
    HasScaling L (s.boost r) Q k' ↔ HasScaling L s Q k := by
  refine ⟨fun h => ?_, fun h => h.boost hρ hplus hminus htr⟩
  obtain ⟨hρ', hplus', hminus'⟩ := boost_relations_symm hρ hplus hminus
  simpa using h.boost hρ' hplus' hminus' (htr.mono fun _ h => h.symm)

/-- **The boosted momenta have only the boosted scaling.** Let `k'` be related to `k` as in
`hasScaling_boost_iff`, with factor `ρ lam ≍ lam ^ (-r)`, and let `k` have scaling `s`. If
`Q ≠ 0`, then `k'` has scaling `t` exactly when `t = s.boost r`. -/
theorem HasScaling.hasScaling_iff_eq_boost (h : HasScaling L s Q k) (hQ : Q ≠ 0)
    (hρ : ρ =Θ[𝓝[>] 0] fun lam => lam ^ (-r))
    (hplus : ∀ᶠ lam in 𝓝[>] 0, L.plus (k' lam) = ρ lam * L.plus (k lam))
    (hminus : ∀ᶠ lam in 𝓝[>] 0, L.minus (k' lam) = (ρ lam)⁻¹ * L.minus (k lam))
    (htr : ∀ᶠ lam in 𝓝[>] 0, B (L.transverseProj (k' lam)) (L.transverseProj (k' lam)) =
      B (L.transverseProj (k lam)) (L.transverseProj (k lam))) :
    HasScaling L t Q k' ↔ t = s.boost r :=
  ((hasScaling_boost_iff hρ hplus hminus htr).2 h).hasScaling_iff hQ

/-- **A boost by `r ≠ 0` preserves no scaling.** Let `k'` be related to `k` as in
`hasScaling_boost_iff`, with factor `ρ lam ≍ lam ^ (-r)` and `r ≠ 0`, and let `k` have scaling
`s`. If `Q ≠ 0`, then `k'` does not have scaling `s`. -/
theorem HasScaling.not_hasScaling_of_boost_of_ne_zero (h : HasScaling L s Q k) (hQ : Q ≠ 0)
    (hr : r ≠ 0)
    (hρ : ρ =Θ[𝓝[>] 0] fun lam => lam ^ (-r))
    (hplus : ∀ᶠ lam in 𝓝[>] 0, L.plus (k' lam) = ρ lam * L.plus (k lam))
    (hminus : ∀ᶠ lam in 𝓝[>] 0, L.minus (k' lam) = (ρ lam)⁻¹ * L.minus (k lam))
    (htr : ∀ᶠ lam in 𝓝[>] 0, B (L.transverseProj (k' lam)) (L.transverseProj (k' lam)) =
      B (L.transverseProj (k lam)) (L.transverseProj (k lam))) :
    ¬HasScaling L s Q k' := by
  rw [h.hasScaling_iff_eq_boost hQ hρ hplus hminus htr, eq_comm, Scaling.boost_eq_self_iff]
  exact hr

/-- The rescaling `LightConeBasis.rescaleMap (ρ lam)` along the axis of a light-cone basis, with
`ρ lam ≍ lam ^ (-r)`, maps the momenta bounded by `s` to those bounded by `s.boost r`. -/
theorem hasScalingLE_boost_rescaleMap_iff {ρ : ℝ → ℝˣ}
    (hρ : (fun lam => (ρ lam : ℝ)) =Θ[𝓝[>] 0] fun lam => lam ^ (-r)) :
    HasScalingLE L (s.boost r) Q (fun lam => L.rescaleMap (ρ lam) (k lam)) ↔
      HasScalingLE L s Q k :=
  hasScalingLE_boost_iff hρ (.of_forall fun _ => L.plus_rescaleMap _ _)
    (.of_forall fun _ => by simp) (.of_forall fun _ => by rw [L.transverseProj_rescaleMap])

/-- The rescaling `LightConeBasis.rescaleMap (ρ lam)` along the axis of a light-cone basis, with
`ρ lam ≍ lam ^ (-r)`, maps the momenta of scaling `s` to those of scaling `s.boost r`. -/
theorem hasScaling_boost_rescaleMap_iff {ρ : ℝ → ℝˣ}
    (hρ : (fun lam => (ρ lam : ℝ)) =Θ[𝓝[>] 0] fun lam => lam ^ (-r)) :
    HasScaling L (s.boost r) Q (fun lam => L.rescaleMap (ρ lam) (k lam)) ↔
      HasScaling L s Q k :=
  hasScaling_boost_iff hρ (.of_forall fun _ => L.plus_rescaleMap _ _)
    (.of_forall fun _ => by simp) (.of_forall fun _ => by rw [L.transverseProj_rescaleMap])

/-- **Every bound by a scaling is invariant under a fixed rescaling** `LightConeBasis.rescaleMap c`
along the axis of a light-cone basis: the constants `c` and `c⁻¹` are absorbed in the order
relations. -/
@[simp]
theorem hasScalingLE_rescaleMap_iff (c : ℝˣ) :
    HasScalingLE L s Q (fun lam => L.rescaleMap c (k lam)) ↔ HasScalingLE L s Q k := by
  simpa using hasScalingLE_boost_rescaleMap_iff (L := L) (s := s) (Q := Q) (k := k) (r := 0)
    (ρ := fun _ => c) (by simp)

/-- **Every scaling is invariant under a fixed rescaling** `LightConeBasis.rescaleMap c` along the
axis of a light-cone basis: the constants `c` and `c⁻¹` are absorbed in the order relations. -/
@[simp]
theorem hasScaling_rescaleMap_iff (c : ℝˣ) :
    HasScaling L s Q (fun lam => L.rescaleMap c (k lam)) ↔ HasScaling L s Q k := by
  simpa using hasScaling_boost_rescaleMap_iff (L := L) (s := s) (Q := Q) (k := k) (r := 0)
    (ρ := fun _ => c) (by simp)

end Boost

section Minkowski

open LinearMap.BilinForm.LightConeBasis

variable {d : ℕ} {s : Scaling} {Q r : ℝ} {β ψ : ℝ → ℝ} {k : ℝ → Lorentz.Vector d}

/-- **Boosting along a coordinate axis.** The Lorentz boosts with speed `β lam`, `|β lam| < 1`,
along the spatial axis `i`, which multiply the plus components along the axis by
`e^{-artanh (β lam)}`, with `e^{-artanh (β lam)} ≍ lam ^ (-r)` as `lam → 0⁺`, map the momenta
bounded by the scaling `s` in the light-cone basis of that axis to those bounded by `s.boost r`. -/
theorem hasScalingLE_boost_minkowskiAxis_boost_iff (i : Fin d) (hβ : ∀ lam, |β lam| < 1)
    (hρ : (fun lam => Real.exp (-Real.artanh (β lam))) =Θ[𝓝[>] 0] fun lam => lam ^ (-r)) :
    HasScalingLE (minkowskiAxis i) (s.boost r) Q
        (fun lam => LorentzGroup.boost i (β lam) (hβ lam) • k lam) ↔
      HasScalingLE (minkowskiAxis i) s Q k :=
  hasScalingLE_boost_iff hρ (.of_forall fun _ => minkowskiAxis_plus_boost _ _ _)
    (.of_forall fun _ => by rw [minkowskiAxis_minus_boost, Real.exp_neg, inv_inv])
    (.of_forall fun _ => by rw [minkowskiAxis_transverseProj_boost])

/-- **Boosting along a coordinate axis.** The Lorentz boosts with speed `β lam`, `|β lam| < 1`,
along the spatial axis `i`, which multiply the plus components along the axis by
`e^{-artanh (β lam)}`, with `e^{-artanh (β lam)} ≍ lam ^ (-r)` as `lam → 0⁺`, map the momenta of
scaling `s` in the light-cone basis of that axis to those of scaling `s.boost r`. -/
theorem hasScaling_boost_minkowskiAxis_boost_iff (i : Fin d) (hβ : ∀ lam, |β lam| < 1)
    (hρ : (fun lam => Real.exp (-Real.artanh (β lam))) =Θ[𝓝[>] 0] fun lam => lam ^ (-r)) :
    HasScaling (minkowskiAxis i) (s.boost r) Q
        (fun lam => LorentzGroup.boost i (β lam) (hβ lam) • k lam) ↔
      HasScaling (minkowskiAxis i) s Q k :=
  hasScaling_boost_iff hρ (.of_forall fun _ => minkowskiAxis_plus_boost _ _ _)
    (.of_forall fun _ => by rw [minkowskiAxis_minus_boost, Real.exp_neg, inv_inv])
    (.of_forall fun _ => by rw [minkowskiAxis_transverseProj_boost])

/-- **Boosting along a coordinate axis, by rapidity.** The inverse Lorentz boosts of rapidity
`ψ lam` along the spatial axis `i`, which raise rapidities along the axis by `ψ lam`, with
`e^{ψ lam} ≍ lam ^ (-r)` as `lam → 0⁺`, map the momenta bounded by the scaling `s` in the
light-cone basis of that axis to those bounded by `s.boost r`. -/
theorem hasScalingLE_boost_minkowskiAxis_inv_boost_tanh_iff (i : Fin d)
    (hψ : (fun lam => Real.exp (ψ lam)) =Θ[𝓝[>] 0] fun lam => lam ^ (-r)) :
    HasScalingLE (minkowskiAxis i) (s.boost r) Q
        (fun lam => (LorentzGroup.boost i (Real.tanh (ψ lam)) (Real.abs_tanh_lt_one _))⁻¹ •
          k lam) ↔
      HasScalingLE (minkowskiAxis i) s Q k := by
  simp only [LorentzGroup.boost_inverse]
  exact hasScalingLE_boost_minkowskiAxis_boost_iff i _ <| by
    simpa only [Real.artanh_neg_eq_neg_artanh, Real.artanh_tanh, neg_neg] using hψ

/-- **Boosting along a coordinate axis, by rapidity.** The inverse Lorentz boosts of rapidity
`ψ lam` along the spatial axis `i`, which raise rapidities along the axis by `ψ lam`, with
`e^{ψ lam} ≍ lam ^ (-r)` as `lam → 0⁺`, map the momenta of scaling `s` in the light-cone basis of
that axis to those of scaling `s.boost r`. -/
theorem hasScaling_boost_minkowskiAxis_inv_boost_tanh_iff (i : Fin d)
    (hψ : (fun lam => Real.exp (ψ lam)) =Θ[𝓝[>] 0] fun lam => lam ^ (-r)) :
    HasScaling (minkowskiAxis i) (s.boost r) Q
        (fun lam => (LorentzGroup.boost i (Real.tanh (ψ lam)) (Real.abs_tanh_lt_one _))⁻¹ •
          k lam) ↔
      HasScaling (minkowskiAxis i) s Q k := by
  simp only [LorentzGroup.boost_inverse]
  exact hasScaling_boost_minkowskiAxis_boost_iff i _ <| by
    simpa only [Real.artanh_neg_eq_neg_artanh, Real.artanh_tanh, neg_neg] using hψ

/-- **Every bound by a scaling is invariant under a fixed boost** along the axis: the Lorentz boost
with speed `β`, `|β| < 1`, along the spatial axis `i` rescales the plus and minus components by the
constants `e^{∓ artanh β}`, which are absorbed in the order relations. -/
@[simp]
theorem hasScalingLE_minkowskiAxis_boost_iff (i : Fin d) {β : ℝ} (hβ : |β| < 1) :
    HasScalingLE (minkowskiAxis i) s Q (fun lam => LorentzGroup.boost i β hβ • k lam) ↔
      HasScalingLE (minkowskiAxis i) s Q k := by
  simpa using hasScalingLE_boost_minkowskiAxis_boost_iff (s := s) (Q := Q) (k := k) (r := 0)
    (β := fun _ => β) i (fun _ => hβ) (by simp)

/-- **Every scaling is invariant under a fixed boost** along the axis: the Lorentz boost with speed
`β`, `|β| < 1`, along the spatial axis `i` rescales the plus and minus components by the constants
`e^{∓ artanh β}`, which are absorbed in the order relations. -/
@[simp]
theorem hasScaling_minkowskiAxis_boost_iff (i : Fin d) {β : ℝ} (hβ : |β| < 1) :
    HasScaling (minkowskiAxis i) s Q (fun lam => LorentzGroup.boost i β hβ • k lam) ↔
      HasScaling (minkowskiAxis i) s Q k := by
  simpa using hasScaling_boost_minkowskiAxis_boost_iff (s := s) (Q := Q) (k := k) (r := 0)
    (β := fun _ => β) i (fun _ => hβ) (by simp)

/-- **Every bound by a scaling is invariant under a fixed inverse boost** along the axis, the
boost with speed `-β` (`LorentzGroup.boost_inverse`). -/
@[simp]
theorem hasScalingLE_minkowskiAxis_inv_boost_iff (i : Fin d) {β : ℝ} (hβ : |β| < 1) :
    HasScalingLE (minkowskiAxis i) s Q (fun lam => (LorentzGroup.boost i β hβ)⁻¹ • k lam) ↔
      HasScalingLE (minkowskiAxis i) s Q k := by
  simp only [LorentzGroup.boost_inverse, hasScalingLE_minkowskiAxis_boost_iff]

/-- **Every scaling is invariant under a fixed inverse boost** along the axis, the boost with
speed `-β` (`LorentzGroup.boost_inverse`). -/
@[simp]
theorem hasScaling_minkowskiAxis_inv_boost_iff (i : Fin d) {β : ℝ} (hβ : |β| < 1) :
    HasScaling (minkowskiAxis i) s Q (fun lam => (LorentzGroup.boost i β hβ)⁻¹ • k lam) ↔
      HasScaling (minkowskiAxis i) s Q k := by
  simp only [LorentzGroup.boost_inverse, hasScaling_minkowskiAxis_boost_iff]

/-- **A collinear momentum boosted by the rapidity `log lam` is soft.** The inverse boost of
rapidity `log lam` along the axis `i`, which lowers rapidities along the axis by `log (1 / lam)`,
maps the momenta of the collinear scaling `(0, 2, 1)` in the light-cone basis of that axis exactly
to those of the soft scaling `(1, 1, 1)`. -/
theorem hasScaling_soft_minkowskiAxis_inv_boost_tanh_log_iff (i : Fin d) :
    HasScaling (minkowskiAxis i) Scaling.soft Q
        (fun lam => (LorentzGroup.boost i (Real.tanh (Real.log lam)) (Real.abs_tanh_lt_one _))⁻¹ •
          k lam) ↔
      HasScaling (minkowskiAxis i) Scaling.collinearPlus Q k := by
  rw [← Scaling.collinearPlus_boost_neg_one]
  refine hasScaling_boost_minkowskiAxis_inv_boost_tanh_iff i (EventuallyEq.isTheta ?_)
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  rw [Real.exp_log hlam, neg_neg, Real.rpow_one]

/-- **A collinear momentum boosted by the rapidity `-log lam` is not soft.** The inverse boost of
rapidity `-log lam` along the axis `i`, which raises rapidities along the axis by `log (1 / lam)`,
maps a momentum of the collinear scaling `(0, 2, 1)` to one whose only scaling is `(-1, 3, 1)`,
which is not soft, provided `Q ≠ 0`. -/
theorem not_hasScaling_soft_minkowskiAxis_inv_boost_tanh_neg_log (i : Fin d) (hQ : Q ≠ 0)
    (h : HasScaling (minkowskiAxis i) Scaling.collinearPlus Q k) :
    ¬HasScaling (minkowskiAxis i) Scaling.soft Q
        (fun lam => (LorentzGroup.boost i (Real.tanh (-Real.log lam)) (Real.abs_tanh_lt_one _))⁻¹ •
          k lam) := by
  have hψ : (fun lam => Real.exp (-Real.log lam)) =Θ[𝓝[>] 0] fun lam => lam ^ (-1 : ℝ) := by
    refine EventuallyEq.isTheta ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    rw [Real.exp_neg, Real.exp_log hlam, Real.rpow_neg_one]
  rw [((hasScaling_boost_minkowskiAxis_inv_boost_tanh_iff i hψ).2 h).hasScaling_iff hQ]
  intro hsoft
  norm_num [Scaling.ext_iff] at hsoft

end Minkowski

end Infrared
end PerturbationTheory
end QFT
end EpsilonEridani
