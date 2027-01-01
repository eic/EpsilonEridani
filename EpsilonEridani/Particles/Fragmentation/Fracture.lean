/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.MeasureTheory.UnitTriangle
public import EpsilonEridani.Particles.Fragmentation.MomentumSumRule
public import EpsilonEridani.Particles.Parton.PDF.Basic

/-!
# Fracture functions

In semi-inclusive deep-inelastic scattering a hadron may be produced in the target region, from
the remnant of the target rather than from the fragmentation of the struck parton. Such events are
described by a fracture function `M_h^i(x, ζ, Q²)`: the joint density for the target to give a
parton of flavour `i` and light-cone momentum fraction `x` to the hard process together with an
observed hadron `h` carrying the fraction `ζ` of the target's light-cone momentum.

The parton, the observed hadron and the unobserved rest of the remnant share the target's
momentum, and none of them carries a negative fraction, so `(x, ζ)` lies in the unit triangle
`x, ζ ≥ 0`, `x + ζ ≤ 1` (`EpsilonEridani.unitTriangle`). The coupling `x ≤ 1 - ζ` between the two
arguments is part of what a fracture function is. In particular a product of a density in `x`
and a profile in `ζ` is not a fracture function as soon as it is non-zero at one point with
`x + ζ > 1` (`Fracture.not_assumptions_mul_of_one_sub_lt`), for instance when neither factor
vanishes on the open unit interval (`Fracture.not_assumptions_mul`).

Trentadue and Veneziano's momentum sum rule states that, once the parton is extracted, the
target-region hadrons carry the remaining momentum `1 - x` of the target:

`∑_h ∫_0^{1-x} dζ ζ M_h^i(x, ζ, Q²) = (1 - x) f_i(x, Q²)`.

It is the predicate `Fracture.MomentumSumRule`, stated here rather than derived from the operator
definition of `M`. It has the shape of the momentum sum rule
`Parton.DoubleParton.MomentumSumRule` of double parton distributions, with the observed
target-region hadron in place of the second parton. Its usable consequence is a bound on each
species by the parton density at the same `x` (`Fracture.MomentumSumRuleAt.integral_mul_le`).

The model `Fracture.ofRemnant f D` respects the coupled support: the parton density `f_i(x)` is
multiplied by a fragmentation family `D_h^i(u)` of the remnant, evaluated at the fraction
`u = ζ / (1 - x)` of the remnant's momentum carried by `h`, with the Jacobian `1 / (1 - x)`. Its
`n`-th `ζ`-moment is `(1 - x)ⁿ f_i(x)` times the `n`-th `z`-moment of `D`, and the fragmentation
momentum sum rule of `D` gives the fracture momentum sum rule.

The coupled support is an assumption carried by `Fracture.Assumptions`, like the momentum sum rule,
not derived from an operator definition of the target correlator.

## Main definitions

* `Fracture Hadron Flavor`: the type of fracture-function families `M h i x ζ Q2`.
* `Fracture.Assumptions M`: support in the unit triangle and non-negativity there.
* `Fracture.MomentumSumRule M f`: the momentum sum rule of `M` against the parton densities `f`, at
  every scale; `Fracture.MomentumSumRuleAt M f Q2` is the sum rule at the scale `Q2`.
* `Fracture.momentumDefect M f`: the momentum of the observed hadrons minus that of the remnant.
* `Fracture.ofRemnant f D`: the fracture function `f_i(x) D_h^i(ζ / (1 - x)) / (1 - x)`.

## Main statements

* `Fracture.Assumptions.eq_zero_of_one_sub_lt`: the coupled support carried by `Assumptions`, in
  the form that a fracture function vanishes for `x > 1 - ζ`.
* `Fracture.not_assumptions_mul_of_one_sub_lt`, `Fracture.not_assumptions_mul`: a density in `x`
  times a profile in `ζ` that is non-zero at one point with `x + ζ > 1`, in particular one whose
  factors do not vanish on the open unit interval, violates the coupled support.
* `Fracture.MomentumSumRuleAt.integral_mul_le`: under the sum rule and non-negativity of `M` on
  `[0, 1 - x]`, each species carries at most the momentum `(1 - x) f_i(x)` of the remnant.
* `Fracture.momentumDefect_eq_zero_iff`: the momentum defect vanishes where the identity holds.
* `Fracture.assumptions_ofRemnant`, `Fracture.integral_pow_mul_ofRemnant`,
  `Fracture.momentumSumRule_ofRemnant`: the remnant model satisfies the structural assumptions, its
  `n`-th `ζ`-moment is `(1 - x)ⁿ f_i(x)` times the `n`-th `z`-moment of `D`, and it satisfies the
  momentum sum rule when `D` does.
* `Fracture.exists_assumptions_momentumSumRule`: every parton density admits a fracture function
  with the coupled support that satisfies the momentum sum rule against it, for a single
  target-region hadron species (`Hadron = Unit`).

## References

* L. Trentadue and G. Veneziano, *Fracture functions: an improved description of inclusive
  hard processes in QCD*, Phys. Lett. B323 (1994) 201.
* M. Grazzini, L. Trentadue and G. Veneziano, *Fracture functions from cut vertices*,
  Nucl. Phys. B519 (1998) 394.
-/

@[expose] public section

namespace EpsilonEridani
namespace Particles
namespace Fragmentation

open Parton.PDF

/-- Fracture-function family `M_h^i(x, ζ, Q²)`: the joint density of a parton of flavour `i` and
momentum fraction `x` extracted from the target and an observed target-region hadron `h` carrying
the fraction `ζ` of the target's momentum, at the scale `Q²`. -/
abbrev Fracture (Hadron Flavor : Type) : Type := Hadron → Flavor → ℝ → ℝ → ℝ → ℝ

namespace Fracture

variable {Hadron Flavor : Type}

/-- Structural assumptions for fracture functions: the pair `(x, ζ)` of momentum fractions is
supported in the unit triangle `x, ζ ≥ 0`, `x + ζ ≤ 1`, and the density is non-negative there. -/
structure Assumptions (M : Fracture Hadron Flavor) : Prop where
  /-- The fracture function vanishes outside the unit triangle. -/
  support : ∀ h i x ζ Q2, (x, ζ) ∉ unitTriangle → M h i x ζ Q2 = 0
  /-- The fracture function is non-negative on the unit triangle. -/
  nonneg : ∀ h i x ζ Q2, (x, ζ) ∈ unitTriangle → 0 ≤ M h i x ζ Q2

end Fracture

end Fragmentation
end Particles
end EpsilonEridani

end

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Fragmentation
namespace Fracture

open MeasureTheory Set Parton.PDF

variable {Hadron Flavor : Type}

/-! ### The coupled support -/

/-- A fracture function vanishes when `x > 1 - ζ`, where the parton and the observed hadron
together would carry more than the target's momentum. This restates the `support` field of
`Assumptions`, an assumption rather than a consequence of an operator definition. -/
theorem Assumptions.eq_zero_of_one_sub_lt {M : Fracture Hadron Flavor} (hM : Assumptions M)
    (h : Hadron) (i : Flavor) {x ζ : ℝ} (Q2 : ℝ) (hxζ : 1 - ζ < x) : M h i x ζ Q2 = 0 :=
  hM.support h i x ζ Q2 fun hmem => by
    rw [mem_unitTriangle] at hmem
    linarith [hmem.2.2]

/-- Any `ζ`-integral of a fracture function, against any weight `g`, runs over the interval
`[0, 1 - x]` only. For `x > 1` both sides vanish. It is the case of a fracture function of
`integral_mk_eq_intervalIntegral_of_forall_compl_unitTriangle_eq_zero`. -/
theorem Assumptions.integral_eq_intervalIntegral {M : Fracture Hadron Flavor} (hM : Assumptions M)
    (g : ℝ → ℝ) (h : Hadron) (i : Flavor) (x Q2 : ℝ) :
    ∫ ζ, g ζ * M h i x ζ Q2 = ∫ ζ in 0..1 - x, g ζ * M h i x ζ Q2 :=
  integral_mk_eq_intervalIntegral_of_forall_compl_unitTriangle_eq_zero
    (F := fun p => g p.2 * M h i p.1 p.2 Q2) x
    (fun ζ hζ => mul_eq_zero_of_right _ (hM.support h i x ζ Q2 hζ))

/-- **A product ansatz violates the coupled support** as soon as it is non-zero at one point with
`x + ζ > 1`: if `f_i(x, Q²) ≠ 0` and `p_h(ζ) ≠ 0` for some hadron `h`, flavour `i`, scale `Q²` and
`1 - ζ < x`, then the product `f_i(x) p_h(ζ)` is not a fracture function. -/
theorem not_assumptions_mul_of_one_sub_lt {f : Pdf Flavor} {p : Hadron → ℝ → ℝ} {h : Hadron}
    {i : Flavor} {x ζ Q2 : ℝ} (hxζ : 1 - ζ < x) (hf : f i x Q2 ≠ 0) (hp : p h ζ ≠ 0) :
    ¬ Assumptions (fun h i x ζ Q2 => f i x Q2 * p h ζ : Fracture Hadron Flavor) :=
  fun hM => mul_ne_zero hf hp (hM.eq_zero_of_one_sub_lt h i Q2 hxζ)

/-- **A product ansatz violates the coupled support.** If, for one hadron `h`, flavour `i` and
scale `Q²`, the parton density `f_i(x)` and the profile `p_h(ζ)` do not vanish on the open unit
interval, then the product `f_i(x) p_h(ζ)` is not a fracture function: at `x = ζ = 3/4` it is
non-zero although the two fractions add up to more than one. -/
theorem not_assumptions_mul {f : Pdf Flavor} {p : Hadron → ℝ → ℝ} {h : Hadron} {i : Flavor}
    {Q2 : ℝ} (hf : ∀ x ∈ Ioo (0 : ℝ) 1, f i x Q2 ≠ 0) (hp : ∀ ζ ∈ Ioo (0 : ℝ) 1, p h ζ ≠ 0) :
    ¬ Assumptions (fun h i x ζ Q2 => f i x Q2 * p h ζ : Fracture Hadron Flavor) := by
  have h34 : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  exact not_assumptions_mul_of_one_sub_lt (x := 3 / 4) (ζ := 3 / 4) (by norm_num) (hf _ h34)
    (hp _ h34)

/-! ### The momentum sum rule -/

/-- **The momentum sum rule at the scale `Q2`** of the fracture functions `M` against the parton
densities `f`: for every flavour `i` and every `0 < x < 1`, each momentum integrand
`ζ M_h^i(x, ζ, Q²)` is integrable on `[0, 1 - x]` and
`∑_h ∫_0^{1-x} dζ ζ M_h^i(x, ζ, Q²) = (1 - x) f_i(x, Q²)`. -/
def MomentumSumRuleAt [Fintype Hadron] (M : Fracture Hadron Flavor) (f : Pdf Flavor) (Q2 : ℝ) :
    Prop :=
  ∀ (i : Flavor) (x : ℝ), 0 < x → x < 1 →
    (∀ h, IntervalIntegrable (fun ζ => ζ * M h i x ζ Q2) volume 0 (1 - x)) ∧
      ∑ h, ∫ ζ in 0..1 - x, ζ * M h i x ζ Q2 = (1 - x) * f i x Q2

/-- Unfolding lemma for `MomentumSumRuleAt`. -/
theorem momentumSumRuleAt_iff [Fintype Hadron] {M : Fracture Hadron Flavor} {f : Pdf Flavor}
    {Q2 : ℝ} : MomentumSumRuleAt M f Q2 ↔ ∀ (i : Flavor) (x : ℝ), 0 < x → x < 1 →
      (∀ h, IntervalIntegrable (fun ζ => ζ * M h i x ζ Q2) volume 0 (1 - x)) ∧
        ∑ h, ∫ ζ in 0..1 - x, ζ * M h i x ζ Q2 = (1 - x) * f i x Q2 :=
  Iff.rfl

/-- **The momentum sum rule** of the fracture functions `M` against the parton densities `f`, at
every scale. -/
def MomentumSumRule [Fintype Hadron] (M : Fracture Hadron Flavor) (f : Pdf Flavor) : Prop :=
  ∀ Q2, MomentumSumRuleAt M f Q2

/-- Unfolding lemma for `MomentumSumRule`. -/
theorem momentumSumRule_iff [Fintype Hadron] {M : Fracture Hadron Flavor} {f : Pdf Flavor} :
    MomentumSumRule M f ↔ ∀ Q2, MomentumSumRuleAt M f Q2 :=
  Iff.rfl

/-- **Each species is bounded by the remnant's momentum.** Under the sum rule at `Q²`, for a
fracture function non-negative almost everywhere on `[0, 1 - x]` at the flavour `i`, the fraction
`x` and the scale `Q²` (the `nonneg` field of `Assumptions` gives it everywhere), the momentum
carried by each species is at most `(1 - x) f_i(x, Q²)`. -/
theorem MomentumSumRuleAt.integral_mul_le [Fintype Hadron] {M : Fracture Hadron Flavor}
    {f : Pdf Flavor} {Q2 : ℝ} (hM : MomentumSumRuleAt M f Q2) {i : Flavor} {x : ℝ} (hx₀ : 0 < x)
    (hx₁ : x < 1) (hnonneg : ∀ h, ∀ᵐ ζ ∂volume.restrict (Icc 0 (1 - x)), 0 ≤ M h i x ζ Q2)
    (h : Hadron) : ∫ ζ in 0..1 - x, ζ * M h i x ζ Q2 ≤ (1 - x) * f i x Q2 := by
  rw [← (hM i x hx₀ hx₁).2]
  refine Finset.single_le_sum (f := fun h => ∫ ζ in 0..1 - x, ζ * M h i x ζ Q2)
    (fun h' _ => intervalIntegral.integral_nonneg_of_ae_restrict (by linarith) ?_)
    (Finset.mem_univ h)
  filter_upwards [hnonneg h', ae_restrict_mem measurableSet_Icc] with ζ h0 hζ
  exact mul_nonneg hζ.1 h0

/-- The momentum defect of the fracture functions `M` against the parton densities `f`: the
momentum of the observed hadrons minus that of the remnant,
`∑_h ∫_0^{1-x} dζ ζ M_h^i(x, ζ, Q²) - (1 - x) f_i(x, Q²)`. Under the momentum sum rule it vanishes
for `0 < x < 1`. -/
def momentumDefect [Fintype Hadron] (M : Fracture Hadron Flavor) (f : Pdf Flavor) : Pdf Flavor :=
  fun i x Q2 => (∑ h, ∫ ζ in 0..1 - x, ζ * M h i x ζ Q2) - (1 - x) * f i x Q2

/-- Unfolding lemma for `momentumDefect`. -/
theorem momentumDefect_apply [Fintype Hadron] (M : Fracture Hadron Flavor) (f : Pdf Flavor)
    (i : Flavor) (x Q2 : ℝ) : momentumDefect M f i x Q2 =
      (∑ h, ∫ ζ in 0..1 - x, ζ * M h i x ζ Q2) - (1 - x) * f i x Q2 :=
  (rfl)

/-- At `x = 1` the momentum defect vanishes. -/
@[simp]
theorem momentumDefect_one [Fintype Hadron] (M : Fracture Hadron Flavor) (f : Pdf Flavor)
    (i : Flavor) (Q2 : ℝ) : momentumDefect M f i 1 Q2 = 0 := by
  simp [momentumDefect_apply]

/-- The momentum defect vanishes at a momentum fraction and scale if and only if the identity of the
momentum sum rule holds there. -/
theorem momentumDefect_eq_zero_iff [Fintype Hadron] {M : Fracture Hadron Flavor} {f : Pdf Flavor}
    {i : Flavor} {x Q2 : ℝ} : momentumDefect M f i x Q2 = 0 ↔
      ∑ h, ∫ ζ in 0..1 - x, ζ * M h i x ζ Q2 = (1 - x) * f i x Q2 := by
  rw [momentumDefect_apply, sub_eq_zero]

/-- Under the momentum sum rule at a scale the momentum defect vanishes there, for `0 < x < 1`. -/
theorem MomentumSumRuleAt.momentumDefect_eq_zero [Fintype Hadron] {M : Fracture Hadron Flavor}
    {f : Pdf Flavor} {Q2 : ℝ} (hM : MomentumSumRuleAt M f Q2) (i : Flavor) {x : ℝ} (hx₀ : 0 < x)
    (hx₁ : x < 1) : momentumDefect M f i x Q2 = 0 :=
  momentumDefect_eq_zero_iff.2 (hM i x hx₀ hx₁).2

/-- Under the momentum sum rule at a scale the momentum defect vanishes there almost everywhere on
`(0, 1]`, including the endpoint `x = 1`. -/
theorem MomentumSumRuleAt.ae_momentumDefect_eq_zero [Fintype Hadron] {M : Fracture Hadron Flavor}
    {f : Pdf Flavor} {Q2 : ℝ} (hM : MomentumSumRuleAt M f Q2) (i : Flavor) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 1), momentumDefect M f i x Q2 = 0 :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ hx =>
    hx.2.lt_or_eq.elim (hM.momentumDefect_eq_zero i hx.1) fun h => h ▸ momentumDefect_one M f i Q2

/-! ### The remnant model -/

/-- The fracture function in which the remnant left by the extracted parton fragments according
to the family `D`: `M_h^i(x, ζ, Q²) = f_i(x, Q²) D_h^i(ζ / (1 - x), Q²) / (1 - x)`. Here
`D_h^i(u, Q²)` is the density of the fraction `u` of the remnant's momentum `1 - x` carried by the
hadron `h` after a parton of flavour `i` has been extracted. -/
def ofRemnant (f : Pdf Flavor) (D : Frag Hadron Flavor) : Fracture Hadron Flavor :=
  fun h i x ζ Q2 => f i x Q2 * D h i (ζ / (1 - x)) Q2 / (1 - x)

/-- Unfolding lemma for `ofRemnant`. -/
@[simp]
theorem ofRemnant_apply (f : Pdf Flavor) (D : Frag Hadron Flavor) (h : Hadron) (i : Flavor)
    (x ζ Q2 : ℝ) : ofRemnant f D h i x ζ Q2 = f i x Q2 * D h i (ζ / (1 - x)) Q2 / (1 - x) :=
  (rfl)

/-- The remnant model of a parton density and a fragmentation family satisfies the structural
assumptions of a fracture function. -/
theorem assumptions_ofRemnant {f : Pdf Flavor} {D : Frag Hadron Flavor} (hf : IsPartonDensity f)
    (hD : Fragmentation.Assumptions D) : Assumptions (ofRemnant f D) where
  support h i x ζ Q2 hxζ := by
    rw [ofRemnant_apply]
    rcases lt_or_ge x 0 with hx | hx
    · rw [hf.support i x Q2 (.inl hx), zero_mul, zero_div]
    rcases lt_or_ge x 1 with hx₁ | hx₁
    · have hc : 0 < 1 - x := by linarith
      rw [hD.support h i _ Q2, mul_zero, zero_div]
      by_contra! hu
      refine hxζ (mem_unitTriangle.2 ⟨hx, by simpa using (le_div_iff₀ hc).1 hu.1, ?_⟩)
      have := (div_le_one hc).1 hu.2
      linarith
    · rcases hx₁.lt_or_eq with hx₁ | rfl
      · rw [hf.support i x Q2 (.inr hx₁), zero_mul, zero_div]
      · rw [sub_self, div_zero]
  nonneg h i x ζ Q2 hxζ := by
    obtain ⟨hx, hζ, hxζ⟩ := mem_unitTriangle.1 hxζ
    rw [ofRemnant_apply]
    have hc : 0 ≤ 1 - x := by linarith
    refine div_nonneg (mul_nonneg (hf.nonneg i x Q2 hx (by linarith)) ?_) hc
    rcases hc.lt_or_eq with hc | hc
    · exact hD.nonneg h i _ Q2 (div_nonneg hζ hc.le) ((div_le_one hc).2 (by linarith))
    · rw [← hc, div_zero]
      exact hD.nonneg h i 0 Q2 le_rfl zero_le_one

/-- The `n`-th `ζ`-moment integrand of the remnant model in the rescaled variable
`u = ζ / (1 - x)`. -/
private theorem pow_mul_ofRemnant (f : Pdf Flavor) (D : Frag Hadron Flavor) (n : ℕ) (h : Hadron)
    (i : Flavor) {x : ℝ} (hx : x ≠ 1) (ζ Q2 : ℝ) :
    ζ ^ n * ofRemnant f D h i x ζ Q2 =
      (1 - x) ^ n * f i x Q2 / (1 - x) * ((ζ / (1 - x)) ^ n * D h i (ζ / (1 - x)) Q2) := by
  have hc : 1 - x ≠ 0 := sub_ne_zero.2 hx.symm
  rw [ofRemnant_apply, div_pow]
  field_simp

/-- **The `ζ`-moments of the remnant model.** For `x ≠ 1`, the `n`-th `ζ`-moment of the remnant
model over the remnant's range `[0, 1 - x]` is `(1 - x)ⁿ f_i(x)` times the `n`-th `z`-moment of
the remnant fragmentation family. For `n = 0` and a remnant family of unit multiplicity this
recovers the parton density. -/
theorem integral_pow_mul_ofRemnant (f : Pdf Flavor) (D : Frag Hadron Flavor) (n : ℕ) (h : Hadron)
    (i : Flavor) {x : ℝ} (hx : x ≠ 1) (Q2 : ℝ) :
    ∫ ζ in 0..1 - x, ζ ^ n * ofRemnant f D h i x ζ Q2 =
      (1 - x) ^ n * f i x Q2 * zMoment D n h i Q2 := by
  have hc : 1 - x ≠ 0 := sub_ne_zero.2 hx.symm
  simp only [pow_mul_ofRemnant f D n h i hx, intervalIntegral.integral_const_mul]
  -- the change of variables `u = ζ / (1 - x)`
  rw [intervalIntegral.integral_comp_div (fun u => u ^ n * D h i u Q2) hc]
  simp only [smul_eq_mul, zero_div, div_self hc, zMoment_eq_intervalIntegral]
  field_simp

/-- The `n`-th `ζ`-moment integrand of the remnant model is integrable on `[0, 1 - x]` when the
`n`-th `z`-moment integrand of the remnant family is integrable on the unit interval. At `x = 1`
the interval is degenerate. -/
theorem intervalIntegrable_pow_mul_ofRemnant (f : Pdf Flavor) {D : Frag Hadron Flavor} {n : ℕ}
    {h : Hadron} {i : Flavor} {Q2 : ℝ} (hD : IntegrableOn (fun u => u ^ n * D h i u Q2) (Icc 0 1))
    (x : ℝ) :
    IntervalIntegrable (fun ζ => ζ ^ n * ofRemnant f D h i x ζ Q2) volume 0 (1 - x) := by
  rcases eq_or_ne x 1 with rfl | hx
  · simp
  simp only [pow_mul_ofRemnant f D n h i hx]
  refine IntervalIntegrable.const_mul ?_ _
  -- the change of variables `u = ζ / (1 - x)` rescales the interval `[0, 1 - x]` to `[0, 1]`
  have hu := ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 hD).comp_mul_right
    (c := (1 - x)⁻¹)
  simpa only [div_eq_mul_inv, zero_mul, one_mul, inv_inv] using hu

/-- **The remnant model satisfies the momentum sum rule** whenever the remnant fragmentation family
satisfies the fragmentation momentum sum rule: the hadrons share the remnant's momentum `1 - x`. -/
theorem momentumSumRule_ofRemnant [Fintype Hadron] (f : Pdf Flavor) {D : Frag Hadron Flavor}
    (hD : Fragmentation.MomentumSumRule D) : MomentumSumRule (ofRemnant f D) f := by
  refine momentumSumRule_iff.2 fun Q2 => momentumSumRuleAt_iff.2 fun i x _ hx₁ => ?_
  obtain ⟨hint, hsum⟩ :=
    Fragmentation.momentumSumRuleAt_iff.1 (Fragmentation.momentumSumRule_iff.1 hD Q2) i
  refine ⟨fun h => by
    simpa only [pow_one] using
      intervalIntegrable_pow_mul_ofRemnant f (n := 1)
        (by simpa only [pow_one] using hint h) x, ?_⟩
  have hmom := fun h => integral_pow_mul_ofRemnant f D 1 h i hx₁.ne Q2
  simp only [pow_one] at hmom
  rw [Finset.sum_congr rfl fun h _ => hmom h, ← Finset.mul_sum, hsum, mul_one]

/-- **Every parton density admits a fracture function with the coupled support that satisfies the
momentum sum rule against it**, for a single target-region hadron species: the remnant model with
the remnant fragmenting uniformly, with density `2` on the unit interval (the family
`powerFrag 0`). -/
theorem exists_assumptions_momentumSumRule {f : Pdf Flavor} (hf : IsPartonDensity f) :
    ∃ M : Fracture Unit Flavor, Assumptions M ∧ MomentumSumRule M f := by
  exact ⟨ofRemnant f (comap id (fun _ => ()) (powerFrag 0)),
    assumptions_ofRemnant hf ((assumptions_powerFrag 0).comap _ _),
    momentumSumRule_ofRemnant f ((momentumSumRule_powerFrag 0).comap Function.bijective_id _)⟩

end Fracture
end Fragmentation
end Particles
end EpsilonEridani
