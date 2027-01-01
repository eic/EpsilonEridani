/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Fragmentation.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# The momentum sum rule for fragmentation functions

A fragmentation function `D_h^i(z, Q²)` is a number density in the momentum fraction `z` of the
observed hadron `h` in the fragmenting parton `i`. Its first moment `∫₀¹ dz z D_h^i(z, Q²)` is the
fraction of the parton's light-cone momentum carried by hadrons of species `h`. The momentum sum
rule states that, summed over all hadron species, this fraction is one:

`∑_h ∫₀¹ dz z D_h^i(z, Q²) = 1` for every flavour `i` and every scale `Q²`.

The Bochner integral `zMoment` assigns `0` to a non-integrable integrand, so a species whose
momentum fraction diverges would contribute `0` to the sum. `MomentumSumRule` therefore also
requires each first-moment integrand `z D_h^i(z, Q²)` to be integrable on `[0, 1]`, which is what
makes the sum of the displayed identity a sum of finite momentum fractions.

The species sum is a `Finset.univ` sum over a `Fintype` species type. The identity is physically
justified only when that type is complete for the final-state sum, and this file does not assume
completeness: `MomentumSumRule` is the identity itself.

## Main definitions

* `Fragmentation.MomentumSumRuleAt D Q2`: the momentum sum rule for the family `D` at one scale;
  `Fragmentation.MomentumSumRule D` is the sum rule at every scale.
* `Fragmentation.twoSpeciesFrag`, `Fragmentation.invFrag`, `Fragmentation.powerFrag`: explicit
  fragmentation families, built with `Fragmentation.indicatorUnitInterval`.

## Main results

* `Fragmentation.zMoment_one_le_one_of_sum_eq_one`: if the first moments of all species are
  non-negative and sum to one, the first moment of each species is at most one. Its packaged form
  `Fragmentation.MomentumSumRuleAt.zMoment_one_le_one` takes the sum rule and non-negativity on the
  unit interval at the given flavour and scale (the `nonneg` field of `Assumptions` supplies it).
  This needs only non-negativity, not completeness.
* `Fragmentation.MomentumSumRuleAt.abs_zMoment_one_le_one`: if, at a fixed flavour and scale, a
  family is dominated in absolute value on the unit interval by one satisfying the sum rule,
  the first moment of each of its species is at most one in absolute value.
* `Fragmentation.MomentumSumRuleAt.comap`: a pullback along a bijection of the hadron species and
  any map of the parton flavours preserves the momentum sum rule.
* `Fragmentation.momentumSumRule_twoSpeciesFrag` and
  `Fragmentation.not_momentumSumRule_single_twoSpeciesFrag`: for `D₀(z) = 2z` and
  `D₁(z) = 2(1 - z)` the sum rule holds for the pair and fails for each member alone, so the sum
  rule is not a per-species statement.
* `Fragmentation.exists_momentumSumRule_not_integrableOn_zeroMoment`: a family satisfying
  `Assumptions` and the momentum sum rule whose zeroth moment `∫₀¹ dz D(z)` diverges, namely
  `D(z) = 1/z` (`Fragmentation.not_integrableOn_zeroMoment_invFrag`). No multiplicity sum rule
  follows from the definitions.
* `Fragmentation.momentumSumRule_powerFrag`: the families `(n + 2) zⁿ` all satisfy the momentum
  sum rule.
* `Fragmentation.zMoment_zero_powerFrag`: the multiplicities `(n + 2)/(n + 1)` of the families
  `(n + 2) zⁿ` are finite but depend on `n`.

## References

* J. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), §12.4.
* A. Metz and A. Vossen, *Parton fragmentation functions*, Prog. Part. Nucl. Phys. 91 (2016) 136,
  `arXiv:1607.02521`, §2.
-/

public section

noncomputable section

open MeasureTheory Set

namespace EpsilonEridani
namespace Particles
namespace Fragmentation

variable {Hadron Flavor : Type}

/-! ### The momentum sum rule -/

/-- The momentum sum rule at the scale `Q2`: for every parton flavour `i`, the first-moment
integrand of every hadron species is integrable on the unit interval, and the first moments of the
fragmentation functions into all hadron species sum to one. -/
def MomentumSumRuleAt [Fintype Hadron] (D : Frag Hadron Flavor) (Q2 : ℝ) : Prop :=
  ∀ i, (∀ h, IntegrableOn (fun z => z * D h i z Q2) (Icc 0 1)) ∧ ∑ h, zMoment D 1 h i Q2 = 1

/-- Unfolding lemma for `MomentumSumRuleAt`. -/
lemma momentumSumRuleAt_iff [Fintype Hadron] {D : Frag Hadron Flavor} {Q2 : ℝ} :
    MomentumSumRuleAt D Q2 ↔ ∀ i, (∀ h, IntegrableOn (fun z => z * D h i z Q2) (Icc 0 1)) ∧
      ∑ h, zMoment D 1 h i Q2 = 1 :=
  Iff.rfl

/-- The momentum sum rule: the sum rule `MomentumSumRuleAt` at every scale. -/
def MomentumSumRule [Fintype Hadron] (D : Frag Hadron Flavor) : Prop :=
  ∀ Q2, MomentumSumRuleAt D Q2

/-- Unfolding lemma for `MomentumSumRule`. -/
lemma momentumSumRule_iff [Fintype Hadron] {D : Frag Hadron Flavor} :
    MomentumSumRule D ↔ ∀ Q2, MomentumSumRuleAt D Q2 :=
  Iff.rfl

/-- A pullback along a bijection `τ` of the hadron species and any map `σ` of the parton flavours
preserves the sum rule at a scale: the species sum of the pulled-back family is the species sum of
`D` at the flavour `σ i`. -/
theorem MomentumSumRuleAt.comap {Hadron' Flavor' : Type} [Fintype Hadron] [Fintype Hadron']
    {D : Frag Hadron Flavor} {Q2 : ℝ} (hD : MomentumSumRuleAt D Q2) {τ : Hadron' → Hadron}
    (hτ : Function.Bijective τ) (σ : Flavor' → Flavor) :
    MomentumSumRuleAt (Fragmentation.comap τ σ D) Q2 := by
  intro i
  obtain ⟨hint, hsum⟩ := hD (σ i)
  refine ⟨fun h => by simpa only [comap_apply] using hint (τ h), ?_⟩
  simp only [zMoment_comap]
  rw [hτ.sum_comp (fun h => zMoment D 1 h (σ i) Q2), hsum]

/-- For a single species, the momentum sum rule says that its first moment is the integral of an
integrable function and equals one. -/
lemma momentumSumRule_iff_of_unique [Fintype Hadron] [Unique Hadron] (D : Frag Hadron Flavor) :
    MomentumSumRule D ↔ ∀ (i : Flavor) (Q2 : ℝ),
      IntegrableOn (fun z => z * D default i z Q2) (Icc 0 1) ∧ zMoment D 1 default i Q2 = 1 := by
  rw [forall_comm]
  simp [momentumSumRule_iff, momentumSumRuleAt_iff, Unique.forall_iff]

/-- If the first moments of all species are non-negative and sum to one, each species carries at
most the whole momentum of the fragmenting parton. -/
theorem zMoment_one_le_one_of_sum_eq_one [Fintype Hadron] {D : Frag Hadron Flavor} {i : Flavor}
    {Q2 : ℝ} (hsum : ∑ h, zMoment D 1 h i Q2 = 1) (hD : ∀ h, 0 ≤ zMoment D 1 h i Q2)
    (h : Hadron) : zMoment D 1 h i Q2 ≤ 1 := by
  have := Finset.single_le_sum (f := fun h' => zMoment D 1 h' i Q2) (fun h' _ => hD h')
    (Finset.mem_univ h)
  rwa [hsum] at this

/-- **The first moment of a dominated family is bounded by one.** Under the momentum sum rule for
`D`, at a fixed flavour `i` and scale `Q²`, the first `z`-moment of a family `G` dominated in
absolute value by `D` on the unit interval is at most one in absolute value. Non-negativity of
`D` on the unit interval is not a separate hypothesis: it follows from the domination. -/
theorem MomentumSumRuleAt.abs_zMoment_one_le_one [Fintype Hadron] {D G : Frag Hadron Flavor}
    {i : Flavor} {Q2 : ℝ} (hsum : MomentumSumRuleAt D Q2)
    (hGD : ∀ h z, z ∈ Icc (0 : ℝ) 1 → |G h i z Q2| ≤ D h i z Q2)
    (h : Hadron) : |zMoment G 1 h i Q2| ≤ 1 := by
  obtain ⟨hint, hone⟩ := hsum i
  refine (abs_zMoment_le_zMoment (by simpa only [pow_one] using hint h)
    (fun z hz => hGD h z hz)).trans ?_
  exact zMoment_one_le_one_of_sum_eq_one hone
    (fun h' => zMoment_nonneg
      (fun z hz => (abs_nonneg (G h' i z Q2)).trans (hGD h' z hz)) 1) h

/-- Under the momentum sum rule, for a family non-negative on the unit interval at a flavour `i`
and scale `Q²` (as the `nonneg` field of `Assumptions` provides), each species carries at most the
whole momentum of the fragmenting parton. It is the case `G = D` of
`MomentumSumRuleAt.abs_zMoment_one_le_one`. -/
theorem MomentumSumRuleAt.zMoment_one_le_one [Fintype Hadron] {D : Frag Hadron Flavor}
    {i : Flavor} {Q2 : ℝ} (hsum : MomentumSumRuleAt D Q2)
    (hD : ∀ h z, z ∈ Icc (0 : ℝ) 1 → 0 ≤ D h i z Q2) (h : Hadron) :
    zMoment D 1 h i Q2 ≤ 1 :=
  le_of_abs_le (hsum.abs_zMoment_one_le_one (fun h' z hz => (abs_of_nonneg (hD h' z hz)).le) h)

/-! ### The sum rule is not a per-species statement -/

/-- The two-species family `D₀(z) = 2z`, `D₁(z) = 2(1 - z)` on the unit interval, cut off outside
it, for a single parton flavour. -/
def twoSpeciesFrag : Frag (Fin 2) Unit :=
  indicatorUnitInterval fun h _ z _ => ![2 * z, 2 * (1 - z)] h

/-- Unfolding lemma for `twoSpeciesFrag`. -/
lemma twoSpeciesFrag_def :
    twoSpeciesFrag = indicatorUnitInterval fun h _ z _ => ![2 * z, 2 * (1 - z)] h :=
  (rfl)

/-- The two-species family satisfies `Assumptions`. -/
lemma assumptions_twoSpeciesFrag : Assumptions twoSpeciesFrag :=
  assumptions_indicatorUnitInterval fun h _ z _ hz₀ hz₁ => by
    fin_cases h <;> simp <;> linarith

/-- The first moment of `twoSpeciesFrag` is `2 / 3` for species `0` and `1 / 3` for species `1`.
-/
lemma zMoment_one_twoSpeciesFrag (h : Fin 2) (Q2 : ℝ) :
    zMoment twoSpeciesFrag 1 h () Q2 = if h = 0 then 2 / 3 else 1 / 3 := by
  rw [twoSpeciesFrag_def, zMoment_indicatorUnitInterval, zMoment_eq_intervalIntegral]
  fin_cases h
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    have : ∀ z : ℝ, z ^ 1 * (2 * z) = z ^ 1 * (2 * z ^ 1) := fun z => by rw [pow_one]
    simp only [this, integral_pow_mul_const_mul_pow]
    norm_num
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have : ∀ z : ℝ, z ^ 1 * (2 * (1 - z)) = z ^ 1 * (2 * z ^ 0) - z ^ 1 * (2 * z ^ 1) :=
      fun z => by ring
    simp only [this]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), integral_pow_mul_const_mul_pow,
      integral_pow_mul_const_mul_pow]
    norm_num

/-- The two-species family satisfies the momentum sum rule: `2/3 + 1/3 = 1`. -/
theorem momentumSumRule_twoSpeciesFrag : MomentumSumRule twoSpeciesFrag := by
  refine fun Q2 _ => ⟨fun h => ?_, ?_⟩
  · rw [twoSpeciesFrag_def]
    refine integrableOn_mul_indicatorUnitInterval (Continuous.continuousOn ?_)
    fin_cases h <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;>
      fun_prop
  · rw [Fin.sum_univ_two, zMoment_one_twoSpeciesFrag, zMoment_one_twoSpeciesFrag]
    norm_num

/-- Neither member of the two-species family satisfies the momentum sum rule on its own. -/
theorem not_momentumSumRule_single_twoSpeciesFrag (h : Fin 2) :
    ¬ MomentumSumRule (fun _ : Unit => twoSpeciesFrag h) := by
  have key : ∀ h : Fin 2, zMoment twoSpeciesFrag 1 h () 0 ≠ 1 := by
    intro h
    rw [zMoment_one_twoSpeciesFrag]
    fin_cases h <;> norm_num
  rw [momentumSumRule_iff_of_unique]
  exact fun hsum => key h (hsum () 0).2

/-! ### No multiplicity sum rule -/

/-- The one-species family `D(z) = 1/z` on the unit interval, cut off outside it. It carries the
whole momentum of the parton but has a divergent multiplicity. -/
def invFrag : Frag Unit Unit :=
  indicatorUnitInterval fun _ _ z _ => z⁻¹

/-- Unfolding lemma for `invFrag`. -/
lemma invFrag_def : invFrag = indicatorUnitInterval fun _ _ z _ => z⁻¹ :=
  (rfl)

/-- `invFrag` satisfies `Assumptions`. -/
lemma assumptions_invFrag : Assumptions invFrag :=
  assumptions_indicatorUnitInterval fun _ _ _ _ hz₀ _ => inv_nonneg.2 hz₀

/-- `invFrag` satisfies the momentum sum rule: `∫₀¹ dz z · z⁻¹ = 1`. -/
theorem momentumSumRule_invFrag : MomentumSumRule invFrag := by
  rw [momentumSumRule_iff_of_unique]
  refine fun _ Q2 => ⟨?_, ?_⟩
  · rw [invFrag_def, integrableOn_indicatorUnitInterval_iff (F := fun z y => z * y),
      integrableOn_Icc_iff_integrableOn_Ioc,
      integrableOn_congr_fun (g := fun _ => (1 : ℝ))
        (fun z (hz : z ∈ Ioc 0 1) => mul_inv_cancel₀ hz.1.ne') measurableSet_Ioc]
    exact integrableOn_const measure_Ioc_lt_top.ne
  rw [invFrag_def, zMoment_indicatorUnitInterval, zMoment_eq_intervalIntegral]
  calc ∫ z in (0 : ℝ)..1, z ^ 1 * z⁻¹ = ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_congr_ae <| Filter.Eventually.of_forall fun z hz => by
          rw [uIoc_of_le zero_le_one] at hz
          simp [hz.1.ne']
    _ = 1 := by simp

/-- The zeroth moment of `invFrag` is not the integral of an integrable function: its
multiplicity `∫₀¹ dz / z` diverges. -/
theorem not_integrableOn_zeroMoment_invFrag (Q2 : ℝ) :
    ¬ IntegrableOn (fun z => invFrag () () z Q2) (Icc 0 1) := by
  rw [invFrag_def, integrableOn_indicatorUnitInterval_iff (F := fun _ y => y),
    integrableOn_Icc_iff_integrableOn_Ioc, ← intervalIntegrable_iff_integrableOn_Ioc_of_le
      zero_le_one, intervalIntegrable_inv_iff]
  simp

/-- No multiplicity sum rule follows from the definitions: some family satisfying `Assumptions`
and the momentum sum rule has a divergent zeroth moment at every scale. -/
theorem exists_momentumSumRule_not_integrableOn_zeroMoment :
    ∃ D : Frag Unit Unit, Assumptions D ∧ MomentumSumRule D ∧
      ∀ Q2, ¬ IntegrableOn (fun z => D () () z Q2) (Icc 0 1) :=
  ⟨invFrag, assumptions_invFrag, momentumSumRule_invFrag, not_integrableOn_zeroMoment_invFrag⟩

/-! ### Power-law families -/

/-- The one-species family `D(z) = (n + 2) zⁿ` on the unit interval, cut off outside it. The
normalisation `n + 2` is the one for which the first moment is one. -/
def powerFrag (n : ℕ) : Frag Unit Unit :=
  indicatorUnitInterval fun _ _ z _ => (n + 2) * z ^ n

/-- Unfolding lemma for `powerFrag`. -/
lemma powerFrag_def (n : ℕ) :
    powerFrag n = indicatorUnitInterval fun _ _ z _ => (n + 2) * z ^ n :=
  (rfl)

/-- `powerFrag n` satisfies `Assumptions`. -/
lemma assumptions_powerFrag (n : ℕ) : Assumptions (powerFrag n) :=
  assumptions_indicatorUnitInterval fun _ _ _ _ hz₀ _ => by positivity

/-- The `k`-th moment of `powerFrag n` is `(n + 2)/(k + n + 1)`. -/
lemma zMoment_powerFrag (n k : ℕ) (Q2 : ℝ) :
    zMoment (powerFrag n) k () () Q2 = (n + 2) / (k + n + 1) := by
  rw [powerFrag_def, zMoment_indicatorUnitInterval, zMoment_const_mul_pow]

/-- Every `powerFrag n` satisfies the momentum sum rule. -/
theorem momentumSumRule_powerFrag (n : ℕ) : MomentumSumRule (powerFrag n) := by
  rw [momentumSumRule_iff_of_unique]
  refine fun _ Q2 => ⟨?_, ?_⟩
  · exact integrableOn_mul_indicatorUnitInterval (Continuous.continuousOn (by fun_prop))
  rw [zMoment_powerFrag]
  have : (n : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- The multiplicity of `powerFrag n` is `(n + 2)/(n + 1)`: finite, but dependent on `n`, although
every member satisfies the momentum sum rule. -/
theorem zMoment_zero_powerFrag (n : ℕ) (Q2 : ℝ) :
    zMoment (powerFrag n) 0 () () Q2 = (n + 2) / (n + 1) := by
  rw [zMoment_powerFrag]
  push_cast
  ring

end Fragmentation
end Particles
end EpsilonEridani
