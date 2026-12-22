/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Polarized.SumRules

/-!
# The twist-three part of `g₂` and the reduced matrix element `d₂`

The Wandzura-Wilczek expression `g₂^WW` (`Polarized.g2WW`) is the part of `g₂` fixed by the
twist-two operators that also determine `g₁`. What is left over,

`g₂bar(x, Q²) = g₂(x, Q²) − g₂^WW(x, Q²)`  for `0 ≤ x ≤ 1`,

is the twist-three remainder (`Polarized.g2Bar`). Its `x²`-weighted moment is the reduced matrix
element

`d₂(Q²) = 3 ∫₀¹ dx x² g₂bar(x, Q²)`

(`Polarized.d2`), which in the operator-product expansion is the matrix element of a
quark-gluon operator; here it is defined as a moment of structure functions, and nothing is
claimed about the operator.

The remainder is cut off to the physical interval `[0, 1]`. On `[0, 1]` it is the difference
`g₂ − g₂^WW` (`g2Bar_of_mem`), and every moment below is an integral over `[0, 1]`. Off `[0, 1]`
the difference itself need not vanish even when `g₁` and `g₂` do, because `g₂^WW` does not
(`g2WW_modelStructureFunctions_of_neg`); with the cut-off, the remainder pair
`twistThreeRemainder G = (g₁, g₂bar)` has physical support exactly when `g₁` does
(`hasPhysicalSupport_twistThreeRemainder_iff`), and it inherits `Regularity` from `G` under
`WandzuraWilczekAssumptions` (`Regularity.twistThreeRemainder`).

## Main statements

* `integral_pow_mul_g2Bar`: for every natural `n`, the moments of the remainder are moments of
  the physical structure functions,
  `∫₀¹ dx xⁿ g₂bar = ∫₀¹ dx xⁿ (g₂ + (n/(n + 1)) g₁)`,
  by the moment relation `integral_pow_mul_g2WW` for `g₂^WW`. No integrability of `g₂` is
  assumed: if `xⁿ (g₂ + (n/(n + 1)) g₁)` is not integrable on `[0, 1]`, neither is `xⁿ g₂bar`.
* `firstMomentG2_twistThreeRemainder`, `burkhardtCottingham_twistThreeRemainder_iff`: the
  remainder has the same first moment as `g₂`, so the Burkhardt-Cottingham sum rule holds for the
  remainder exactly when it holds for `g₂`, consistently with its holding for `g₂^WW`
  (`burkhardtCottingham_wandzuraWilczek`).
* `d2_eq_integral`: `d₂ = ∫₀¹ dx x² (2 g₁ + 3 g₂)`, the form in which `d₂` is measured, with no
  twist separation on the right.
* `d2_wandzuraWilczek`: `d₂` vanishes for every Wandzura-Wilczek pair, and
  `exists_g2_ne_g2WW_of_d2_ne_zero`: a nonzero `d₂` forces `g₂ ≠ g₂^WW` somewhere on `[0, 1]`,
  whatever `g₁` is. A nonzero `d₂` is thus a model-independent signal of twist three.
* `d2_modelStructureFunctions`: the explicit pair `g₁ = x`, `g₂ = 0` of `Polarized.SumRules` has
  `d₂ = 1/2`, so it is not a Wandzura-Wilczek pair.

## References

* E. V. Shuryak and A. I. Vainshtein, *Theory of power corrections to deep inelastic scattering
  in quantum chromodynamics. II. Q⁴ effects: polarized target*, Nucl. Phys. B **201** (1982) 141.
* R. L. Jaffe, *g₂ — the nucleon's other spin-dependent structure function*, Comments Nucl.
  Part. Phys. **19** (1990) 239.
* M. Anselmino, A. Efremov and E. Leader, *The theory and phenomenology of polarized deep
  inelastic scattering*, Phys. Rept. **261** (1995) 1, §8.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Polarized

open MeasureTheory

/-! ### The twist-three remainder -/

/-- The twist-three remainder `g₂bar(x, Q²) = g₂(x, Q²) − g₂^WW(x, Q²)` on the physical interval
`0 ≤ x ≤ 1`, and `0` outside it. -/
def g2Bar (G : StructureFunctions) (x Q2 : ℝ) : ℝ :=
  (Set.Icc (0 : ℝ) 1).indicator (fun x => G.g2 x Q2 - g2WW G x Q2) x

/-- The remainder at a fixed scale is the indicator of `[0, 1]` carrying `g₂ − g₂^WW`. -/
theorem g2Bar_eq_indicator (G : StructureFunctions) (Q2 : ℝ) :
    (fun x => g2Bar G x Q2) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x => G.g2 x Q2 - g2WW G x Q2) :=
  (rfl)

/-- On the physical interval the remainder is the difference `g₂ − g₂^WW`. -/
theorem g2Bar_of_mem (G : StructureFunctions) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (Q2 : ℝ) :
    g2Bar G x Q2 = G.g2 x Q2 - g2WW G x Q2 :=
  Set.indicator_of_mem hx _

/-- Off the physical interval the remainder vanishes. -/
theorem g2Bar_of_notMem (G : StructureFunctions) {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1)
    (Q2 : ℝ) : g2Bar G x Q2 = 0 :=
  Set.indicator_of_notMem hx _

/-- On the physical interval `g₂` splits into its Wandzura-Wilczek part and the remainder,
`g₂ = g₂^WW + g₂bar`. -/
theorem g2WW_add_g2Bar (G : StructureFunctions) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (Q2 : ℝ) : g2WW G x Q2 + g2Bar G x Q2 = G.g2 x Q2 := by
  rw [g2Bar_of_mem G hx]
  ring

/-- A Wandzura-Wilczek pair has no twist-three remainder: `g₂^WW` is built from `g₁` alone, and
`wandzuraWilczek G` has the same `g₁` as `G`. -/
@[simp]
theorem g2Bar_wandzuraWilczek (G : StructureFunctions) (x Q2 : ℝ) :
    g2Bar (wandzuraWilczek G) x Q2 = 0 := by
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · simp [g2Bar_of_mem _ hx, g2WW_apply]
  · exact g2Bar_of_notMem _ hx Q2

/-- The remainder pair `(g₁, g₂bar)`: the same `g₁` as `G`, and `g₂` replaced by its twist-three
remainder `g2Bar G`. Together with `wandzuraWilczek G` it splits `G` on the physical interval
(`g2WW_add_g2Bar`). -/
def twistThreeRemainder (G : StructureFunctions) : StructureFunctions where
  g1 := G.g1
  g2 := g2Bar G

/-- The remainder pair has the `g₁` of `G`. -/
@[simp]
theorem twistThreeRemainder_g1 (G : StructureFunctions) : (twistThreeRemainder G).g1 = G.g1 :=
  (rfl)

/-- The `g₂` of the remainder pair is the twist-three remainder `g₂bar`. -/
@[simp]
theorem twistThreeRemainder_g2 (G : StructureFunctions) :
    (twistThreeRemainder G).g2 = g2Bar G :=
  (rfl)

/-- The remainder pair has physical support exactly when `g₁` does: its `g₂` vanishes off
`[0, 1]` by construction. -/
theorem hasPhysicalSupport_twistThreeRemainder_iff {G : StructureFunctions} :
    HasPhysicalSupport (twistThreeRemainder G) ↔ ∀ x Q2, x < 0 ∨ 1 < x → G.g1 x Q2 = 0 := by
  refine ⟨fun h => by simpa using h.support_g1, fun h => ⟨by simpa using h, fun x Q2 hx => ?_⟩⟩
  rw [twistThreeRemainder_g2, g2Bar_of_notMem]
  rintro ⟨h0, h1⟩
  rcases hx with hx | hx <;> linarith

/-- The remainder pair inherits physical support from `G`. -/
theorem HasPhysicalSupport.twistThreeRemainder {G : StructureFunctions}
    (h : HasPhysicalSupport G) : HasPhysicalSupport (twistThreeRemainder G) :=
  hasPhysicalSupport_twistThreeRemainder_iff.2 h.support_g1

/-- The remainder pair inherits `Regularity` from `G` at every scale at which the
Wandzura-Wilczek moments are licensed: `g₂^WW` is integrable on `[0, 1]`
(`WandzuraWilczekAssumptions.g2WW_integrableOn`), and the cut-off to `[0, 1]` makes the remainder
measurable on the whole line. -/
theorem Regularity.twistThreeRemainder {G : StructureFunctions} (hG : Regularity G)
    (hWW : ∀ Q2, WandzuraWilczekAssumptions G Q2) : Regularity (twistThreeRemainder G) where
  measurable_g1 := by simpa using hG.measurable_g1
  measurable_g2 Q2 := by
    rw [twistThreeRemainder_g2, g2Bar_eq_indicator,
      aestronglyMeasurable_indicator_iff measurableSet_Icc]
    exact (hG.measurable_g2 Q2).restrict.sub (hWW Q2).g2WW_integrableOn.aestronglyMeasurable
  integrableOn_g1 := by simpa using hG.integrableOn_g1
  integrableOn_g2 Q2 := by
    rw [twistThreeRemainder_g2, g2Bar_eq_indicator]
    exact ((hG.integrableOn_g2 Q2).sub (hWW Q2).g2WW_integrableOn).indicator measurableSet_Icc

/-! ### Moments of the remainder -/

/-- **The moments of the twist-three remainder.** For every natural `n`,

`∫₀¹ dx xⁿ g₂bar(x, Q²) = ∫₀¹ dx xⁿ (g₂(x, Q²) + (n/(n + 1)) g₁(x, Q²))`,

from the moment relation `∫₀¹ dx xⁿ g₂^WW = −(n/(n + 1)) ∫₀¹ dx xⁿ g₁` of
`integral_pow_mul_g2WW`. Only `WandzuraWilczekAssumptions` is assumed: when the right-hand
integrand is not integrable on `[0, 1]`, neither is the left-hand one, and both sides are `0`. -/
theorem integral_pow_mul_g2Bar (G : StructureFunctions) (Q2 : ℝ)
    (hWW : WandzuraWilczekAssumptions G Q2) (n : ℕ) :
    (∫ x in Set.Icc (0 : ℝ) 1, x ^ n * g2Bar G x Q2) =
      ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * (G.g2 x Q2 + n / (n + 1) * G.g1 x Q2) := by
  set c : ℝ := n / (n + 1)
  have hcont : ContinuousOn (fun x : ℝ => x ^ n) (Set.Icc (0 : ℝ) 1) :=
    (continuous_pow n).continuousOn
  have hg1 := hWW.g1_integrableOn.continuousOn_mul hcont isCompact_Icc
  have hWW' := hWW.g2WW_integrableOn.continuousOn_mul hcont isCompact_Icc
  -- The twist-two integrand `xⁿ (g₂^WW + c g₁)` is integrable with vanishing integral.
  have hh : IntegrableOn (fun x => x ^ n * (g2WW G x Q2 + c * G.g1 x Q2))
      (Set.Icc (0 : ℝ) 1) := by
    refine (hWW'.add (hg1.const_mul c)).congr_fun (fun x _ => ?_) measurableSet_Icc
    simp only [Pi.add_apply]
    ring
  have hh0 : (∫ x in Set.Icc (0 : ℝ) 1, x ^ n * (g2WW G x Q2 + c * G.g1 x Q2)) = 0 := by
    simp only [mul_add, mul_left_comm _ c]
    rw [integral_add hWW' (hg1.const_mul c), integral_const_mul,
      integral_pow_mul_g2WW G Q2 hWW n]
    ring
  have heq : Set.EqOn (fun x => x ^ n * g2Bar G x Q2)
      (fun x => x ^ n * (G.g2 x Q2 + c * G.g1 x Q2) -
        x ^ n * (g2WW G x Q2 + c * G.g1 x Q2)) (Set.Icc (0 : ℝ) 1) := fun x hx => by
    simp only [g2Bar_of_mem G hx]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc heq]
  by_cases hf : IntegrableOn (fun x => x ^ n * (G.g2 x Q2 + c * G.g1 x Q2)) (Set.Icc (0 : ℝ) 1)
  · rw [integral_sub hf hh, hh0, sub_zero]
  · -- Neither side is integrable: the twist-two integrand is, so their difference is not.
    rw [integral_undef hf, integral_undef]
    intro h'
    refine hf ((IntegrableOn.add h' hh).congr_fun (fun x _ => ?_) measurableSet_Icc)
    simp only [Pi.add_apply]
    ring

/-- The remainder has the same first moment as `g₂`, because `g₂^WW` has first moment zero
(`firstMoment_g2WW_eq_zero`). This is the `n = 0` case of `integral_pow_mul_g2Bar`. -/
theorem firstMomentG2_twistThreeRemainder (G : StructureFunctions) (Q2 : ℝ)
    (hWW : WandzuraWilczekAssumptions G Q2) :
    firstMomentG2 (twistThreeRemainder G) Q2 = firstMomentG2 G Q2 := by
  simpa [firstMomentG2] using integral_pow_mul_g2Bar G Q2 hWW 0

/-- The Burkhardt-Cottingham sum rule holds for the twist-three remainder exactly when it holds
for `g₂`. Under the same hypothesis it holds for the twist-two part
(`burkhardtCottingham_wandzuraWilczek`), so the sum rule is a constraint on the remainder
alone. -/
theorem burkhardtCottingham_twistThreeRemainder_iff (G : StructureFunctions)
    (hWW : ∀ Q2, WandzuraWilczekAssumptions G Q2) :
    BurkhardtCottingham (twistThreeRemainder G) ↔ BurkhardtCottingham G :=
  ⟨fun h => ⟨fun Q2 => firstMomentG2_twistThreeRemainder G Q2 (hWW Q2) ▸ h.bc Q2⟩,
    fun h => ⟨fun Q2 => (firstMomentG2_twistThreeRemainder G Q2 (hWW Q2)).symm ▸ h.bc Q2⟩⟩

/-! ### The reduced matrix element `d₂` -/

/-- The reduced twist-three matrix element `d₂(Q²) = 3 ∫₀¹ dx x² g₂bar(x, Q²)`, the
`x²`-weighted moment of the twist-three remainder, in the standard normalisation in which
`d₂ = ∫₀¹ dx x² (2 g₁ + 3 g₂)` (`d2_eq_integral`). -/
def d2 (G : StructureFunctions) (Q2 : ℝ) : ℝ :=
  3 * ∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 * g2Bar G x Q2

/-- The defining formula of `d2`. -/
theorem d2_def (G : StructureFunctions) (Q2 : ℝ) :
    d2 G Q2 = 3 * ∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 * g2Bar G x Q2 :=
  (rfl)

/-- **`d₂` as a moment of the physical structure functions**,

`d₂(Q²) = ∫₀¹ dx x² (2 g₁(x, Q²) + 3 g₂(x, Q²))`:

the `n = 2` case of `integral_pow_mul_g2Bar`. The right-hand side makes no reference to the
twist decomposition, which is what makes `d₂` measurable. -/
theorem d2_eq_integral (G : StructureFunctions) (Q2 : ℝ)
    (hWW : WandzuraWilczekAssumptions G Q2) :
    d2 G Q2 = ∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 * (2 * G.g1 x Q2 + 3 * G.g2 x Q2) := by
  rw [d2_def, integral_pow_mul_g2Bar G Q2 hWW 2, ← integral_const_mul]
  congr 1 with x
  push_cast
  ring

/-- `d₂` vanishes for every Wandzura-Wilczek pair, with no integrability hypothesis: the
remainder vanishes identically (`g2Bar_wandzuraWilczek`). With `d2_eq_integral` this gives
`∫₀¹ dx x² (2 g₁ + 3 g₂^WW) = 0` whenever `WandzuraWilczekAssumptions` holds. -/
@[simp]
theorem d2_wandzuraWilczek (G : StructureFunctions) (Q2 : ℝ) : d2 (wandzuraWilczek G) Q2 = 0 := by
  simp [d2_def]

/-- **A nonzero `d₂` is a signal of twist three.** If `d₂(Q²) ≠ 0`, then `g₂(·, Q²)` differs from
its Wandzura-Wilczek part somewhere on the physical interval. No hypothesis on `g₁` or `g₂` is
needed. -/
theorem exists_g2_ne_g2WW_of_d2_ne_zero {G : StructureFunctions} {Q2 : ℝ} (h : d2 G Q2 ≠ 0) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, G.g2 x Q2 ≠ g2WW G x Q2 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  refine h ?_
  rw [d2_def, setIntegral_congr_fun measurableSet_Icc (g := fun _ => 0) fun x hx => by
    simp [g2Bar_of_mem G hx, hcon x hx]]
  simp

/-- **An explicit pair with nonzero `d₂`.** The pair `g₁ = x`, `g₂ = 0` on `[0, 1]`
(`modelStructureFunctions`) has `d₂ = 2 ∫₀¹ dx x³ = 1/2` at every scale. By
`exists_g2_ne_g2WW_of_d2_ne_zero` its vanishing `g₂` is therefore not the Wandzura-Wilczek `g₂`
of its `g₁`. -/
theorem d2_modelStructureFunctions (Q2 : ℝ) : d2 modelStructureFunctions Q2 = 1 / 2 := by
  rw [d2_eq_integral _ Q2 (wandzuraWilczekAssumptions_modelStructureFunctions Q2)]
  have heq : (fun x : ℝ => x ^ 2 * (2 * modelStructureFunctions.g1 x Q2 +
      3 * modelStructureFunctions.g2 x Q2)) =
      fun x => 2 * (x ^ 2 * modelStructureFunctions.g1 x Q2) := by
    funext x
    simp only [modelStructureFunctions]
    ring
  rw [heq, integral_const_mul, integral_pow_mul_modelG1]
  norm_num

end Polarized
end DIS
end Scattering
end QFT
end EpsilonEridani
