/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.Polarized.SumRules

/-!
# The twist-three part of `g₂` and the reduced matrix element `d₂`

The Wandzura-Wilczek expression `g₂^WW` (`Polarized.g2WW`) is the part of `g₂` fixed by `g₁`
alone. What is left over,

`g₂bar(x, Q²) = g₂(x, Q²) − g₂^WW(x, Q²)`,

is conventionally called the twist-three remainder (`Polarized.g2Bar`). In this file it is only
the deviation of `g₂` from the Wandzura-Wilczek relation. Identifying it with twist-three operator
content needs the operator-product-expansion input that `g₂^WW` is the whole twist-two part of
`g₂`. That input is not formalised here, and nothing below depends on it. Its `x²`-weighted
moment is the reduced matrix element

`d₂(Q²) = 3 ∫₀¹ dx x² g₂bar(x, Q²)`

(`Polarized.d2`), which in the operator-product expansion is the matrix element of a
quark-gluon operator; here it is defined as a moment of structure functions, and nothing is
claimed about the operator.

The remainder pair `twistThreeRemainder G = (g₁, g₂bar)` inherits `Regularity` from `G`
(`Regularity.twistThreeRemainder`). It does not in general inherit
physical support. Off `[0, 1]` the remainder is `−g₂^WW` whenever `g₂` vanishes there, and
`g₂^WW` need not vanish there (`g2WW_modelStructureFunctions_of_neg`). So, given that `g₂` is
supported in `[0, 1]`, the remainder pair has physical support exactly when the Wandzura-Wilczek
pair does (`hasPhysicalSupport_twistThreeRemainder_iff`), and the model pair is an explicit failure
(`not_hasPhysicalSupport_twistThreeRemainder_modelStructureFunctions`). Every moment below is an
integral over `[0, 1]`, so none is affected.

## Main statements

* `integral_pow_mul_g2Bar`: for every natural `n`, the moments of the remainder are moments of
  the physical structure functions,
  `∫₀¹ dx xⁿ g₂bar = ∫₀¹ dx xⁿ (g₂ + (n/(n + 1)) g₁)`,
  by the moment relation `integral_pow_mul_g2WW` for `g₂^WW`. The only hypothesis is
  integrability of `xⁿ g₁` on `[0, 1]`, which `WandzuraWilczekAssumptions` implies for every `n`.
  No integrability of `g₂` is assumed: if `xⁿ (g₂ + (n/(n + 1)) g₁)` is not integrable on
  `[0, 1]`, neither is `xⁿ g₂bar`.
* `firstMomentG2_twistThreeRemainder`, `burkhardtCottingham_twistThreeRemainder_iff`: the
  remainder has the same first moment as `g₂`, so the Burkhardt-Cottingham sum rule holds for the
  remainder exactly when it holds for `g₂`, consistently with its holding for `g₂^WW`
  (`burkhardtCottingham_wandzuraWilczek`).
* `d2_eq_integral`: when `x² g₁` is integrable on `[0, 1]`, `d₂ = ∫₀¹ dx x² (2 g₁ + 3 g₂)`, with
  no twist separation on the right. When `x² g₂(·, Q²)` is integrable on `[0, 1]` (for instance
  under `Regularity`) this is the form in which `d₂` is measured. Without that, both sides may be
  undefined integrals, equal only through the value `0` that Lean assigns to them.
* `d2_wandzuraWilczek`: `d₂` vanishes for every Wandzura-Wilczek pair, and
  `exists_g2_ne_g2WW_of_d2_ne_zero`: a nonzero `d₂` forces `g₂ ≠ g₂^WW` somewhere on `[0, 1]`,
  whatever `g₁` is. A nonzero `d₂` thus signals, model-independently, a failure of the
  Wandzura-Wilczek relation. Reading this as a signal of twist-three operators needs the
  operator-product-expansion input that is not formalised here.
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

/-- The twist-three remainder `g₂bar(x, Q²) = g₂(x, Q²) − g₂^WW(x, Q²)`: the deviation of `g₂`
from the Wandzura-Wilczek relation. -/
def g2Bar (G : StructureFunctions) (x Q2 : ℝ) : ℝ :=
  G.g2 x Q2 - g2WW G x Q2

/-- The defining formula of `g2Bar`. -/
theorem g2Bar_apply (G : StructureFunctions) (x Q2 : ℝ) :
    g2Bar G x Q2 = G.g2 x Q2 - g2WW G x Q2 :=
  (rfl)

/-- `g₂` splits into its Wandzura-Wilczek part and the remainder, `g₂ = g₂^WW + g₂bar`. -/
@[simp]
theorem g2WW_add_g2Bar (G : StructureFunctions) (x Q2 : ℝ) :
    g2WW G x Q2 + g2Bar G x Q2 = G.g2 x Q2 := by
  rw [g2Bar_apply]
  ring

/-- A Wandzura-Wilczek pair has no twist-three remainder: `g₂^WW` is built from `g₁` alone, and
`wandzuraWilczek G` has the same `g₁` as `G`. -/
@[simp]
theorem g2Bar_wandzuraWilczek (G : StructureFunctions) (x Q2 : ℝ) :
    g2Bar (wandzuraWilczek G) x Q2 = 0 := by
  simp [g2Bar_apply, g2WW_apply]

/-- The remainder pair `(g₁, g₂bar)`: the same `g₁` as `G`, and `g₂` replaced by its twist-three
remainder `g2Bar G`. Together with `wandzuraWilczek G` it splits `G` (`g2WW_add_g2Bar`). -/
def twistThreeRemainder (G : StructureFunctions) : StructureFunctions where
  g1 := G.g1
  g2 := g2Bar G

-- The projection lemmas are written by hand rather than generated by `@[simps]`: the body of
-- `twistThreeRemainder` is not exposed, and the module system rejects `@[simps]`'s `rfl`-proofs
-- of exported lemmas about an unexposed definition.

/-- The remainder pair has the `g₁` of `G`. -/
@[simp]
theorem twistThreeRemainder_g1 (G : StructureFunctions) : (twistThreeRemainder G).g1 = G.g1 :=
  (rfl)

/-- The `g₂` of the remainder pair is the twist-three remainder `g₂bar`. -/
@[simp]
theorem twistThreeRemainder_g2 (G : StructureFunctions) :
    (twistThreeRemainder G).g2 = g2Bar G :=
  (rfl)

/-- Given that `g₂` is supported in `[0, 1]`, the remainder pair has physical support exactly when
the Wandzura-Wilczek pair does: both have the `g₁` of `G`, and off `[0, 1]` the remainder is
`0 − g₂^WW`. No support hypothesis on `g₁` is needed. -/
theorem hasPhysicalSupport_twistThreeRemainder_iff {G : StructureFunctions}
    (hG2 : ∀ x Q2, x < 0 ∨ 1 < x → G.g2 x Q2 = 0) :
    HasPhysicalSupport (twistThreeRemainder G) ↔ HasPhysicalSupport (wandzuraWilczek G) := by
  constructor <;> exact fun h => ⟨by simpa using h.support_g1, fun x Q2 hx => by
    simpa [g2Bar_apply, hG2 x Q2 hx] using h.support_g2 x Q2 hx⟩

/-- The remainder pair need not inherit physical support from `G`. The model pair has physical
support (`assumptions_modelStructureFunctions`), but its remainder is `0 − 1 = −1` at every
`x < 0` (`g2WW_modelStructureFunctions_of_neg`). -/
theorem not_hasPhysicalSupport_twistThreeRemainder_modelStructureFunctions :
    ¬ HasPhysicalSupport (twistThreeRemainder modelStructureFunctions) := by
  intro h
  have h1 := h.support_g2 (-1) 0 (Or.inl (by norm_num))
  rw [twistThreeRemainder_g2, g2Bar_apply,
    g2WW_modelStructureFunctions_of_neg (by norm_num)] at h1
  simp at h1

/-- The remainder pair inherits `Regularity` from `G`. `g₂^WW` is measurable whenever `g₁` is
(`aestronglyMeasurable_g2WW`), and integrable on `[0, 1]` because a regular pair satisfies
`WandzuraWilczekAssumptions` (`Regularity.wandzuraWilczekAssumptions`,
`WandzuraWilczekAssumptions.g2WW_integrableOn`). -/
theorem Regularity.twistThreeRemainder {G : StructureFunctions} (hG : Regularity G) :
    Regularity (twistThreeRemainder G) where
  measurable_g1 := by simpa using hG.measurable_g1
  measurable_g2 Q2 := by
    simp only [twistThreeRemainder_g2, g2Bar_apply]
    exact (hG.measurable_g2 Q2).sub (aestronglyMeasurable_g2WW (hG.measurable_g1 Q2))
  integrableOn_g1 := by simpa using hG.integrableOn_g1
  integrableOn_g2 Q2 := by
    simp only [twistThreeRemainder_g2, g2Bar_apply]
    exact (hG.integrableOn_g2 Q2).sub (hG.wandzuraWilczekAssumptions Q2).g2WW_integrableOn

/-! ### Moments of the remainder -/

/-- **The moments of the twist-three remainder.** For every natural `n`,

`∫₀¹ dx xⁿ g₂bar(x, Q²) = ∫₀¹ dx xⁿ (g₂(x, Q²) + (n/(n + 1)) g₁(x, Q²))`,

from the moment relation `∫₀¹ dx xⁿ g₂^WW = −(n/(n + 1)) ∫₀¹ dx xⁿ g₁` of
`integral_pow_mul_g2WW`. Only the weight-`n` hypothesis of that relation is assumed:
integrability of `xⁿ g₁(·, Q²)` on `[0, 1]`, which `WandzuraWilczekAssumptions` implies for every
`n` (`WandzuraWilczekAssumptions.integrableOn_pow_mul_g1`) and which is strictly weaker for
`n > 0`. When `xⁿ g₂(·, Q²)` is integrable on `[0, 1]` (for instance under `Regularity`), both
sides are genuine integrals and this is the physical moment identity. Otherwise the left-hand
integrand is integrable exactly when the right-hand one is, so either both sides are genuine
integrals or both are undefined, with the value `0` that Lean assigns to an undefined integral.
An integrability hypothesis on `g₂` would only weaken the statement. -/
theorem integral_pow_mul_g2Bar (G : StructureFunctions) (Q2 : ℝ) {n : ℕ}
    (hn : IntegrableOn (fun x : ℝ => x ^ n * G.g1 x Q2) (Set.Icc (0 : ℝ) 1)) :
    (∫ x in Set.Icc (0 : ℝ) 1, x ^ n * g2Bar G x Q2) =
      ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * (G.g2 x Q2 + n / (n + 1) * G.g1 x Q2) := by
  set c : ℝ := n / (n + 1)
  have hWW' := integrableOn_pow_mul_g2WW hn
  -- The Wandzura-Wilczek integrand `xⁿ (g₂^WW + c g₁)` is integrable with vanishing integral.
  have hh : IntegrableOn (fun x => x ^ n * (g2WW G x Q2 + c * G.g1 x Q2))
      (Set.Icc (0 : ℝ) 1) := by
    refine (hWW'.add (hn.const_mul c)).congr_fun (fun x _ => ?_) measurableSet_Icc
    simp only [Pi.add_apply]
    ring
  have hh0 : (∫ x in Set.Icc (0 : ℝ) 1, x ^ n * (g2WW G x Q2 + c * G.g1 x Q2)) = 0 := by
    simp only [mul_add, mul_left_comm _ c]
    rw [integral_add hWW' (hn.const_mul c), integral_const_mul,
      integral_pow_mul_g2WW G Q2 hn]
    ring
  have heq : Set.EqOn (fun x => x ^ n * g2Bar G x Q2)
      (fun x => x ^ n * (G.g2 x Q2 + c * G.g1 x Q2) -
        x ^ n * (g2WW G x Q2 + c * G.g1 x Q2)) (Set.Icc (0 : ℝ) 1) := fun x _ => by
    simp only [g2Bar_apply]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc heq]
  by_cases hf : IntegrableOn (fun x => x ^ n * (G.g2 x Q2 + c * G.g1 x Q2)) (Set.Icc (0 : ℝ) 1)
  · rw [integral_sub hf hh, hh0, sub_zero]
  · -- Neither side is integrable: the Wandzura-Wilczek integrand is, so their difference is not.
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
  simpa [firstMomentG2] using integral_pow_mul_g2Bar G Q2 (hWW.integrableOn_pow_mul_g1 0)

/-- The Burkhardt-Cottingham sum rule holds for the twist-three remainder exactly when it holds
for `g₂`. Under the same hypothesis it holds for the Wandzura-Wilczek part
(`burkhardtCottingham_wandzuraWilczek`), so the sum rule is a constraint on the remainder
alone. -/
theorem burkhardtCottingham_twistThreeRemainder_iff (G : StructureFunctions)
    (hWW : ∀ Q2, WandzuraWilczekAssumptions G Q2) :
    BurkhardtCottingham (twistThreeRemainder G) ↔ BurkhardtCottingham G :=
  ⟨fun h => ⟨fun Q2 => firstMomentG2_twistThreeRemainder G Q2 (hWW Q2) ▸ h.bc Q2⟩,
    fun h => ⟨fun Q2 => (firstMomentG2_twistThreeRemainder G Q2 (hWW Q2)).symm ▸ h.bc Q2⟩⟩

/-! ### The reduced matrix element `d₂` -/

/-- The reduced matrix element `d₂(Q²) = 3 ∫₀¹ dx x² g₂bar(x, Q²)`, the `x²`-weighted moment of
the remainder `g₂ − g₂^WW`, in the standard normalisation in which, when `x² g₁` is integrable
on `[0, 1]`, `d₂ = ∫₀¹ dx x² (2 g₁ + 3 g₂)` (`d2_eq_integral`). It is defined
as a moment of structure functions. Its identification with a twist-three operator matrix element
is not claimed. -/
def d2 (G : StructureFunctions) (Q2 : ℝ) : ℝ :=
  3 * ∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 * g2Bar G x Q2

/-- The defining formula of `d2`. -/
theorem d2_def (G : StructureFunctions) (Q2 : ℝ) :
    d2 G Q2 = 3 * ∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 * g2Bar G x Q2 :=
  (rfl)

/-- **`d₂` as a moment of the physical structure functions**,

`d₂(Q²) = ∫₀¹ dx x² (2 g₁(x, Q²) + 3 g₂(x, Q²))`:

the `n = 2` case of `integral_pow_mul_g2Bar`. The right-hand side makes no reference to the
twist decomposition. Only the weight-two hypothesis is assumed: integrability of `x² g₁(·, Q²)`
on `[0, 1]`, which `WandzuraWilczekAssumptions` implies
(`WandzuraWilczekAssumptions.integrableOn_pow_mul_g1`).
When `x² g₂(·, Q²)` is integrable on `[0, 1]` (for instance under `Regularity`), both sides are
genuine integrals, and this is what makes `d₂` measurable from `g₁` and `g₂`. Otherwise both
sides may be undefined integrals, and the identity then holds only through the value `0` that
Lean assigns to them. -/
theorem d2_eq_integral (G : StructureFunctions) (Q2 : ℝ)
    (h2 : IntegrableOn (fun x : ℝ => x ^ 2 * G.g1 x Q2) (Set.Icc (0 : ℝ) 1)) :
    d2 G Q2 = ∫ x in Set.Icc (0 : ℝ) 1, x ^ 2 * (2 * G.g1 x Q2 + 3 * G.g2 x Q2) := by
  rw [d2_def, integral_pow_mul_g2Bar G Q2 h2, ← integral_const_mul]
  congr 1 with x
  push_cast
  ring

/-- `d₂` vanishes for every Wandzura-Wilczek pair, with no integrability hypothesis: the
remainder vanishes identically (`g2Bar_wandzuraWilczek`). With `d2_eq_integral` this gives
`∫₀¹ dx x² (2 g₁ + 3 g₂^WW) = 0` whenever `x² g₁` is integrable on `[0, 1]`. -/
@[simp]
theorem d2_wandzuraWilczek (G : StructureFunctions) (Q2 : ℝ) : d2 (wandzuraWilczek G) Q2 = 0 := by
  simp [d2_def]

/-- **A nonzero `d₂` signals a failure of the Wandzura-Wilczek relation.** If `d₂(Q²) ≠ 0`, then
`g₂(·, Q²)` differs from its Wandzura-Wilczek expression somewhere on the physical interval. No
hypothesis on `g₁` or `g₂` is needed. -/
theorem exists_g2_ne_g2WW_of_d2_ne_zero {G : StructureFunctions} {Q2 : ℝ} (h : d2 G Q2 ≠ 0) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, G.g2 x Q2 ≠ g2WW G x Q2 := by
  rw [d2_def] at h
  obtain ⟨x, hx, hne⟩ := exists_ne_zero_of_setIntegral_ne_zero (right_ne_zero_of_mul h)
  exact ⟨x, hx, fun heq => hne (by simp [g2Bar_apply, heq])⟩

/-- **An explicit pair with nonzero `d₂`.** The pair `g₁ = x`, `g₂ = 0` on `[0, 1]`
(`modelStructureFunctions`) has `d₂ = 2 ∫₀¹ dx x³ = 1/2` at every scale. By
`exists_g2_ne_g2WW_of_d2_ne_zero` its vanishing `g₂` is therefore not the Wandzura-Wilczek `g₂`
of its `g₁`. -/
theorem d2_modelStructureFunctions (Q2 : ℝ) : d2 modelStructureFunctions Q2 = 1 / 2 := by
  rw [d2_eq_integral _ Q2
    ((wandzuraWilczekAssumptions_modelStructureFunctions Q2).integrableOn_pow_mul_g1 2)]
  have heq : (fun x : ℝ => x ^ 2 * (2 * modelStructureFunctions.g1 x Q2 +
      3 * modelStructureFunctions.g2 x Q2)) =
      fun x => 2 * (x ^ 2 * modelStructureFunctions.g1 x Q2) := by
    funext x
    simp only [modelStructureFunctions_g2_apply]
    ring
  rw [heq, integral_const_mul, integral_pow_mul_modelG1]
  norm_num

end Polarized
end DIS
end Scattering
end QFT
end EpsilonEridani
