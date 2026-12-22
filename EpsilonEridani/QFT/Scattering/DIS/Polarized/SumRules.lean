/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import EpsilonEridani.Mathematics.Calculus.IntegralRpow
public import EpsilonEridani.QFT.Scattering.DIS.Polarized.Basic
import TauCeti.MeasureTheory.Integral.Prod.Basic
/-!

# Polarized Sum Rules

## i. Overview

This module states the polarized DIS sum rules as what they are: identities for the first
moments `Γ₁(Q²) = ∫₀¹ dx g₁(x, Q²)` and `Γ₂(Q²) = ∫₀¹ dx g₂(x, Q²)`.

**Moment convention.** Weighted moments here carry an explicit weight `xⁿ`,
`∫₀¹ dx xⁿ g(x, Q²)`, the scale of `EpsilonEridani.Particles.Parton.PDF.mellinMoment`, where
`mellinMoment f n = ∫₀¹ dx xⁿ f`. The literature's `n`-th moment `∫₀¹ dx xⁿ⁻¹ g` is index
`n − 1` on this scale. `firstMomentG1` and `firstMomentG2` are the weight-`x⁰` case `n = 0`
(literature index `1`): plain integrals over `[0, 1]`. The sum rules of §A–C use only these.

## ii. Key results

- `BjorkenSumRule` — the proton-neutron non-singlet identity, with the nucleon axial
  charge ratio `g_A/g_V` and the perturbative correction series as explicit inputs rather
  than hard-coded numbers.
- `EllisJaffeSumRule` — the proton-only statement. It is *conditional* on a vanishing
  strange-quark polarization, and that hypothesis is an explicit field, because the sum
  rule is violated experimentally: stating it unconditionally would formalize a falsehood
  about the physical proton.
- `BurkhardtCottingham` — `Γ₂(Q²) = 0`.
- `g2WW`, `wandzuraWilczek` — the twist-2 Wandzura-Wilczek expression for `g₂` in terms of
  `g₁`, together with its moments `integral_pow_mul_g2WW`: for every natural `n`,
  `∫₀¹ dx xⁿ g₂^WW = −(n/(n + 1)) ∫₀¹ dx xⁿ g₁` (the moment form of the Wandzura-Wilczek
  relation, as stated by Cortes, Pire and Ralston), by a Fubini argument on the triangle
  `0 ≤ x < y ≤ 1` (`integral_pow_mul_tail_swap`). Its `n = 0` case is
  `firstMoment_g2WW_eq_zero`, so the Wandzura-Wilczek `g₂` satisfies the Burkhardt-Cottingham
  sum rule (`burkhardtCottingham_wandzuraWilczek`). `WandzuraWilczekAssumptions`, whose one field
  `prod_integrable` is the product-measure integrability that Fubini needs, is equivalent to
  integrability of `g₁` on `[0, 1]`. The `n`-th moment needs only its weight-`n` analogue,
  integrability of `xⁿ g₁` on `[0, 1]` (`prod_integrable_pow_of_integrableOn`), which
  `WandzuraWilczekAssumptions` implies for every `n` and which is strictly weaker for `n > 0`.

## iii. Table of contents

- A. Bjorken sum rule
- B. Ellis-Jaffe sum rule
- C. Burkhardt-Cottingham sum rule
- D. Wandzura-Wilczek relation
- E. An explicit structure-function pair
- F. Remaining targets, not yet formalized here

## References

- J. D. Bjorken, Phys. Rev. **148** (1966) 1467.
- J. Ellis and R. L. Jaffe, Phys. Rev. D **9** (1974) 1444.
- H. Burkhardt and W. N. Cottingham, Ann. Phys. **56** (1970) 453.
- S. Wandzura and F. Wilczek, Phys. Lett. B **72** (1977) 195.
- J. L. Cortes, B. Pire and J. P. Ralston, Z. Phys. C **55** (1992) 409.

-/

@[expose] public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Polarized

/-! ## A. Bjorken sum rule -/

/-- The Bjorken sum rule for a proton/neutron pair of polarized structure functions.

`Γ₁ᵖ(Q²) − Γ₁ⁿ(Q²) = (1/6) |g_A/g_V| (1 + Δ(Q²))`, an identity for the non-singlet
combination of first moments, tied to the nucleon axial charge.

Both `gAOverGV` and the perturbative correction `correction` are inputs rather than
derived quantities. `gAOverGV` is a nucleon matrix element that this repository does not
yet formalize (see the note at the end of the module); `correction` is the QCD radiative
series, which is scheme- and order-dependent, so it is kept an abstract function of `Q²`
rather than a hard-coded expansion. -/
structure BjorkenSumRule (Gp Gn : StructureFunctions) (gAOverGV : ℝ)
    (correction : ℝ → ℝ) : Prop where
  /-- The non-singlet first-moment identity, at every scale. -/
  bjorken : ∀ Q2, firstMomentG1 Gp Q2 - firstMomentG1 Gn Q2
    = (1 / 6) * |gAOverGV| * (1 + correction Q2)

/-- The experimental use of the Bjorken sum rule: it determines `|g_A/g_V|` from the
measured non-singlet first moment, once the perturbative correction is known.

This is an inversion of the sum rule, not a restatement of it. -/
lemma abs_gAOverGV_eq_of_bjorken
    (Gp Gn : StructureFunctions) (gAOverGV : ℝ) (correction : ℝ → ℝ)
    (hB : BjorkenSumRule Gp Gn gAOverGV correction)
    (Q2 : ℝ) (hCorr : 1 + correction Q2 ≠ 0) :
    |gAOverGV|
      = 6 * (firstMomentG1 Gp Q2 - firstMomentG1 Gn Q2) / (1 + correction Q2) := by
  have h := hB.bjorken Q2
  rw [eq_div_iff hCorr, h]
  ring

/-! ## B. Ellis-Jaffe sum rule -/

/-- The Ellis-Jaffe sum rule for the proton.

Unlike the Bjorken sum rule this is *not* a consequence of current algebra alone: it needs
the extra hypothesis that the strange-quark polarization vanishes. That hypothesis is the
field `strange_unpolarized`, and it is what the measurement of `Γ₁ᵖ` falsified — the
"proton spin problem". Formalizing the conclusion without carrying the hypothesis would
state something false about the physical proton.

The structure therefore carries the leading-twist flavour decomposition of the first
moment as a separate field, so that `strange_unpolarized` is a hypothesis that does real
work on it, rather than a free-floating equation about an unconstrained function.

`deltaU`, `deltaD`, `deltaS` are the scale-dependent quark helicity charges
`Δq(Q²) = ∫₀¹ dx [Δq(x, Q²) + Δq̄(x, Q²)]`, and the quark charge weights are
`e_u² = 4/9`, `e_d² = e_s² = 1/9`. -/
structure EllisJaffeSumRule (Gp : StructureFunctions)
    (deltaU deltaD deltaS : ℝ → ℝ) (correction : ℝ → ℝ) : Prop where
  /-- Leading-twist quark-parton decomposition of the proton first moment,
  `Γ₁ᵖ = ½ Σ_q e_q² Δq`, dressed by the perturbative correction. -/
  moment_decomposition : ∀ Q2,
    firstMomentG1 Gp Q2
      = (1 / 2) * ((4 / 9) * deltaU Q2 + (1 / 9) * deltaD Q2 + (1 / 9) * deltaS Q2)
        * (1 + correction Q2)
  /-- The SU(3)-symmetric hypothesis of a vanishing strange-quark polarization. This is
  the assumption that experiment rejects. -/
  strange_unpolarized : ∀ Q2, deltaS Q2 = 0

/-- The Ellis-Jaffe prediction: under a vanishing strange polarization, the proton first
moment is fixed by the up and down helicity charges alone.

`Γ₁ᵖ(Q²) = (1/18) (4 Δu(Q²) + Δd(Q²)) (1 + Δ(Q²))`. -/
lemma ellisJaffe_prediction
    (Gp : StructureFunctions) (deltaU deltaD deltaS correction : ℝ → ℝ)
    (hEJ : EllisJaffeSumRule Gp deltaU deltaD deltaS correction)
    (Q2 : ℝ) :
    firstMomentG1 Gp Q2
      = (1 / 18) * (4 * deltaU Q2 + deltaD Q2) * (1 + correction Q2) := by
  rw [hEJ.moment_decomposition Q2, hEJ.strange_unpolarized Q2]
  ring

/-! ## C. Burkhardt-Cottingham sum rule -/

/-- The Burkhardt-Cottingham sum rule, `∫₀¹ dx g₂(x, Q²) = 0` at every scale.

It follows from the analytic structure of the forward virtual Compton amplitude rather
than from the parton model, so at this level it is a hypothesis; `g2WW` below gives a
family of structure functions that provably satisfies it. -/
structure BurkhardtCottingham (G : StructureFunctions) : Prop where
  /-- The vanishing of the first moment of `g₂`, at every scale. -/
  bc : ∀ Q2, firstMomentG2 G Q2 = 0

/-! ## D. Wandzura-Wilczek relation -/

/-- The Wandzura-Wilczek (twist-2) expression for `g₂` in terms of `g₁`:

`g₂^WW(x, Q²) = −g₁(x, Q²) + ∫_x¹ (dy / y) g₁(y, Q²)`.

The tail integral is taken over `Set.Ioc x 1`; the half-open interval is the natural one
for the triangle decomposition `0 ≤ x < y ≤ 1` used below, and differs from `Set.Icc x 1`
by a null set, so the value is unchanged. -/
def g2WW (G : StructureFunctions) (x Q2 : ℝ) : ℝ :=
  -G.g1 x Q2 + ∫ y in Set.Ioc x 1, G.g1 y Q2 / y

/-- The defining formula of `g2WW`: `g₂^WW(x, Q²) = −g₁(x, Q²) + ∫_(x,1] (dy / y) g₁(y, Q²)`. -/
lemma g2WW_apply (G : StructureFunctions) (x Q2 : ℝ) :
    g2WW G x Q2 = -G.g1 x Q2 + ∫ y in Set.Ioc x 1, G.g1 y Q2 / y :=
  rfl

/-- The Wandzura-Wilczek structure-function pair built from a given `g₁`: the same `g₁`,
and `g₂` replaced by its twist-2 Wandzura-Wilczek expression. -/
@[simps]
def wandzuraWilczek (G : StructureFunctions) : StructureFunctions where
  g1 := G.g1
  g2 := g2WW G

/-- Integrability hypothesis needed to evaluate the moments of the Wandzura-Wilczek `g₂` at a
fixed scale `Q²`.

It is collected here rather than assumed inline at each use, per the repository convention for
definitions that integrate. Only `g₁` appears: `g₂^WW` is built from it. The one-dimensional
integrability of `g₁` and of the tail on `[0, 1]` are not separate fields: both follow from
`prod_integrable` (`WandzuraWilczekAssumptions.g1_integrableOn`, then `integrableOn_pow_mul_tail`
at `n = 0`). Conversely, integrability of `g₁` on `[0, 1]` implies `prod_integrable`
(`wandzuraWilczekAssumptions_iff_integrableOn`). -/
structure WandzuraWilczekAssumptions (G : StructureFunctions) (Q2 : ℝ) : Prop where
  /-- The integrand of the double integral is integrable for the product measure on
  `[0, 1] × [0, 1]`. This is exactly the hypothesis that licenses the Fubini swap
  `∫₀¹ dx ∫_x¹ dy = ∫₀¹ dy ∫₀^y dx`. -/
  prod_integrable :
    MeasureTheory.Integrable
      (fun p : ℝ × ℝ => if p.1 < p.2 then G.g1 p.2 Q2 / p.2 else 0)
      ((MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))

/-- The `x`-slice of the Wandzura-Wilczek product integrand: for `0 ≤ x`, the tail `(x, 1]` is
exactly the part of `[0, 1]` above `x`, so the tail integral is the integral over the *fixed*
set `[0, 1]` against an `if`. That is what makes the product measure in `prod_integrable` the
right one for Fubini. -/
private lemma integral_tail_eq_setIntegral_ite (G : StructureFunctions) (Q2 : ℝ) {x : ℝ}
    (hx : 0 ≤ x) :
    (∫ y in Set.Ioc x 1, G.g1 y Q2 / y)
      = ∫ y in Set.Icc (0 : ℝ) 1, if x < y then G.g1 y Q2 / y else 0 := by
  have hset : Set.Icc (0 : ℝ) 1 ∩ Set.Ioi x = Set.Ioc x 1 := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hx.trans h.1.le, h.2⟩, h.1⟩⟩
  rw [← hset, ← MeasureTheory.setIntegral_indicator measurableSet_Ioi]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  by_cases h : x < y <;> simp [h]

/-- The `y`-slice of the weighted Wandzura-Wilczek product integrand: for `y ∈ [0, 1]` the
inner `x`-integral is `∫_[0,y) dx xⁿ = yⁿ⁺¹/(n + 1)` times the constant `g₁(y)/y`. -/
private lemma setIntegral_pow_mul_ite (G : StructureFunctions) (Q2 : ℝ) (n : ℕ) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x in Set.Icc (0 : ℝ) 1, x ^ n * (if x < y then G.g1 y Q2 / y else 0))
      = G.g1 y Q2 / y * (y ^ (n + 1) / (n + 1)) := by
  have hset : Set.Icc (0 : ℝ) 1 ∩ Set.Iio y = Set.Ico 0 y := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio, Set.mem_Ico]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.le.trans hy.2⟩, h.2⟩⟩
  have hind : Set.EqOn (fun x : ℝ => x ^ n * (if x < y then G.g1 y Q2 / y else 0))
      (Set.indicator (Set.Iio y) fun x => x ^ n * (G.g1 y Q2 / y)) (Set.Icc (0 : ℝ) 1) :=
    fun x _ => by by_cases h : x < y <;> simp [h]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc hind,
    MeasureTheory.setIntegral_indicator measurableSet_Iio, hset,
    MeasureTheory.integral_mul_const, setIntegral_Ico_pow hy.1, zero_pow n.succ_ne_zero,
    sub_zero]
  ring

/-- `g₁(·, Q²)` is integrable on the physical support `[0, 1]`: up to the null point `y = 0`
it is the `y`-marginal `g₁(y)/y · y` of the integrand of `prod_integrable`. -/
lemma WandzuraWilczekAssumptions.g1_integrableOn
    {G : StructureFunctions} {Q2 : ℝ} (hWW : WandzuraWilczekAssumptions G Q2) :
    MeasureTheory.IntegrableOn (fun x : ℝ => G.g1 x Q2) (Set.Icc (0 : ℝ) 1) := by
  refine hWW.prod_integrable.integral_prod_right.congr ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc,
    MeasureTheory.ae_restrict_of_ae (MeasureTheory.Measure.ae_ne MeasureTheory.volume (0 : ℝ))]
    with y hy hy0
  have h := setIntegral_pow_mul_ite G Q2 0 hy
  simp only [pow_zero, one_mul] at h
  rw [h]
  simp [hy0]

/-- The Wandzura-Wilczek `g₂(·, Q²)` is almost-everywhere strongly measurable on the whole line
whenever `g₁(·, Q²)` is: the tail `x ↦ ∫_(x,1] dy g₁(y)/y` is a parametric integral of the jointly
measurable integrand `1_{x < y ≤ 1} g₁(y)/y`. -/
lemma aestronglyMeasurable_g2WW {G : StructureFunctions} {Q2 : ℝ}
    (h : MeasureTheory.AEStronglyMeasurable (fun x : ℝ => G.g1 x Q2)) :
    MeasureTheory.AEStronglyMeasurable (fun x : ℝ => g2WW G x Q2) := by
  simp only [g2WW_apply]
  exact h.neg.add (TauCeti.aestronglyMeasurable_setIntegral_of_measurableSet
    (K := fun _ y => G.g1 y Q2 / y) (R := fun x y => y ∈ Set.Ioc x 1)
    (h.div₀ measurable_id.aestronglyMeasurable).comp_snd
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)))

/-- **The Wandzura-Wilczek product integrand of a function integrable on `[0, 1]` is
integrable.** For `f` integrable on `[0, 1]`, the integrand `(x, y) ↦ f(y)/y` on the triangle
`x < y` (and `0` off it) is integrable for the product measure on `[0, 1] × [0, 1]`, so the
Fubini swap `∫₀¹ dx ∫_x¹ dy = ∫₀¹ dy ∫₀^y dx` applies to it. -/
lemma integrable_ite_lt_div_of_integrableOn {f : ℝ → ℝ}
    (h : MeasureTheory.IntegrableOn f (Set.Icc (0 : ℝ) 1)) :
    MeasureTheory.Integrable (fun p : ℝ × ℝ => if p.1 < p.2 then f p.2 / p.2 else 0)
      ((MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  -- TauCeti's triangular-kernel integrability `integrable_indicator_lt_pow_smul` at `t = 0`,
  -- `j = 0`, applied to `f(y)/y` cut off at `y = 1`, needs only `y · f(y)/y = f(y)`
  -- integrable on `(0, 1]`.
  set g : ℝ → ℝ := (Set.Iic 1).indicator fun y => f y / y with hg
  have hg1 : MeasureTheory.IntegrableOn (fun τ => (τ - 0) ^ (0 + 1) • g τ) (Set.Ioi 0) := by
    have h' : MeasureTheory.IntegrableOn ((Set.Iic 1).indicator f) (Set.Ioi 0) := by
      rw [MeasureTheory.integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet,
        Set.Iic_inter_Ioi]
      exact h.mono_set Set.Ioc_subset_Icc_self
    refine h'.congr_fun (fun τ (hτ : 0 < τ) => ?_) measurableSet_Ioi
    by_cases hτ1 : τ ≤ 1
    · simp [hg, hτ1, mul_div_cancel₀ _ hτ.ne']
    · simp [hg, hτ1]
  -- Restrict the integrability on `(0, ∞)²` to `(0, 1]²`, which is `[0, 1]²` up to a null set.
  have hT := (TauCeti.integrable_indicator_lt_pow_smul hg1).restrict
    (s := Set.Ioc (0 : ℝ) 1 ×ˢ Set.Ioc (0 : ℝ) 1)
  rw [← MeasureTheory.Measure.prod_restrict,
    MeasureTheory.Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.2 Set.Ioc_subset_Ioi_self] at hT
  rw [MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm]
  refine hT.congr ?_
  rw [MeasureTheory.Measure.prod_restrict]
  filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)]
    with q hq
  simp [hg, Set.indicator_apply, hq.2.2]

/-- **`WandzuraWilczekAssumptions` is integrability of `g₁` on `[0, 1]`.** The product-measure
hypothesis reduces to one-dimensional integrability of `g₁(·, Q²)`, so a caller can discharge
`WandzuraWilczekAssumptions G Q2` from `IntegrableOn (G.g1 · Q2) (Icc 0 1)`, as
`Regularity.wandzuraWilczekAssumptions` does. -/
lemma wandzuraWilczekAssumptions_iff_integrableOn {G : StructureFunctions} {Q2 : ℝ} :
    WandzuraWilczekAssumptions G Q2 ↔
      MeasureTheory.IntegrableOn (fun x : ℝ => G.g1 x Q2) (Set.Icc (0 : ℝ) 1) :=
  ⟨WandzuraWilczekAssumptions.g1_integrableOn,
    fun h => ⟨integrable_ite_lt_div_of_integrableOn h⟩⟩

/-- A regular pair satisfies `WandzuraWilczekAssumptions` at every scale: `Regularity` includes
integrability of `g₁` on `[0, 1]` (`wandzuraWilczekAssumptions_iff_integrableOn`). -/
lemma Regularity.wandzuraWilczekAssumptions {G : StructureFunctions} (hG : Regularity G)
    (Q2 : ℝ) : WandzuraWilczekAssumptions G Q2 :=
  wandzuraWilczekAssumptions_iff_integrableOn.2 (hG.integrableOn_g1 Q2)

/-- `WandzuraWilczekAssumptions` gives integrability of `xⁿ g₁(x, Q²)` on `[0, 1]` for every
natural `n`, since `xⁿ` is continuous and `[0, 1]` is compact. This is the weight-`n` hypothesis
of the moment relations below, so each of them specialises to `WandzuraWilczekAssumptions`. -/
lemma WandzuraWilczekAssumptions.integrableOn_pow_mul_g1
    {G : StructureFunctions} {Q2 : ℝ} (hWW : WandzuraWilczekAssumptions G Q2) (n : ℕ) :
    MeasureTheory.IntegrableOn (fun x : ℝ => x ^ n * G.g1 x Q2) (Set.Icc (0 : ℝ) 1) :=
  hWW.g1_integrableOn.continuousOn_mul (continuous_pow n).continuousOn isCompact_Icc

/-- **The weighted Wandzura-Wilczek product integrand is integrable** whenever `xⁿ g₁(x, Q²)` is
integrable on `[0, 1]`: this is the weight-`n` analogue of `prod_integrable`, the hypothesis that
licenses the Fubini swap of `integral_pow_mul_tail_swap`. For `n > 0` the hypothesis is strictly
weaker than `WandzuraWilczekAssumptions`. -/
lemma prod_integrable_pow_of_integrableOn {G : StructureFunctions} {Q2 : ℝ} {n : ℕ}
    (hn : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ n * G.g1 x Q2) (Set.Icc (0 : ℝ) 1)) :
    MeasureTheory.Integrable
      (fun p : ℝ × ℝ => p.1 ^ n * (if p.1 < p.2 then G.g1 p.2 Q2 / p.2 else 0))
      ((MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) := by
  have hIcc : MeasurableSet (Set.Icc (0 : ℝ) 1) := measurableSet_Icc
  -- On the triangle `0 ≤ x < y ≤ 1` the integrand `xⁿ g₁(y)/y` is `(x/y)ⁿ`, bounded by `1`,
  -- times `yⁿ g₁(y)/y`, the unweighted product integrand of `yⁿ g₁(y)`, which is integrable.
  have hF := integrable_ite_lt_div_of_integrableOn hn
  refine (hF.bdd_mul (c := 1) (f := fun p : ℝ × ℝ => if p.1 < p.2 then (p.1 / p.2) ^ n else 0)
    ?_ ?_).congr (Filter.Eventually.of_forall fun p => ?_)
  · exact (Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      ((measurable_fst.div measurable_snd).pow_const n) measurable_const).aestronglyMeasurable
  · rw [MeasureTheory.Measure.prod_restrict]
    filter_upwards [MeasureTheory.ae_restrict_mem (hIcc.prod hIcc)] with p hp
    split_ifs with h
    · have h0 : 0 ≤ p.1 / p.2 := div_nonneg hp.1.1 (hp.1.1.trans h.le)
      rw [norm_pow, Real.norm_of_nonneg h0]
      exact pow_le_one₀ h0 ((div_le_one (hp.1.1.trans_lt h)).2 h.le)
    · simp
  · dsimp only
    split_ifs with h
    · rcases eq_or_ne p.2 0 with h0 | h0
      · simp [h0]
      · rw [div_pow]
        field_simp
    · simp

/-- The weighted Wandzura-Wilczek tail `x ↦ xⁿ ∫_(x,1] dy g₁(y, Q²)/y` is integrable on
`[0, 1]` whenever `xⁿ g₁(x, Q²)` is: it is the `x`-marginal of the weighted product integrand
(`prod_integrable_pow_of_integrableOn`). -/
lemma integrableOn_pow_mul_tail {G : StructureFunctions} {Q2 : ℝ} {n : ℕ}
    (hn : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ n * G.g1 x Q2) (Set.Icc (0 : ℝ) 1)) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ => x ^ n * ∫ y in Set.Ioc x 1, G.g1 y Q2 / y) (Set.Icc (0 : ℝ) 1) :=
  MeasureTheory.IntegrableOn.congr_fun
    (prod_integrable_pow_of_integrableOn hn).integral_prod_left
    (fun x hx => by
      simp only [MeasureTheory.integral_const_mul, integral_tail_eq_setIntegral_ite G Q2 hx.1])
    measurableSet_Icc

/-- The weighted Wandzura-Wilczek `g₂`, `x ↦ xⁿ g₂^WW(x, Q²)`, is integrable on `[0, 1]`
whenever `xⁿ g₁(x, Q²)` is: it is `−xⁿ g₁` plus the weighted tail
(`integrableOn_pow_mul_tail`). -/
lemma integrableOn_pow_mul_g2WW {G : StructureFunctions} {Q2 : ℝ} {n : ℕ}
    (hn : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ n * G.g1 x Q2) (Set.Icc (0 : ℝ) 1)) :
    MeasureTheory.IntegrableOn (fun x : ℝ => x ^ n * g2WW G x Q2) (Set.Icc (0 : ℝ) 1) := by
  simp only [g2WW_apply, mul_add, mul_neg]
  exact hn.neg.add (integrableOn_pow_mul_tail hn)

/-- The Wandzura-Wilczek `g₂(·, Q²)` is integrable on the physical support `[0, 1]`: the `n = 0`
case of `integrableOn_pow_mul_g2WW`. -/
lemma WandzuraWilczekAssumptions.g2WW_integrableOn
    {G : StructureFunctions} {Q2 : ℝ} (hWW : WandzuraWilczekAssumptions G Q2) :
    MeasureTheory.IntegrableOn (fun x : ℝ => g2WW G x Q2) (Set.Icc (0 : ℝ) 1) := by
  simpa using integrableOn_pow_mul_g2WW (hWW.integrableOn_pow_mul_g1 0)

/-- Fubini on the triangle `{(x, y) : 0 ≤ x ≤ 1, x < y ≤ 1}` with the weight `xⁿ`: integrating
`xⁿ` times the Wandzura-Wilczek tail over `x ∈ [0, 1]` and swapping the order of integration
replaces the inner `x`-integral by `∫_[0,y) dx xⁿ = yⁿ⁺¹/(n + 1)`.

The only hypothesis is integrability of `xⁿ g₁` on `[0, 1]`, which makes the weighted product
integrand integrable (`prod_integrable_pow_of_integrableOn`).

The `n = 0` case of this swap is due to grex. -/
lemma integral_pow_mul_tail_swap
    (G : StructureFunctions) (Q2 : ℝ) {n : ℕ}
    (hn : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ n * G.g1 x Q2) (Set.Icc (0 : ℝ) 1)) :
    (∫ x in Set.Icc (0 : ℝ) 1, x ^ n * ∫ y in Set.Ioc x 1, G.g1 y Q2 / y)
      = ∫ y in Set.Icc (0 : ℝ) 1, G.g1 y Q2 / y * (y ^ (n + 1) / (n + 1)) := by
  -- (1) Rewrite each tail as an integral over the fixed set `[0, 1]` (the `x`-slice).
  have step1 : Set.EqOn
      (fun x : ℝ => x ^ n * ∫ y in Set.Ioc x 1, G.g1 y Q2 / y)
      (fun x : ℝ => ∫ y in Set.Icc (0 : ℝ) 1, x ^ n * (if x < y then G.g1 y Q2 / y else 0))
      (Set.Icc (0 : ℝ) 1) := fun x hx => by
    dsimp only
    rw [integral_tail_eq_setIntegral_ite G Q2 hx.1, MeasureTheory.integral_const_mul]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc step1]
  -- (2) Fubini on the product of the two restricted measures; the weighted integrand is
  -- integrable by `prod_integrable_pow_of_integrableOn`.
  rw [MeasureTheory.integral_integral_swap (prod_integrable_pow_of_integrableOn hn)]
  -- (3) The inner `x`-integral is `∫_[0,y) dx xⁿ` times the constant `g₁(y)/y` (the `y`-slice).
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun y hy =>
    setIntegral_pow_mul_ite G Q2 n hy

/-- Integrating `xⁿ` times the Wandzura-Wilczek tail over `[0, 1]` returns the `n`-th
weighted moment of `g₁` divided by `n + 1`,
`∫₀¹ dx xⁿ ∫_x¹ (dy/y) g₁(y) = (1/(n + 1)) ∫₀¹ dy yⁿ g₁(y)`.

The swap of `integral_pow_mul_tail_swap` produces a factor `yⁿ⁺¹/(n + 1)` which absorbs the `1/y`,
almost everywhere on `[0, 1]` — the exceptional point `y = 0` is null. -/
lemma integral_pow_mul_tail
    (G : StructureFunctions) (Q2 : ℝ) {n : ℕ}
    (hn : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ n * G.g1 x Q2) (Set.Icc (0 : ℝ) 1)) :
    (∫ x in Set.Icc (0 : ℝ) 1, x ^ n * ∫ y in Set.Ioc x 1, G.g1 y Q2 / y)
      = (∫ y in Set.Icc (0 : ℝ) 1, y ^ n * G.g1 y Q2) / (n + 1) := by
  rw [integral_pow_mul_tail_swap G Q2 hn, ← MeasureTheory.integral_div]
  refine MeasureTheory.integral_congr_ae ?_
  have hne :
      ∀ᵐ y : ℝ ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), y ≠ 0 := by
    refine MeasureTheory.ae_restrict_of_ae ?_
    rw [MeasureTheory.ae_iff]
    simp
  filter_upwards [hne] with y hy
  field_simp
  ring

/-- **The moments of the Wandzura-Wilczek `g₂`** (the moment form of the Wandzura-Wilczek
relation, in the form stated by Cortes, Pire and Ralston): for every natural `n`,

`∫₀¹ dx xⁿ g₂^WW(x, Q²) = −(n/(n + 1)) ∫₀¹ dx xⁿ g₁(x, Q²)`.

The `−g₁` term contributes `−∫₀¹ xⁿ g₁` and the tail term `+(1/(n + 1)) ∫₀¹ xⁿ g₁`, by
`integral_pow_mul_tail`. At `n = 0` this is the Burkhardt-Cottingham sum rule for `g₂^WW`,
`firstMoment_g2WW_eq_zero`. In the literature's convention `∫₀¹ dx xⁿ⁻¹ g`, the `n`-th moment
of `g₂^WW` is `−((n − 1)/n)` times that of `g₁`. -/
theorem integral_pow_mul_g2WW
    (G : StructureFunctions) (Q2 : ℝ) {n : ℕ}
    (hn : MeasureTheory.IntegrableOn (fun x : ℝ => x ^ n * G.g1 x Q2) (Set.Icc (0 : ℝ) 1)) :
    (∫ x in Set.Icc (0 : ℝ) 1, x ^ n * g2WW G x Q2)
      = -(n / (n + 1)) * ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * G.g1 x Q2 := by
  simp only [g2WW_apply, mul_add, mul_neg]
  rw [MeasureTheory.integral_add (f := fun x => -(x ^ n * G.g1 x Q2)) hn.neg
      (integrableOn_pow_mul_tail hn),
    MeasureTheory.integral_neg, integral_pow_mul_tail G Q2 hn]
  field_simp
  ring

/-- **The Wandzura-Wilczek `g₂` satisfies the Burkhardt-Cottingham sum rule.**

`∫₀¹ dx g₂^WW(x, Q²) = 0`: the `n = 0` case of `integral_pow_mul_g2WW`. -/
theorem firstMoment_g2WW_eq_zero
    (G : StructureFunctions) (Q2 : ℝ)
    (hWW : WandzuraWilczekAssumptions G Q2) :
    (∫ x in Set.Icc (0 : ℝ) 1, g2WW G x Q2) = 0 := by
  simpa using integral_pow_mul_g2WW G Q2 (hWW.integrableOn_pow_mul_g1 0)

/-- The Wandzura-Wilczek structure-function pair satisfies the Burkhardt-Cottingham sum
rule at every scale for which the integrability hypotheses hold. -/
theorem burkhardtCottingham_wandzuraWilczek
    (G : StructureFunctions)
    (hWW : ∀ Q2, WandzuraWilczekAssumptions G Q2) :
    BurkhardtCottingham (wandzuraWilczek G) := by
  refine ⟨fun Q2 => ?_⟩
  have h := firstMoment_g2WW_eq_zero G Q2 (hWW Q2)
  simpa [firstMomentG2] using h

/-! ## E. An explicit structure-function pair

Every result above is conditional on `WandzuraWilczekAssumptions` or, for the weighted moments,
on its weight-`n` analogue, which it implies. The pair below satisfies `WandzuraWilczekAssumptions`
at every scale, so the Burkhardt-Cottingham sum rule for the Wandzura-Wilczek `g₂` holds
unconditionally for a concrete object (`burkhardtCottingham_modelStructureFunctions`). The
same instance makes the general moment relation `integral_pow_mul_g2WW` unconditional for the
model: with the moments of `g₁` in closed form (`integral_pow_mul_modelG1`,
`∫₀¹ dx xⁿ g₁ = 1/(n + 2)`), every weighted moment of its Wandzura-Wilczek `g₂` is explicit,
`∫₀¹ dx xⁿ g₂^WW = −n/((n + 1)(n + 2))` (`integral_pow_mul_g2WW_modelStructureFunctions`).

The model is the simplest one whose tail integral has a closed form: `g₁(x, Q²) = x` on
`[0, 1]` and `0` outside, at every scale. Then `g₁(y)/y` is the indicator of `(0, 1]` — the
point `y = 0` included, where `g₁(0) = 0` and the junk value of `0/0` is `0`
(`modelG1_div_eq_indicator`, on which the tail computation rests) — so the Wandzura-Wilczek tail is
`1 - max x 0` (`integral_tail_modelG1`).

It also settles a question about `g2WW` that the definition leaves open:
`g2WW_modelStructureFunctions_of_neg` shows the Wandzura-Wilczek `g₂` is *not* supported in
`[0, 1]` even when `g₁` is. See the docstring there.
-/

/-- The explicit `g₁` used below: `x` on the physical support, `0` outside, at every
scale. -/
def modelG1 : ℝ → ℝ → ℝ := fun x _ => Set.indicator (Set.Icc (0 : ℝ) 1) id x

/-- An explicit polarized structure-function pair, with `g₂ = 0`. Only `g₁` enters
`WandzuraWilczekAssumptions`; the twist-2 `g₂` built from this `g₁` is
`g2WW modelStructureFunctions`. -/
def modelStructureFunctions : StructureFunctions where
  g1 := modelG1
  g2 := fun _ _ => 0

/-- The `g₁` of the model pair: `x` on `[0, 1]`, `0` outside. -/
@[simp] lemma modelStructureFunctions_g1_apply (x Q2 : ℝ) :
    modelStructureFunctions.g1 x Q2 = Set.indicator (Set.Icc (0 : ℝ) 1) id x :=
  rfl

/-- The `g₂` of the model pair vanishes identically. -/
@[simp] lemma modelStructureFunctions_g2_apply (x Q2 : ℝ) :
    modelStructureFunctions.g2 x Q2 = 0 :=
  rfl

/-- The Wandzura-Wilczek integrand of the model is the indicator of `(0, 1]`. -/
lemma modelG1_div_eq_indicator (Q2 : ℝ) :
    (fun y : ℝ => modelStructureFunctions.g1 y Q2 / y)
      = Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (1 : ℝ)) := by
  funext y
  rw [modelStructureFunctions_g1_apply]
  by_cases hy : y ∈ Set.Ioc (0 : ℝ) 1
  · have hmem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
    have hy0 : y ≠ 0 := hy.1.ne'
    simp [hy, hmem, div_self hy0]
  · rcases lt_trichotomy y 0 with h | h | h
    · have hIcc : y ∉ Set.Icc (0 : ℝ) 1 := fun hm => absurd hm.1 (not_le.mpr h)
      simp [hy, hIcc]
    · simp [h]
    · have hIcc : y ∉ Set.Icc (0 : ℝ) 1 := fun hm => hy ⟨h, hm.2⟩
      simp [hy, hIcc]

/-- The Wandzura-Wilczek tail of the model in closed form:
`∫_(x,1] dy g₁(y, Q²)/y = 1 - max x 0` for every `x ≤ 1`. -/
lemma integral_tail_modelG1 (Q2 : ℝ) {x : ℝ} (hx : x ≤ 1) :
    (∫ y in Set.Ioc x 1, modelStructureFunctions.g1 y Q2 / y) = 1 - max x 0 := by
  have hmax : max x 0 ≤ 1 := max_le hx zero_le_one
  rw [modelG1_div_eq_indicator Q2,
    MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.Ioc_inter_Ioc]
  simp only [min_self]
  rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le hmax, smul_eq_mul, mul_one]

/-- The model `g₁` is globally integrable: it is an indicator of a compact interval carrying
a continuous function. -/
lemma integrable_modelG1 (Q2 : ℝ) :
    MeasureTheory.Integrable (fun x : ℝ => modelStructureFunctions.g1 x Q2) := by
  simp only [modelStructureFunctions_g1_apply]
  exact (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
    continuous_id.integrableOn_Icc

/-- **`WandzuraWilczekAssumptions` holds for the model**, at every scale: the model `g₁` is
integrable (`integrable_modelG1`), which is all `WandzuraWilczekAssumptions` asks
(`wandzuraWilczekAssumptions_iff_integrableOn`). -/
lemma wandzuraWilczekAssumptions_modelStructureFunctions (Q2 : ℝ) :
    WandzuraWilczekAssumptions modelStructureFunctions Q2 :=
  wandzuraWilczekAssumptions_iff_integrableOn.2 (integrable_modelG1 Q2).integrableOn

/-- **The Burkhardt-Cottingham sum rule, unconditionally, for an explicit pair.**
`∫₀¹ dx g₂^WW(x, Q²) = 0` at every scale for the Wandzura-Wilczek `g₂` built from `modelG1`,
with every field of `WandzuraWilczekAssumptions` discharged rather than assumed. -/
theorem burkhardtCottingham_modelStructureFunctions :
    BurkhardtCottingham (wandzuraWilczek modelStructureFunctions) :=
  burkhardtCottingham_wandzuraWilczek modelStructureFunctions
    wandzuraWilczekAssumptions_modelStructureFunctions

/-- The weighted moments of the model `g₁` in closed form:
`∫₀¹ dx xⁿ g₁(x, Q²) = ∫₀¹ dx xⁿ⁺¹ = 1/(n + 2)`. -/
lemma integral_pow_mul_modelG1 (Q2 : ℝ) (n : ℕ) :
    (∫ x in Set.Icc (0 : ℝ) 1, x ^ n * modelStructureFunctions.g1 x Q2) = 1 / (n + 2) := by
  have heq : Set.EqOn (fun x : ℝ => x ^ n * modelStructureFunctions.g1 x Q2)
      (fun x : ℝ => x ^ (n + 1)) (Set.Icc (0 : ℝ) 1) := by
    intro x hx
    simp [Set.indicator_of_mem hx, pow_succ]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc heq,
    MeasureTheory.integral_Icc_eq_integral_Ico, setIntegral_Ico_pow zero_le_one]
  push_cast
  ring

/-- **The moments of the Wandzura-Wilczek `g₂` of the model, unconditionally.** For every
natural `n`, `∫₀¹ dx xⁿ g₂^WW(x, Q²) = −n/((n + 1)(n + 2))`, from the general relation
`integral_pow_mul_g2WW` with its hypothesis discharged by `WandzuraWilczekAssumptions` and the
moments of `g₁` from `integral_pow_mul_modelG1`. The value agrees with direct integration of
`g₂^WW(x, Q²) = 1 − 2x` on `[0, 1]`, and vanishes at `n = 0`, as
`burkhardtCottingham_modelStructureFunctions` requires. -/
theorem integral_pow_mul_g2WW_modelStructureFunctions (Q2 : ℝ) (n : ℕ) :
    (∫ x in Set.Icc (0 : ℝ) 1, x ^ n * g2WW modelStructureFunctions x Q2)
      = -(n / ((n + 1) * (n + 2))) := by
  rw [integral_pow_mul_g2WW _ Q2
      ((wandzuraWilczekAssumptions_modelStructureFunctions Q2).integrableOn_pow_mul_g1 n),
    integral_pow_mul_modelG1]
  field_simp

/-- The model pair satisfies `Polarized.Assumptions`. This is a satisfiability witness for that
bundle, nothing more. -/
lemma assumptions_modelStructureFunctions : Assumptions modelStructureFunctions := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x Q2 hx
    have hIcc : x ∉ Set.Icc (0 : ℝ) 1 := by
      rcases hx with h | h
      · exact fun hm => absurd hm.1 (not_le.mpr h)
      · exact fun hm => absurd hm.2 (not_le.mpr h)
    simp [hIcc]
  · intro x Q2 _
    rfl
  · intro Q2
    exact (measurable_id.indicator measurableSet_Icc).aestronglyMeasurable
  · intro Q2
    exact MeasureTheory.aestronglyMeasurable_const
  · intro Q2
    exact (integrable_modelG1 Q2).integrableOn
  · intro Q2
    exact MeasureTheory.integrableOn_zero

/-- **`g2WW` is not supported in the physical interval, even when `g₁` is.** For the model,
`g₂^WW(x, Q²) = 1` at every `x < 0`: the tail `∫_(x,1] dy g₁(y, Q²)/y` does not know that `x`
is unphysical, and `−g₁(x)` vanishes there, so nothing cancels it.

No sum rule above is affected — every moment here is an integral over `[0, 1]`, where the
expression is the Wandzura-Wilczek relation of the literature. What it does mean is that
`wandzuraWilczek G` must not be assumed to satisfy `Polarized.HasPhysicalSupport`, and hence
not `Polarized.Assumptions` either, however well `G` itself does: compare
`assumptions_modelStructureFunctions` for the same `g₁`. A `g₂^WW` that vanishes off `[0, 1]`
needs the tail's lower limit clamped at `max x 0`; that is a change to the definition and is
left to whoever needs it, since every consumer here integrates over `[0, 1]` only. -/
lemma g2WW_modelStructureFunctions_of_neg {x : ℝ} (hx : x < 0) (Q2 : ℝ) :
    g2WW modelStructureFunctions x Q2 = 1 := by
  have hx1 : x ≤ 1 := by linarith
  have hg1 : modelStructureFunctions.g1 x Q2 = 0 := by
    have hIcc : x ∉ Set.Icc (0 : ℝ) 1 := fun hm => absurd hm.1 (not_le.mpr hx)
    simp [hIcc]
  rw [g2WW_apply, hg1, integral_tail_modelG1 Q2 hx1, max_eq_right hx.le]
  ring

/-! ## F. Remaining targets

Two statements in this family are deliberately absent.

- **Sum-rule conservation under evolution.** That the momentum and valence sum rules hold
  at every scale, given that they hold at one and that the DGLAP kernels satisfy
  `Σ_i ∫₀¹ dx x P_ij(x) = 0`, requires the evolution equation to be stated correctly
  first. The current `dglapRhsLogScale` applies `alphaS` without the conventional
  `1/(2π)`; fixing that is the subject of the `task/e2-dglap-wellposedness` branch, and
  this theorem should be added on top of it, not before it.
- **Derivation of the Bjorken sum rule.** `gAOverGV` is a nucleon axial-current matrix
  element. Once the repository formalizes that matrix element, `BjorkenSumRule` becomes
  derivable rather than assumed; until then it stays an input and is documented as
  external.
-/

end Polarized
end DIS
end Scattering
end QFT
end EpsilonEridani
