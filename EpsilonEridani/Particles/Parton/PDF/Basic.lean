/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Wouter Deconinck
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import EpsilonEridani.Mathematics.Logic.Function.DependsOn
/-!

# Collinear PDF Object Model

This module introduces first-class collinear PDF objects with explicit assumptions,
sum-rule interfaces, and Mellin-moment hooks.

-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace PDF

variable {Flavor : Type}

/-- A collinear PDF family with flavor index `i`, Bjorken variable `x`, and scale `Q2`. -/
abbrev Pdf (Flavor : Type) : Type := Flavor → ℝ → ℝ → ℝ

/-- The Mellin moment used by evolution and sum-rule interfaces. -/
def mellinMoment (f : Pdf Flavor) (n : ℕ) (i : Flavor) (Q2 : ℝ) : ℝ :=
  ∫ x in Set.Icc (0 : ℝ) 1, x ^ n * f i x Q2

/-- The Mellin moment is the set integral over `(0, 1]` since the endpoint `0` is null. -/
lemma mellinMoment_eq_setIntegral_Ioc (f : Pdf Flavor) (n : ℕ) (i : Flavor) (Q2 : ℝ) :
    mellinMoment f n i Q2 = ∫ x in Set.Ioc (0 : ℝ) 1, x ^ n * f i x Q2 := by
  rw [mellinMoment, MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- A Mellin moment is the interval integral of its integrand from `0` to `1`. -/
lemma mellinMoment_eq_intervalIntegral (f : Pdf Flavor) (n : ℕ) (i : Flavor) (Q2 : ℝ) :
    mellinMoment f n i Q2 = ∫ x in (0 : ℝ)..1, x ^ n * f i x Q2 := by
  rw [mellinMoment_eq_setIntegral_Ioc, intervalIntegral.integral_of_le zero_le_one]

/-- Cutting a PDF off to `(0, 1]` preserves its Mellin moments. -/
@[simp] lemma mellinMoment_indicator_Ioc (f : Pdf Flavor) (n : ℕ) (i : Flavor) (Q2 : ℝ) :
    mellinMoment (fun j x q => (Set.Ioc (0 : ℝ) 1).indicator (f j · q) x) n i Q2 =
      mellinMoment f n i Q2 := by
  rw [mellinMoment_eq_setIntegral_Ioc, mellinMoment_eq_setIntegral_Ioc]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => by
    simp only [Set.indicator_of_mem hx]

/-- Integrating a Mellin integrand out to `a ≥ 1` gives the unit-interval moment if the
PDF vanishes almost everywhere on `(1, a]`. -/
lemma intervalIntegral_pow_mul_eq_mellinMoment_of_ae_eq_zero {a : ℝ} (ha : 1 ≤ a)
    (f : Pdf Flavor) (n : ℕ) (i : Flavor) (Q2 : ℝ)
    (hf : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc 1 a)), f i x Q2 = 0) :
    (∫ x in (0 : ℝ)..a, x ^ n * f i x Q2) = mellinMoment f n i Q2 := by
  rw [mellinMoment_eq_setIntegral_Ioc, intervalIntegral.integral_of_le (zero_le_one.trans ha)]
  refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    measurableSet_Ioc.nullMeasurableSet (Set.Ioc_subset_Ioc_right ha) ?_
  filter_upwards [(MeasureTheory.ae_restrict_iff' measurableSet_Ioc).1 hf] with x hx h
  have h₁ : 1 < x := lt_of_not_ge fun h' => h.2 ⟨h.1.1, h'⟩
  rw [hx ⟨h₁, h.1.2⟩, mul_zero]

/-- Integrating the Mellin integrand of a PDF cut off to `(0, 1]` up to any endpoint
at or above one gives the uncut PDF's Mellin moment. -/
lemma intervalIntegral_pow_mul_indicator_eq_mellinMoment {a : ℝ} (ha : 1 ≤ a)
    (f : Pdf Flavor) (n : ℕ) (i : Flavor) (Q2 : ℝ) :
    (∫ x in (0 : ℝ)..a, x ^ n * (Set.Ioc (0 : ℝ) 1).indicator (f i · Q2) x) =
      mellinMoment f n i Q2 := by
  let g : Pdf Flavor := fun j x q => (Set.Ioc (0 : ℝ) 1).indicator (f j · q) x
  have hg : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc 1 a)), g i x Q2 = 0 :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2
      (.of_forall fun x hx => by
        have hx' : x ∉ Set.Ioc (0 : ℝ) 1 := fun h => hx.1.not_ge h.2
        exact Set.indicator_of_notMem hx' _)
  exact (intervalIntegral_pow_mul_eq_mellinMoment_of_ae_eq_zero ha g n i Q2 hg).trans
    (mellinMoment_indicator_Ioc f n i Q2)

/-- The difference of two moments of the same order, of two densities at two flavours, is the
interval integral of the difference of the moment integrands, when both are integrable on the unit
interval. -/
lemma mellinMoment_sub_mellinMoment {f g : Pdf Flavor} {n : ℕ} {i j : Flavor} {Q2 : ℝ}
    (hf : IntervalIntegrable (fun x => x ^ n * f i x Q2) MeasureTheory.volume 0 1)
    (hg : IntervalIntegrable (fun x => x ^ n * g j x Q2) MeasureTheory.volume 0 1) :
    mellinMoment f n i Q2 - mellinMoment g n j Q2
      = ∫ x in (0 : ℝ)..1, x ^ n * (f i x Q2 - g j x Q2) := by
  rw [mellinMoment_eq_intervalIntegral, mellinMoment_eq_intervalIntegral,
    ← intervalIntegral.integral_sub hf hg]
  simp only [mul_sub]

/-- The sum of two moments of the same order, of two densities at two flavours, is the interval
integral of the sum of the moment integrands, when both are integrable on the unit interval. -/
lemma mellinMoment_add_mellinMoment {f g : Pdf Flavor} {n : ℕ} {i j : Flavor} {Q2 : ℝ}
    (hf : IntervalIntegrable (fun x => x ^ n * f i x Q2) MeasureTheory.volume 0 1)
    (hg : IntervalIntegrable (fun x => x ^ n * g j x Q2) MeasureTheory.volume 0 1) :
    mellinMoment f n i Q2 + mellinMoment g n j Q2
      = ∫ x in (0 : ℝ)..1, x ^ n * (f i x Q2 + g j x Q2) := by
  rw [mellinMoment_eq_intervalIntegral, mellinMoment_eq_intervalIntegral,
    ← intervalIntegral.integral_add hf hg]
  simp only [mul_add]

/-- The difference of two zeroth moments is the interval integral of the difference of the
densities, when both densities are integrable on the unit interval: the `n = 0` case of
`mellinMoment_sub_mellinMoment`. -/
lemma mellinMoment_zero_sub_mellinMoment_zero {f g : Pdf Flavor} {i j : Flavor} {Q2 : ℝ}
    (hf : IntervalIntegrable (fun x => f i x Q2) MeasureTheory.volume 0 1)
    (hg : IntervalIntegrable (fun x => g j x Q2) MeasureTheory.volume 0 1) :
    mellinMoment f 0 i Q2 - mellinMoment g 0 j Q2 = ∫ x in (0 : ℝ)..1, (f i x Q2 - g j x Q2) := by
  simpa only [pow_zero, one_mul] using mellinMoment_sub_mellinMoment (n := 0)
    (by simpa only [pow_zero, one_mul] using hf) (by simpa only [pow_zero, one_mul] using hg)

/-- The zeroth Mellin moment is the integral of the density over the physical support. Not a
`simp` lemma: `mellinMoment` stays folded under `simp`, as in `mellinMoment_comap` and
`mellinMoment_weight`. -/
lemma mellinMoment_zero_eq_integral (f : Pdf Flavor) (i : Flavor) (Q2 : ℝ) :
    mellinMoment f 0 i Q2 = ∫ x in Set.Icc (0 : ℝ) 1, f i x Q2 := by
  simp only [mellinMoment, pow_zero, one_mul]

/-- Structural assumptions for a collinear PDF object.

The `nonneg` field is derivable, not fundamental. Positivity of a leading-twist parton density
is a consequence of positive semidefiniteness of the parton spin-density matrix, and for any
density built through that route it is a theorem: see `PDF.pdfOfSpinDensity_nonneg` and
`PDF.assumptions_pdfOfSpinDensity` in `Physlib/Particles/Parton/PDF/Positivity.lean`, where the
remaining three fields are exactly what has to be supplied. The field is kept here so that
existing users of `Assumptions` are unaffected. -/
structure Assumptions (f : Pdf Flavor) : Prop where
  support : ∀ i x Q2, x < 0 ∨ 1 < x → f i x Q2 = 0
  nonneg : ∀ i x Q2, 0 ≤ x → x ≤ 1 → 0 ≤ f i x Q2
  measurable : ∀ i Q2, MeasureTheory.AEStronglyMeasurable (fun x : ℝ => f i x Q2)
  momentIntegrable : ∀ n i Q2, MeasureTheory.Integrable (fun x : ℝ => x ^ n * f i x Q2)

/-- Outside the physical support domain, the PDF vanishes. -/
lemma eq_zero_of_not_mem_unitInterval
    (f : Pdf Flavor) (h : Assumptions f) (i : Flavor) (x Q2 : ℝ)
    (hx : x < 0 ∨ 1 < x) :
    f i x Q2 = 0 :=
  h.support i x Q2 hx

/-- On the unit interval, the PDF is nonnegative. -/
lemma nonneg_on_unitInterval
    (f : Pdf Flavor) (h : Assumptions f) (i : Flavor) (x Q2 : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ f i x Q2 :=
  h.nonneg i x Q2 hx0 hx1

/-- Integrability of Mellin-moment integrands provided by structural assumptions. -/
lemma mellinMoment_integrable
    (f : Pdf Flavor) (h : Assumptions f) (n : ℕ) (i : Flavor) (Q2 : ℝ) :
  MeasureTheory.Integrable (fun x : ℝ => x ^ n * f i x Q2) :=
  h.momentIntegrable n i Q2

/-- The zeroth minus the first Mellin moment is the integral of `(1 - x) f(x)` over `[0, 1]`:
`∫₀¹ f - ∫₀¹ x f = ∫₀¹ (1 - x) f`. -/
lemma mellinMoment_zero_sub_mellinMoment_one_eq_setIntegral_one_sub_mul {f : Pdf Flavor}
    {i : Flavor} {Q2 : ℝ}
    (h : MeasureTheory.IntegrableOn (fun x => f i x Q2) (Set.Icc 0 1)) :
    mellinMoment f 0 i Q2 - mellinMoment f 1 i Q2 =
      ∫ x in Set.Icc (0 : ℝ) 1, (1 - x) * f i x Q2 := by
  have hx : MeasureTheory.IntegrableOn (fun x => x * f i x Q2) (Set.Icc 0 1) :=
    h.continuousOn_mul continuousOn_id isCompact_Icc
  simp only [mellinMoment, pow_zero, one_mul, pow_one, sub_mul]
  exact (MeasureTheory.integral_sub h hx).symm

/-! ### The analytic/physical split of `Assumptions`

`Assumptions` bundles two kinds of hypothesis, and the difference decides what can be
discharged and what cannot.

* `IsPartonDensity` is the **physical** half: the momentum fraction lies in `[0, 1]` and the
  density is nonnegative there. This is not a gap in the development. It is what the words
  "parton density" mean, and there is no formulation in which it becomes a theorem about an
  arbitrary function `Flavor → ℝ → ℝ → ℝ`; a concrete model either has the property or is
  not a parton density. (For a density built from a spin-density matrix the `nonneg` clause
  *is* a theorem — `EpsilonEridani.Particles.Parton.PDF.pdfOfSpinDensity_nonneg` — but that is a
  statement about that construction, not about `Pdf` in general.)
* `Regularity` is the **analytic** half: measurability in the momentum fraction and
  integrability of the Mellin-moment integrands. These are genuine obligations, and
  `EpsilonEridani.Particles.Parton.PDF.Model` discharges them for an explicit model.

`assumptions_iff` records that the split is exact: the bundle is the conjunction of the two
halves and nothing else. `Assumptions` itself is left in place with its field set unchanged,
because modules outside this one take it as a hypothesis.
-/

/-- **What it means to be a collinear parton density**: support in the physical range of the
momentum fraction, and nonnegativity there. A definition, not a theorem. -/
structure IsPartonDensity (f : Pdf Flavor) : Prop where
  /-- The density vanishes outside `[0, 1]`. -/
  support : ∀ i x Q2, x < 0 ∨ 1 < x → f i x Q2 = 0
  /-- The density is nonnegative on `[0, 1]`. -/
  nonneg : ∀ i x Q2, 0 ≤ x → x ≤ 1 → 0 ≤ f i x Q2

/-- **The analytic half of `Assumptions`**: measurability and moment integrability. Unlike
`IsPartonDensity` these are obligations that a concrete model discharges. -/
structure Regularity (f : Pdf Flavor) : Prop where
  /-- `f i · Q2` is almost-everywhere strongly measurable. -/
  measurable : ∀ i Q2, MeasureTheory.AEStronglyMeasurable (fun x : ℝ => f i x Q2)
  /-- Every Mellin-moment integrand of `f` is integrable. -/
  momentIntegrable : ∀ n i Q2, MeasureTheory.Integrable (fun x : ℝ => x ^ n * f i x Q2)

/-- The physical half of a full assumption bundle. -/
lemma Assumptions.isPartonDensity {f : Pdf Flavor} (h : Assumptions f) :
    IsPartonDensity f :=
  { support := h.support, nonneg := h.nonneg }

/-- Every Mellin moment of a parton density is non-negative, since the moment integrand
`xⁿ f` is non-negative on `[0, 1]`. -/
lemma IsPartonDensity.mellinMoment_nonneg {f : Pdf Flavor} (h : IsPartonDensity f) (n : ℕ)
    (i : Flavor) (Q2 : ℝ) : 0 ≤ mellinMoment f n i Q2 :=
  MeasureTheory.setIntegral_nonneg measurableSet_Icc fun x hx =>
    mul_nonneg (pow_nonneg hx.1 n) (h.nonneg i x Q2 hx.1 hx.2)

/-- The analytic half of a full assumption bundle. -/
lemma Assumptions.regularity {f : Pdf Flavor} (h : Assumptions f) : Regularity f :=
  { measurable := h.measurable, momentIntegrable := h.momentIntegrable }

/-- Under the analytic assumptions, each density is integrable: the zeroth Mellin-moment
integrand. -/
lemma Regularity.integrable {f : Pdf Flavor} (h : Regularity f) (i : Flavor) (Q2 : ℝ) :
    MeasureTheory.Integrable (fun x : ℝ => f i x Q2) := by
  simpa only [pow_zero, one_mul] using h.momentIntegrable 0 i Q2

/-- Under the analytic half of the assumptions, every density is interval integrable, on any
interval: the interval form of `Regularity.integrable`. -/
lemma Regularity.intervalIntegrable {f : Pdf Flavor} (h : Regularity f) (i : Flavor) (Q2 a b : ℝ) :
    IntervalIntegrable (fun x => f i x Q2) MeasureTheory.volume a b :=
  (h.integrable i Q2).intervalIntegrable

/-- Under the analytic half of the assumptions, every moment integrand `xⁿ f_i(x)` is interval
integrable, on any interval: the interval form of `Regularity.momentIntegrable`. -/
lemma Regularity.momentIntervalIntegrable {f : Pdf Flavor} (h : Regularity f) (n : ℕ) (i : Flavor)
    (Q2 a b : ℝ) : IntervalIntegrable (fun x => x ^ n * f i x Q2) MeasureTheory.volume a b :=
  (h.momentIntegrable n i Q2).intervalIntegrable

/-- The split is exact: `Assumptions` is the conjunction of the physical and the analytic
half, with no residue. -/
lemma assumptions_iff {f : Pdf Flavor} :
    Assumptions f ↔ IsPartonDensity f ∧ Regularity f :=
  ⟨fun h => ⟨h.isPartonDensity, h.regularity⟩, fun h =>
    { support := h.1.support
      nonneg := h.1.nonneg
      measurable := h.2.measurable
      momentIntegrable := h.2.momentIntegrable }⟩

/-- A density of a regular family is integrable on every set, in particular on the physical
support `[0, 1]`, which is the form in which the regularity of a density feeds the
integrability statements of the structure-function layer. -/
lemma Regularity.integrableOn {f : Pdf Flavor} (h : Regularity f) (i : Flavor) (Q2 : ℝ)
    {s : Set ℝ} : MeasureTheory.IntegrableOn (fun x : ℝ => f i x Q2) s :=
  (h.integrable i Q2).integrableOn

/-- Sum-rule assumptions used by the PDF interfaces. -/
structure SumRuleAssumptions [Fintype Flavor] (f : Pdf Flavor) : Type where
  momentum : ∀ Q2, (∑ i, mellinMoment f 1 i Q2) = 1
  /-- Target value of the zeroth Mellin moment of each flavor. -/
  valenceTarget : Flavor → ℝ
  valence : ∀ i Q2, mellinMoment f 0 i Q2 = valenceTarget i

/-- Momentum sum-rule interface theorem. -/
lemma momentum_sumRule [Fintype Flavor]
    (f : Pdf Flavor) (h : SumRuleAssumptions f) (Q2 : ℝ) :
    (∑ i, mellinMoment f 1 i Q2) = 1 :=
  h.momentum Q2

/-- Valence sum-rule interface theorem. -/
lemma valence_sumRule [Fintype Flavor]
    (f : Pdf Flavor) (h : SumRuleAssumptions f) (i : Flavor) (Q2 : ℝ) :
    mellinMoment f 0 i Q2 = h.valenceTarget i :=
  h.valence i Q2

/-! ### Pulling a density back along a map of parton indices

A map `σ : κ → ι` of parton indices pulls a density over `ι` back to a density over `κ`,
`comap σ f k = f (σ k)`. The density assumptions survive any such pullback; the summed moments
and the sum-rule bundle survive a bijective one. Charge conjugation and flavour symmetries act on
densities this way. -/

section Comap

variable {ι κ μ : Type}

/-- A moment of a density depends on it only through the density of the given parton at the
given scale on the unit interval. -/
lemma mellinMoment_congr {f : Pdf ι} {g : Pdf κ} {i : ι} {j : κ} {Q2 : ℝ}
    (h : Set.EqOn (f i · Q2) (g j · Q2) (Set.Icc 0 1)) (n : ℕ) :
    mellinMoment f n i Q2 = mellinMoment g n j Q2 :=
  MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x hx => by
    simp only [show f i x Q2 = g j x Q2 from h hx]

/-- The density over `κ` whose parton `k` carries the density of parton `σ k` in `f`. -/
def comap (σ : κ → ι) (f : Pdf ι) : Pdf κ := fun k => f (σ k)

@[simp]
lemma comap_apply (σ : κ → ι) (f : Pdf ι) (k : κ) (x Q2 : ℝ) :
    comap σ f k x Q2 = f (σ k) x Q2 :=
  rfl

/-- The pullback of a density along `σ` is its composition with `σ`. -/
lemma comap_eq_comp (σ : κ → ι) (f : Pdf ι) : comap σ f = f ∘ σ :=
  rfl

@[simp]
lemma comap_id (f : Pdf ι) : comap id f = f :=
  rfl

@[simp]
lemma comap_comap (σ : κ → ι) (τ : μ → κ) (f : Pdf ι) :
    comap τ (comap σ f) = comap (σ ∘ τ) f :=
  rfl

@[simp]
lemma comap_add (σ : κ → ι) (f g : Pdf ι) : comap σ (f + g) = comap σ f + comap σ g :=
  rfl

@[simp]
lemma comap_smul (σ : κ → ι) (c : ℝ) (f : Pdf ι) : comap σ (c • f) = c • comap σ f :=
  rfl

@[simp]
lemma comap_zero (σ : κ → ι) : comap σ (0 : Pdf ι) = 0 :=
  rfl

@[simp]
lemma comap_neg (σ : κ → ι) (f : Pdf ι) : comap σ (-f) = -comap σ f :=
  rfl

@[simp]
lemma comap_sub (σ : κ → ι) (f g : Pdf ι) : comap σ (f - g) = comap σ f - comap σ g :=
  rfl

/-- A function of the densities determined by the densities of the partons in `S` becomes, after
pulling its argument back along `σ`, determined by the densities of the partons in `σ '' S`. -/
lemma dependsOn_comp_comap {β : Type*} (σ : κ → ι) {F : Pdf κ → β} {S : Set κ}
    (hF : DependsOn F S) : DependsOn (F ∘ comap σ) (σ '' S) := by
  convert hF.comp_precomp (α := fun _ => ℝ → ℝ → ℝ) using 1
  funext f
  rw [Function.comp_apply, comap_eq_comp, Function.comp_def]

@[simp]
lemma mellinMoment_comap (σ : κ → ι) (f : Pdf ι) (n : ℕ) (k : κ) (Q2 : ℝ) :
    mellinMoment (comap σ f) n k Q2 = mellinMoment f n (σ k) Q2 :=
  mellinMoment_congr (fun _ _ => comap_apply σ f k _ Q2) n

/-- A bijective pullback preserves every moment summed over all partons. -/
lemma sum_mellinMoment_comap [Fintype ι] [Fintype κ] {σ : κ → ι} (hσ : σ.Bijective)
    (f : Pdf ι) (n : ℕ) (Q2 : ℝ) :
    ∑ k, mellinMoment (comap σ f) n k Q2 = ∑ i, mellinMoment f n i Q2 := by
  simp only [mellinMoment_comap]
  exact hσ.sum_comp fun i => mellinMoment f n i Q2

/-- A pullback preserves the physical half of the assumptions. -/
lemma IsPartonDensity.comap {f : Pdf ι} (h : IsPartonDensity f) (σ : κ → ι) :
    IsPartonDensity (comap σ f) where
  support k x Q2 hx := by simpa only [comap_apply] using h.support (σ k) x Q2 hx
  nonneg k x Q2 hx₀ hx₁ := by simpa only [comap_apply] using h.nonneg (σ k) x Q2 hx₀ hx₁

/-- A pullback preserves the analytic half of the assumptions. -/
lemma Regularity.comap {f : Pdf ι} (h : Regularity f) (σ : κ → ι) :
    Regularity (comap σ f) where
  measurable k Q2 := by simpa only [comap_apply] using h.measurable (σ k) Q2
  momentIntegrable n k Q2 := by simpa only [comap_apply] using h.momentIntegrable n (σ k) Q2

/-- A pullback preserves the density assumptions. -/
lemma Assumptions.comap {f : Pdf ι} (h : Assumptions f) (σ : κ → ι) :
    Assumptions (comap σ f) :=
  assumptions_iff.2 ⟨h.isPartonDensity.comap σ, h.regularity.comap σ⟩

/-- A bijective pullback preserves the sum-rule bundle, with the target value of each parton
taken from its image. -/
def SumRuleAssumptions.comap [Fintype ι] [Fintype κ] {f : Pdf ι} (h : SumRuleAssumptions f)
    {σ : κ → ι} (hσ : σ.Bijective) : SumRuleAssumptions (comap σ f) where
  momentum Q2 := (sum_mellinMoment_comap hσ f 1 Q2).trans (h.momentum Q2)
  valenceTarget k := h.valenceTarget (σ k)
  valence k Q2 := (mellinMoment_comap σ f 0 k Q2).trans (h.valence (σ k) Q2)

@[simp]
lemma SumRuleAssumptions.comap_valenceTarget [Fintype ι] [Fintype κ] {f : Pdf ι}
    (h : SumRuleAssumptions f) {σ : κ → ι} (hσ : σ.Bijective) (k : κ) :
    (h.comap hσ).valenceTarget k = h.valenceTarget (σ k) :=
  rfl

end Comap

/-! ### Rescaling a density parton by parton

A weight `w : ι → ℝ` rescales a density over `ι` parton by parton, `weight w f i x Q2 =
w i * f i x Q2`, and rescales every moment of each parton by the same factor. The density
assumptions survive a nonnegative weight, and a pullback of a rescaling is the rescaling of the
pullback by the pulled-back weight (`comap_weight`). A model density populating only some partons
is built this way. If every parton of `f` carries a scale-independent number density, rescaling by
weights `w` under which its momentum fractions sum to one gives a density carrying the sum-rule
bundle (`sumRuleAssumptionsWeight`). -/

section Weight

variable {ι κ : Type}

/-- The density whose parton `i` carries `w i` times the density of `i` in `f`. -/
def weight (w : ι → ℝ) (f : Pdf ι) : Pdf ι := fun i x Q2 => w i * f i x Q2

@[simp]
lemma weight_apply (w : ι → ℝ) (f : Pdf ι) (i : ι) (x Q2 : ℝ) :
    weight w f i x Q2 = w i * f i x Q2 :=
  rfl

/-- Rescaling a parton rescales each of its moments by the same factor. -/
@[simp]
lemma mellinMoment_weight (w : ι → ℝ) (f : Pdf ι) (n : ℕ) (i : ι) (Q2 : ℝ) :
    mellinMoment (weight w f) n i Q2 = w i * mellinMoment f n i Q2 := by
  rw [mellinMoment, mellinMoment, ← MeasureTheory.integral_const_mul]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ => by
    rw [weight_apply]; ring

/-- Pulling back a rescaled density rescales the pullback, by the pulled-back weight. -/
@[simp]
lemma comap_weight (σ : κ → ι) (w : ι → ℝ) (f : Pdf ι) :
    comap σ (weight w f) = weight (w ∘ σ) (comap σ f) :=
  rfl

/-- A nonnegative weight preserves the physical half of the assumptions. -/
lemma IsPartonDensity.weight {f : Pdf ι} (h : IsPartonDensity f) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) : IsPartonDensity (PDF.weight w f) where
  support i x Q2 hx := by rw [weight_apply, h.support i x Q2 hx, mul_zero]
  nonneg i x Q2 hx₀ hx₁ := mul_nonneg (hw i) (h.nonneg i x Q2 hx₀ hx₁)

/-- Any weight preserves the analytic half of the assumptions. -/
lemma Regularity.weight {f : Pdf ι} (h : Regularity f) (w : ι → ℝ) :
    Regularity (PDF.weight w f) where
  measurable i Q2 := (h.measurable i Q2).const_mul _
  momentIntegrable n i Q2 := by
    have hrw : (fun x : ℝ => x ^ n * PDF.weight w f i x Q2)
        = fun x : ℝ => w i * (x ^ n * f i x Q2) := by
      funext x
      rw [weight_apply]
      ring
    rw [hrw]
    exact (h.momentIntegrable n i Q2).const_mul _

/-- Restricting a PDF to a measurable set preserves measurability and moment integrability. -/
lemma Regularity.indicator {f : Pdf ι} (h : Regularity f) {s : Set ℝ} (hs : MeasurableSet s) :
    Regularity (fun i x Q2 => s.indicator (f i · Q2) x) where
  measurable i Q2 := (h.measurable i Q2).indicator hs
  momentIntegrable n i Q2 := by
    simp_rw [← Set.indicator_mul_right _ (fun x : ℝ => x ^ n)]
    exact (h.momentIntegrable n i Q2).indicator hs

/-- A nonnegative weight preserves the density assumptions. -/
lemma Assumptions.weight {f : Pdf ι} (h : Assumptions f) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    Assumptions (PDF.weight w f) :=
  assumptions_iff.2 ⟨h.isPartonDensity.weight hw, h.regularity.weight w⟩

/-- **The momentum sum rule for a rescaled density.** Rescaling `f` by weights `w` puts unit total
momentum on the density at the scale `Q2` when the momentum fractions of `f` at that scale, weighted
by `w`, sum to one. -/
lemma sum_mellinMoment_one_weight [Fintype ι] {f : Pdf ι} {w : ι → ℝ} {Q2 : ℝ}
    (hw : ∑ i, w i * mellinMoment f 1 i Q2 = 1) :
    ∑ i, mellinMoment (weight w f) 1 i Q2 = 1 := by
  simpa only [mellinMoment_weight] using hw

/-- **The sum-rule bundle of a rescaled density with scale-independent number densities**: if every
parton `i` of `f` carries the number density `m₀ i` at every scale, and the momentum fractions of
`f` weighted by `w` sum to one at every scale, rescaling `f` by `w` gives a density carrying the
sum-rule bundle `SumRuleAssumptions`, the valence target of each flavour being its weight times its
number density. -/
def sumRuleAssumptionsWeight [Fintype ι] {f : Pdf ι} {w m₀ : ι → ℝ}
    (h0 : ∀ i Q2, mellinMoment f 0 i Q2 = m₀ i)
    (hw : ∀ Q2, ∑ i, w i * mellinMoment f 1 i Q2 = 1) : SumRuleAssumptions (weight w f) where
  momentum Q2 := sum_mellinMoment_one_weight (hw Q2)
  valenceTarget i := w i * m₀ i
  valence i Q2 := by rw [mellinMoment_weight, h0]

@[simp]
lemma sumRuleAssumptionsWeight_valenceTarget [Fintype ι] {f : Pdf ι} {w m₀ : ι → ℝ}
    (h0 : ∀ i Q2, mellinMoment f 0 i Q2 = m₀ i)
    (hw : ∀ Q2, ∑ i, w i * mellinMoment f 1 i Q2 = 1) (i : ι) :
    (sumRuleAssumptionsWeight h0 hw).valenceTarget i = w i * m₀ i :=
  (rfl)

end Weight

/-! ### Adding densities

Two densities over the same partons add parton by parton, `(f + g) i x Q2 = f i x Q2 + g i x Q2`.
Both halves of the density assumptions survive addition, and a moment of the sum is the sum of
the moments whenever both moment integrands are integrable. A combination of partons such as
`q_i + qbar_i` is built as a sum of pullbacks. -/

section Add

variable {ι : Type}

/-- When both moment integrands are integrable on the unit interval, the moment of the sum is the
sum of the moments. -/
lemma mellinMoment_add {f g : Pdf ι} {n : ℕ} {i : ι} {Q2 : ℝ}
    (hf : IntervalIntegrable (fun x => x ^ n * f i x Q2) MeasureTheory.volume 0 1)
    (hg : IntervalIntegrable (fun x => x ^ n * g i x Q2) MeasureTheory.volume 0 1) :
    mellinMoment (f + g) n i Q2 = mellinMoment f n i Q2 + mellinMoment g n i Q2 := by
  rw [mellinMoment_add_mellinMoment hf hg, mellinMoment_eq_intervalIntegral]
  simp only [Pi.add_apply]

/-- The sum of two densities satisfying the physical half of the assumptions satisfies it. -/
lemma IsPartonDensity.add {f g : Pdf ι} (hf : IsPartonDensity f) (hg : IsPartonDensity g) :
    IsPartonDensity (f + g) where
  support i x Q2 hx := by
    simp only [Pi.add_apply, hf.support i x Q2 hx, hg.support i x Q2 hx, add_zero]
  nonneg i x Q2 hx₀ hx₁ := add_nonneg (hf.nonneg i x Q2 hx₀ hx₁) (hg.nonneg i x Q2 hx₀ hx₁)

/-- The sum of two regular densities is regular. -/
lemma Regularity.add {f g : Pdf ι} (hf : Regularity f) (hg : Regularity g) :
    Regularity (f + g) where
  measurable i Q2 := (hf.measurable i Q2).add (hg.measurable i Q2)
  momentIntegrable n i Q2 := by
    simp only [Pi.add_apply, mul_add]
    exact (hf.momentIntegrable n i Q2).add (hg.momentIntegrable n i Q2)

/-- The sum of two densities satisfying the density assumptions satisfies them. -/
lemma Assumptions.add {f g : Pdf ι} (hf : Assumptions f) (hg : Assumptions g) :
    Assumptions (f + g) :=
  assumptions_iff.2 ⟨hf.isPartonDensity.add hg.isPartonDensity, hf.regularity.add hg.regularity⟩

end Add

/-! ### Domination by a regular density

A polarized distribution such as a helicity or a transversity density is not a `Pdf` in the
probabilistic sense, but positivity bounds it in absolute value by the unpolarized density. Such a
bound transfers the analytic half of the assumptions from the unpolarized density to the
polarized one, leaving only measurability to supply. -/

/-- A measurable distribution bounded in absolute value by a regular density is regular: every
Mellin-moment integrand is dominated by the corresponding integrand of the density. -/
lemma Regularity.of_abs_le {f g : Pdf Flavor} (hf : Regularity f)
    (hm : ∀ i Q2, MeasureTheory.AEStronglyMeasurable (fun x : ℝ => g i x Q2))
    (hle : ∀ i x Q2, |g i x Q2| ≤ f i x Q2) : Regularity g where
  measurable := hm
  momentIntegrable n i Q2 := by
    refine (hf.momentIntegrable n i Q2).mono
      ((continuous_pow n).aestronglyMeasurable.mul (hm i Q2)) (Filter.Eventually.of_forall
        fun x => ?_)
    simp only [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hle i x Q2).trans (le_abs_self _)) (abs_nonneg _)

end PDF
end Parton
end Particles
end EpsilonEridani
