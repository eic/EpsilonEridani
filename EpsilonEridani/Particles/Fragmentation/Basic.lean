/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-!

# Fragmentation Function Interfaces (Stage 13)

This module introduces minimal fragmentation-function interfaces for
semi-inclusive DIS extensions.

It also provides basic lemmas about the `z`-moments `zMoment` (as interval integrals, as the
moments `PDF.mellinMoment` of each hadron's family, non-negativity, domination by a second
family, and the moments of monomials `c zᵐ`), and the construction
`indicatorUnitInterval`, which cuts a family off outside the unit interval and is
used to build explicit fragmentation families satisfying `Assumptions`.

Finally it provides the pullback `comap τ σ D` of a family along a map `τ` of the observed
hadrons and a map `σ` of the parton flavours, which is how charge conjugation and the flavour
symmetries of a hadron multiplet act on fragmentation families. The pullback preserves
`Assumptions` and carries every `z`-moment to a `z`-moment. A family fixed by a pullback is
`Invariant`. Summing a family over finite sets of partons also preserves `Assumptions`
(`Assumptions.finsetSum`).

-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace EpsilonEridani
namespace Particles
namespace Fragmentation

variable {Hadron Flavor : Type}

/-- Fragmentation-function family `D_h^i(z,Q2)`. -/
abbrev Frag (Hadron Flavor : Type) : Type := Hadron → Flavor → ℝ → ℝ → ℝ

/-- Structural assumptions for fragmentation functions. -/
structure Assumptions (D : Frag Hadron Flavor) : Prop where
  support : ∀ h i z Q2, z < 0 ∨ 1 < z → D h i z Q2 = 0
  nonneg : ∀ h i z Q2, 0 ≤ z → z ≤ 1 → 0 ≤ D h i z Q2

/-- Mellin-like z-moment for fragmentation functions. -/
def zMoment
    (D : Frag Hadron Flavor)
    (n : ℕ)
    (h : Hadron)
    (i : Flavor)
    (Q2 : ℝ) : ℝ :=
  ∫ z in Set.Icc (0 : ℝ) 1, z ^ n * D h i z Q2

/-- A `z`-moment as an interval integral over `0..1`. -/
lemma zMoment_eq_intervalIntegral (D : Frag Hadron Flavor) (n : ℕ) (h : Hadron) (i : Flavor)
    (Q2 : ℝ) : zMoment D n h i Q2 = ∫ z in (0 : ℝ)..1, z ^ n * D h i z Q2 := by
  rw [zMoment, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

/-- A `z`-moment of `D` is the moment `PDF.mellinMoment` of the family `D h`, indexed by the
parton flavour. -/
lemma zMoment_eq_mellinMoment (D : Frag Hadron Flavor) (n : ℕ) (h : Hadron) (i : Flavor)
    (Q2 : ℝ) : zMoment D n h i Q2 = Parton.PDF.mellinMoment (D h) n i Q2 := by
  rw [zMoment_eq_intervalIntegral, Parton.PDF.mellinMoment_eq_intervalIntegral]

/-- A `z`-moment of a family that is non-negative on the unit interval is non-negative. -/
lemma zMoment_nonneg {D : Frag Hadron Flavor} {h : Hadron} {i : Flavor} {Q2 : ℝ}
    (hD : ∀ z ∈ Icc (0 : ℝ) 1, 0 ≤ D h i z Q2) (n : ℕ) : 0 ≤ zMoment D n h i Q2 :=
  setIntegral_nonneg measurableSet_Icc fun z hz => mul_nonneg (pow_nonneg hz.1 n) (hD z hz)

/-- A `z`-moment of a family dominated in absolute value on the unit interval by a second family
is dominated by the corresponding moment of the second family, provided that moment's integrand
is integrable. -/
lemma abs_zMoment_le_zMoment {D G : Frag Hadron Flavor} {h : Hadron} {i : Flavor} {Q2 : ℝ}
    {n : ℕ}
    (hD : IntegrableOn (fun z => z ^ n * D h i z Q2) (Icc 0 1))
    (hGD : ∀ z ∈ Icc (0 : ℝ) 1, |G h i z Q2| ≤ D h i z Q2) :
    |zMoment G n h i Q2| ≤ zMoment D n h i Q2 := by
  rw [← Real.norm_eq_abs, zMoment, zMoment]
  refine norm_integral_le_of_norm_le hD (ae_restrict_of_forall_mem measurableSet_Icc fun z hz => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hz.1 n)]
  exact mul_le_mul_of_nonneg_left (hGD z hz) (pow_nonneg hz.1 n)

/-- The `k`-th moment over the unit interval of the monomial `c zᵐ` is `c / (k + m + 1)`. -/
lemma integral_pow_mul_const_mul_pow (c : ℝ) (k m : ℕ) :
    ∫ z in (0 : ℝ)..1, z ^ k * (c * z ^ m) = c / (k + m + 1) := by
  have : ∀ z : ℝ, z ^ k * (c * z ^ m) = c * z ^ (k + m) := fun z => by ring
  simp only [this, intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  ring

/-- The `k`-th moment of the monomial family `c zᵐ` is `c / (k + m + 1)`. -/
lemma zMoment_const_mul_pow (c : ℝ) (m k : ℕ) (h : Hadron) (i : Flavor) (Q2 : ℝ) :
    zMoment (fun _ _ z _ => c * z ^ m : Frag Hadron Flavor) k h i Q2 = c / (k + m + 1) := by
  rw [zMoment_eq_intervalIntegral, integral_pow_mul_const_mul_pow]

/-- Support consequence outside the physical z-interval. -/
lemma eq_zero_of_not_mem_unitInterval
    (D : Frag Hadron Flavor)
    (hD : Assumptions D)
    (h : Hadron)
    (i : Flavor)
    (z Q2 : ℝ)
    (hz : z < 0 ∨ 1 < z) :
    D h i z Q2 = 0 :=
  hD.support h i z Q2 hz

/-- The family that agrees with `f` for `z ∈ [0, 1]` and vanishes outside. -/
def indicatorUnitInterval (f : Frag Hadron Flavor) : Frag Hadron Flavor :=
  fun h i z Q2 => (Icc (0 : ℝ) 1).indicator (fun z => f h i z Q2) z

/-- On the unit interval, `indicatorUnitInterval f` agrees with `f`. -/
@[simp]
lemma indicatorUnitInterval_of_mem (f : Frag Hadron Flavor) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1)
    (h : Hadron) (i : Flavor) (Q2 : ℝ) : indicatorUnitInterval f h i z Q2 = f h i z Q2 :=
  indicator_of_mem hz _

/-- Off the unit interval, `indicatorUnitInterval f` vanishes. -/
@[simp]
lemma indicatorUnitInterval_of_notMem (f : Frag Hadron Flavor) {z : ℝ} (hz : z ∉ Icc (0 : ℝ) 1)
    (h : Hadron) (i : Flavor) (Q2 : ℝ) : indicatorUnitInterval f h i z Q2 = 0 :=
  indicator_of_notMem hz _

/-- Cutting off outside the unit interval does not change the `z`-moments, which only see the unit
interval. -/
@[simp]
lemma zMoment_indicatorUnitInterval (f : Frag Hadron Flavor) :
    zMoment (indicatorUnitInterval f) = zMoment f := by
  ext n h i Q2
  exact setIntegral_congr_fun measurableSet_Icc fun z hz => by
    rw [indicatorUnitInterval_of_mem f hz]

/-- Cutting off outside the unit interval does not change integrability on the unit interval: for
any `F : ℝ → ℝ → ℝ`, the integrand `fun z => F z (D h i z Q2)` is integrable on `[0, 1]` for
`D = indicatorUnitInterval f` exactly when it is for `D = f`. With `F := fun z y => z ^ n * y` this
covers the `z`-moment integrands, and with `F := fun _ y => y` the family itself. -/
lemma integrableOn_indicatorUnitInterval_iff (f : Frag Hadron Flavor) (F : ℝ → ℝ → ℝ)
    (h : Hadron) (i : Flavor) (Q2 : ℝ) :
    IntegrableOn (fun z => F z (indicatorUnitInterval f h i z Q2)) (Icc 0 1) ↔
      IntegrableOn (fun z => F z (f h i z Q2)) (Icc 0 1) :=
  integrableOn_congr_fun (fun z hz => by rw [indicatorUnitInterval_of_mem f hz]) measurableSet_Icc

/-- The first-moment integrand of the cut-off of a family that is continuous in `z` on the unit
interval is integrable there. -/
lemma integrableOn_mul_indicatorUnitInterval {f : Frag Hadron Flavor} {h : Hadron} {i : Flavor}
    {Q2 : ℝ} (hf : ContinuousOn (fun z => f h i z Q2) (Icc 0 1)) :
    IntegrableOn (fun z => z * indicatorUnitInterval f h i z Q2) (Icc 0 1) :=
  (integrableOn_indicatorUnitInterval_iff f (fun z y => z * y) h i Q2).2
    (continuousOn_id.mul hf).integrableOn_Icc

/-- The cut-off of a family that is non-negative on the unit interval satisfies `Assumptions`. -/
lemma assumptions_indicatorUnitInterval {f : Frag Hadron Flavor}
    (hf : ∀ h i z Q2, 0 ≤ z → z ≤ 1 → 0 ≤ f h i z Q2) : Assumptions (indicatorUnitInterval f) where
  support h i z Q2 hz := indicatorUnitInterval_of_notMem f (by grind) h i Q2
  nonneg h i z Q2 hz₀ hz₁ := by
    rw [indicatorUnitInterval_of_mem f ⟨hz₀, hz₁⟩]
    exact hf h i z Q2 hz₀ hz₁

end Fragmentation
end Particles
end EpsilonEridani

end

end

/-! The pullback and invariance are used through their characteristic lemmas, so their bodies are
not exposed. -/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Fragmentation

variable {Hadron Flavor : Type}

section Comap

variable {Hadron' Flavor' Hadron'' Flavor'' : Type}

/-- The family over `Hadron'` and `Flavor'` whose fragmentation of parton `i` into hadron `h` is
the fragmentation of `σ i` into `τ h` in `D`. Charge conjugation and the flavour symmetries of a
hadron multiplet act on fragmentation families this way. -/
def comap (τ : Hadron' → Hadron) (σ : Flavor' → Flavor) (D : Frag Hadron Flavor) :
    Frag Hadron' Flavor' :=
  fun h i => D (τ h) (σ i)

@[simp]
lemma comap_apply (τ : Hadron' → Hadron) (σ : Flavor' → Flavor) (D : Frag Hadron Flavor)
    (h : Hadron') (i : Flavor') (z Q2 : ℝ) : comap τ σ D h i z Q2 = D (τ h) (σ i) z Q2 :=
  (rfl)

@[simp]
lemma comap_id (D : Frag Hadron Flavor) : comap id id D = D :=
  (rfl)

@[simp]
lemma comap_comap (τ : Hadron' → Hadron) (σ : Flavor' → Flavor) (τ' : Hadron'' → Hadron')
    (σ' : Flavor'' → Flavor') (D : Frag Hadron Flavor) :
    comap τ' σ' (comap τ σ D) = comap (τ ∘ τ') (σ ∘ σ') D :=
  (rfl)

/-- Cutting off outside the unit interval commutes with a pullback: both act on the value of the
family and neither touches the momentum fraction. -/
@[simp]
lemma comap_indicatorUnitInterval (τ : Hadron' → Hadron) (σ : Flavor' → Flavor)
    (f : Frag Hadron Flavor) :
    comap τ σ (indicatorUnitInterval f) = indicatorUnitInterval (comap τ σ f) :=
  (rfl)

@[simp]
lemma zMoment_comap (τ : Hadron' → Hadron) (σ : Flavor' → Flavor) (D : Frag Hadron Flavor)
    (n : ℕ) (h : Hadron') (i : Flavor') (Q2 : ℝ) :
    zMoment (comap τ σ D) n h i Q2 = zMoment D n (τ h) (σ i) Q2 :=
  (rfl)

/-- Summing a family over a finite set of partons, chosen for each hadron and each label `i'` of a
new parton index, preserves the structural assumptions. -/
lemma Assumptions.finsetSum {D : Frag Hadron Flavor} (hD : Assumptions D)
    (t : Hadron → Flavor' → Finset Flavor) :
    Assumptions (fun h i' z Q2 => ∑ i ∈ t h i', D h i z Q2) where
  support h _ z Q2 hz := Finset.sum_eq_zero fun i _ => hD.support h i z Q2 hz
  nonneg h _ z Q2 hz₀ hz₁ := Finset.sum_nonneg fun i _ => hD.nonneg h i z Q2 hz₀ hz₁

/-- A pullback preserves the structural assumptions. -/
lemma Assumptions.comap {D : Frag Hadron Flavor} (hD : Assumptions D) (τ : Hadron' → Hadron)
    (σ : Flavor' → Flavor) : Assumptions (Fragmentation.comap τ σ D) where
  support h i z Q2 hz := hD.support (τ h) (σ i) z Q2 hz
  nonneg h i z Q2 hz₀ hz₁ := hD.nonneg (τ h) (σ i) z Q2 hz₀ hz₁

/-- A family is *invariant* under a map `τ` of the observed hadrons and a map `σ` of the parton
flavours when pulling it back along them returns the family: `D_{τ h}^{σ i} = D_h^i`. -/
def Invariant (τ : Hadron → Hadron) (σ : Flavor → Flavor) (D : Frag Hadron Flavor) : Prop :=
  comap τ σ D = D

variable {τ : Hadron → Hadron} {σ σ' : Flavor → Flavor} {D : Frag Hadron Flavor}

lemma invariant_def : Invariant τ σ D ↔ comap τ σ D = D :=
  Iff.rfl

lemma invariant_iff : Invariant τ σ D ↔ ∀ h i z Q2, D (τ h) (σ i) z Q2 = D h i z Q2 := by
  simp only [invariant_def, funext_iff, comap_apply]

lemma Invariant.apply (hD : Invariant τ σ D) (h : Hadron) (i : Flavor) (z Q2 : ℝ) :
    D (τ h) (σ i) z Q2 = D h i z Q2 :=
  invariant_iff.1 hD h i z Q2

/-- For an invariant family, a sum over the image of a set of partons in the image hadron is the
sum over the set in the hadron. -/
lemma Invariant.sum_image [DecidableEq Flavor] (hD : Invariant τ σ D) {t : Finset Flavor}
    (hσ : Set.InjOn σ t) (h : Hadron) (z Q2 : ℝ) :
    ∑ i ∈ t.image σ, D (τ h) i z Q2 = ∑ i ∈ t, D h i z Q2 := by
  rw [Finset.sum_image hσ]
  exact Finset.sum_congr rfl fun i _ => hD.apply h i z Q2

/-- A family invariant under two maps of the partons paired with the same surjective map of the
hadrons takes the same value on both images of a parton inside one hadron:
`D_h^{σ' i} = D_h^{σ i}`. This is what reduces the number of independent fragmentation functions of
a multiplet: for the pion triplet, charge conjugation and the exchange of the up and the down
flavour act on the hadrons by the same involution, which turns the fragmentation of a down quark
into the fragmentation of an up antiquark. -/
lemma Invariant.apply_eq_apply (hτ : Function.Surjective τ)
    (hσ : Invariant τ σ D) (hσ' : Invariant τ σ' D) (h : Hadron) (i : Flavor) (z Q2 : ℝ) :
    D h (σ' i) z Q2 = D h (σ i) z Q2 := by
  obtain ⟨h₀, rfl⟩ := hτ h
  rw [hσ'.apply h₀ i z Q2, hσ.apply h₀ i z Q2]

end Comap

end Fragmentation
end Particles
end EpsilonEridani
