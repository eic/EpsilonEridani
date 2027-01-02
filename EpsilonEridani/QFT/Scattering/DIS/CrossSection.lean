/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.Flavor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# The leading-order neutral-current DIS cross section

The inclusive differential cross section for `e p → e X` through single photon exchange,

$$\frac{d^2\sigma}{dx\,dQ^2}
  = \frac{4\pi\alpha^2}{x\,Q^4}\Bigl[(1-y)\,F_2 + x y^2 F_1\Bigr].$$

With the Callan–Gross relation `F₂ = 2x F₁` — equivalently a vanishing longitudinal structure
function, which is exactly the leading-order statement — the bracket collapses onto `F₂` times
a function of the inelasticity alone:

$$(1-y) F_2 + x y^2 F_1 = F_2\Bigl(1 - y + \tfrac{y^2}{2}\Bigr).$$

That function is `yFactor` below.  Writing it this way is not cosmetic: `yFactor` is *strictly
positive for every real `y`*, with no kinematic hypothesis at all, which is what makes the
positivity of the cross section reduce to the positivity of `F₂`.  `yFactor_pos` proves it by
completing the square, and `two_mul_yFactor` recovers the `1 + (1-y)²` form usually quoted.

## Relabelling flavours and limiting ratios of `F₂`

`f2LO_comp` says that relabelling the flavours of the densities by a bijection is the same as
relabelling the charges the other way, and `f2LO_lineMap` that `F₂` is affine in the densities.
The limiting-ratio theorems `tendsto_f2LO_div_f2LO`,
`tendsto_f2LO_div_f2LO_of_tendsto_div` and `tendsto_f2LO_div_f2LO_of_tendsto_div_zero` give the
limit of `F₂` with one charge assignment over `F₂` with another along a filter, such as `x → 1⁻`,
on which the densities have known limiting ratios against a reference function. The limit depends
on those density ratios and not on the charges alone. Together with `f2LO_comp` they give the
large-`x` ratio `F₂^p / F₂^n` of the proton and the neutron in `DIS.Isospin`.

## Why this file is at the `ℝ` level

The generator samples this distribution in `Float` (`Physlib.Generator.CrossSection`).  The
plan's Phase 1 asks for "specification lemmas against the existing `ℝ` definitions", while §6
rules out anything needing a proved `Float`↔`ℝ` bridge; those two pull in opposite directions.
The resolution taken here is to put **all the provable content at the `ℝ` level**, where
positivity, the Callan–Gross reduction and the conventional-form identity are ordinary
theorems, and to let the `Float` layer be an explicitly-unproved transcription of these
definitions.  Nothing is claimed about the transcription beyond its being one.

## Scope

Single photon exchange only.  No `Z` exchange and hence no parity violation, no `γ`–`Z`
interference, and no charged-current process; at the reference configuration of the generator
plan (`√s = 60 GeV`, `Q² ≲ 10³ GeV²`) the `Z` contribution is a per-mille-level correction, but
it is a real omission and not an approximation that improves with statistics.
-/

@[expose] public section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS

open scoped BigOperators

open EpsilonEridani.Particles.Parton (LightFlavor)

/-- The inelasticity factor `1 - y + y²/2` appearing in the leading-order neutral-current
cross section once Callan–Gross has been used. -/
noncomputable def yFactor (y : ℝ) : ℝ := 1 - y + y ^ 2 / 2

/-- `yFactor` is a shifted square: `1 - y + y²/2 = ((y-1)² + 1)/2`. -/
lemma yFactor_eq_sq (y : ℝ) : yFactor y = ((y - 1) ^ 2 + 1) / 2 := by
  unfold yFactor; ring

/-- **The inelasticity factor is strictly positive for every real `y`.**

No kinematic hypothesis is needed — not even `0 ≤ y ≤ 1`.  This is what reduces positivity of
the cross section to positivity of `F₂`. -/
lemma yFactor_pos (y : ℝ) : 0 < yFactor y := by
  rw [yFactor_eq_sq]
  positivity

/-- `yFactor` is bounded below by `1/2`, attained at `y = 1`. -/
lemma yFactor_ge_half (y : ℝ) : 1 / 2 ≤ yFactor y := by
  rw [yFactor_eq_sq]
  have h : (0 : ℝ) ≤ (y - 1) ^ 2 := sq_nonneg _
  linarith

/-- The conventional form: `2(1 - y + y²/2) = 1 + (1-y)²`. -/
lemma two_mul_yFactor (y : ℝ) : 2 * yFactor y = 1 + (1 - y) ^ 2 := by
  unfold yFactor; ring

/-- The leading-order neutral-current differential cross section `d²σ/(dx dQ²)`,
in terms of the electromagnetic coupling `α`, the Bjorken variable `x`, the hard scale `Q²`,
the inelasticity `y`, and the structure function value `F₂ = F2`. -/
noncomputable def loNCdSigma (α x Q2 y F2 : ℝ) : ℝ :=
  4 * Real.pi * α ^ 2 / (x * Q2 ^ 2) * F2 * yFactor y

/-- The same cross section in the form usually quoted, with `1 + (1-y)²` and a factor `2π`. -/
lemma loNCdSigma_eq_conventional (α x Q2 y F2 : ℝ) :
    loNCdSigma α x Q2 y F2
      = 2 * Real.pi * α ^ 2 / (x * Q2 ^ 2) * F2 * (1 + (1 - y) ^ 2) := by
  unfold loNCdSigma
  rw [← two_mul_yFactor]
  ring

/-- **The cross section is non-negative wherever `F₂` is.**

The only hypotheses are that the kinematic point is in the physical region (`0 < x`, `0 < Q²`)
and that the structure function is non-negative; no constraint on `y` is required, by
`yFactor_pos`. -/
lemma loNCdSigma_nonneg {α x Q2 y F2 : ℝ} (hx : 0 < x) (hQ : 0 < Q2) (hF : 0 ≤ F2) :
    0 ≤ loNCdSigma α x Q2 y F2 := by
  unfold loNCdSigma
  have hy : 0 < yFactor y := yFactor_pos y
  have hden : 0 < x * Q2 ^ 2 := by positivity
  have hpre : 0 ≤ 4 * Real.pi * α ^ 2 / (x * Q2 ^ 2) := by positivity
  have : 0 ≤ 4 * Real.pi * α ^ 2 / (x * Q2 ^ 2) * F2 := mul_nonneg hpre hF
  exact mul_nonneg this hy.le

/-- Strict positivity, when the coupling and the structure function are strictly positive. -/
lemma loNCdSigma_pos {α x Q2 y F2 : ℝ} (hα : α ≠ 0) (hx : 0 < x) (hQ : 0 < Q2) (hF : 0 < F2) :
    0 < loNCdSigma α x Q2 y F2 := by
  unfold loNCdSigma
  have hy : 0 < yFactor y := yFactor_pos y
  have hα2 : 0 < α ^ 2 := by positivity
  have hpre : 0 < 4 * Real.pi * α ^ 2 / (x * Q2 ^ 2) := by positivity
  exact mul_pos (mul_pos hpre hF) hy

/-- The leading-order structure function `F₂ = x ∑_f e_f² (f + f̄)`, as a flavour sum over
charge-weighted parton densities.  `q f x Q2` is understood to be the *sum* of the quark and
antiquark densities of flavour `f`. -/
noncomputable def f2LO {Flavor : Type} [Fintype Flavor]
    (charge : Flavor → ℝ) (q : Flavor → ℝ → ℝ → ℝ) (x Q2 : ℝ) : ℝ :=
  x * ∑ f, (charge f) ^ 2 * q f x Q2

/-- The defining formula of the leading-order structure function, `F₂ = x ∑_f e_f² q_f`. -/
theorem f2LO_def {Flavor : Type} [Fintype Flavor] (charge : Flavor → ℝ)
    (q : Flavor → ℝ → ℝ → ℝ) (x Q2 : ℝ) :
    f2LO charge q x Q2 = x * ∑ f, charge f ^ 2 * q f x Q2 := (rfl)

/-- The structure function of two disjoint flavour sectors is the sum of their
separate structure functions. -/
theorem f2LO_sumElim {ι κ : Type} [Fintype ι] [Fintype κ] (c₁ : ι → ℝ) (c₂ : κ → ℝ)
    (q : ι ⊕ κ → ℝ → ℝ → ℝ) (x Q2 : ℝ) :
    f2LO (Sum.elim c₁ c₂) q x Q2 =
      f2LO c₁ (fun i => q (.inl i)) x Q2 + f2LO c₂ (fun j => q (.inr j)) x Q2 := by
  simp only [f2LO_def, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_add]

/-- With three active flavours, the up weight is `4/9` and the down and strange weights are
`1/9`. -/
theorem f2LO_lightFlavorCharge (q : LightFlavor → ℝ → ℝ → ℝ) (x Q2 : ℝ) :
    f2LO LightFlavor.charge q x Q2 =
      x * (4 / 9 * q .u x Q2 + 1 / 9 * q .d x Q2 + 1 / 9 * q .s x Q2) := by
  norm_num [f2LO_def, LightFlavor.sum_univ]

/-- With charm added as the fourth active flavour, its weight is `4/9`, the same as up. -/
theorem f2LO_sumElim_lightFlavorCharge (q : LightFlavor ⊕ Unit → ℝ → ℝ → ℝ) (x Q2 : ℝ) :
    f2LO (Sum.elim LightFlavor.charge fun _ => 2 / 3) q x Q2 =
      x * (4 / 9 * q (.inl .u) x Q2 + 1 / 9 * q (.inl .d) x Q2 + 1 / 9 * q (.inl .s) x Q2 +
        4 / 9 * q (.inr ()) x Q2) := by
  rw [f2LO_sumElim, f2LO_lightFlavorCharge, f2LO_def, Fintype.sum_unique, ← mul_add]
  norm_num


/-- **Relabelling the flavours of the densities is relabelling the charges the other way.** For a
bijection `σ` of flavour types, `F₂` of the densities `q ∘ σ` with charges `charge` is `F₂` of
`q` with charges `charge ∘ σ⁻¹`. -/
@[simp]
theorem f2LO_comp {ι κ : Type} [Fintype ι] [Fintype κ] (σ : κ ≃ ι) (charge : κ → ℝ)
    (q : ι → ℝ → ℝ → ℝ) (x Q2 : ℝ) :
    f2LO charge (q ∘ σ) x Q2 = f2LO (charge ∘ σ.symm) q x Q2 := by
  simp only [f2LO_def, Function.comp_apply]
  rw [← σ.sum_comp fun i => charge (σ.symm i) ^ 2 * q i x Q2]
  simp

/-- **The leading-order structure function is affine in the densities.** At the point
`(1 - t) q₀ + t q₁` of the segment from `q₀` to `q₁`,
`F₂[(1 - t) q₀ + t q₁] = (1 - t) F₂[q₀] + t F₂[q₁]`. -/
theorem f2LO_lineMap {Flavor : Type} [Fintype Flavor] (charge : Flavor → ℝ)
    (q₀ q₁ : Flavor → ℝ → ℝ → ℝ) (t : ℝ) :
    f2LO charge (AffineMap.lineMap q₀ q₁ t) =
      AffineMap.lineMap (f2LO charge q₀) (f2LO charge q₁) t := by
  funext x Q2
  simp only [f2LO_def, AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring

/-- `F₂` is non-negative wherever the parton densities are, which with `loNCdSigma_nonneg`
gives a non-negative cross section. -/
lemma f2LO_nonneg {Flavor : Type} [Fintype Flavor]
    (charge : Flavor → ℝ) {q : Flavor → ℝ → ℝ → ℝ} {x Q2 : ℝ}
    (hx : 0 ≤ x) (hq : ∀ f, 0 ≤ q f x Q2) : 0 ≤ f2LO charge q x Q2 := by
  unfold f2LO
  refine mul_nonneg hx (Finset.sum_nonneg fun f _ => ?_)
  exact mul_nonneg (sq_nonneg _) (hq f)

/-- The cross section built from leading-order parton densities is non-negative on the
physical region. -/
lemma loNCdSigma_f2LO_nonneg {Flavor : Type} [Fintype Flavor]
    {α x Q2 y : ℝ} (charge : Flavor → ℝ) {q : Flavor → ℝ → ℝ → ℝ}
    (hx : 0 < x) (hQ : 0 < Q2) (hq : ∀ f, 0 ≤ q f x Q2) :
    0 ≤ loNCdSigma α x Q2 y (f2LO charge q x Q2) :=
  loNCdSigma_nonneg hx hQ (f2LO_nonneg charge hx.le hq)

open Filter Topology in
/-- **The limiting ratio of `F₂` under two charge assignments.** If, along a filter `l` on which
`x` and a reference function `w` are eventually non-zero, every density `q i` is asymptotically
`ρ i` times `w`, then `F₂` with charges `e` over `F₂` with charges `e'` tends to
`Σ e_i² ρ_i / Σ e'_i² ρ_i`, provided the limiting denominator does not vanish. With `f2LO_comp`
this also gives the limiting ratio of `F₂` for two targets whose densities differ by a relabelling
of the flavours. -/
theorem tendsto_f2LO_div_f2LO {Flavor : Type} [Fintype Flavor] {e e' : Flavor → ℝ}
    {q : Flavor → ℝ → ℝ → ℝ} {Q2 : ℝ} {l : Filter ℝ} {w : ℝ → ℝ} {ρ : Flavor → ℝ}
    (hx : ∀ᶠ x in l, x ≠ 0) (hw : ∀ᶠ x in l, w x ≠ 0)
    (hq : ∀ i, Tendsto (fun x => q i x Q2 / w x) l (𝓝 (ρ i)))
    (hρ : ∑ i, e' i ^ 2 * ρ i ≠ 0) :
    Tendsto (fun x => f2LO e q x Q2 / f2LO e' q x Q2) l
      (𝓝 ((∑ i, e i ^ 2 * ρ i) / ∑ i, e' i ^ 2 * ρ i)) := by
  have hlim (c : Flavor → ℝ) :
      Tendsto (fun x => ∑ i, c i ^ 2 * (q i x Q2 / w x)) l (𝓝 (∑ i, c i ^ 2 * ρ i)) :=
    tendsto_finsetSum _ fun i _ => (hq i).const_mul (c i ^ 2)
  refine ((hlim e).div (hlim e') hρ).congr' ?_
  filter_upwards [hx, hw] with x hx hw
  have h (c : Flavor → ℝ) : f2LO c q x Q2 = x * w x * ∑ i, c i ^ 2 * (q i x Q2 / w x) := by
    rw [f2LO_def, mul_assoc, Finset.mul_sum (a := w x)]
    refine congrArg (x * ·) (Finset.sum_congr rfl fun i _ => ?_)
    field_simp
  rw [Pi.div_apply, h, h, mul_div_mul_left _ _ (mul_ne_zero hx hw)]

open Filter Topology in
/-- **The limiting ratio of `F₂` against a reference density.** If, along a filter `l` on which `x`
and the density `q u` are eventually non-zero, every other density `q i` is asymptotically `ρ i`
times `q u`, then with `ρ u = 1` the ratio of `F₂` with charges `e` to `F₂` with charges `e'`
tends to `Σ e_i² ρ_i / Σ e'_i² ρ_i`, provided the limiting denominator does not vanish. This is
`tendsto_f2LO_div_f2LO` with `q u` as the reference function. -/
theorem tendsto_f2LO_div_f2LO_of_tendsto_div {Flavor : Type} [Fintype Flavor]
    {e e' : Flavor → ℝ} {q : Flavor → ℝ → ℝ → ℝ} {Q2 : ℝ} {l : Filter ℝ} {ρ : Flavor → ℝ}
    (u : Flavor) (hx : ∀ᶠ x in l, x ≠ 0) (hu : ∀ᶠ x in l, q u x Q2 ≠ 0)
    (hq : ∀ i, i ≠ u → Tendsto (fun x => q i x Q2 / q u x Q2) l (𝓝 (ρ i))) (hρu : ρ u = 1)
    (hρ : ∑ i, e' i ^ 2 * ρ i ≠ 0) :
    Tendsto (fun x => f2LO e q x Q2 / f2LO e' q x Q2) l
      (𝓝 ((∑ i, e i ^ 2 * ρ i) / ∑ i, e' i ^ 2 * ρ i)) := by
  have hq' (i : Flavor) : Tendsto (fun x => q i x Q2 / q u x Q2) l (𝓝 (ρ i)) := by
    rcases eq_or_ne i u with rfl | hi
    · rw [hρu]
      exact tendsto_const_nhds.congr' (hu.mono fun x hx => (div_self hx).symm)
    · exact hq i hi
  exact tendsto_f2LO_div_f2LO hx hu hq' hρ

open Filter Topology in
/-- **The limiting ratio of `F₂` when one density dominates.** If, along a filter `l` on which `x`
and the density `q u` are eventually non-zero, every other density is negligible against `q u`,
then the ratio of `F₂` with charges `e` to `F₂` with charges `e'` tends to `e_u² / e'_u²`, provided
`e'_u ≠ 0`. -/
theorem tendsto_f2LO_div_f2LO_of_tendsto_div_zero {Flavor : Type} [Fintype Flavor]
    {e e' : Flavor → ℝ} {q : Flavor → ℝ → ℝ → ℝ} {Q2 : ℝ} {l : Filter ℝ} (u : Flavor)
    (hx : ∀ᶠ x in l, x ≠ 0) (hu : ∀ᶠ x in l, q u x Q2 ≠ 0) (he' : e' u ≠ 0)
    (h : ∀ i, i ≠ u → Tendsto (fun x => q i x Q2 / q u x Q2) l (𝓝 0)) :
    Tendsto (fun x => f2LO e q x Q2 / f2LO e' q x Q2) l (𝓝 (e u ^ 2 / e' u ^ 2)) := by
  classical
  have hρ : ∑ i, e' i ^ 2 * (if i = u then 1 else 0) ≠ 0 := by
    simpa using he'
  simpa using tendsto_f2LO_div_f2LO_of_tendsto_div (ρ := fun i => if i = u then 1 else 0) u hx hu
    (fun i hi => by simpa [hi] using h i hi) (by simp) hρ

end DIS
end Scattering
end QFT
end EpsilonEridani
