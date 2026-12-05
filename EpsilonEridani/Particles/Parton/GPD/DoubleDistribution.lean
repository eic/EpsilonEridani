/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/
module

public import EpsilonEridani.Particles.Parton.GPD.Basic
/-!

# Double Distributions and the D-term

This module introduces the double-distribution representation of a generalized parton
distribution, together with the D-term, and the GPD it induces.

## The representation

Lorentz covariance forces the `x`-moments of a GPD to be form factors of local twist-2
operators, hence polynomials in the momentum transfer. The constructive statement of
that fact is the double-distribution representation (Müller *et al.*, Fortschr. Phys.
**42** (1994) 101; Radyushkin, Phys. Rev. D **56** (1997) 5524):

```text
H(x, ξ, t) = ∫∫ dβ dα δ(x - β - αξ) [ F(β, α, t) + ξ δ(β) D(α, t) ]
```

with `F` supported on the rhombus `|β| + |α| ≤ 1`.

Two features of that formula are load-bearing and are recorded as *fields* of the
structures below rather than derived:

* `DoubleDistribution.alphaSymm`, the symmetry `F(β, α, t) = F(β, -α, t)`. Without it the
  moments of `H` are general polynomials in `ξ` rather than *even* polynomials, and the
  identification of the top coefficient with the D-term collapses (Radyushkin, §3).
* `DTerm.odd`, the oddness `D(-u, t) = -D(u, t)`. The D-term is expanded in odd
  Gegenbauer polynomials `C_{2k+1}^{3/2}`; its oddness is what confines it to the
  even-power slots of the moment polynomial (Polyakov and Weiss, Phys. Rev. D **60**
  (1999) 114017).

## The one-dimensional form used here

Delta functions are awkward in Lean, so the `α`-integral is done by hand. For `ξ ≠ 0`,
solving `x = β + αξ` for `α` gives `α = (x - β)/ξ` with Jacobian `1/|ξ|`, and the
D-term piece `ξ δ(β) D(α, t)` collapses to `sign ξ · D(x/ξ, t)`:

```text
H(x, ξ, t) = (1/|ξ|) ∫ dβ F(β, (x - β)/ξ, t) + (ξ/|ξ|) D(x/ξ, t)     (ξ ≠ 0)
H(x, 0, t) = ∫ dα F(x, α, t)                                          (ξ = 0)
```

The `ξ = 0` branch is separate because of the `1/|ξ|`; it is the forward limit, and
`forwardLimit_ofDoubleDistribution` below discharges the GPD forward-limit relation for
it. Note that the D-term carries `ξ/|ξ|` and *not* `1/|ξ|`: the explicit factor `ξ`
multiplying `δ(β) D(α, t)` in the representation is what puts the D-term in the
`ξ^(n+1)` slot of the moment polynomial rather than the `ξ^n` slot.

## Skewness range

The induced GPD vanishes outside `|x| ≤ 1` only for physical skewness `|ξ| ≤ 1`; for
`|ξ| > 1` the rhombus is stretched past the unit interval. The hypothesis is therefore
carried explicitly in `gpdOfDoubleDistribution_eq_zero_of_one_lt_abs`.

-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace GPD

variable {Flavor : Type}

/-- A double distribution `F(β, α, t)` supported on the rhombus `|β| + |α| ≤ 1`. -/
@[ext]
structure DoubleDistribution (Flavor : Type) : Type where
  /-- The double distribution itself, indexed by flavor and `(β, α, t)`. -/
  F : Flavor → ℝ → ℝ → ℝ → ℝ
  /-- Support on the rhombus `|β| + |α| ≤ 1`. -/
  support : ∀ i β α t, 1 < |β| + |α| → F i β α t = 0
  /-- Symmetry in `α`, the source of the evenness of GPD moments in `ξ`. -/
  alphaSymm : ∀ i β α t, F i β (-α) t = F i β α t
  /-- Joint integrability on the `(β, α)` plane. With the support condition it gives the
  integrability of every monomial moment (`DoubleDistribution.momentIntegrable`). -/
  integrable : ∀ i t, MeasureTheory.Integrable (fun p : ℝ × ℝ => F i p.1 p.2 t)

/-- A D-term `D(u, t)`, a function of `u = x/ξ` supported on `|u| ≤ 1`. -/
@[ext]
structure DTerm (Flavor : Type) : Type where
  /-- The D-term itself, indexed by flavor and `(u, t)`. -/
  D : Flavor → ℝ → ℝ → ℝ
  /-- Support on `|u| ≤ 1`, i.e. the ERBL region `|x| ≤ |ξ|`. -/
  support : ∀ i u t, 1 < |u| → D i u t = 0
  /-- Oddness in `u`, the expansion in odd Gegenbauer polynomials. -/
  odd : ∀ i u t, D i (-u) t = -D i u t
  /-- Integrability in `u`. With the support condition it gives the integrability of every
  monomial moment (`DTerm.momentIntegrable`). -/
  integrable : ∀ i t, MeasureTheory.Integrable (fun u : ℝ => D i u t)

/-- Every `(β, α)` monomial moment `β^m α^k F(β, α, t)` of a double distribution is integrable:
on the rhombus `|β| + |α| ≤ 1` both monomial factors are at most `1` in size, and off it `F`
vanishes. -/
lemma DoubleDistribution.momentIntegrable (dd : DoubleDistribution Flavor) (i : Flavor)
    (m k : ℕ) (t : ℝ) :
    MeasureTheory.Integrable (fun p : ℝ × ℝ => p.1 ^ m * p.2 ^ k * dd.F i p.1 p.2 t) := by
  refine (dd.integrable i t).norm.mono'
    (((continuous_fst.pow m).mul (continuous_snd.pow k)).aestronglyMeasurable.mul
      (dd.integrable i t).aestronglyMeasurable) (Filter.Eventually.of_forall fun p => ?_)
  simp only [norm_mul, norm_pow, Real.norm_eq_abs]
  by_cases h : 1 < |p.1| + |p.2|
  · rw [dd.support i p.1 p.2 t h, abs_zero, mul_zero]
  · -- on the rhombus `|β| ≤ 1` and `|α| ≤ 1`
    have h1 : |p.1| ≤ 1 := by linarith [abs_nonneg p.2]
    have h2 : |p.2| ≤ 1 := by linarith [abs_nonneg p.1]
    have hmon : |p.1| ^ m * |p.2| ^ k ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (abs_nonneg _) h1)
      (pow_le_one₀ (abs_nonneg _) h2) (pow_nonneg (abs_nonneg _) _) zero_le_one
    rw [mul_one] at hmon
    exact mul_le_of_le_one_left (abs_nonneg _) hmon

/-- Every monomial moment `u^m D(u, t)` of a D-term is integrable: on the support `|u| ≤ 1`
the monomial is at most `1` in size, and off it `D` vanishes. -/
lemma DTerm.momentIntegrable (dt : DTerm Flavor) (i : Flavor) (m : ℕ) (t : ℝ) :
    MeasureTheory.Integrable (fun u : ℝ => u ^ m * dt.D i u t) := by
  refine (dt.integrable i t).norm.mono'
    ((continuous_id.pow m).aestronglyMeasurable.mul (dt.integrable i t).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u => ?_)
  simp only [norm_mul, norm_pow, Real.norm_eq_abs]
  by_cases h : 1 < |u|
  · rw [dt.support i u t h, abs_zero, mul_zero]
  · exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (not_lt.mp h))

/-- The GPD induced by a double distribution together with a D-term.

For `ξ ≠ 0` this is the `α`-integrated form of the delta-function representation; for
`ξ = 0` it is the forward limit. See the module docstring for the derivation. -/
def gpdOfDoubleDistribution (dd : DoubleDistribution Flavor) (dt : DTerm Flavor) :
    Gpd Flavor :=
  fun i x xi t =>
    if xi = 0 then
      ∫ α : ℝ, dd.F i x α t
    else
      (|xi|)⁻¹ * (∫ β : ℝ, dd.F i β ((x - β) / xi) t) + (xi / |xi|) * dt.D i (x / xi) t

/-- A GPD model whose `H` and `E` are both built from double distributions. -/
def Model.ofDoubleDistribution
    (ddH : DoubleDistribution Flavor) (dtH : DTerm Flavor)
    (ddE : DoubleDistribution Flavor) (dtE : DTerm Flavor) : Model Flavor where
  H := gpdOfDoubleDistribution ddH dtH
  E := gpdOfDoubleDistribution ddE dtE

/-- The `H` GPD of `Model.ofDoubleDistribution` is the one induced by `ddH` and `dtH`. -/
@[simp]
lemma Model.ofDoubleDistribution_H
    (ddH : DoubleDistribution Flavor) (dtH : DTerm Flavor)
    (ddE : DoubleDistribution Flavor) (dtE : DTerm Flavor) :
    (Model.ofDoubleDistribution ddH dtH ddE dtE).H = gpdOfDoubleDistribution ddH dtH :=
  (rfl)

/-- The `E` GPD of `Model.ofDoubleDistribution` is the one induced by `ddE` and `dtE`. -/
@[simp]
lemma Model.ofDoubleDistribution_E
    (ddH : DoubleDistribution Flavor) (dtH : DTerm Flavor)
    (ddE : DoubleDistribution Flavor) (dtE : DTerm Flavor) :
    (Model.ofDoubleDistribution ddH dtH ddE dtE).E = gpdOfDoubleDistribution ddE dtE :=
  (rfl)

/-- The forward parton density carried by a double distribution, `f(x) = ∫ dα F(x, α, 0)`. -/
def pdfOfDoubleDistribution (dd : DoubleDistribution Flavor) : PDF.Pdf Flavor :=
  fun i x _Q2 => ∫ α : ℝ, dd.F i x α 0

/-- The forward parton density of a double distribution is its `α`-integral at `t = 0`, at
every scale. -/
@[simp]
lemma pdfOfDoubleDistribution_apply (dd : DoubleDistribution Flavor) (i : Flavor)
    (x Q2 : ℝ) :
    pdfOfDoubleDistribution dd i x Q2 = ∫ α : ℝ, dd.F i x α 0 :=
  (rfl)

/-- At zero skewness the induced GPD is the `α`-integral of the double distribution. -/
lemma gpdOfDoubleDistribution_zero_skewness
    (dd : DoubleDistribution Flavor) (dt : DTerm Flavor) (i : Flavor) (x t : ℝ) :
    gpdOfDoubleDistribution dd dt i x 0 t = ∫ α : ℝ, dd.F i x α t := by
  simp [gpdOfDoubleDistribution]

/-- The induced GPD at nonzero skewness, with the skewness branch already resolved.

The companion of `gpdOfDoubleDistribution_zero_skewness`; both exist so that downstream
proofs never have to rewrite inside the `if`. -/
lemma gpdOfDoubleDistribution_ne_zero_skewness (dd : DoubleDistribution Flavor)
    (dt : DTerm Flavor) (i : Flavor) (x xi t : ℝ) (hxi : xi ≠ 0) :
    gpdOfDoubleDistribution dd dt i x xi t
      = (|xi|)⁻¹ * (∫ β : ℝ, dd.F i β ((x - β) / xi) t)
        + (xi / |xi|) * dt.D i (x / xi) t := by
  simp [gpdOfDoubleDistribution, hxi]

/-- The GPD forward-limit relation is *discharged*, not assumed, for a model built from
double distributions: `H(x, 0, 0)` is by construction the induced parton density. -/
lemma forwardLimit_ofDoubleDistribution
    (ddH ddE : DoubleDistribution Flavor) (dtH dtE : DTerm Flavor) (Q2 : ℝ) :
    ForwardLimitToPdfAtScale (Model.ofDoubleDistribution ddH dtH ddE dtE)
      (pdfOfDoubleDistribution ddH) Q2 := by
  intro i x
  simp [gpdOfDoubleDistribution_zero_skewness, pdfOfDoubleDistribution_apply]

/-- The induced GPD has the physical support `|x| ≤ 1`, for physical skewness `|ξ| ≤ 1`.

Both contributions vanish pointwise: the D-term because `|x/ξ| ≥ |x| > 1` leaves its
support, and the double-distribution integrand because `|x| ≤ |β| + |ξ| |α| ≤ |β| + |α|`
would force the rhombus condition `|β| + |α| ≤ 1`. -/
lemma gpdOfDoubleDistribution_eq_zero_of_one_lt_abs
    (dd : DoubleDistribution Flavor) (dt : DTerm Flavor)
    (i : Flavor) (x xi t : ℝ) (hxi : |xi| ≤ 1) (hx : 1 < |x|) :
    gpdOfDoubleDistribution dd dt i x xi t = 0 := by
  by_cases hxi0 : xi = 0
  · subst hxi0
    have hzero : ∀ α : ℝ, dd.F i x α t = 0 := by
      intro α
      refine dd.support i x α t ?_
      have hα : (0 : ℝ) ≤ |α| := abs_nonneg α
      linarith
    simp [gpdOfDoubleDistribution, hzero]
  · have hne : xi ≠ 0 := hxi0
    -- The D-term argument `x/ξ` is outside the D-term support.
    have hcancel : x / xi * xi = x := by field_simp
    have hmul : |x / xi| * |xi| = |x| := by rw [← abs_mul, hcancel]
    have hstep : |x / xi| * (1 - |xi|) = |x / xi| - |x| := by
      rw [mul_sub, mul_one, hmul]
    have hnn : 0 ≤ |x / xi| * (1 - |xi|) := mul_nonneg (abs_nonneg _) (by linarith)
    have hD : dt.D i (x / xi) t = 0 := dt.support i (x / xi) t (by linarith)
    -- The double-distribution integrand vanishes identically in `β`.
    have hF : ∀ β : ℝ, dd.F i β ((x - β) / xi) t = 0 := by
      intro β
      by_contra hnz
      have hle : |β| + |(x - β) / xi| ≤ 1 := by
        by_contra hgt
        exact hnz (dd.support i β ((x - β) / xi) t (not_le.mp hgt))
      have hcancel2 : (x - β) / xi * xi = x - β := by field_simp
      have hmul2 : |(x - β) / xi| * |xi| = |x - β| := by rw [← abs_mul, hcancel2]
      have hstep2 : |(x - β) / xi| * (1 - |xi|) = |(x - β) / xi| - |x - β| := by
        rw [mul_sub, mul_one, hmul2]
      have hnn2 : 0 ≤ |(x - β) / xi| * (1 - |xi|) := mul_nonneg (abs_nonneg _) (by linarith)
      have htri : |x| ≤ |β| + |x - β| := by
        have h0 : |β + (x - β)| ≤ |β| + |x - β| := abs_add_le _ _
        have hxe : β + (x - β) = x := by ring
        rw [hxe] at h0
        exact h0
      linarith
    simp [gpdOfDoubleDistribution, hxi0, hF, hD]

end GPD
end Parton
end Particles
end EpsilonEridani
