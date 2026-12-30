/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Tempered distributions given by integration against a function

`TemperedDistribution.IsRepresentedBy D q` says that the tempered distribution `D` is integration
against the function `q`, with an absolutely convergent integral for every Schwartz function. The
function needs neither be bounded nor lie in an `Lᵖ` space. The function determines the
distribution. On a finite-dimensional space the function is locally integrable, and the distribution
determines it almost everywhere. The distributional derivative of a distribution represented by a
differentiable function is represented by the classical derivative, as soon as the latter is
integrable against Schwartz functions. Multiplication of the distribution by a function of temperate
growth is multiplication of the function that represents it. A plane wave represents the Fourier
transform of a delta distribution.
-/

public section

open MeasureTheory
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace TemperedDistribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The tempered distribution `D` is integration against the function `q`: for every Schwartz
function `φ` the product `φ • q` is integrable, with integral `D φ`. -/
def IsRepresentedBy (D : 𝓢'(E, F)) (q : E → F) (μ : Measure E := by volume_tac) : Prop :=
  ∀ φ : 𝓢(E, ℂ), Integrable (fun x => φ x • q x) μ ∧ D φ = ∫ x, φ x • q x ∂μ

variable {D D' : 𝓢'(E, F)} {q q' : E → F} {μ : Measure E}

theorem isRepresentedBy_iff : IsRepresentedBy D q μ ↔
    ∀ φ : 𝓢(E, ℂ), Integrable (fun x => φ x • q x) μ ∧ D φ = ∫ x, φ x • q x ∂μ := Iff.rfl

/-- A function that represents a tempered distribution is integrable against Schwartz functions. -/
theorem IsRepresentedBy.integrable_smul (h : IsRepresentedBy D q μ) (φ : 𝓢(E, ℂ)) :
    Integrable (fun x => φ x • q x) μ := (h φ).1

/-- A represented tempered distribution is evaluated by integration. -/
theorem IsRepresentedBy.apply_eq_integral (h : IsRepresentedBy D q μ) (φ : 𝓢(E, ℂ)) :
    D φ = ∫ x, φ x • q x ∂μ := (h φ).2

/-- A function represents at most one tempered distribution. -/
theorem IsRepresentedBy.unique (h : IsRepresentedBy D q μ) (h' : IsRepresentedBy D' q μ) :
    D = D' := by
  ext φ
  rw [h.apply_eq_integral, h'.apply_eq_integral]

/-- A represented distribution is also represented by any almost everywhere equal function. -/
theorem IsRepresentedBy.congr_ae (h : IsRepresentedBy D q μ) (hq : q =ᵐ[μ] q') :
    IsRepresentedBy D q' μ := fun φ => by
  have hφ : (fun x => φ x • q x) =ᵐ[μ] fun x => φ x • q' x := hq.mono fun x hx => by simp only [hx]
  exact ⟨(h.integrable_smul φ).congr hφ, (h.apply_eq_integral φ).trans (integral_congr_ae hφ)⟩

/-- On a finite-dimensional space, a function that represents a tempered distribution is locally
integrable. -/
theorem IsRepresentedBy.locallyIntegrable [BorelSpace E] [FiniteDimensional ℝ E]
    (h : IsRepresentedBy D q μ) : LocallyIntegrable q μ := fun x => by
  -- A smooth bump function that equals `1` near `x` is a Schwartz function.
  let g : ContDiffBump x := ⟨1, 2, one_pos, one_lt_two⟩
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := g.hasCompactSupport.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp g.contDiff
  refine ⟨Metric.closedBall x g.rIn, Metric.closedBall_mem_nhds x g.rIn_pos,
    ((h.integrable_smul (hg₁.toSchwartzMap hg₂)).integrableOn).congr_fun (fun y hy => ?_)
      Metric.isClosed_closedBall.measurableSet⟩
  simp [g.one_of_mem_closedBall hy]

/-- Two functions that represent the same tempered distribution on a finite-dimensional space agree
almost everywhere. -/
theorem IsRepresentedBy.ae_eq [BorelSpace E] [FiniteDimensional ℝ E] [CompleteSpace F]
    (h : IsRepresentedBy D q μ) (h' : IsRepresentedBy D q' μ) : q =ᵐ[μ] q' := by
  -- The proof follows TauCeti's `MeasureTheory.Lp.ae_eq_of_toTemperedDistribution_apply_eq`, with
  -- both functions only assumed to represent the distribution.
  refine ae_eq_of_integral_contDiff_smul_eq h.locallyIntegrable h'.locallyIntegrable
    fun g hg hgc => ?_
  -- A smooth compactly supported real function is a complex Schwartz function.
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  simpa using (h.apply_eq_integral (hg₁.toSchwartzMap hg₂)).symm.trans
    (h'.apply_eq_integral (hg₁.toSchwartzMap hg₂))

/-- The zero function represents the zero distribution. -/
@[simp]
theorem isRepresentedBy_zero : IsRepresentedBy (0 : 𝓢'(E, F)) 0 μ := fun φ => by simp

/-- The sum of two represented distributions is represented by the sum of the functions. -/
theorem IsRepresentedBy.add (h : IsRepresentedBy D q μ) (h' : IsRepresentedBy D' q' μ) :
    IsRepresentedBy (D + D') (q + q') μ := fun φ => by
  simp only [Pi.add_apply, smul_add, add_apply, h.apply_eq_integral, h'.apply_eq_integral]
  exact ⟨(h.integrable_smul φ).add (h'.integrable_smul φ),
    (integral_add (h.integrable_smul φ) (h'.integrable_smul φ)).symm⟩

/-- A multiple of a represented distribution is represented by the multiple of the function. -/
theorem IsRepresentedBy.const_smul (h : IsRepresentedBy D q μ) (c : ℂ) :
    IsRepresentedBy (c • D) (c • q) μ := fun φ => by
  simp only [Pi.smul_apply, smul_comm _ c, smul_apply, h.apply_eq_integral]
  exact ⟨(h.integrable_smul φ).smul c, (integral_smul c _).symm⟩

/-- The product of a represented distribution with a function `g` of temperate growth is represented
by the product of `g` with the function. -/
theorem IsRepresentedBy.smulLeftCLM (h : IsRepresentedBy D q μ) {g : E → ℂ}
    (hg : g.HasTemperateGrowth) : IsRepresentedBy (smulLeftCLM F g D) (g • q) μ := fun φ => by
  have hφ (x : E) : SchwartzMap.smulLeftCLM ℂ g φ x • q x = φ x • (g • q) x := by
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, Pi.smul_apply', smul_assoc, smul_comm]
  simpa only [smulLeftCLM_apply_apply, hφ] using h (SchwartzMap.smulLeftCLM ℂ g φ)

/-- The tempered distribution of an `Lᵖ` function is represented by that function. -/
theorem isRepresentedBy_toTemperedDistribution_toLp [BorelSpace E]
    [CompleteSpace F] [μ.HasTemperateGrowth] {p : ENNReal} [Fact (1 ≤ p)] (hq : MemLp q p μ) :
    IsRepresentedBy (Lp.toTemperedDistribution (hq.toLp q)) q μ := fun φ => by
  have h : (fun x => φ x • hq.toLp q x) =ᵐ[μ] fun x => φ x • q x :=
    hq.coeFn_toLp.mono fun x hx => by simp only [hx]
  refine ⟨?_, (Lp.toTemperedDistribution_apply _ φ).trans (integral_congr_ae h)⟩
  -- Hölder's inequality: a Schwartz function lies in `L^{p.conjExponent}`, the Hölder conjugate
  -- of `p`, so its product with an `Lᵖ` function lies in `L¹` and is integrable. This inlines
  -- TauCeti's `Lp.integrable_schwartzMap_smul`: importing its module would also import
  -- `TauCeti.Analysis.Distribution.TemperateGrowth`, whose `Function.HasTemperateGrowth.prod`
  -- clashes with Physlib's once every module is imported together.
  exact (memLp_one_iff_integrable.1
      ((φ.memLp p.conjExponent (ENNReal.HolderConjugate.ne_zero p.conjExponent p) μ).smul
        (Lp.memLp (hq.toLp q)))).congr h

/-- The Fourier transform of the delta distribution at `ξ` is represented by the plane wave
`exp(-2π i ⟪x, ξ⟫)`. -/
theorem isRepresentedBy_fourier_delta {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (ξ : V) :
    IsRepresentedBy (𝓕 (delta ξ : 𝓢'(V, ℂ))) fun x => (Real.fourierChar (-⟪x, ξ⟫_ℝ) : ℂ) :=
  fun φ => by
  refine ⟨φ.integrable.mul_bdd (c := 1) (by fun_prop) (.of_forall fun x => by simp), ?_⟩
  simp only [fourier_apply, delta_apply, SchwartzMap.fourier_coe, Real.fourier_eq, smul_eq_mul,
    Circle.smul_def, mul_comm]

/-- The plane wave `c exp(-i x₀ s)` represents a multiple of the Fourier transform of a
delta distribution. -/
theorem isRepresentedBy_planeWave (c : ℂ) (x₀ : ℝ) :
    IsRepresentedBy (c • 𝓕 (delta (x₀ / (2 * Real.pi)) : 𝓢'(ℝ, ℂ)))
      fun s : ℝ => c * Complex.exp (↑(-(x₀ * s)) * Complex.I) := by
  convert (isRepresentedBy_fourier_delta (x₀ / (2 * Real.pi))).const_smul c using 1
  funext s
  rw [Pi.smul_apply, smul_eq_mul, Real.fourierChar_apply]
  congr 3
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  field_simp

/-- If `D` is represented by a differentiable function whose derivative is integrable against
Schwartz functions, the distributional derivative of `D` is represented by that derivative. -/
theorem IsRepresentedBy.derivCLM {D : 𝓢'(ℝ, F)} {q q' : ℝ → F} (h : IsRepresentedBy D q)
    (hq : ∀ x, HasDerivAt q (q' x) x) (hq' : ∀ φ : 𝓢(ℝ, ℂ), Integrable fun x => φ x • q' x) :
    IsRepresentedBy (derivCLM F D) q' := fun φ => by
  refine ⟨hq' φ, ?_⟩
  have hd : Integrable fun x => deriv φ x • q x := by
    simpa only [SchwartzMap.derivCLM_apply] using h.integrable_smul (SchwartzMap.derivCLM ℂ ℂ φ)
  have hp := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := ContinuousLinearMap.lsmul ℝ ℂ) (fun x _ => φ.hasDerivAt x) (fun x _ => hq x)
    (by simpa only [ContinuousLinearMap.lsmul_apply] using hq' φ)
    (by simpa only [ContinuousLinearMap.lsmul_apply] using hd)
    (by simpa only [ContinuousLinearMap.lsmul_apply] using h.integrable_smul φ)
  simp only [ContinuousLinearMap.lsmul_apply] at hp
  rw [derivCLM_apply_apply, map_neg, h.apply_eq_integral, hp]
  simp only [SchwartzMap.derivCLM_apply]

end TemperedDistribution
