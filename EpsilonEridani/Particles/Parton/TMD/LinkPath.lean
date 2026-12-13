/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.TMD.GaugeLink

import EpsilonEridani.Mathematics.Analysis.Complex.CircleExtensions
import EpsilonEridani.Mathematics.LinearAlgebra.Dual.LemmasExtensions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The gauge-link path of an off-forward parton correlator

A gauge-invariant (generalized) transverse-momentum-dependent parton correlator joins its two
quark fields by a gauge link, and which path the link follows is part of the definition of the
distribution. Three paths occur: the future-pointing staple of semi-inclusive deep-inelastic
scattering, whose legs run to light-cone `+∞` along the light-like direction `n`, the
past-pointing staple of the Drell–Yan process, whose legs run to light-cone `-∞`, and the
straight Wilson line between the two field points, which is the light-like line of the collinear
correlator when the field points have no transverse separation. This module records the path as
data, `TMD.LinkPath`, so that a correlator can take it as an explicit argument, and realizes each
path as a piecewise-linear path of `EpsilonEridani.Particles.Parton.TMD.GaugeLink`.

The constructors carry no transverse position of the rung: for field points `x` and `y` the rung
of either staple spans the separation `y - x` at light-cone distance `±∞`, so its transverse
position is determined by the field points, which a correlator integrates over in its Fourier
transform. The realization `LinkPath.cutoffPath L n Λ x y` therefore takes the field points, the
leg direction `n` and a light-cone cutoff `Λ`: the staples have legs `x → x ± Λ n` and
`y ± Λ n → y` joined by their far segment from `x ± Λ n` to `y ± Λ n`. The staples at light-cone
infinity are the limits `Λ → ∞` of these, which are not constructed here (they need not exist
for a general gauge link, `TMD.GaugeLink`).

Reversal `LinkPath.reverse` exchanges the two staples and fixes the straight line; it is an
involution, and on the realized paths it is the reversal `n ↦ -n` of the light-cone direction of
the legs (`LinkPath.cutoffPath_reverse`), the effect of time reversal on the legs of a staple.

The three paths are genuinely different. When the field points are separated along `n`, every
path gives the straight link (`LinkPath.pathLink_cutoffPath_of_sub_mem_span`), so at zero
transverse separation the three agree. Off that line the straight line is not the limit of
either staple: as soon as `n ≠ 0` and `y - x ∉ ℝ ∙ n` there is a gauge link in light-cone gauge
whose staple links both converge as `Λ → ∞`, to limits different from the straight link
(`LinkPath.exists_isAxialGauge_tendsto_pathLink_cutoffPath_ne`). It is the link of the abelian
potential `A(z) · w = arctan (f (z - x)) g w`, for linear forms with `f n = 1`, `f (y - x) = 0`,
`g n = 0` and `g (y - x) = 1`, whose field strength is integrable over the strip swept by the
staple. A linear abelian gauge potential (`GaugeLink.ofBilin`) cannot serve: its staple link
is the straight link times the phase `exp(∓ i Λ F(n, y - x))` of the flux through the staple
(`LinkPath.pathLink_cutoffPath_stapleFuture_ofBilin`), which has a limit as `Λ → ∞`, namely the
straight link, only when `F(n, y - x) = 0` (`LinkPath.tendsto_pathLink_cutoffPath_ofBilin_iff`
and `Circle.tendsto_exp_mul_atTop_iff`).

## Main definitions

* `TMD.LinkPath`: the future-pointing staple, the past-pointing staple and the straight line.
* `TMD.LinkPath.reverse`: the reversal exchanging the two staples.
* `TMD.LinkPath.cutoffPath`: the corners of a link path between two field points, with the legs
  of the staples cut off at a finite light-cone distance.

## Main results

* `TMD.LinkPath.reverse_reverse`, `TMD.LinkPath.reverse_eq_self_iff`: reversal is an
  involution whose only fixed point is the straight line.
* `TMD.LinkPath.cutoffPath_reverse`: reversal reverses the light-cone direction of the legs.
* `TMD.LinkPath.pathLink_cutoffPath_of_sub_mem_span`: at separation along `n` every path gives
  the straight link.
* `TMD.LinkPath.exists_isAxialGauge_tendsto_pathLink_cutoffPath_ne`: the straight line is not
  the limit of either staple.
* `TMD.LinkPath.tendsto_pathLink_cutoffPath_ofBilin_iff`: for a linear abelian potential the
  staple link tends to the straight link only for vanishing flux.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), §13.4.
* A. V. Belitsky, X. Ji and F. Yuan, *Final state interactions and gauge invariant parton
  distributions*, Nucl. Phys. B 656 (2003) 165, arXiv:hep-ph/0208038.
* S. Meissner, A. Metz and M. Schlegel, *Generalized parton correlation functions for a spin-1/2
  hadron*, JHEP 08 (2009) 056, arXiv:0906.5323, §2.
-/

public section

noncomputable section

open Filter Topology

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace TMD

/-- The path of the gauge link joining the two quark fields of a parton correlator. -/
inductive LinkPath where
  /-- The future-pointing staple, whose legs run to light-cone `+∞`: the link of
  semi-inclusive deep-inelastic scattering, resumming final-state interactions. -/
  | stapleFuture : LinkPath
  /-- The past-pointing staple, whose legs run to light-cone `-∞`: the link of the Drell–Yan
  process, resumming initial-state interactions. -/
  | staplePast : LinkPath
  /-- The straight Wilson line between the two field points, light-like at zero transverse
  separation. It has no rung and is not a staple. -/
  | straight : LinkPath
  deriving DecidableEq

namespace LinkPath

/-! ### Reversal -/

/-- The reversal of a link path, exchanging the future- and the past-pointing staples and fixing
the straight line. -/
def reverse : LinkPath → LinkPath
  | stapleFuture => staplePast
  | staplePast => stapleFuture
  | straight => straight

@[simp]
theorem reverse_stapleFuture : stapleFuture.reverse = staplePast := (rfl)

@[simp]
theorem reverse_staplePast : staplePast.reverse = stapleFuture := (rfl)

@[simp]
theorem reverse_straight : straight.reverse = straight := (rfl)

/-- Reversal is an involution. -/
@[simp]
theorem reverse_reverse (L : LinkPath) : L.reverse.reverse = L := by
  cases L <;> simp

/-- Reversal is an involution, as a `Function.Involutive` statement. -/
theorem reverse_involutive : Function.Involutive reverse :=
  reverse_reverse

/-- The straight line is the only link path fixed by reversal. -/
@[simp]
theorem reverse_eq_self_iff {L : LinkPath} : L.reverse = L ↔ L = straight := by
  cases L <;> simp

/-! ### The realized paths -/

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The corners of the link path `L` from the field point `x` to the field point `y`, with the legs
of the staples along the direction `n` cut off at light-cone distance `Λ`: the future-pointing
staple is `staplePath (Λ • n) (y - x) x y`, through `x + Λ n` and `y + Λ n`, the past-pointing
staple the same with `-Λ` in place of `Λ`, and the straight line the segment `[x, y]`. -/
def cutoffPath (L : LinkPath) (n : V) (Λ : ℝ) (x y : V) : List V :=
  match L with
  | stapleFuture => staplePath (Λ • n) (y - x) x y
  | staplePast => staplePath ((-Λ) • n) (y - x) x y
  | straight => [x, y]

@[simp]
theorem cutoffPath_stapleFuture (n : V) (Λ : ℝ) (x y : V) :
    stapleFuture.cutoffPath n Λ x y = staplePath (Λ • n) (y - x) x y := (rfl)

@[simp]
theorem cutoffPath_staplePast (n : V) (Λ : ℝ) (x y : V) :
    staplePast.cutoffPath n Λ x y = staplePath ((-Λ) • n) (y - x) x y := (rfl)

@[simp]
theorem cutoffPath_straight (n : V) (Λ : ℝ) (x y : V) :
    straight.cutoffPath n Λ x y = [x, y] := (rfl)

/-- Reversal of a link path reverses the light-cone direction of its legs. -/
@[simp]
theorem cutoffPath_reverse (L : LinkPath) (n : V) (Λ : ℝ) (x y : V) :
    L.reverse.cutoffPath n Λ x y = L.cutoffPath (-n) Λ x y := by
  cases L <;> simp [neg_smul, smul_neg]

/-! ### Separation along the legs -/

variable {G : Type*} [Group G]

/-- **At separation along the legs every path gives the straight link.** When the field points
`x` and `y` are separated along the leg direction `n` — at zero transverse separation — every
corner of every link path lies on the line through `x` and `y`, so the staples give the link of
the straight line `W x y`, at every cutoff. -/
theorem pathLink_cutoffPath_of_sub_mem_span (W : GaugeLink V G) (L : LinkPath) {n x y : V}
    (h : y - x ∈ ℝ ∙ n) (Λ : ℝ) :
    W.pathLink (L.cutoffPath n Λ x y) = W x y := by
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 h
  obtain rfl : y = x + s • n := by rw [hs, add_sub_cancel]
  have key (c : ℝ) : W.pathLink (staplePath (c • n) (x + s • n - x) x (x + s • n)) =
      W x (x + s • n) := by
    have e₁ : x + c • n + (x + s • n - x) = x + (c + s) • n := by module
    rw [GaugeLink.pathLink_staplePath, GaugeLink.transverseLink_def, e₁,
      W.apply_add_smul_add_smul x n c, W.apply_add_smul_add_smul x n (c + s)]
    group
  cases L
  · exact key Λ
  · exact key (-Λ)
  · simp

/-! ### The staples of a linear abelian gauge potential -/

/-- The future-pointing staple link of a linear abelian gauge potential `A(z) · w = B z w` is the
straight link times `exp(-i Λ F(n, y - x))`, the phase of the flux of the field strength
`F = B - B.flip` through the staple and the straight segment. -/
theorem pathLink_cutoffPath_stapleFuture_ofBilin (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (n : V) (Λ : ℝ)
    (x y : V) :
    (GaugeLink.ofBilin B).pathLink (stapleFuture.cutoffPath n Λ x y) =
      GaugeLink.ofBilin B x y * Circle.exp (-(Λ * (B - B.flip) n (y - x))) := by
  rw [cutoffPath_stapleFuture, GaugeLink.pathLink_staplePath_ofBilin]
  congr 2
  simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.flip_apply,
    smul_eq_mul]
  ring

/-- The past-pointing staple link of a linear abelian gauge potential `A(z) · w = B z w` is the
straight link times `exp(i Λ F(n, y - x))`, the phase of the flux of the field strength
`F = B - B.flip` through the staple and the straight segment. -/
theorem pathLink_cutoffPath_staplePast_ofBilin (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (n : V) (Λ : ℝ)
    (x y : V) :
    (GaugeLink.ofBilin B).pathLink (staplePast.cutoffPath n Λ x y) =
      GaugeLink.ofBilin B x y * Circle.exp (Λ * (B - B.flip) n (y - x)) := by
  simpa using pathLink_cutoffPath_stapleFuture_ofBilin B n (-Λ) x y

/-- **The straight line is the limit of a staple only for vanishing flux.** For the gauge link of
a linear abelian gauge potential `A(z) · w = B z w`, the link along the path `L` with cutoff `Λ`
tends to the straight link `W x y` as `Λ → ∞` exactly when `L` is the straight line or the field
strength `F = B - B.flip` vanishes on the leg direction `n` and the separation `y - x`. -/
theorem tendsto_pathLink_cutoffPath_ofBilin_iff (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (L : LinkPath)
    (n x y : V) :
    Tendsto (fun Λ => (GaugeLink.ofBilin B).pathLink (L.cutoffPath n Λ x y)) atTop
        (𝓝 (GaugeLink.ofBilin B x y)) ↔
      L = straight ∨ (B - B.flip) n (y - x) = 0 := by
  have hexp (c : ℝ) :
      Tendsto (fun Λ : ℝ => GaugeLink.ofBilin B x y * Circle.exp (Λ * c)) atTop
          (𝓝 (GaugeLink.ofBilin B x y)) ↔ c = 0 := by
    have h₁ := Filter.tendsto_const_mul_iff (GaugeLink.ofBilin B x y) (c := (1 : Circle))
      (f := fun Λ : ℝ => Circle.exp (Λ * c)) (l := atTop)
    rw [mul_one] at h₁
    rw [h₁, Circle.tendsto_exp_mul_atTop_iff, and_iff_left rfl]
  cases L
  · simp_rw [pathLink_cutoffPath_stapleFuture_ofBilin, ← mul_neg]
    rw [hexp, neg_eq_zero]
    simp
  · simp_rw [pathLink_cutoffPath_staplePast_ofBilin, hexp]
    simp
  · simp

/-! ### A staple at light-cone infinity that differs from the straight line -/

/-- The phase `∫ A · dz` along the segment from `x` to `y` of the abelian gauge potential
`A(z) · w = φ (f z) * g w`, for an antiderivative `Ψ` of `φ`: `g (y - x)` times the divided
difference of `Ψ` between `f x` and `f y`, or `g (y - x) * φ (f x)` when `f x = f y`. -/
private def prodPhase (φ Ψ : ℝ → ℝ) (f g : Module.Dual ℝ V) (x y : V) : ℝ :=
  if f x = f y then g (y - x) * φ (f x) else g (y - x) * (Ψ (f y) - Ψ (f x)) / (f y - f x)

private theorem prodPhase_of_apply_eq_zero (φ Ψ : ℝ → ℝ) (f g : Module.Dual ℝ V) {x y : V}
    (h : g (y - x) = 0) : prodPhase φ Ψ f g x y = 0 := by
  unfold prodPhase
  split_ifs <;> simp [h]

private theorem prodPhase_swap (φ Ψ : ℝ → ℝ) (f g : Module.Dual ℝ V) (x y : V) :
    prodPhase φ Ψ f g y x = -prodPhase φ Ψ f g x y := by
  have hg : g (x - y) = -g (y - x) := by rw [← map_neg, neg_sub]
  unfold prodPhase
  rcases eq_or_ne (f x) (f y) with h | h
  · simp only [h, ↓reduceIte, hg]
    ring
  · have h₁ := sub_ne_zero.2 h
    have h₂ := sub_ne_zero.2 (Ne.symm h)
    simp only [h, Ne.symm h, ↓reduceIte, hg]
    field_simp
    ring

private theorem prodPhase_add_of_mem_segment (φ Ψ : ℝ → ℝ) (f g : Module.Dual ℝ V) {x y m : V}
    (hm : m ∈ segment ℝ x y) :
    prodPhase φ Ψ f g x m + prodPhase φ Ψ f g m y = prodPhase φ Ψ f g x y := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hm
  obtain rfl : a = 1 - b := by linarith
  have hfm : f ((1 - b) • x + b • y) = f x + b * (f y - f x) := by
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have hgx : g ((1 - b) • x + b • y - x) = b * g (y - x) := by
    simp only [map_sub, map_add, map_smul, smul_eq_mul]
    ring
  have hgy : g (y - ((1 - b) • x + b • y)) = (1 - b) * g (y - x) := by
    simp only [map_sub, map_add, map_smul, smul_eq_mul]
    ring
  unfold prodPhase
  rw [hfm, hgx, hgy]
  rcases eq_or_ne (f x) (f y) with h | h
  · simp only [← h, sub_self, mul_zero, add_zero, ↓reduceIte]
    ring
  have hd : f y - f x ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  rcases eq_or_ne b 0 with rfl | hb
  · simp [h]
  rcases eq_or_ne b 1 with rfl | hb'
  · simp [h]
  have h₁ : f x ≠ f x + b * (f y - f x) := by simpa using mul_ne_zero hb hd
  have h₂ : f x + b * (f y - f x) ≠ f y := by
    intro h₂
    exact mul_ne_zero (sub_ne_zero.2 (Ne.symm hb')) hd (by linear_combination -h₂)
  simp only [h₁, h₂, h, ↓reduceIte]
  field_simp
  ring

/-- The gauge link `exp(-i ∫ A · dz)` of the abelian gauge potential `A(z) · w = φ (f z) * g w`,
for an antiderivative `Ψ` of `φ`. -/
private def prodLink (φ Ψ : ℝ → ℝ) (f g : Module.Dual ℝ V) : GaugeLink V Circle where
  toFun x y := Circle.exp (-prodPhase φ Ψ f g x y)
  toFun_swap_eq_inv' x y := by rw [prodPhase_swap, Circle.exp_neg]
  toFun_mul_toFun' x y m hm := by
    rw [← Circle.exp_add, ← neg_add, prodPhase_add_of_mem_segment φ Ψ f g hm]

/-- **The straight line is not the limit of either staple.** For a non-zero leg direction `n` and
field points whose separation `y - x` does not lie along `n`, there is a gauge link, in axial
gauge for `n` (light-cone gauge for light-like `n`), for which each staple link converges as the
cutoff `Λ → ∞`, to a limit different from the straight link `W x y`. It is the link of the
abelian potential `A(z) · w = arctan (f (z - x)) g w`, for linear forms with `f n = 1`,
`f (y - x) = 0`, `g n = 0` and `g (y - x) = 1`: its staple links tend to `exp(∓ i π / 2)` and its
straight link is `1`. Both hypotheses are needed: for `n = 0` the staples degenerate to the segment
`[x, y]`, and for `y - x ∈ ℝ ∙ n` every path gives the straight link
(`pathLink_cutoffPath_of_sub_mem_span`). -/
theorem exists_isAxialGauge_tendsto_pathLink_cutoffPath_ne {n x y : V} (hn : n ≠ 0)
    (hxy : y - x ∉ ℝ ∙ n) :
    ∃ W : GaugeLink V Circle, W.IsAxialGauge n ∧ ∀ L : LinkPath, L ≠ straight →
      ∃ U : Circle, Tendsto (fun Λ => W.pathLink (L.cutoffPath n Λ x y)) atTop (𝓝 U) ∧
        U ≠ W x y := by
  obtain ⟨g, hgn, hgw⟩ :=
    Submodule.exists_dual_apply_eq_zero_and_apply_eq_one_of_notMem_span_singleton hxy
  have hn' : n ∉ ℝ ∙ (y - x) := by
    intro h
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact hxy (Submodule.mem_span_singleton.2
      ⟨a⁻¹, by rw [smul_smul, inv_mul_cancel₀ (left_ne_zero_of_smul hn), one_smul]⟩)
  obtain ⟨f, hfw, hfn⟩ :=
    Submodule.exists_dual_apply_eq_zero_and_apply_eq_one_of_notMem_span_singleton hn'
  set W := prodLink (fun t => Real.arctan (t - f x))
    (fun t => (t - f x) * Real.arctan (t - f x) - Real.log (1 + (t - f x) ^ 2) / 2) f g
  -- The links along `n` are trivial, since `g n = 0`.
  have hphase (a b : V) (h : g (b - a) = 0) : W a b = 1 := by
    simp [W, prodLink, prodPhase_of_apply_eq_zero _ _ _ _ h]
  have hleg (z : V) (t : ℝ) : W z (z + t • n) = 1 := hphase _ _ (by simp [hgn])
  -- The staple with legs `c • n` has the link `exp(-i arctan c)`, the straight line `1`.
  have hstaple (c : ℝ) :
      W.pathLink (staplePath (c • n) (y - x) x y) = Circle.exp (-Real.arctan c) := by
    have hy : y - (x + c • n + (y - x)) = (-c) • n := by module
    have hf : f (x + c • n) = f (x + c • n + (y - x)) := by simp [hfw]
    have hg : g (x + c • n + (y - x) - (x + c • n)) = 1 := by rw [add_sub_cancel_left, hgw]
    have hc : f (x + c • n + (y - x)) - f x = c := by simp [hfw, hfn]
    rw [GaugeLink.pathLink_staplePath, GaugeLink.transverseLink_def, hleg,
      hphase _ y (by rw [hy, map_smul, hgn, smul_zero]), one_mul, mul_one]
    simp only [W, prodLink, GaugeLink.coe_mk, prodPhase, hf, ↓reduceIte, hg, hc, one_mul]
  have hstraight : W x y = 1 := by
    have hf : f x = f y := by rw [map_sub, sub_eq_zero] at hfw; exact hfw.symm
    simp [W, prodLink, prodPhase, hf]
  have harctan := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have hexp (s : ℝ) (hs : s = Real.pi / 2 ∨ s = -(Real.pi / 2)) : Circle.exp s ≠ 1 := by
    intro h
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h
    have : (4 * k : ℝ) = 1 ∨ (4 * k : ℝ) = -1 := by
      rcases hs with rfl | rfl
      · left; nlinarith [Real.pi_pos]
      · right; nlinarith [Real.pi_pos]
    norm_cast at this
    omega
  refine ⟨W, GaugeLink.isAxialGauge_iff.2 hleg, fun L hL => ?_⟩
  rw [hstraight]
  cases L
  · refine ⟨Circle.exp (-(Real.pi / 2)), ?_, hexp _ (.inr rfl)⟩
    simp_rw [cutoffPath_stapleFuture, hstaple]
    exact (Circle.exp.continuous.tendsto _).comp harctan.neg
  · refine ⟨Circle.exp (Real.pi / 2), ?_, hexp _ (.inl rfl)⟩
    simp_rw [cutoffPath_staplePast, hstaple, Real.arctan_neg, neg_neg]
    exact (Circle.exp.continuous.tendsto _).comp harctan
  · exact absurd rfl hL

end LinkPath

end TMD
end Parton
end Particles
end EpsilonEridani
