/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.TMD.GaugeLink

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Field
import TauCeti.Dynamics.Flow.Translation

/-!
# The gauge-link path of an off-forward parton correlator

A gauge-invariant (generalized) transverse-momentum-dependent parton correlator joins its two
quark fields by a gauge link, and which path the link follows is part of the definition of the
distribution. Three paths occur: the future-pointing staple of semi-inclusive deep-inelastic
scattering, whose legs run to light-cone `+∞` along the light-like direction `n`, the
past-pointing staple of the Drell–Yan process, whose legs run to light-cone `-∞`, and the
straight Wilson line between the two field points, which is the light-like line of the collinear
correlator when the field points have no transverse separation. This module records the path as
data, `GTMD.LinkPath`, so that a correlator can take it as an explicit argument, and realizes each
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
either staple: for the gauge link of a linear abelian gauge potential (`TMD.GaugeLink.ofBilin`)
the staple link is the straight link times the phase `exp(∓ i Λ F(n, y - x))` of the flux
through the staple (`LinkPath.pathLink_cutoffPath_stapleFuture_ofBilin`), which tends to the
straight link as `Λ → ∞` exactly when `F(n, y - x) = 0`
(`LinkPath.tendsto_pathLink_cutoffPath_ofBilin_iff`), and such a potential with
`F(n, y - x) ≠ 0` exists in light-cone gauge as soon as `n ≠ 0` and `y - x ∉ ℝ ∙ n`
(`LinkPath.exists_isAxialGauge_not_tendsto_pathLink_cutoffPath`).

## Main definitions

* `GTMD.LinkPath`: the future-pointing staple, the past-pointing staple and the straight line.
* `GTMD.LinkPath.reverse`: the reversal exchanging the two staples.
* `GTMD.LinkPath.cutoffPath`: the corners of a link path between two field points, with the legs
  of the staples cut off at a finite light-cone distance.

## Main results

* `GTMD.LinkPath.reverse_reverse`, `GTMD.LinkPath.reverse_eq_self_iff`: reversal is an
  involution whose only fixed point is the straight line.
* `GTMD.LinkPath.cutoffPath_reverse`: reversal reverses the light-cone direction of the legs.
* `GTMD.LinkPath.pathLink_cutoffPath_of_sub_mem_span`: at separation along `n` every path gives
  the straight link.
* `GTMD.LinkPath.tendsto_pathLink_cutoffPath_ofBilin_iff`,
  `GTMD.LinkPath.exists_isAxialGauge_not_tendsto_pathLink_cutoffPath`: the straight line is not
  the limit of either staple.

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
namespace GTMD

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
staple is `TMD.staplePath (Λ • n) (y - x) x y`, through `x + Λ n` and `y + Λ n`, the past-pointing
staple the same with `-Λ` in place of `Λ`, and the straight line the segment `[x, y]`. -/
def cutoffPath (L : LinkPath) (n : V) (Λ : ℝ) (x y : V) : List V :=
  match L with
  | stapleFuture => TMD.staplePath (Λ • n) (y - x) x y
  | staplePast => TMD.staplePath ((-Λ) • n) (y - x) x y
  | straight => [x, y]

@[simp]
theorem cutoffPath_stapleFuture (n : V) (Λ : ℝ) (x y : V) :
    stapleFuture.cutoffPath n Λ x y = TMD.staplePath (Λ • n) (y - x) x y := (rfl)

@[simp]
theorem cutoffPath_staplePast (n : V) (Λ : ℝ) (x y : V) :
    staplePast.cutoffPath n Λ x y = TMD.staplePath ((-Λ) • n) (y - x) x y := (rfl)

@[simp]
theorem cutoffPath_straight (n : V) (Λ : ℝ) (x y : V) :
    straight.cutoffPath n Λ x y = [x, y] := (rfl)

/-- Reversal of a link path reverses the light-cone direction of its legs. -/
theorem cutoffPath_reverse (L : LinkPath) (n : V) (Λ : ℝ) (x y : V) :
    L.reverse.cutoffPath n Λ x y = L.cutoffPath (-n) Λ x y := by
  cases L <;> simp [neg_smul, smul_neg]

/-! ### Separation along the legs -/

variable {G : Type*} [Group G]

/-- **At separation along the legs every path gives the straight link.** When the field points
`x` and `y` are separated along the leg direction `n` — at zero transverse separation — every
corner of every link path lies on the line through `x` and `y`, so the staples give the link of
the straight line `W x y`, at every cutoff. -/
theorem pathLink_cutoffPath_of_sub_mem_span (W : TMD.GaugeLink V G) (L : LinkPath) {n x y : V}
    (h : y - x ∈ ℝ ∙ n) (Λ : ℝ) :
    W.pathLink (L.cutoffPath n Λ x y) = W x y := by
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 h
  obtain rfl : y = x + s • n := by rw [hs, add_sub_cancel]
  have key (c : ℝ) : W.pathLink (TMD.staplePath (c • n) (x + s • n - x) x (x + s • n)) =
      W x (x + s • n) := by
    have e₁ : x + c • n + (x + s • n - x) = x + (c + s) • n := by module
    rw [TMD.GaugeLink.pathLink_staplePath, TMD.GaugeLink.transverseLink_def, e₁,
      W.apply_add_smul_add_smul x n c, W.apply_add_smul_add_smul x n (c + s)]
    group
  cases L
  · exact key Λ
  · exact key (-Λ)
  · simp

/-! ### The straight line is not the limit of a staple -/

/-- The future-pointing staple link of a linear abelian gauge potential `A(z) · w = B z w` is the
straight link times `exp(-i Λ F(n, y - x))`, the phase of the flux of the field strength
`F = B - B.flip` through the staple and the straight segment. -/
theorem pathLink_cutoffPath_stapleFuture_ofBilin (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (n : V) (Λ : ℝ)
    (x y : V) :
    (TMD.GaugeLink.ofBilin B).pathLink (stapleFuture.cutoffPath n Λ x y) =
      TMD.GaugeLink.ofBilin B x y * Circle.exp (-(Λ * (B - B.flip) n (y - x))) := by
  rw [cutoffPath_stapleFuture, TMD.GaugeLink.pathLink_staplePath_ofBilin]
  congr 2
  simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.flip_apply,
    smul_eq_mul]
  ring

/-- The past-pointing staple link of a linear abelian gauge potential `A(z) · w = B z w` is the
straight link times `exp(i Λ F(n, y - x))`, the phase of the flux of the field strength
`F = B - B.flip` through the staple and the straight segment. -/
theorem pathLink_cutoffPath_staplePast_ofBilin (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (n : V) (Λ : ℝ)
    (x y : V) :
    (TMD.GaugeLink.ofBilin B).pathLink (staplePast.cutoffPath n Λ x y) =
      TMD.GaugeLink.ofBilin B x y * Circle.exp (Λ * (B - B.flip) n (y - x)) := by
  rw [cutoffPath_staplePast, TMD.GaugeLink.pathLink_staplePath_ofBilin]
  congr 2
  simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.flip_apply,
    smul_eq_mul]
  ring

/-- **The straight line is the limit of a staple only for vanishing flux.** For the gauge link of
a linear abelian gauge potential `A(z) · w = B z w`, the link along the path `L` with cutoff `Λ`
tends to the straight link `W x y` as `Λ → ∞` exactly when `L` is the straight line or the field
strength `F = B - B.flip` vanishes on the leg direction `n` and the separation `y - x`. -/
theorem tendsto_pathLink_cutoffPath_ofBilin_iff (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (L : LinkPath)
    (n x y : V) :
    Tendsto (fun Λ => (TMD.GaugeLink.ofBilin B).pathLink (L.cutoffPath n Λ x y)) atTop
        (𝓝 (TMD.GaugeLink.ofBilin B x y)) ↔
      L = straight ∨ (B - B.flip) n (y - x) = 0 := by
  -- The phase `exp(i Λ c)` tends to `1` only for `c = 0`, since a periodic function with a
  -- limit at `+∞` is constant.
  have hexp (c : ℝ) :
      Tendsto (fun Λ : ℝ => TMD.GaugeLink.ofBilin B x y * Circle.exp (Λ * c)) atTop
          (𝓝 (TMD.GaugeLink.ofBilin B x y)) ↔ c = 0 := by
    have h₁ := Filter.tendsto_const_mul_iff (TMD.GaugeLink.ofBilin B x y) (c := (1 : Circle))
      (f := fun Λ : ℝ => Circle.exp (Λ * c)) (l := atTop)
    rw [mul_one] at h₁
    refine h₁.trans ⟨fun h => ?_, fun hc => by simp [hc]⟩
    by_contra hc
    -- `Λ ↦ exp(i Λ c)` has the positive period `d = |2π / c|`, and `π / c + k d → ∞`.
    have hd : 0 < |2 * Real.pi / c| := abs_pos.2 (div_ne_zero Real.two_pi_pos.ne' hc)
    have hper : Function.Periodic (fun Λ : ℝ => Circle.exp (Λ * c)) |2 * Real.pi / c| := by
      rcases abs_choice (2 * Real.pi / c) with h' | h' <;> rw [h']
      exacts [Circle.periodic_exp.mul_const c, (Circle.periodic_exp.mul_const c).neg]
    have := hper.eq_of_tendsto_of_tendsto_add_nsmul h (z := Real.pi / c) <| by
      simpa only [nsmul_eq_mul] using
        tendsto_atTop_add_const_left _ _ (Tendsto.atTop_mul_const hd tendsto_natCast_atTop_atTop)
    simp only [div_mul_cancel₀ _ hc] at this
    exact Circle.exp_pi_ne_one this
  cases L
  · simp_rw [pathLink_cutoffPath_stapleFuture_ofBilin, ← mul_neg]
    rw [hexp, neg_eq_zero]
    simp
  · simp_rw [pathLink_cutoffPath_staplePast_ofBilin, hexp]
    simp
  · simp

/-- **The straight line is not the limit of either staple.** For a non-zero leg direction `n` and
field points whose separation `y - x` does not lie along `n`, there is a gauge link, in axial
gauge for `n` (light-cone gauge for light-like `n`), for which neither staple link tends to the
straight link `W x y` as the cutoff `Λ → ∞`. Both hypotheses are needed: for `n = 0` the staples
degenerate to the segment `[x, y]`, and for `y - x ∈ ℝ ∙ n` every path gives the straight link
(`pathLink_cutoffPath_of_sub_mem_span`). -/
theorem exists_isAxialGauge_not_tendsto_pathLink_cutoffPath {n x y : V} (hn : n ≠ 0)
    (hxy : y - x ∉ ℝ ∙ n) :
    ∃ W : TMD.GaugeLink V Circle, W.IsAxialGauge n ∧ ∀ L : LinkPath, L ≠ straight →
      ¬Tendsto (fun Λ => W.pathLink (L.cutoffPath n Λ x y)) atTop (𝓝 (W x y)) := by
  -- A linear form `g` vanishing on `n` and not on `y - x`, and a linear form `f` with `f n = 1`;
  -- the potential `B z u = f z * g u` is in axial gauge for `n` with `F(n, y - x) = g (y - x)`.
  obtain ⟨g, hgd, hgn⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxy inferInstance
  have hgn' : g n = 0 := (Submodule.eq_bot_iff _).1 hgn _
    (Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self n))
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℝ hn
  set B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := (LinearMap.mul ℝ ℝ).compl₁₂ f g
  have hB (z u : V) : B z u = f z * g u := by simp [B]
  refine ⟨TMD.GaugeLink.ofBilin B,
    TMD.GaugeLink.isAxialGauge_ofBilin fun z => by simp [hB, hgn'], fun L hL => ?_⟩
  rw [tendsto_pathLink_cutoffPath_ofBilin_iff, not_or]
  refine ⟨hL, ?_⟩
  simpa [hB, hf, hgn'] using hgd

end LinkPath

end GTMD
end Parton
end Particles
end EpsilonEridani
