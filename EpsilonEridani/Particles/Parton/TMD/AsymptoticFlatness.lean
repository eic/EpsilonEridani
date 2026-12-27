/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.TMD.LinkPath
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Gauge links that are flat at light-cone infinity

The rung of a staple-shaped gauge link lies at light-cone distance `Λ` from the two quark fields.
If the field strength dies out at light-cone infinity, the gauge field there is a pure gauge, and
the rungs of three staples joining three field points `a`, `b`, `c` in turn close up to a trivial
loop as `Λ → ∞`. Here that condition is `TMD.LinkPath.IsAsymptoticallyFlat`: the product of the
links along the path `L` from `a` to `b`, from `b` to `c` and from `c` back to `a` tends strongly
to the identity on the colour space.

The condition is what gives a staple correlator the form of a sum over intermediate states: up to
an error that vanishes as `Λ → ∞`, the link from `a` to `b` factorizes through any third point into
a part that depends on `a` and a part that depends on `b`. Its consequence is
`TMD.LinkPath.IsAsymptoticallyFlat.sum_nonneg`, the positivity of the limiting link kernel. The
link itself does not become trivial, and the staples do not become the straight line:
`TMD.LinkPath.isAsymptoticallyFlat_stapleFuture_ofSeparable` applies to the abelian potential
`A(z) · w = arctan (f (z - x)) g w` of
`TMD.LinkPath.exists_isAxialGauge_tendsto_pathLink_cutoffPath_ne`, whose staple links have limits
different from the straight link. At a finite cutoff no such factorization is available in general.

## Main definitions

* `TMD.LinkPath.IsAsymptoticallyFlat`: the closed loops of three links along a link path are
  asymptotically trivial.

## Main results

* `TMD.LinkPath.IsAsymptoticallyFlat.sum_nonneg`: the limits of the matrix elements
  `⟪ξ i, W(a i → a j) ξ j⟫` have a non-negative sum.
* `TMD.LinkPath.tendsto_pathLink_cutoffPath_stapleFuture_ofSeparable`: the limit of the link along
  the future-pointing staple for a separable abelian potential in axial gauge that converges at
  light-cone infinity.
* `TMD.LinkPath.isAsymptoticallyFlat_stapleFuture_ofSeparable`: such a potential is asymptotically
  flat for the future-pointing staple.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), §13.4.
* A. V. Belitsky, X. Ji and F. Yuan, *Final state interactions and gauge invariant parton
  distributions*, Nucl. Phys. B 656 (2003) 165, arXiv:hep-ph/0208038.
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace ComplexOrder

namespace EpsilonEridani.Particles.Parton.TMD.LinkPath

variable {V G C : Type*} [AddCommGroup V] [Module ℝ V] [Group G]
  [NormedAddCommGroup C] [InnerProductSpace ℂ C]

/-- The gauge link `W`, acting on colour through `ρ`, is flat at light-cone infinity for the link
path `L` with legs along `n` and field points in `s`: for all field points `a`, `b`, `c`, the
product of the links along `L` from `a` to `b`, from `b` to `c` and from `c` to `a` tends strongly
to the identity as the cutoff `Λ` of the legs goes to infinity. In this product the legs at `b` and
`c` cancel, and what remains is the loop of the three rungs, transported to `a`. -/
def IsAsymptoticallyFlat (L : LinkPath) (W : GaugeLink V G) (ρ : G →* C ≃ₗᵢ[ℂ] C) (n : V)
    (s : Set V) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ ξ : C, Tendsto (fun Λ : ℝ =>
    ρ (W.pathLink (L.cutoffPath n Λ a b) * W.pathLink (L.cutoffPath n Λ b c) *
      W.pathLink (L.cutoffPath n Λ c a)) ξ) atTop (𝓝 ξ)

variable {L : LinkPath} {W : GaugeLink V G} {ρ : G →* C ≃ₗᵢ[ℂ] C} {n : V} {s : Set V}

theorem isAsymptoticallyFlat_iff : L.IsAsymptoticallyFlat W ρ n s ↔
    ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ ξ : C, Tendsto (fun Λ : ℝ =>
      ρ (W.pathLink (L.cutoffPath n Λ a b) * W.pathLink (L.cutoffPath n Λ b c) *
        W.pathLink (L.cutoffPath n Λ c a)) ξ) atTop (𝓝 ξ) := Iff.rfl

/-- **Positivity of the link kernel at light-cone infinity.** Let the gauge link be flat at
light-cone infinity, and let `K i j` be the limit as `Λ → ∞` of the matrix element of the link from
`a i` to `a j` between the colour vectors `ξ i` and `ξ j`. Then `∑ i j, K i j` is non-negative. -/
theorem IsAsymptoticallyFlat.sum_nonneg (h : L.IsAsymptoticallyFlat W ρ n s) {κ : Type*}
    [Fintype κ] {a : κ → V} (ha : ∀ i, a i ∈ s) (ξ : κ → C) {K : κ → κ → ℂ}
    (hK : ∀ i j, Tendsto (fun Λ : ℝ =>
      ⟪ξ i, ρ (W.pathLink (L.cutoffPath n Λ (a i) (a j))) (ξ j)⟫_ℂ) atTop (𝓝 (K i j))) :
    0 ≤ ∑ i, ∑ j, K i j := by
  rcases isEmpty_or_nonempty κ with _ | ⟨⟨o⟩⟩
  · simp
  let S (Λ : ℝ) (i j : κ) : G := W.pathLink (L.cutoffPath n Λ (a i) (a j))
  have hS (Λ : ℝ) (i j : κ) : S Λ j i = (S Λ i j)⁻¹ := pathLink_cutoffPath_swap_eq_inv W L n Λ _ _
  have hmul (g g' : G) (x : C) : ρ g (ρ g' x) = ρ (g * g') x := by
    rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]
  have hinner (g : G) (x y : C) : ⟪x, ρ g y⟫_ℂ = ⟪ρ g⁻¹ x, y⟫_ℂ := by
    rw [← (ρ g).inner_map_map (ρ g⁻¹ x) y, hmul, mul_inv_cancel, map_one,
      LinearIsometryEquiv.coe_one, id_eq]
  -- Transport every vector to the point `a o`; the Gram matrix of the results has the limit `K`.
  let η (Λ : ℝ) (i : κ) : C := ρ (S Λ o i) (ξ i)
  have hη (i j : κ) : Tendsto (fun Λ => ⟪η Λ i, η Λ j⟫_ℂ) atTop (𝓝 (K i j)) := by
    have hloop := (tendsto_const_nhds (x := ξ j)).sub (h _ (ha j) _ (ha i) _ (ha o) (ξ j))
    have herr : Tendsto (fun Λ => ⟪ρ (S Λ i j)⁻¹ (ξ i),
        ξ j - ρ (S Λ j i * S Λ i o * S Λ o j) (ξ j)⟫_ℂ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun Λ => norm_inner_le_norm _ _) ?_
      simp only [LinearIsometryEquiv.norm_map]
      simpa using hloop.norm.const_mul ‖ξ i‖
    have := (hK i j).sub herr
    rw [sub_zero] at this
    refine this.congr fun Λ => ?_
    have hprod : S Λ i j * (S Λ j i * S Λ i o * S Λ o j) = (S Λ o i)⁻¹ * S Λ o j := by
      rw [hS Λ i j, hS Λ o i]; group
    rw [inner_sub_right, ← hinner, ← hinner, hmul, hprod, ← hmul,
      hinner (S Λ o i)⁻¹, inv_inv]
    simp only [S, η, sub_sub_cancel]
  refine ge_of_tendsto' (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hη i j)
    fun Λ => ?_
  simp only [← inner_sum, ← sum_inner]
  rw [inner_self_eq_norm_sq_to_K]
  positivity

/-- **The staple link of a convergent separable potential.** Let `Ψ` be an antiderivative of `φ`,
let `φ` tend to `ℓ` at `+∞`, and let `f n > 0` and `g n = 0`. Then the link of the abelian potential
`A(z) · w = φ (f z) * g w` along the future-pointing staple from `a` to `b` tends to the phase
`exp(-i ℓ g (b - a))` as the cutoff of the legs is removed. -/
theorem tendsto_pathLink_cutoffPath_stapleFuture_ofSeparable {φ Ψ : ℝ → ℝ} {ℓ : ℝ}
    (hΨ : ∀ t, HasDerivAt Ψ (φ t) t) (hφ : Tendsto φ atTop (𝓝 ℓ)) {f g : Module.Dual ℝ V}
    (hfn : 0 < f n) (hgn : g n = 0) (a b : V) :
    Tendsto (fun Λ : ℝ => (GaugeLink.ofSeparable φ Ψ f g).pathLink
      (stapleFuture.cutoffPath n Λ a b)) atTop (𝓝 (Circle.exp (-(g (b - a) * ℓ)))) := by
  -- The divided difference of `Ψ` is a value of `φ`, by the mean value theorem.
  have hslope (x y : ℝ) (hxy : x ≠ y) : ∃ t, min x y ≤ t ∧ (Ψ y - Ψ x) / (y - x) = φ t := by
    wlog h : x < y generalizing x y
    · obtain ⟨t, ht, he⟩ := this y x hxy.symm (hxy.lt_or_gt.resolve_left h)
      exact ⟨t, min_comm x y ▸ ht, by rw [← he, ← neg_sub, ← neg_sub x, neg_div_neg_eq]⟩
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope Ψ φ h
      (fun t _ => (hΨ t).continuousAt.continuousWithinAt) fun t _ => hΨ t
    exact ⟨t, (min_le_left _ _).trans ht.1.le, he.symm⟩
  have hrung (Λ : ℝ) : ∃ t, min (f a) (f b) + Λ * f n ≤ t ∧
      (GaugeLink.ofSeparable φ Ψ f g).pathLink (stapleFuture.cutoffPath n Λ a b) =
        Circle.exp (-(g (b - a) * φ t)) := by
    have hfa : f (a + Λ • n) = f a + Λ * f n := by simp
    have hfb : f (a + Λ • n + (b - a)) = f b + Λ * f n := by simp; ring
    rw [cutoffPath_stapleFuture, GaugeLink.pathLink_staplePath_eq_transverseLink_of_legs_eq_one,
      GaugeLink.transverseLink_def, GaugeLink.ofSeparable_apply, hfa, hfb, add_sub_cancel_left,
      ← min_add_add_right]
    · split_ifs with h
      · exact ⟨_, min_le_left _ _, rfl⟩
      · obtain ⟨t, ht, he⟩ := hslope _ _ h
        exact ⟨t, ht, by rw [mul_div_assoc, he]⟩
    · exact GaugeLink.ofSeparable_apply_eq_one_of_apply_sub_eq_zero _ _ _ _ (by simp [hgn])
    · exact GaugeLink.ofSeparable_apply_eq_one_of_apply_sub_eq_zero _ _ _ _ (by simp [hgn])
  choose t ht he using hrung
  have htop : Tendsto t atTop atTop := tendsto_atTop_mono ht
    (tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const hfn))
  simp only [he]
  exact (Circle.exp.continuous.tendsto _).comp ((hφ.comp htop).const_mul _).neg

/-- **A convergent separable potential is asymptotically flat.** Let `Ψ` be an antiderivative of
`φ`, let `φ` converge at `+∞`, and let `f n > 0` and `g n = 0`. Then the link of the abelian
potential `A(z) · w = φ (f z) * g w`, which is in axial gauge for `n`, is flat at light-cone
infinity for the future-pointing staple, in every strongly continuous unitary representation of
`U(1)`. The potential tends to the constant pure gauge `ℓ • g`, `ℓ` the limit of `φ`, on the
rungs, and need not vanish there. -/
theorem isAsymptoticallyFlat_stapleFuture_ofSeparable {φ Ψ : ℝ → ℝ} {ℓ : ℝ}
    (hΨ : ∀ t, HasDerivAt Ψ (φ t) t) (hφ : Tendsto φ atTop (𝓝 ℓ)) {f g : Module.Dual ℝ V}
    (hfn : 0 < f n) (hgn : g n = 0) {ρ : Circle →* C ≃ₗᵢ[ℂ] C}
    (hρ : ∀ ξ, Continuous fun u => ρ u ξ) (s : Set V) :
    stapleFuture.IsAsymptoticallyFlat (GaugeLink.ofSeparable φ Ψ f g) ρ n s := by
  intro a _ b _ c _ ξ
  have hlink := tendsto_pathLink_cutoffPath_stapleFuture_ofSeparable hΨ hφ hfn hgn
  have h := ((hlink a b).mul (hlink b c)).mul (hlink c a)
  rw [← Circle.exp_add, ← Circle.exp_add, show -(g (b - a) * ℓ) + -(g (c - b) * ℓ) +
    -(g (a - c) * ℓ) = 0 by simp only [map_sub]; ring, Circle.exp_zero] at h
  simpa only [map_one, LinearIsometryEquiv.coe_one, id_eq, Function.comp_def] using
    ((hρ ξ).tendsto 1).comp h

end EpsilonEridani.Particles.Parton.TMD.LinkPath
