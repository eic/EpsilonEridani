/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Lattice.Continuation.Uniqueness
public import EpsilonEridani.Relativity.Causality.LightLikeExtensions
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# The slit domain of a separation and null separations on its boundary

The invariant `-z² = -z·z` of a separation is positive at every nonzero Euclidean separation
and at every spacelike Minkowski separation, and non-positive at every light-like or timelike
one. A function of one separation that depends on it only through `-z²`, as the free scalar
propagator does, and is holomorphic in `-z²` on the slit plane `ℂ \ (-∞, 0]`, is holomorphic in
`z` on the *slit domain*

  `slitDomain d = {z ∈ ComplexSeparation d | -z·z ∈ slitPlane}`,

a named analyticity domain on which the null-separation obstruction can be stated as a
statement about a boundary. This file proves:

* `slitDomain d` is open (`isOpen_slitDomain`), and for `d ≥ 1` path-connected
  (`isPathConnected_slitDomain`). For `d = 0` it is the complement of the real line in `ℂ`, which
  is not connected.
* Its Euclidean points are exactly the continuations of nonzero Euclidean separations
  (`continuation_mem_slitDomain_iff`), and its real points are exactly the spacelike Minkowski
  separations (`ofMinkowski_mem_slitDomain_iff`). So it contains everything a Euclidean
  calculation evaluates except the origin, together with every spacelike separation.
* A function of `-z²` that is holomorphic on the slit plane is holomorphic on `slitDomain d`
  (`analyticOnNhd_slitDomain_of_differentiableOn`).
* **Null separations are boundary points.** A nonzero light-like separation `v` is not in
  `slitDomain d` but is the limit, within `slitDomain d`, of the spacelike separations obtained by
  shrinking its time component
  (`tendsto_ofMinkowski_sub_ofTemporalComponent_nhdsWithin_slitDomain`).
  So it lies on the frontier (`ofMinkowski_mem_frontier_slitDomain_of_lightLike`): a value at a
  null separation is a boundary value, reached as a limit along a path in the domain, and the
  uniqueness theorem, which speaks about points of the domain, does not supply it.
* **Uniqueness on the slit domain.** For `d ≥ 1`, two functions holomorphic on `slitDomain d`
  that agree at the continuation of every nonzero Euclidean separation agree on all of it
  (`eqOn_slitDomain_of_eq_continuation`).

## The argument for connectedness

Every point of `ComplexSeparation d` is `continuation a + i continuation b` for real Euclidean
separations `a` and `b`, and then `-z² = ‖a‖² - ‖b‖² + 2i⟪a, b⟫`. Along the segment
`s ↦ continuation a + i s continuation b`, `s ∈ [0, 1]`, the invariant is
`‖a‖² - s²‖b‖² + 2is⟪a, b⟫`, which stays in the slit plane if it starts there at `s = 1`. So
every point of the slit domain is joined inside it to the continuation of a nonzero Euclidean
separation, and these form a path-connected set once the Euclidean space has dimension at least
two.

## References

* R. F. Streater and A. S. Wightman, *PCT, Spin and Statistics, and All That*, Chapter 2.
* X. Ji, Y.-S. Liu, Y. Liu, J.-H. Zhang and Y. Zhao, *Large-momentum effective theory*,
  Rev. Mod. Phys. 93 (2021) 035005, Sections II and III.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Lattice
namespace Continuation

open Complex Filter Lorentz Lorentz.Vector Set Topology

variable {d : ℕ}

/-- The *slit domain*: the complexified separations `z` whose invariant `-z·z` lies in the slit
plane `ℂ \ (-∞, 0]`. A function of `-z·z` that is holomorphic on the slit plane is holomorphic
here. -/
def slitDomain (d : ℕ) : Set (ComplexSeparation d) :=
  {z | -complexMinkowskiProduct z z ∈ slitPlane}

/-- A complexified separation lies in the slit domain exactly when its invariant `-z·z` lies in
the slit plane. -/
theorem mem_slitDomain_iff {z : ComplexSeparation d} :
    z ∈ slitDomain d ↔ -complexMinkowskiProduct z z ∈ slitPlane :=
  Iff.rfl

/-- The invariant `-z·z` is a polynomial in the components of `z`. -/
private theorem neg_complexMinkowskiProduct_self_eq :
    (fun z : ComplexSeparation d => -complexMinkowskiProduct z z) =
      fun z => -(z (Sum.inl 0) * z (Sum.inl 0) - ∑ i, z (Sum.inr i) * z (Sum.inr i)) :=
  funext fun z => by rw [complexMinkowskiProduct_apply]

/-- The slit domain is open. -/
theorem isOpen_slitDomain : IsOpen (slitDomain d) := by
  have hc : Continuous fun z : ComplexSeparation d => -complexMinkowskiProduct z z := by
    rw [neg_complexMinkowskiProduct_self_eq]
    fun_prop
  exact isOpen_slitPlane.preimage hc

/-- A function of the invariant `-z·z` that is holomorphic on the slit plane is holomorphic on the
slit domain. -/
theorem analyticOnNhd_slitDomain_of_differentiableOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {g : ℂ → F} (hg : DifferentiableOn ℂ g slitPlane) :
    AnalyticOnNhd ℂ (fun z => g (-complexMinkowskiProduct z z)) (slitDomain d) := by
  have hq : AnalyticOnNhd ℂ (fun z : ComplexSeparation d => -complexMinkowskiProduct z z) univ := by
    rw [neg_complexMinkowskiProduct_self_eq]
    intro z _
    have h : ∀ μ, AnalyticAt ℂ (fun z : ComplexSeparation d => z μ) z := fun μ =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ⊕ Fin d => ℂ) μ).analyticAt z
    exact (((h _).mul (h _)).sub (Finset.analyticAt_fun_sum _ fun i _ => (h _).mul (h _))).neg
  exact (hg.analyticOnNhd isOpen_slitPlane).comp (hq.mono (subset_univ _)) fun z hz => hz

/-- The continuation of a Euclidean separation lies in the slit domain exactly when the separation
is nonzero. -/
@[simp]
theorem continuation_mem_slitDomain_iff {x : EuclideanSeparation d} :
    continuation x ∈ slitDomain d ↔ x ≠ 0 := by
  rw [mem_slitDomain_iff, complexMinkowskiProduct_continuation_self, neg_neg,
    ofReal_mem_slitPlane]
  exact ⟨fun h hx => by simp [hx] at h, fun hx => pow_pos (norm_pos_iff.2 hx) 2⟩

/-- A real Minkowski separation lies in the slit domain exactly when it is spacelike. -/
@[simp]
theorem ofMinkowski_mem_slitDomain_iff {v : Vector d} :
    ofMinkowski v ∈ slitDomain d ↔ causalCharacter v = .spaceLike := by
  simp [mem_slitDomain_iff, spaceLike_iff_norm_sq_neg, ← ofReal_neg, ofReal_mem_slitPlane]

/-! ### Null separations are boundary points -/

/-- **A null separation is approached through the slit domain.** Shrinking the time component of
a nonzero light-like separation `v` gives spacelike separations `v - t v⁰ e₀`, `0 < t < 2`, in the
slit domain, and these tend to `v` as `t → 0⁺`. -/
theorem tendsto_ofMinkowski_sub_ofTemporalComponent_nhdsWithin_slitDomain {v : Vector d}
    (hv : causalCharacter v = .lightLike) (hne : v ≠ 0) :
    Tendsto (fun t : ℝ => ofMinkowski (v - ofTemporalComponent (t * v.timeComponent)))
      (𝓝[>] 0) (𝓝[slitDomain d] (ofMinkowski v)) := by
  have hc : Continuous fun t : ℝ => ofMinkowski (v - ofTemporalComponent (t * v.timeComponent)) :=
    (LinearMap.continuous_of_finiteDimensional _).comp (by fun_prop)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with t ht
    exact ofMinkowski_mem_slitDomain_iff.2
      (causalCharacter_sub_ofTemporalComponent_eq_spaceLike_of_lightLike hv hne ht.1 ht.2)

/-- **A null separation is a boundary point of the slit domain.** A nonzero light-like
separation is not in the slit domain but lies in its closure, so it lies on its frontier. -/
theorem ofMinkowski_mem_frontier_slitDomain_of_lightLike {v : Vector d}
    (hv : causalCharacter v = .lightLike) (hne : v ≠ 0) :
    ofMinkowski v ∈ frontier (slitDomain d) := by
  rw [isOpen_slitDomain.frontier_eq]
  refine ⟨mem_closure_iff_nhdsWithin_neBot.2 ?_, ?_⟩
  · exact (tendsto_ofMinkowski_sub_ofTemporalComponent_nhdsWithin_slitDomain hv hne).neBot
  · simp [hv]

/-! ### Connectedness -/

/-- Every complexified separation is `continuation a + i continuation b` for real Euclidean
separations `a` and `b`. -/
private theorem exists_continuation_add_I_smul_continuation (z : ComplexSeparation d) :
    ∃ a b : EuclideanSeparation d, continuation a + I • continuation b = z := by
  refine ⟨WithLp.toLp 2 (Sum.elim (fun _ => -(z (Sum.inl 0)).im) fun i => (z (Sum.inr i)).re),
    WithLp.toLp 2 (Sum.elim (fun _ => (z (Sum.inl 0)).re) fun i => (z (Sum.inr i)).im),
    funext fun μ => ?_⟩
  rcases μ with a | i
  · rw [Subsingleton.elim a 0]
    apply Complex.ext <;> simp
  · apply Complex.ext <;> simp

/-- The invariant of `continuation a + c continuation b`. -/
private theorem neg_complexMinkowskiProduct_continuation_add_smul (a b : EuclideanSeparation d)
    (c : ℂ) :
    -complexMinkowskiProduct (continuation a + c • continuation b)
        (continuation a + c • continuation b) =
      ((‖a‖ ^ 2 : ℝ) : ℂ) + 2 * c * ((inner ℝ a b : ℝ) : ℂ) + c ^ 2 * ((‖b‖ ^ 2 : ℝ) : ℂ) := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    complexMinkowskiProduct_continuation, real_inner_self_eq_norm_sq, real_inner_comm a b]
  ring

/-- Along the segment from `continuation a` to `continuation a + i continuation b`, the slit
domain is never left. -/
private theorem continuation_add_smul_mem_slitDomain {a b : EuclideanSeparation d}
    (h : continuation a + I • continuation b ∈ slitDomain d) {s : ℝ} (hs₀ : 0 ≤ s)
    (hs₁ : s ≤ 1) :
    continuation a + ((s : ℂ) * I) • continuation b ∈ slitDomain d := by
  have hI : I • continuation b = (((1 : ℝ) : ℂ) * I) • continuation b := by simp
  rw [hI] at h
  rw [mem_slitDomain_iff, neg_complexMinkowskiProduct_continuation_add_smul,
    mem_slitPlane_iff] at h ⊢
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat,
    im_ofNat, sq, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add, zero_sub] at h ⊢
  by_cases hab : inner ℝ a b = 0
  · simp only [hab, mul_zero, ne_eq, not_true_eq_false, or_false] at h ⊢
    nlinarith [mul_le_mul hs₁ hs₁ hs₀ zero_le_one, sq_nonneg ‖b‖]
  · rcases hs₀.eq_or_lt with rfl | hs
    · left
      have ha : a ≠ 0 := by rintro rfl; simp at hab
      simpa using norm_pos_iff.2 ha
    · right
      exact mul_ne_zero (mul_ne_zero two_ne_zero hs.ne') hab

/-- The slit domain is path-connected once there is at least one spatial dimension. -/
theorem isPathConnected_slitDomain [NeZero d] : IsPathConnected (slitDomain d) := by
  have hc : Continuous (continuation (d := d)) := LinearMap.continuous_of_finiteDimensional _
  have hrank : 1 < Module.rank ℝ (EuclideanSeparation d) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    exact_mod_cast Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero (NeZero.ne d))
  have hE := (isPathConnected_compl_singleton_of_one_lt_rank hrank 0).image hc
  have hED : continuation '' {0}ᶜ ⊆ slitDomain d := by
    rintro _ ⟨x, hx, rfl⟩
    exact continuation_mem_slitDomain_iff.2 hx
  obtain ⟨x₀, hx₀, hjoin⟩ := hE
  refine ⟨x₀, hED hx₀, fun {z} hz => ?_⟩
  obtain ⟨a, b, rfl⟩ := exists_continuation_add_I_smul_continuation z
  have ha : continuation a ∈ slitDomain d := by
    simpa using continuation_add_smul_mem_slitDomain hz le_rfl zero_le_one
  refine ((hjoin ⟨a, continuation_mem_slitDomain_iff.1 ha, rfl⟩).mono hED).trans
    (JoinedIn.ofLine (f := fun s : ℝ => continuation a + ((s : ℂ) * I) • continuation b)
      (by fun_prop) (by simp) (by simp) ?_)
  rintro _ ⟨s, hs, rfl⟩
  exact continuation_add_smul_mem_slitDomain hz hs.1 hs.2

/-- **Uniqueness on the slit domain.** Two functions holomorphic on the slit domain that agree at
the continuation of every nonzero Euclidean separation agree on all of it. -/
theorem eqOn_slitDomain_of_eq_continuation [NeZero d] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {f g : ComplexSeparation d → F} (hf : AnalyticOnNhd ℂ f (slitDomain d))
    (hg : AnalyticOnNhd ℂ g (slitDomain d))
    (hfg : ∀ x : EuclideanSeparation d, x ≠ 0 → f (continuation x) = g (continuation x)) :
    EqOn f g (slitDomain d) := by
  have hx : (EuclideanSpace.single (Sum.inl 0) 1 : EuclideanSeparation d) ≠ 0 := by simp
  refine eqOn_of_eqOn_euclideanSection hf hg isOpen_slitDomain
    isPathConnected_slitDomain.isConnected.isPreconnected
    ⟨_, continuation_mem_slitDomain_iff.2 hx, by
      rw [SetLike.mem_coe, euclideanSection_def]; exact LinearMap.mem_range_self _ _⟩ ?_
  rintro _ ⟨hz, hzE⟩
  rw [SetLike.mem_coe, euclideanSection_def] at hzE
  obtain ⟨x, rfl⟩ := hzE
  exact hfg x (continuation_mem_slitDomain_iff.1 hz)

end Continuation
end Lattice
end QFT
end EpsilonEridani
