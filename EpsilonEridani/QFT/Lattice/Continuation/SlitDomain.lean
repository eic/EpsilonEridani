/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Lattice.Continuation.Uniqueness
public import EpsilonEridani.Relativity.Causality.LightLikeExtensions
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Complex.SqrtDeriv
public import TauCeti.Analysis.Complex.Sqrt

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
  is not connected. It is dense (`dense_slitDomain`), so its frontier is its complement
  (`frontier_slitDomain`).
* Its Euclidean points are exactly the continuations of nonzero Euclidean separations
  (`continuation_mem_slitDomain_iff`), and its real points are exactly the spacelike Minkowski
  separations (`ofMinkowski_mem_slitDomain_iff`). So it contains everything a Euclidean
  calculation evaluates except the origin, together with every spacelike separation.
* A function of `-z²` that is holomorphic on the slit plane is holomorphic on `slitDomain d`
  (`analyticOnNhd_slitDomain_of_differentiableOn`).
* **Null separations are boundary points.** A real Minkowski separation lies on the frontier of
  `slitDomain d` exactly when it is not spacelike (`ofMinkowski_mem_frontier_slitDomain_iff`), so
  every light-like separation does. A nonzero light-like separation `v` is the limit, within
  `slitDomain d`, of the spacelike separations obtained by shrinking its time component
  (`tendsto_ofMinkowski_sub_ofTemporalComponent_mul_timeComponent_nhdsWithin_slitDomain`). So
  the null point lies on the frontier and is approached from inside the domain along
  `v - t v⁰ e₀`: a value there can only be defined as a limit from inside the domain, and the
  uniqueness theorem, which speaks about points of the domain, does not assign it a value.
* **The invariant length.** The principal square root `√(-z·z)` of the invariant (`invariantLength`)
  is holomorphic on `slitDomain d` (`analyticOnNhd_invariantLength`). It is `‖x‖` at the
  continuation of a Euclidean separation `x` (`invariantLength_continuation`), its real part at a
  real Minkowski separation `v` is `√(-v·v)`: the proper length if `v` is spacelike, and `0`
  otherwise (`re_invariantLength_ofMinkowski`; the invariant length itself is `√(-v·v)` when
  `v·v ≤ 0`, `invariantLength_ofMinkowski_of_minkowskiProduct_self_nonpos`), it squares to the
  invariant (`invariantLength_sq`), and its real part is continuous, positive exactly on the slit
  domain (`re_invariantLength_pos_iff`) and zero exactly on its frontier
  (`re_invariantLength_eq_zero_iff`).
* **Uniqueness on the slit domain.** For `d ≥ 1`, two functions holomorphic on `slitDomain d`
  that agree at the continuation of every nonzero Euclidean separation agree on all of it
  (`eqOn_slitDomain_of_eq_continuation`). They also agree at the origin if both have a finite
  continuous limit there from the slit domain (`eqOn_insert_zero_slitDomain_of_eq_continuation`).

## The argument for connectedness

Every point of `ComplexSeparation d` is `continuation a + i continuation b` for real Euclidean
separations `a` and `b` (`exists_continuation_add_I_smul_continuation`), and then
`-z² = ‖a‖² - ‖b‖² + 2i⟪a, b⟫` (`neg_complexMinkowskiProduct_continuation_add_I_smul_self_re`,
`neg_complexMinkowskiProduct_continuation_add_I_smul_self_im`). Along the segment
`s ↦ continuation a + i continuation (s b)`, `s ∈ [0, 1]`, the invariant is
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

/-- The slit domain is open. -/
theorem isOpen_slitDomain : IsOpen (slitDomain d) :=
  isOpen_slitPlane.preimage continuous_complexMinkowskiProduct_self.neg

/-- The slit domain is dense in `ComplexSeparation d`. -/
theorem dense_slitDomain : Dense (slitDomain d) := by
  -- The invariant `-z·z` is a nonconstant analytic function, hence an open map, and the slit
  -- plane contains the dense set of non-real numbers.
  have hopen : IsOpenMap fun z : ComplexSeparation d => -complexMinkowskiProduct z z := by
    refine analyticOnNhd_complexMinkowskiProduct_self.neg.is_constant_or_isOpenMap.resolve_left ?_
    -- `-z·z` is `0` at the origin and `‖e₀‖² = 1` at the continuation of a unit vector `e₀`.
    rintro ⟨w, hw⟩
    have h := (hw (continuation (EuclideanSpace.single (Sum.inl 0) 1))).trans (hw 0).symm
    simp at h
  exact (((dense_compl_singleton (0 : ℝ)).preimage isOpenMap_im).mono
    fun _ hw => mem_slitPlane_iff.2 (Or.inr hw)).preimage hopen

/-- The frontier of the slit domain is its complement: the separations `z` whose invariant `-z·z`
lies on the half-line `(-∞, 0]`. -/
theorem frontier_slitDomain : frontier (slitDomain d) = (slitDomain d)ᶜ := by
  rw [isOpen_slitDomain.frontier_eq, dense_slitDomain.closure_eq, ← compl_eq_univ_sdiff]

/-- A function of the invariant `-z·z` that is holomorphic on the slit plane is holomorphic on the
slit domain. -/
theorem analyticOnNhd_slitDomain_of_differentiableOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] {g : ℂ → F} (hg : DifferentiableOn ℂ g slitPlane) :
    AnalyticOnNhd ℂ (fun z => g (-complexMinkowskiProduct z z)) (slitDomain d) :=
  (hg.analyticOnNhd isOpen_slitPlane).comp
    (analyticOnNhd_complexMinkowskiProduct_self.neg.mono (subset_univ _))
    fun _ => mem_slitDomain_iff.1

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
theorem tendsto_ofMinkowski_sub_ofTemporalComponent_mul_timeComponent_nhdsWithin_slitDomain
    {v : Vector d} (hv : causalCharacter v = .lightLike) (hne : v ≠ 0) :
    Tendsto (fun t : ℝ => ofMinkowski (v - ofTemporalComponent (t * v.timeComponent)))
      (𝓝[>] 0) (𝓝[slitDomain d] (ofMinkowski v)) := by
  have hc : Continuous fun t : ℝ => ofMinkowski (v - ofTemporalComponent (t * v.timeComponent)) :=
    continuous_ofMinkowski.comp (by fun_prop)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 by norm_num)] with t ht
    exact ofMinkowski_mem_slitDomain_iff.2
      (causalCharacter_sub_ofTemporalComponent_mul_timeComponent_eq_spaceLike_of_lightLike hv hne
        ht.1 ht.2)

/-- **Null separations are boundary points of the slit domain.** A real Minkowski separation lies
on the frontier of the slit domain exactly when it is not spacelike; in particular every
light-like separation does. -/
theorem ofMinkowski_mem_frontier_slitDomain_iff {v : Vector d} :
    ofMinkowski v ∈ frontier (slitDomain d) ↔ causalCharacter v ≠ .spaceLike := by
  rw [frontier_slitDomain, mem_compl_iff, ofMinkowski_mem_slitDomain_iff]

/-! ### The invariant length -/

/-- The *invariant length* `√(-z·z)` of a complexified separation: the principal square root of
its invariant `-z·z`. It is the Euclidean length at the continuation of a Euclidean separation and
the proper length `√(-v·v)` at a spacelike Minkowski separation `v`; it is holomorphic on the slit
domain, where its real part is positive. -/
noncomputable def invariantLength (z : ComplexSeparation d) : ℂ :=
  Complex.sqrt (-complexMinkowskiProduct z z)

/-- The invariant length as the principal square root of the invariant. -/
theorem invariantLength_def (z : ComplexSeparation d) :
    invariantLength z = Complex.sqrt (-complexMinkowskiProduct z z) :=
  (rfl)

/-- The invariant length squares to the invariant `-z·z`. -/
@[simp]
theorem invariantLength_sq (z : ComplexSeparation d) :
    invariantLength z ^ 2 = -complexMinkowskiProduct z z := by
  rw [invariantLength_def]
  exact Complex.sq_sqrt _

/-- The real part of the invariant length: for `s = -z·z`, `Re √s = √((‖s‖ + Re s) / 2)`. -/
theorem re_invariantLength (z : ComplexSeparation d) :
    (invariantLength z).re =
      √((‖-complexMinkowskiProduct z z‖ + (-complexMinkowskiProduct z z).re) / 2) := by
  rw [invariantLength_def, Complex.sqrt, cpow_inv_two_re]

/-- The real part of the invariant length is nonnegative. -/
@[simp]
theorem re_invariantLength_nonneg (z : ComplexSeparation d) : 0 ≤ (invariantLength z).re := by
  rw [invariantLength_def]
  exact Complex.sqrt_re_nonneg _

/-- The real part of the invariant length is continuous on all of `ComplexSeparation d`, across
the cut of the square root as well. -/
theorem continuous_re_invariantLength :
    Continuous fun z : ComplexSeparation d => (invariantLength z).re := by
  simp_rw [re_invariantLength]
  have := continuous_complexMinkowskiProduct_self (d := d)
  fun_prop

/-- The real part of the invariant length is positive exactly on the slit domain. -/
@[simp]
theorem re_invariantLength_pos_iff {z : ComplexSeparation d} :
    0 < (invariantLength z).re ↔ z ∈ slitDomain d := by
  rw [invariantLength_def, mem_slitDomain_iff]
  exact Complex.sqrt_re_pos_iff _

/-- The real part of the invariant length vanishes exactly on the frontier of the slit domain. -/
@[simp]
theorem re_invariantLength_eq_zero_iff {z : ComplexSeparation d} :
    (invariantLength z).re = 0 ↔ z ∈ frontier (slitDomain d) := by
  rw [frontier_slitDomain, mem_compl_iff, ← re_invariantLength_pos_iff, not_lt]
  exact (re_invariantLength_nonneg z).ge_iff_eq'.symm

/-- Near a frontier point of the slit domain, the real part of the invariant length tends to
`0`. -/
theorem tendsto_re_invariantLength_of_mem_frontier {z₀ : ComplexSeparation d}
    (hz₀ : z₀ ∈ frontier (slitDomain d)) :
    Tendsto (fun z => (invariantLength z).re) (𝓝 z₀) (𝓝 0) := by
  have h := continuous_re_invariantLength.tendsto z₀
  rwa [re_invariantLength_eq_zero_iff.2 hz₀] at h

/-- The invariant length of a continued Euclidean separation is its Euclidean length. -/
@[simp]
theorem invariantLength_continuation (x : EuclideanSeparation d) :
    invariantLength (continuation x) = ‖x‖ := by
  simp [invariantLength_def, Complex.sqrt_of_nonneg, -ofReal_pow]

/-- At a real Minkowski separation `v`, the real part of the invariant length is `√(-v·v)`: the
proper length if `v` is spacelike, and `0` otherwise. -/
@[simp]
theorem re_invariantLength_ofMinkowski (v : Vector d) :
    (invariantLength (ofMinkowski v)).re = √(-⟪v, v⟫ₘ) := by
  rw [invariantLength_def, complexMinkowskiProduct_ofMinkowski, ← ofReal_neg,
    Complex.re_sqrt_ofReal]

/-- At a real Minkowski separation `v` with `v·v ≤ 0` (spacelike or light-like), the invariant
length is the real number `√(-v·v)`: the proper length of `v`, and `0` if `v` is light-like. -/
@[simp]
theorem invariantLength_ofMinkowski_of_minkowskiProduct_self_nonpos {v : Vector d}
    (hv : ⟪v, v⟫ₘ ≤ 0) : invariantLength (ofMinkowski v) = √(-⟪v, v⟫ₘ) := by
  rw [invariantLength_def, complexMinkowskiProduct_ofMinkowski, ← ofReal_neg,
    Complex.sqrt_of_nonneg (zero_le_real.2 (neg_nonneg.2 hv)), ofReal_re]

/-- The invariant length is holomorphic on the slit domain. -/
theorem analyticOnNhd_invariantLength :
    AnalyticOnNhd ℂ (invariantLength (d := d)) (slitDomain d) := by
  rw [funext invariantLength_def]
  exact analyticOnNhd_slitDomain_of_differentiableOn Complex.differentiableOn_sqrt

/-! ### Connectedness -/

/-- Scaling `b` by `s ∈ [0, 1]` in `continuation a + i continuation b` never leaves the slit
domain: the invariant `‖a‖² - s²‖b‖² + 2is⟪a, b⟫` stays in the slit plane. -/
private theorem continuation_add_I_smul_continuation_smul_mem_slitDomain
    {a b : EuclideanSeparation d} (h : continuation a + I • continuation b ∈ slitDomain d) {s : ℝ}
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    continuation a + I • continuation (s • b) ∈ slitDomain d := by
  rw [mem_slitDomain_iff, mem_slitPlane_iff,
    neg_complexMinkowskiProduct_continuation_add_I_smul_self_re,
    neg_complexMinkowskiProduct_continuation_add_I_smul_self_im] at h ⊢
  rw [norm_smul, Real.norm_of_nonneg hs₀, inner_smul_right]
  by_cases hab : inner ℝ a b = 0
  · have h' := h.resolve_right (by simp [hab])
    exact Or.inl (by nlinarith [mul_le_mul hs₁ hs₁ hs₀ zero_le_one, sq_nonneg ‖b‖])
  · rcases hs₀.eq_or_lt with rfl | hs
    · have ha : a ≠ 0 := by rintro rfl; simp at hab
      exact Or.inl (by simpa using pow_pos (norm_pos_iff.2 ha) 2)
    · exact Or.inr (mul_ne_zero two_ne_zero (mul_ne_zero hs.ne' hab))

/-- The slit domain is path-connected once there is at least one spatial dimension. -/
theorem isPathConnected_slitDomain [NeZero d] : IsPathConnected (slitDomain d) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSeparation d) := by
    have := NeZero.pos d
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    norm_cast
    omega
  have hE := (isPathConnected_compl_singleton_of_one_lt_rank hrank 0).image continuous_continuation
  have hED : continuation '' {0}ᶜ ⊆ slitDomain d := by
    rintro _ ⟨x, hx, rfl⟩
    exact continuation_mem_slitDomain_iff.2 hx
  obtain ⟨x₀, hx₀, hjoin⟩ := hE
  refine ⟨x₀, hED hx₀, fun {z} hz => ?_⟩
  obtain ⟨a, b, rfl⟩ := exists_continuation_add_I_smul_continuation z
  have ha : continuation a ∈ slitDomain d := by
    simpa using continuation_add_I_smul_continuation_smul_mem_slitDomain hz le_rfl zero_le_one
  refine ((hjoin ⟨a, continuation_mem_slitDomain_iff.1 ha, rfl⟩).mono hED).trans
    (JoinedIn.ofLine (f := fun s : ℝ => continuation a + I • continuation (s • b))
      (by fun_prop) (by simp) (by simp) ?_)
  rintro _ ⟨s, hs, rfl⟩
  exact continuation_add_I_smul_continuation_smul_mem_slitDomain hz hs.1 hs.2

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
    ⟨_, continuation_mem_slitDomain_iff.2 hx, continuation_mem_euclideanSection _⟩ ?_
  rintro _ ⟨hz, hzE⟩
  rw [SetLike.mem_coe, euclideanSection_def] at hzE
  obtain ⟨x, rfl⟩ := hzE
  exact hfg x (continuation_mem_slitDomain_iff.1 hz)

/-- Exact Euclidean values at nonzero separations determine the continued matrix element on
the slit domain together with the origin, provided both continuations have a finite continuous
limit at the origin from the slit domain. In particular this determines the value for every
local or spacelike real separation. -/
theorem eqOn_insert_zero_slitDomain_of_eq_continuation [NeZero d]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {f g : ComplexSeparation d → F}
    (hf : AnalyticOnNhd ℂ f (slitDomain d)) (hg : AnalyticOnNhd ℂ g (slitDomain d))
    (hf0 : ContinuousWithinAt f (slitDomain d) 0) (hg0 : ContinuousWithinAt g (slitDomain d) 0)
    (hfg : ∀ x : EuclideanSeparation d, x ≠ 0 → f (continuation x) = g (continuation x)) :
    EqOn f g (insert 0 (slitDomain d)) := by
  refine (eqOn_slitDomain_of_eq_continuation hf hg hfg).of_subset_closure
    ?_ ?_ (subset_insert _ _) ?_
  · simp only [ContinuousOn, continuousWithinAt_insert, forall_mem_insert]
    exact ⟨hf0, hf.continuousOn⟩
  · simp only [ContinuousOn, continuousWithinAt_insert, forall_mem_insert]
    exact ⟨hg0, hg.continuousOn⟩
  · rw [dense_slitDomain.closure_eq]
    exact subset_univ _

end Continuation
end Lattice
end QFT
end EpsilonEridani
