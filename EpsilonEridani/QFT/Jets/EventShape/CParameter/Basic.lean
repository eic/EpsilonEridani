/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Algebra.Order.BigOperators.Group.Multiset
public import EpsilonEridani.QFT.Jets.Frame.Transport
public import EpsilonEridani.QFT.Jets.Observable.PairSum

/-!
# The `C` parameter

The `C` parameter of a final state `s` relative to a frame is

  `C = (3 / 2) ∑_{a, b ∈ s} |a| |b| (1 - cos² θ_ab) / (∑_{a ∈ s} |a|)²`,

with `|a|` the spatial norm `Frame.spatialNorm` and `cos θ_ab` the formula `Frame.cosAngle a b`, the
sum running over the ordered pairs of particles, diagonal pairs included. For a form symmetric and
nonpositive on spatial momenta, `cos θ_ab` is the cosine of the opening angle `Frame.angle a b`
(`Frame.cos_angle`), and `1 - cos² θ_ab` is `sin² θ_ab`. Without these hypotheses `cos² θ_ab` may
exceed `1`, and the factor `1 - cos² θ_ab` may be negative.

With three spatial coordinates, that is, components `a_i` satisfying `Frame.IsSpatialCoordinates`,
this is the usual definition through the linearised momentum tensor
`Θ_ij = ∑_a a_i a_j / |a| / ∑_a |a|`, `C = 3 (λ₁ λ₂ + λ₂ λ₃ + λ₃ λ₁)` with `λ_i` the eigenvalues of
`Θ`: here `λ₁ λ₂ + λ₂ λ₃ + λ₃ λ₁ = ((tr Θ)² - tr Θ²) / 2`, which is `(1 - tr Θ²) / 2` when the total
spatial norm `∑_a |a|` is nonzero, since then `tr Θ = 1`, and
`tr Θ² = ∑_{a, b} (a · b)² / (|a| |b|) / (∑_a |a|)²`. The pair form needs no basis and no
eigenvalues, so it is the definition over the abstract momentum space used here.

For a form symmetric and nonpositive on the span of the spatial parts of the final state, the `C`
parameter vanishes exactly when every two momenta of nonzero spatial norm have `|cos θ_ab| = 1`.
For a form negative definite there, as a Minkowski form is, these are the two-jet configurations, in
which the spatial parts lie along one axis
(`Frame.cParameter_eq_zero_iff_finrank_span_spatialPart_le_one` in
`EpsilonEridani.QFT.Jets.EventShape.CParameter.Tensor`).

The `C` parameter is collinear safe, and, for a form symmetric and nonpositive on spatial momenta
whose spatial norm is continuous at zero, infrared safe. On a finite-dimensional momentum space with
its canonical topology the spatial norm is continuous (`Frame.continuous_spatialNorm`). The pair
weight `|a| |b| (1 - cos² θ_ab)` is positively homogeneous of degree one in each momentum, which
makes the numerator a collinear safe pair sum (`isCollinearSafe_multisetSum_map_multisetSum_map`).
Under the hypotheses for infrared safety it is squeezed between `0` and `|a| |b|`, so it vanishes as
either momentum goes soft, which makes the numerator infrared safe
(`isInfraredSafe_multisetSum_map_multisetSum_map`). On a final state of zero total spatial norm,
where the quotient is `0 / 0 = 0`, an added momentum is the only one with a direction, so the `C`
parameter stays `0`.

Each factor `1 - cos² θ_ab` is at most `1`, which bounds `C` by `3 / 2` in any number of spatial
dimensions. The tensor `Θ` is in `EpsilonEridani.QFT.Jets.EventShape.MomentumTensor`; the eigenvalue
formula, and the sharp bound `C ≤ 1` in three spatial dimensions for a form symmetric and
nonpositive on spatial momenta, are in `EpsilonEridani.QFT.Jets.EventShape.CParameter.Tensor`.

## Main definitions

* `Frame.cParameterWeight`: the weight `|a| |b| (1 - cos² θ_ab)` of a pair of momenta.
* `Frame.cParameter`: the `C` parameter of a final state relative to a frame.

## Main statements

* `Frame.cParameter_nonneg`, `Frame.cParameter_le_three_halves`: `0 ≤ C ≤ 3 / 2`, the lower bound
  for a form symmetric and nonpositive on the span of the spatial parts of the final state.
* `Frame.cParameter_eq_zero_iff`: for a form symmetric and nonpositive on that span, `C = 0` exactly
  when every two momenta of nonzero spatial norm have `|cos θ_ab| = 1`.
* `Frame.cParameter_pair`: for a form symmetric on spatial momenta, the `C` parameter of a
  two-particle final state is `3 |a| |b| (1 - cos² θ_ab) / (|a| + |b|)²`.
* `Frame.cParameter_map_smul`: the `C` parameter is unchanged when every momentum is rescaled by
  the same nonzero factor.
* `Frame.isCollinearSafe_cParameter`, `Frame.isIRCSafe_cParameter`: the `C` parameter is collinear
  safe, and infrared and collinear safe for a form symmetric and nonpositive on spatial momenta
  whose spatial norm is continuous at zero.
* `Frame.cParameter_eq_of_n_eq_smul`: the `C` parameter is unchanged when the frame vector is
  rescaled. That any two Breit frames of a configuration give the same `C`, for a symmetric form and
  a momentum transfer of nonzero self-pairing, is in
  `EpsilonEridani.QFT.Jets.EventShape.CParameter.Breit`.
* `Frame.cParameter_restrict`: the `C` parameter of a final state in a subspace containing the frame
  vector is the same relative to the frame and to its restriction.

## References

* G. Parisi, *Super inclusive cross sections*, Phys. Lett. B 74 (1978) 65.
* J. F. Donoghue, F. E. Low and S.-Y. Pi, *Tensor analysis of hadronic jets in quantum
  chromodynamics*, Phys. Rev. D 20 (1979) 2759.
* R. K. Ellis, W. J. Stirling and B. R. Webber, *QCD and Collider Physics*, Cambridge University
  Press (1996), §3.3.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Jets

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open Filter Topology

variable {V : Type} [AddCommGroup V] [Module ℝ V]

namespace Frame

variable {g : Bilin V} (F : Frame g)

/-- The weight `|a| |b| (1 - cos² θ_ab)` of a pair of momenta in the `C` parameter, with `|a|` the
spatial norm and `cos θ_ab` the formula `Frame.cosAngle a b`. For a form symmetric and nonpositive
on spatial momenta, `1 - cos² θ_ab` is the squared sine of the opening angle. -/
def cParameterWeight (a b : V) : ℝ :=
  F.spatialNorm a * F.spatialNorm b * (1 - F.cosAngle a b ^ 2)

theorem cParameterWeight_def (a b : V) :
    F.cParameterWeight a b = F.spatialNorm a * F.spatialNorm b * (1 - F.cosAngle a b ^ 2) :=
  (rfl)

/-- The **`C` parameter** of a final state relative to a frame,
`C = (3 / 2) ∑_{a, b ∈ s} |a| |b| (1 - cos² θ_ab) / (∑_{a ∈ s} |a|)²`, with `|a|` the spatial
norm, `cos θ_ab` the formula `Frame.cosAngle a b` and the sum over the ordered pairs of particles.
It is `0` on a final state of zero total spatial norm. -/
def cParameter (s : Multiset V) : ℝ :=
  3 / 2 * (s.map fun a => (s.map (F.cParameterWeight a)).sum).sum / (s.map F.spatialNorm).sum ^ 2

theorem cParameter_def (s : Multiset V) :
    F.cParameter s =
      3 / 2 * (s.map fun a => (s.map (F.cParameterWeight a)).sum).sum /
        (s.map F.spatialNorm).sum ^ 2 :=
  (rfl)

/-! ### The pair weight -/

/-- A momentum has no transverse extent relative to itself. -/
@[simp]
theorem cParameterWeight_self (a : V) : F.cParameterWeight a a = 0 := by
  by_cases ha : F.spatialNorm a = 0
  · simp [cParameterWeight_def, ha]
  · simp [cParameterWeight_def, F.cosAngle_self ha]

@[simp]
theorem cParameterWeight_zero_left (b : V) : F.cParameterWeight 0 b = 0 := by
  simp [cParameterWeight_def]

@[simp]
theorem cParameterWeight_zero_right (a : V) : F.cParameterWeight a 0 = 0 := by
  simp [cParameterWeight_def]

theorem cParameterWeight_comm (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (a b : V) : F.cParameterWeight a b = F.cParameterWeight b a := by
  rw [cParameterWeight_def, cParameterWeight_def, F.cosAngle_comm hg, mul_comm (F.spatialNorm a)]

/-- Reversing the first momentum does not change the pair weight. -/
@[simp]
theorem cParameterWeight_neg_left (a b : V) :
    F.cParameterWeight (-a) b = F.cParameterWeight a b := by
  simp only [cParameterWeight_def, spatialNorm_neg, cosAngle_neg_left, neg_sq]

/-- Reversing the second momentum does not change the pair weight. -/
@[simp]
theorem cParameterWeight_neg_right (a b : V) :
    F.cParameterWeight a (-b) = F.cParameterWeight a b := by
  simp only [cParameterWeight_def, spatialNorm_neg, cosAngle_neg_right, neg_sq]

/-- The pair weight only sees the spatial part of its first momentum. -/
@[simp]
theorem cParameterWeight_spatialPart_left (a b : V) :
    F.cParameterWeight (F.spatialPart a) b = F.cParameterWeight a b := by
  simp only [cParameterWeight_def, spatialNorm_spatialPart, cosAngle_spatialPart_left]

/-- The pair weight only sees the spatial part of its second momentum. -/
@[simp]
theorem cParameterWeight_spatialPart_right (a b : V) :
    F.cParameterWeight a (F.spatialPart b) = F.cParameterWeight a b := by
  simp only [cParameterWeight_def, spatialNorm_spatialPart, cosAngle_spatialPart_right]

/-- The pair weight is homogeneous of degree one in the size of its first momentum,
`w (c a) b = |c| w a b`. -/
@[simp]
theorem cParameterWeight_smul_left (c : ℝ) (a b : V) :
    F.cParameterWeight (c • a) b = |c| * F.cParameterWeight a b := by
  have hpos {c : ℝ} (hc : 0 < c) : F.cParameterWeight (c • a) b = c * F.cParameterWeight a b := by
    rw [cParameterWeight_def, cParameterWeight_def, spatialNorm_smul, abs_of_pos hc,
      F.cosAngle_smul_left_of_pos hc]
    ring
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [← neg_neg c, neg_smul, cParameterWeight_neg_left, hpos (neg_pos.2 hc), abs_neg,
      abs_of_pos (neg_pos.2 hc)]
  · simp
  · rw [hpos hc, abs_of_pos hc]

/-- The pair weight is homogeneous of degree one in the size of its second momentum,
`w a (c b) = |c| w a b`. -/
@[simp]
theorem cParameterWeight_smul_right (c : ℝ) (a b : V) :
    F.cParameterWeight a (c • b) = |c| * F.cParameterWeight a b := by
  have hpos {c : ℝ} (hc : 0 < c) : F.cParameterWeight a (c • b) = c * F.cParameterWeight a b := by
    rw [cParameterWeight_def, cParameterWeight_def, spatialNorm_smul, abs_of_pos hc,
      F.cosAngle_smul_right_of_pos hc]
    ring
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · rw [← neg_neg c, neg_smul, cParameterWeight_neg_right, hpos (neg_pos.2 hc), abs_neg,
      abs_of_pos (neg_pos.2 hc)]
  · simp
  · rw [hpos hc, abs_of_pos hc]

/-- The pair weight vanishes exactly when one of the momenta has zero spatial norm or the two have
`|cos θ_ab| = 1`. For a form negative definite on spatial momenta, the latter means that they
are parallel or antiparallel. -/
theorem cParameterWeight_eq_zero_iff (a b : V) :
    F.cParameterWeight a b = 0 ↔
      (F.spatialNorm a ≠ 0 → F.spatialNorm b ≠ 0 → |F.cosAngle a b| = 1) := by
  have hc : 1 - F.cosAngle a b ^ 2 = 0 ↔ |F.cosAngle a b| = 1 := by
    rw [sub_eq_zero, eq_comm, ← sq_abs, pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero]
  rw [cParameterWeight_def, mul_eq_zero, mul_eq_zero, hc]
  tauto

/-- The pair weight is at most the product `|a| |b|` of the spatial norms. -/
theorem cParameterWeight_le (a b : V) :
    F.cParameterWeight a b ≤ F.spatialNorm a * F.spatialNorm b :=
  mul_le_of_le_one_right (mul_nonneg (F.spatialNorm_nonneg a) (F.spatialNorm_nonneg b))
    (sub_le_self _ (sq_nonneg _))

variable {F}

/-- The pair weight is nonnegative for two momenta whose spatial parts lie in a subspace `S` on
which the form is symmetric and nonpositive. For a Minkowski form, `S` can be the space of all
spatial momenta. -/
theorem cParameterWeight_nonneg {S : Submodule ℝ V} (hg : (g.restrict S).IsSymm)
    (hs : ∀ v ∈ S, g v v ≤ 0) {a b : V} (ha : F.spatialPart a ∈ S) (hb : F.spatialPart b ∈ S) :
    0 ≤ F.cParameterWeight a b := by
  have h := (-g.restrict S).apply_sq_le_of_symm (fun v => by simpa using hs v v.property)
    (LinearMap.BilinForm.isSymm_iff.1 hg.neg) ⟨_, ha⟩ ⟨_, hb⟩
  simp only [LinearMap.neg_apply, LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply,
    ← F.spatialNorm_sq (hs _ ha), ← F.spatialNorm_sq (hs _ hb), ← mul_pow] at h
  refine mul_nonneg (mul_nonneg (F.spatialNorm_nonneg a) (F.spatialNorm_nonneg b))
    (sub_nonneg.2 ?_)
  rw [cosAngle_def, div_pow]
  exact div_le_one_of_le₀ h (sq_nonneg _)

variable (F)

/-! ### Values and bounds -/

@[simp]
theorem cParameter_zero : F.cParameter 0 = 0 := by
  simp [cParameter_def]

/-- A one-particle final state has `C = 0`. -/
@[simp]
theorem cParameter_singleton (p : V) : F.cParameter {p} = 0 := by
  simp [cParameter_def]

/-- For a form symmetric on spatial momenta, the `C` parameter of a two-particle final state is
`C = 3 |a| |b| (1 - cos² θ_ab) / (|a| + |b|)²`. -/
theorem cParameter_pair (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm) (a b : V) :
    F.cParameter {a, b} =
      3 * F.cParameterWeight a b / (F.spatialNorm a + F.spatialNorm b) ^ 2 := by
  rw [cParameter_def]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, cParameterWeight_self,
    F.cParameterWeight_comm hg b a]
  ring

/-- A final state of zero total spatial norm has `C = 0`, by the convention `0 / 0 = 0`. -/
theorem cParameter_eq_zero_of_sum_map_spatialNorm_eq_zero {s : Multiset V}
    (h : (s.map F.spatialNorm).sum = 0) : F.cParameter s = 0 := by
  rw [cParameter_def, h, zero_pow two_ne_zero, div_zero]

/-- Adding a momentum to a final state of zero total spatial norm gives `C = 0`: the added
momentum is the only one with a direction. -/
theorem cParameter_cons_eq_zero_of_sum_map_spatialNorm_eq_zero {s : Multiset V}
    (h : (s.map F.spatialNorm).sum = 0) (p : V) : F.cParameter (p ::ₘ s) = 0 := by
  rw [cParameter_def, Multiset.sum_map_sum_map_eq_zero, mul_zero, zero_div]
  intro a ha b hb
  rcases Multiset.mem_cons.1 ha with rfl | ha
  · rcases Multiset.mem_cons.1 hb with rfl | hb
    · exact F.cParameterWeight_self _
    · simp [cParameterWeight_def, F.spatialNorm_eq_zero_of_mem_of_sum_map_spatialNorm_eq_zero h hb]
  · simp [cParameterWeight_def, F.spatialNorm_eq_zero_of_mem_of_sum_map_spatialNorm_eq_zero h ha]

/-- The `C` parameter is unchanged when every momentum is rescaled by the same nonzero factor: the
numerator and the squared scalar momentum sum both scale by `c²`. -/
@[simp]
theorem cParameter_map_smul {c : ℝ} (hc : c ≠ 0) (s : Multiset V) :
    F.cParameter (s.map (c • ·)) = F.cParameter s := by
  simp only [cParameter_def, Multiset.map_map, Function.comp_def, cParameterWeight_smul_left,
    cParameterWeight_smul_right, spatialNorm_smul, Multiset.sum_map_mul_left, mul_pow]
  conv_rhs => rw [← mul_div_mul_left _ _ (pow_ne_zero 2 (abs_ne_zero.2 hc))]
  ring

variable {F}

/-- For a form symmetric and nonpositive on the span of the spatial parts of the final state, as a
Minkowski form is, `0 ≤ C`. -/
theorem cParameter_nonneg {s : Multiset V}
    (hg : (g.restrict (Submodule.span ℝ (F.spatialPart '' {p | p ∈ s}))).IsSymm)
    (hs : ∀ v ∈ Submodule.span ℝ (F.spatialPart '' {p | p ∈ s}), g v v ≤ 0) :
    0 ≤ F.cParameter s := by
  rw [cParameter_def]
  refine div_nonneg (mul_nonneg (by norm_num) (Multiset.sum_nonneg ?_)) (sq_nonneg _)
  exact Multiset.forall_mem_map_iff.2 fun a ha => Multiset.sum_nonneg
    (Multiset.forall_mem_map_iff.2 fun b hb => cParameterWeight_nonneg hg hs
      (Submodule.subset_span (Set.mem_image_of_mem _ ha))
      (Submodule.subset_span (Set.mem_image_of_mem _ hb)))

/-- The `C` parameter is at most `3 / 2`, since each `1 - cos² θ_ab` is at most `1` and
`∑_{a, b} |a| |b| = (∑_a |a|)²`. This bound holds in any number of spatial dimensions. -/
theorem cParameter_le_three_halves (s : Multiset V) : F.cParameter s ≤ 3 / 2 := by
  have hN : (s.map fun a => (s.map (F.cParameterWeight a)).sum).sum ≤
      (s.map F.spatialNorm).sum ^ 2 := by
    rw [sq, ← Multiset.sum_map_mul_right]
    refine Multiset.sum_map_le_sum_map _ _ fun a _ => ?_
    rw [← Multiset.sum_map_mul_left]
    exact Multiset.sum_map_le_sum_map _ _ fun b _ => F.cParameterWeight_le a b
  rw [cParameter_def]
  rcases (sq_nonneg (s.map F.spatialNorm).sum).eq_or_lt with h | h
  · rw [← h, div_zero]
    norm_num
  · rw [div_le_iff₀ h]
    linarith

/-- The **two-jet endpoint** of the `C` parameter: for a form symmetric and nonpositive on the
span of the spatial parts of the final state, `C = 0` exactly when every two momenta of nonzero
spatial norm have `|cos θ_ab| = 1`. For a form negative definite there, these are the configurations
in which every such pair is parallel or antiparallel. -/
theorem cParameter_eq_zero_iff {s : Multiset V}
    (hg : (g.restrict (Submodule.span ℝ (F.spatialPart '' {p | p ∈ s}))).IsSymm)
    (hs : ∀ v ∈ Submodule.span ℝ (F.spatialPart '' {p | p ∈ s}), g v v ≤ 0) :
    F.cParameter s = 0 ↔ ∀ a ∈ s, ∀ b ∈ s, F.spatialNorm a ≠ 0 → F.spatialNorm b ≠ 0 →
      |F.cosAngle a b| = 1 := by
  rw [cParameter_def, div_eq_zero_iff, mul_eq_zero, or_iff_right (by norm_num : (3 / 2 : ℝ) ≠ 0),
    pow_eq_zero_iff two_ne_zero]
  constructor
  · rintro (hN | hD) a ha b hb hna hnb
    · exact (F.cParameterWeight_eq_zero_iff a b).1
        ((Multiset.sum_map_sum_map_eq_zero_iff_of_nonneg
          fun c hc d hd => cParameterWeight_nonneg hg hs
            (Submodule.subset_span (Set.mem_image_of_mem _ hc))
            (Submodule.subset_span (Set.mem_image_of_mem _ hd))).1 hN a ha b hb) hna hnb
    · exact (hna (F.spatialNorm_eq_zero_of_mem_of_sum_map_spatialNorm_eq_zero hD ha)).elim
  · exact fun h => Or.inl (Multiset.sum_map_sum_map_eq_zero fun a ha b hb =>
      (F.cParameterWeight_eq_zero_iff a b).2 (h a ha b hb))

/-! ### Safety -/

variable (F)

/-- The `C` parameter is collinear safe: its numerator and the scalar momentum sum in its
denominator are sums of positively homogeneous functions of the momenta. -/
theorem isCollinearSafe_cParameter : IsCollinearSafe F.cParameter := by
  have h := (isCollinearSafe_multisetSum_map_multisetSum_map (w := F.cParameterWeight)
    (fun c hc a b => by rw [cParameterWeight_smul_left, abs_of_nonneg hc, smul_eq_mul])
    (fun c hc a b => by rw [cParameterWeight_smul_right, abs_of_nonneg hc, smul_eq_mul])).map₂
    (fun x y => 3 / 2 * x / y ^ 2)
    (isCollinearSafe_multisetSum.comp_multisetMap_of_smul (f := F.spatialNorm) fun c hc a => by
      rw [spatialNorm_smul, abs_of_nonneg hc, smul_eq_mul])
  simpa only [isCollinearSafe_def, cParameter_def] using h

variable {F}

/-- The `C` parameter is infrared safe, for a form symmetric and nonpositive on spatial momenta
whose spatial norm is continuous at zero. On a finite-dimensional momentum space with its canonical
topology, `F.continuous_spatialNorm.continuousAt` supplies the continuity. -/
theorem isInfraredSafe_cParameter [TopologicalSpace V] (hc : ContinuousAt F.spatialNorm 0)
    (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) :
    IsInfraredSafe F.cParameter := by
  have hnorm : Tendsto F.spatialNorm (𝓝 0) (𝓝 0) := by
    simpa using hc.tendsto
  have hsoft (b : V) : Tendsto (fun p => F.spatialNorm p * F.spatialNorm b) (𝓝 0) (𝓝 0) := by
    simpa using hnorm.mul_const (F.spatialNorm b)
  have hw (a b : V) : 0 ≤ F.cParameterWeight a b :=
    cParameterWeight_nonneg hg (by rintro _ ⟨v, rfl⟩; exact hs v) (LinearMap.mem_range_self _ a)
      (LinearMap.mem_range_self _ b)
  have hN := isInfraredSafe_multisetSum_map_multisetSum_map (w := F.cParameterWeight)
    (by simp only [cParameterWeight_self]; exact tendsto_const_nhds)
    (fun b => squeeze_zero (fun p => hw p b)
      (fun p => F.cParameterWeight_le p b) (hsoft b))
    (fun a => squeeze_zero (fun p => hw a p)
      (fun p => (F.cParameterWeight_le a p).trans_eq (mul_comm _ _)) (hsoft a))
  rw [isInfraredSafe_def]
  intro s
  by_cases hD : (s.map F.spatialNorm).sum = 0
  · -- An added momentum is the only one with a direction, so `C` vanishes with and without it.
    simp only [F.cParameter_cons_eq_zero_of_sum_map_spatialNorm_eq_zero hD]
    rw [F.cParameter_eq_zero_of_sum_map_spatialNorm_eq_zero hD]
    exact tendsto_const_nhds
  · have hDt := isInfraredSafe_def.1 (isInfraredSafe_multisetSum.comp_multisetMap hnorm) s
    simp only [cParameter_def]
    exact ((isInfraredSafe_def.1 hN s).const_mul (3 / 2)).div (hDt.pow 2) (pow_ne_zero 2 hD)

/-- The `C` parameter is infrared and collinear safe, for a form symmetric and nonpositive on
spatial momenta whose spatial norm is continuous at zero, as it is on a finite-dimensional momentum
space with its canonical topology (`Frame.continuous_spatialNorm`). -/
theorem isIRCSafe_cParameter [TopologicalSpace V] (hc : ContinuousAt F.spatialNorm 0)
    (hg : (g.restrict (LinearMap.range F.spatialPart)).IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) :
    IsIRCSafe F.cParameter :=
  ⟨F.isCollinearSafe_cParameter, isInfraredSafe_cParameter hc hg hs⟩

variable (F)

/-- The `C` parameter is unchanged when the frame vector is rescaled. -/
theorem cParameter_eq_of_n_eq_smul (F' : Frame g) {c : ℝ} (h : F'.n = c • F.n) :
    F'.cParameter = F.cParameter := by
  ext s
  simp only [cParameter_def, cParameterWeight_def, F.spatialNorm_eq_of_n_eq_smul F' h,
    F.cosAngle_eq_of_n_eq_smul F' h]

/-- The `C` parameter of a final state in a subspace containing the frame vector, relative to the
restricted frame, is the one relative to the frame. -/
@[simp]
theorem cParameter_restrict (U : Submodule ℝ V) (hn : F.n ∈ U) (s : Multiset U) :
    (F.restrict U hn).cParameter s = F.cParameter (s.map (↑)) := by
  simp only [cParameter_def, cParameterWeight_def, spatialNorm_restrict, cosAngle_restrict,
    Multiset.map_map, Function.comp_def]

end Frame

end Jets
end QFT
end EpsilonEridani
