/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Jets.Frame.Basic
public import EpsilonEridani.QFT.Jets.Observable.PairSum

/-!
# The `C` parameter

The `C` parameter of a final state `s` relative to a frame is

  `C = (3 / 2) ∑_{a, b ∈ s} |a| |b| sin² θ_ab / (∑_{a ∈ s} |a|)²`,

with `|a|` the spatial norm `Frame.spatialNorm` and `θ_ab` the opening angle, the sum running over
the ordered pairs of particles, diagonal pairs included. Here `sin² θ_ab` is written
`1 - cos² θ_ab` with `cos θ_ab = Frame.cosAngle a b`, so that no angle needs to be taken.

In three spatial dimensions this is the usual definition through the linearised momentum tensor
`Θ_ij = ∑_a a_i a_j / |a| / ∑_a |a|`, `C = 3 (λ₁ λ₂ + λ₂ λ₃ + λ₃ λ₁)` with `λ_i` the eigenvalues of
`Θ`: since `tr Θ = 1`, `λ₁ λ₂ + λ₂ λ₃ + λ₃ λ₁ = (1 - tr Θ²) / 2`, and
`tr Θ² = ∑_{a, b} (a · b)² / (|a| |b|) / (∑_a |a|)²`. The pair form needs no basis and no
eigenvalues, so it is the definition over the abstract momentum space used here.

For a symmetric form nonpositive on spatial momenta, as a Minkowski form is, the `C` parameter
vanishes exactly on the two-jet configurations, those in which every pair of momenta of nonzero
spatial norm is parallel or antiparallel, and it is infrared and collinear safe. The pair weight
`|a| |b| sin² θ_ab` is positively homogeneous of degree one in each momentum, which makes the
numerator a collinear safe pair sum (`isCollinearSafe_sum_map_sum_map`), and it is squeezed
between `0` and `|a| |b|`, so it vanishes as either momentum goes soft, which makes the numerator
infrared safe (`isInfraredSafe_sum_map_sum_map`). On a final state of zero total spatial norm,
where the quotient is `0 / 0 = 0`, an added momentum is the only one with a direction, so the `C`
parameter stays `0`.

Each term `sin² θ_ab` is at most `1`, which bounds `C` by `3 / 2` in any number of spatial
dimensions. The sharper bound `C ≤ 1` needs three spatial dimensions and is not proved here.

## Main definitions

* `Frame.cParameterWeight`: the weight `|a| |b| sin² θ_ab` of a pair of momenta.
* `Frame.cParameter`: the `C` parameter of a final state relative to a frame.

## Main statements

* `Frame.cParameter_nonneg`, `Frame.cParameter_le_three_halves`: `0 ≤ C ≤ 3 / 2`, the lower bound
  for a symmetric form nonpositive on spatial momenta.
* `Frame.cParameter_eq_zero_iff`: `C = 0` exactly when every two momenta of nonzero spatial norm
  have `|cos θ_ab| = 1`, the two-jet endpoint.
* `Frame.cParameter_pair`: the `C` parameter of a two-particle final state,
  `3 |a| |b| sin² θ_ab / (|a| + |b|)²`.
* `Frame.isIRCSafe_cParameter`: the `C` parameter is infrared and collinear safe, for a symmetric
  form nonpositive on spatial momenta on a finite-dimensional momentum space.
* `Frame.cParameter_eq_of_n_eq_smul`: the `C` parameter is unchanged when the frame vector is
  rescaled.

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

/-- The weight `|a| |b| sin² θ_ab` of a pair of momenta in the `C` parameter, with `|a|` the
spatial norm and `sin² θ_ab` written `1 - cos² θ_ab`. -/
def cParameterWeight (a b : V) : ℝ :=
  F.spatialNorm a * F.spatialNorm b * (1 - F.cosAngle a b ^ 2)

theorem cParameterWeight_def (a b : V) :
    F.cParameterWeight a b = F.spatialNorm a * F.spatialNorm b * (1 - F.cosAngle a b ^ 2) :=
  (rfl)

/-- The **`C` parameter** of a final state relative to a frame,
`C = (3 / 2) ∑_{a, b ∈ s} |a| |b| sin² θ_ab / (∑_{a ∈ s} |a|)²`, with `|a|` the spatial norm and
the sum over the ordered pairs of particles. It is `0` on a final state of zero total spatial
norm. -/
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

theorem cParameterWeight_comm (hg : g.IsSymm) (a b : V) :
    F.cParameterWeight a b = F.cParameterWeight b a := by
  rw [cParameterWeight_def, cParameterWeight_def, F.cosAngle_comm hg, mul_comm (F.spatialNorm a)]

/-- The pair weight is positively homogeneous of degree one in its first momentum. -/
theorem cParameterWeight_smul_left {c : ℝ} (hc : 0 ≤ c) (a b : V) :
    F.cParameterWeight (c • a) b = c * F.cParameterWeight a b := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  · rw [cParameterWeight_def, cParameterWeight_def, spatialNorm_smul, abs_of_pos hc,
      F.cosAngle_smul_left_of_pos hc]
    ring

/-- The pair weight is positively homogeneous of degree one in its second momentum. -/
theorem cParameterWeight_smul_right {c : ℝ} (hc : 0 ≤ c) (a b : V) :
    F.cParameterWeight a (c • b) = c * F.cParameterWeight a b := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  · rw [cParameterWeight_def, cParameterWeight_def, spatialNorm_smul, abs_of_pos hc,
      F.cosAngle_smul_right_of_pos hc]
    ring

/-- The pair weight vanishes exactly when one of the momenta has zero spatial norm or the two are
parallel or antiparallel. -/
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

/-- For a symmetric form nonpositive on spatial momenta, as a Minkowski form is, the pair weight is
nonnegative. -/
theorem cParameterWeight_nonneg (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (a b : V) :
    0 ≤ F.cParameterWeight a b :=
  mul_nonneg (mul_nonneg (F.spatialNorm_nonneg a) (F.spatialNorm_nonneg b))
    (sub_nonneg.2 ((sq_le_one_iff_abs_le_one _).2 (F.abs_cosAngle_le_one hg hs a b)))

private theorem sum_map_cParameterWeight_nonneg (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (a : V) (s : Multiset V) :
    0 ≤ (s.map (F.cParameterWeight a)).sum :=
  Multiset.sum_nonneg (Multiset.forall_mem_map_iff.2 fun b _ => cParameterWeight_nonneg hg hs a b)

variable (F)

/-! ### Values and bounds -/

@[simp]
theorem cParameter_zero : F.cParameter 0 = 0 := by
  simp [cParameter_def]

/-- A one-particle final state has `C = 0`. -/
@[simp]
theorem cParameter_singleton (p : V) : F.cParameter {p} = 0 := by
  simp [cParameter_def]

/-- The `C` parameter of a two-particle final state, `C = 3 |a| |b| sin² θ_ab / (|a| + |b|)²`. -/
theorem cParameter_pair (hg : g.IsSymm) (a b : V) :
    F.cParameter {a, b} =
      3 * F.cParameterWeight a b / (F.spatialNorm a + F.spatialNorm b) ^ 2 := by
  rw [cParameter_def]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, cParameterWeight_self,
    F.cParameterWeight_comm hg b a]
  ring

variable {F}

/-- For a symmetric form nonpositive on spatial momenta, as a Minkowski form is, `0 ≤ C`. -/
theorem cParameter_nonneg (hg : g.IsSymm) (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0)
    (s : Multiset V) : 0 ≤ F.cParameter s := by
  rw [cParameter_def]
  refine div_nonneg (mul_nonneg (by norm_num) (Multiset.sum_nonneg ?_)) (sq_nonneg _)
  exact Multiset.forall_mem_map_iff.2 fun a _ => sum_map_cParameterWeight_nonneg hg hs a s

/-- The `C` parameter is at most `3 / 2`, since each `sin² θ_ab` is at most `1` and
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

/-- The **two-jet endpoint** of the `C` parameter: for a symmetric form nonpositive on spatial
momenta, `C = 0` exactly when every two momenta of nonzero spatial norm are parallel or
antiparallel, `|cos θ_ab| = 1`. -/
theorem cParameter_eq_zero_iff (hg : g.IsSymm)
    (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) {s : Multiset V} :
    F.cParameter s = 0 ↔ ∀ a ∈ s, ∀ b ∈ s, F.spatialNorm a ≠ 0 → F.spatialNorm b ≠ 0 →
      |F.cosAngle a b| = 1 := by
  rw [cParameter_def, div_eq_zero_iff, mul_eq_zero, or_iff_right (by norm_num : (3 / 2 : ℝ) ≠ 0),
    pow_eq_zero_iff two_ne_zero]
  constructor
  · rintro (hN | hD) a ha b hb hna hnb
    · have hrow := Multiset.all_zero_of_le_zero_le_of_sum_eq_zero
        (Multiset.forall_mem_map_iff.2 fun c _ => sum_map_cParameterWeight_nonneg hg hs c s) hN _
        (Multiset.mem_map_of_mem _ ha)
      exact (F.cParameterWeight_eq_zero_iff a b).1 (Multiset.all_zero_of_le_zero_le_of_sum_eq_zero
        (Multiset.forall_mem_map_iff.2 fun d _ => cParameterWeight_nonneg hg hs a d) hrow _
        (Multiset.mem_map_of_mem _ hb)) hna hnb
    · exact (hna (Multiset.all_zero_of_le_zero_le_of_sum_eq_zero
        (Multiset.forall_mem_map_iff.2 fun c _ => F.spatialNorm_nonneg c) hD _
        (Multiset.mem_map_of_mem _ ha))).elim
  · refine fun h => Or.inl (Multiset.sum_eq_zero (Multiset.forall_mem_map_iff.2 fun a ha => ?_))
    exact Multiset.sum_eq_zero (Multiset.forall_mem_map_iff.2 fun b hb =>
      (F.cParameterWeight_eq_zero_iff a b).2 (h a ha b hb))

/-! ### Safety -/

variable (F)

/-- The `C` parameter is collinear safe: its numerator and the scalar momentum sum in its
denominator are sums of positively homogeneous functions of the momenta. -/
theorem isCollinearSafe_cParameter : IsCollinearSafe F.cParameter := by
  have hN := isCollinearSafe_sum_map_sum_map (fun c hc a b => F.cParameterWeight_smul_left hc a b)
    (fun c hc a b => F.cParameterWeight_smul_right hc a b)
  rw [isCollinearSafe_def]
  intro s p z hz
  have hD : ((z • p ::ₘ (1 - z) • p ::ₘ s).map F.spatialNorm).sum =
      ((p ::ₘ s).map F.spatialNorm).sum := by
    simp only [Multiset.map_cons, Multiset.sum_cons, spatialNorm_smul, abs_of_nonneg hz.1,
      abs_of_nonneg (sub_nonneg.2 hz.2), ← add_assoc, ← add_mul, add_sub_cancel, one_mul]
  rw [cParameter_def, cParameter_def, hD, isCollinearSafe_def.1 hN s p z hz]

variable {F}

/-- The `C` parameter is infrared safe, for a symmetric form nonpositive on spatial momenta on a
finite-dimensional momentum space. -/
theorem isInfraredSafe_cParameter [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V]
    (hg : g.IsSymm) (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) :
    IsInfraredSafe F.cParameter := by
  have hnorm : Tendsto F.spatialNorm (𝓝 0) (𝓝 0) := by
    simpa using F.continuous_spatialNorm.tendsto 0
  have hsoft (b : V) : Tendsto (fun p => F.spatialNorm p * F.spatialNorm b) (𝓝 0) (𝓝 0) := by
    simpa using hnorm.mul_const (F.spatialNorm b)
  have hN := isInfraredSafe_sum_map_sum_map (w := F.cParameterWeight)
    (by simp only [cParameterWeight_self]; exact tendsto_const_nhds)
    (fun b => squeeze_zero (fun p => cParameterWeight_nonneg hg hs p b)
      (fun p => F.cParameterWeight_le p b) (hsoft b))
    (fun a => squeeze_zero (fun p => cParameterWeight_nonneg hg hs a p)
      (fun p => (F.cParameterWeight_le a p).trans_eq (mul_comm _ _)) (hsoft a))
  rw [isInfraredSafe_def]
  intro s
  by_cases hD : (s.map F.spatialNorm).sum = 0
  · -- Every momentum of `s` has zero spatial norm, so an added momentum is the only one with a
    -- direction and `C` vanishes with and without it.
    have h0 (b : V) (hb : b ∈ s) : F.spatialNorm b = 0 :=
      Multiset.all_zero_of_le_zero_le_of_sum_eq_zero
        (Multiset.forall_mem_map_iff.2 fun c _ => F.spatialNorm_nonneg c) hD _
        (Multiset.mem_map_of_mem _ hb)
    have hcons (p : V) : F.cParameter (p ::ₘ s) = 0 := by
      refine (cParameter_eq_zero_iff hg hs).2 fun a ha b hb hna hnb => ?_
      rcases Multiset.mem_cons.1 ha with rfl | ha
      · rcases Multiset.mem_cons.1 hb with rfl | hb
        · rw [F.cosAngle_self hna, abs_one]
        · exact absurd (h0 b hb) hnb
      · exact absurd (h0 a ha) hna
    simp only [hcons, (cParameter_eq_zero_iff hg hs).2 fun a ha _ _ hna _ => absurd (h0 a ha) hna]
    exact tendsto_const_nhds
  · have hDt : Tendsto (fun p => ((p ::ₘ s).map F.spatialNorm).sum) (𝓝 0)
        (𝓝 (s.map F.spatialNorm).sum) := by
      simp only [Multiset.map_cons, Multiset.sum_cons]
      simpa using hnorm.add_const (s.map F.spatialNorm).sum
    simp only [cParameter_def]
    exact ((isInfraredSafe_def.1 hN s).const_mul (3 / 2)).div (hDt.pow 2) (pow_ne_zero 2 hD)

/-- The `C` parameter is infrared and collinear safe, for a symmetric form nonpositive on spatial
momenta on a finite-dimensional momentum space. -/
theorem isIRCSafe_cParameter [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V]
    (hg : g.IsSymm) (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) :
    IsIRCSafe F.cParameter :=
  ⟨F.isCollinearSafe_cParameter, isInfraredSafe_cParameter hg hs⟩

variable (F)

/-- The `C` parameter is unchanged when the frame vector is rescaled. -/
theorem cParameter_eq_of_n_eq_smul (F' : Frame g) {c : ℝ} (h : F'.n = c • F.n) :
    F'.cParameter = F.cParameter := by
  ext s
  simp only [cParameter_def, cParameterWeight_def, F.spatialNorm_eq_of_n_eq_smul F' h,
    F.cosAngle_eq_of_n_eq_smul F' h]

end Frame

end Jets
end QFT
end EpsilonEridani
