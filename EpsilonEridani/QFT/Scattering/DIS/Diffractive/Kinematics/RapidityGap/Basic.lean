/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Order.Interval.Set.MaxGap
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.Rapidity

/-!
# The rapidity gap of a final state

A diffractive event is recognised by a *rapidity gap*: a large interval of rapidity containing
no final-state particle, separating the diffractive system `X` from the target system `Y`. The
rapidity of a particle is the rapidity `Lorentz.Vector.rapidity` of its four-momentum along an
axis, and it depends on the frame in which the momentum is written. The frame is therefore an
argument of the definition: for a final state `p : ι → Lorentz.Vector d`, a Lorentz
transformation `Λ` taking the momenta to the frame of observation, and an axis `n`, the rapidity
gap `rapidityGap p Λ n` is the largest gap (`Set.maxGap`) of the set of rapidities
`(Λ • p j).rapidity n` of the particles. In the hadronic centre-of-mass frame with the incoming
target direction as axis, it is the gap of diffractive deep-inelastic scattering.

Composing frames moves the outer factor into the momenta (`rapidityGap_mul`), and the gap does
not depend on the orientation of the axis (`rapidityGap_neg_right`): reversing the axis reverses
the sign of every rapidity, which reflects the set of rapidities.

For a finite nonempty final state the gap is well defined in the strong sense that it is
attained: two particles have rapidities `y₁ ≤ y₂` with no particle strictly between them and
`y₂ - y₁` equal to the gap (`exists_rapidityGap_eq`), and no interval of rapidity between two
particles that is free of particles is longer (`sub_le_rapidityGap_of_disjoint`). Conversely, a
nonnegative bound on the particle-free intervals between two particles bounds the gap, for any
final state (`rapidityGap_le`). If the final state splits into two nonempty parts with every
particle of the second at least `c` higher in rapidity than every particle of the first, the gap
is at least `c` (`le_rapidityGap_of_forall_le_sub`); this is how a gap between the diffractive
system and the target-side system is bounded below.

Along a coordinate axis `i`, rapidity is additive under boosts along that axis
(`Lorentz.Vector.rapidity_boost_single`), so such a boost shifts every rapidity along the axis by
the same amount. Hence the gap measured along the coordinate axis `i`, `n = EuclideanSpace.single
i 1`, is unchanged when a boost `LorentzGroup.boost i β hβ` along that same axis is composed on
the left of `Λ` (`rapidityGap_boost_mul`), provided every particle lies inside the light cone
along the axis, `|(Λ • p j)ⁱ| < |(Λ • p j)⁰|`. This hypothesis excludes a massless particle
moving exactly along the axis, whose rapidity is infinite and for which `Lorentz.Vector.rapidity`
returns the junk value `0`.

## Main declarations

* `rapidityGap p Λ n`: the rapidity gap of the final state `p` in the frame `Λ` along the axis
  `n`.
* `rapidityGap_neg_right`: the gap does not depend on the orientation of the axis.
* `exists_rapidityGap_eq`: for a finite nonempty final state the gap is attained by two
  particles with no particle between them.
* `le_rapidityGap_of_forall_le_sub`: a final state split into two parts separated by `c` in
  rapidity has gap at least `c`.
* `rapidityGap_boost_mul`: the gap along a coordinate axis is invariant under boosts along that
  axis, for particles inside the light cone along it.

## References

* Wolf, *Rept. Prog. Phys.* **73** (2010) 116202, §2.
* Barone and Predazzi, *High-Energy Particle Diffraction*, ch. 1.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace DIS
namespace Diffractive
namespace Kinematics

open Set
open scoped Pointwise

variable {d : ℕ} {ι : Type*}

/-- The *rapidity gap* of a final state `p : ι → Lorentz.Vector d`, observed in the frame `Λ`
along the axis `n`: the largest gap (`Set.maxGap`) of the set of rapidities
`(Λ • p j).rapidity n`. For a finite nonempty final state it is the length of the largest
interval of rapidity lying between two particles and containing no particle
(`exists_rapidityGap_eq`, `sub_le_rapidityGap_of_disjoint`), and the empty final state has gap
`0`; otherwise it is the supremum of the lengths of the particle-free intervals whose endpoints
are particle rapidities (`Set.gapLengths`), with the junk value `0` if these are unbounded.
A massless particle moving exactly along the axis has infinite rapidity and enters with the junk
value `0` of `Lorentz.Vector.rapidity`, so the gap is the physical one for final states inside the
light cone along the axis. -/
def rapidityGap (p : ι → Lorentz.Vector d) (Λ : LorentzGroup d) (n : EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  (range fun j => (Λ • p j).rapidity n).maxGap

/-- Defining expression for `rapidityGap`. -/
theorem rapidityGap_def (p : ι → Lorentz.Vector d) (Λ : LorentzGroup d)
    (n : EuclideanSpace ℝ (Fin d)) :
    rapidityGap p Λ n = (range fun j => (Λ • p j).rapidity n).maxGap :=
  (rfl)

/-- The rapidity gap is nonnegative. -/
theorem rapidityGap_nonneg (p : ι → Lorentz.Vector d) (Λ : LorentzGroup d)
    (n : EuclideanSpace ℝ (Fin d)) : 0 ≤ rapidityGap p Λ n :=
  maxGap_nonneg _

/-- **Composing frames.** The rapidity gap in the frame `Λ₁ * Λ₂` is the gap in the frame `Λ₁`
of the final state transformed by `Λ₂`. -/
theorem rapidityGap_mul (p : ι → Lorentz.Vector d) (Λ₁ Λ₂ : LorentzGroup d)
    (n : EuclideanSpace ℝ (Fin d)) :
    rapidityGap p (Λ₁ * Λ₂) n = rapidityGap (fun j => Λ₂ • p j) Λ₁ n := by
  simp only [rapidityGap_def, mul_smul]

/-- **The rapidity gap does not depend on the orientation of the axis.** Reversing the axis
reverses the sign of every rapidity (`Lorentz.Vector.rapidity_neg_right`), which reflects the
set of rapidities and leaves its largest gap unchanged (`Set.maxGap_neg`). -/
@[simp]
theorem rapidityGap_neg_right (p : ι → Lorentz.Vector d) (Λ : LorentzGroup d)
    (n : EuclideanSpace ℝ (Fin d)) : rapidityGap p Λ (-n) = rapidityGap p Λ n := by
  simp only [rapidityGap_def, Lorentz.Vector.rapidity_neg_right, ← neg_range, maxGap_neg]

/-- **The rapidity gap depends only on the direction of the axis.** Rescaling the axis by a
positive factor leaves every rapidity unchanged (`Lorentz.Vector.rapidity_smul_right_of_pos`), so
an unnormalised axis may be replaced by a unit one. -/
theorem rapidityGap_smul_right_of_pos (p : ι → Lorentz.Vector d) (Λ : LorentzGroup d) {c : ℝ}
    (hc : 0 < c) (n : EuclideanSpace ℝ (Fin d)) : rapidityGap p Λ (c • n) = rapidityGap p Λ n := by
  simp only [rapidityGap_def, Lorentz.Vector.rapidity_smul_right_of_pos _ hc]

/-- **The rapidity gap of a finite final state is attained.** For a finite nonempty final state
there are two particles `j`, `k` with rapidities `y_j ≤ y_k`, no particle with rapidity strictly
between them, and `y_k - y_j` equal to the rapidity gap. -/
theorem exists_rapidityGap_eq [Finite ι] [Nonempty ι] (p : ι → Lorentz.Vector d)
    (Λ : LorentzGroup d) (n : EuclideanSpace ℝ (Fin d)) :
    ∃ j k, (Λ • p j).rapidity n ≤ (Λ • p k).rapidity n ∧
      (∀ l, (Λ • p l).rapidity n ∉ Ioo ((Λ • p j).rapidity n) ((Λ • p k).rapidity n)) ∧
      (Λ • p k).rapidity n - (Λ • p j).rapidity n = rapidityGap p Λ n := by
  obtain ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, hjk, h, hδ⟩ :=
    exists_maxGap_eq (finite_range fun j => (Λ • p j).rapidity n) (range_nonempty _)
  exact ⟨j, k, hjk, fun l hl => Set.disjoint_left.1 h hl ⟨l, rfl⟩, hδ⟩

/-- **No particle-free interval of rapidity is longer than the gap.** For a finite final state,
an interval `(a, b)` of rapidity lying between the rapidities of two particles and
containing the rapidity of no particle has length at most the rapidity gap. -/
theorem sub_le_rapidityGap_of_disjoint [Finite ι] {Λ : LorentzGroup d}
    {n : EuclideanSpace ℝ (Fin d)} {p : ι → Lorentz.Vector d} {a b : ℝ} {j k : ι}
    (hj : (Λ • p j).rapidity n ≤ a) (hk : b ≤ (Λ • p k).rapidity n)
    (h : ∀ l, (Λ • p l).rapidity n ∉ Ioo a b) : b - a ≤ rapidityGap p Λ n :=
  sub_le_maxGap_of_disjoint (finite_range _) ⟨j, rfl⟩ ⟨k, rfl⟩ hj hk
    (Set.disjoint_left.2 <| by rintro _ hy ⟨l, rfl⟩; exact h l hy)

/-- **An upper bound on the rapidity gap.** If every particle-free interval of rapidity whose
endpoints are the rapidities `y_j ≤ y_k` of two particles has length at most `c`, then so does the
rapidity gap, provided `0 ≤ c`: this covers the empty final state, whose gap is `0`. No finiteness
is needed. -/
theorem rapidityGap_le {Λ : LorentzGroup d} {n : EuclideanSpace ℝ (Fin d)}
    {p : ι → Lorentz.Vector d} {c : ℝ}
    (h : ∀ j k, (Λ • p j).rapidity n ≤ (Λ • p k).rapidity n →
      (∀ l, (Λ • p l).rapidity n ∉ Ioo ((Λ • p j).rapidity n) ((Λ • p k).rapidity n)) →
      (Λ • p k).rapidity n - (Λ • p j).rapidity n ≤ c)
    (hc : 0 ≤ c) : rapidityGap p Λ n ≤ c := by
  refine maxGap_le (fun δ hδ => ?_) hc
  obtain ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, hjk, hd, rfl⟩ := mem_gapLengths.1 hδ
  exact h j k hjk fun l hl => Set.disjoint_left.1 hd hl ⟨l, rfl⟩

/-- If a final state has only two distinct rapidities (or just one), its gap is the
difference between those rapidities. Multiple particles may occupy either rapidity. -/
theorem rapidityGap_eq_sub_of_forall_eq {Λ : LorentzGroup d}
    {n : EuclideanSpace ℝ (Fin d)} {p : ι → Lorentz.Vector d} {j k : ι}
    (hjk : (Λ • p j).rapidity n ≤ (Λ • p k).rapidity n)
    (h : ∀ l, (Λ • p l).rapidity n = (Λ • p j).rapidity n ∨
      (Λ • p l).rapidity n = (Λ • p k).rapidity n) :
    rapidityGap p Λ n = (Λ • p k).rapidity n - (Λ • p j).rapidity n := by
  apply le_antisymm
  · refine rapidityGap_le (fun a b _ _ => ?_) (sub_nonneg.mpr hjk)
    rcases h a with ha | ha <;> rcases h b with hb | hb <;> rw [ha, hb] <;> linarith
  · rw [rapidityGap_def]
    have hfin : (range fun l => (Λ • p l).rapidity n).Finite :=
      ((finite_singleton ((Λ • p k).rapidity n)).insert ((Λ • p j).rapidity n)).subset
        (by
          rintro _ ⟨l, rfl⟩
          simpa using h l)
    refine sub_le_maxGap hfin.gapLengths.bddAbove ⟨j, rfl⟩ ⟨k, rfl⟩
      (Set.disjoint_left.2 ?_)
    rintro _ hl ⟨l, rfl⟩
    simp only [mem_Ioo] at hl
    rcases h l with he | he <;> rw [he] at hl
    · exact lt_irrefl _ hl.1
    · exact lt_irrefl _ hl.2

/-- **A separation bound on the rapidity gap.** If a finite final state splits into two nonempty
parts `s` and `sᶜ` and every particle of `sᶜ` lies at least `c` higher in rapidity than every
particle of `s`, then the rapidity gap is at least `c`: the interval between the highest particle
of `s` and the lowest particle of `sᶜ` contains no particle. -/
theorem le_rapidityGap_of_forall_le_sub [Finite ι] {Λ : LorentzGroup d}
    {n : EuclideanSpace ℝ (Fin d)} {p : ι → Lorentz.Vector d} {s : Set ι} (hs : s.Nonempty)
    (hsc : sᶜ.Nonempty) {c : ℝ}
    (h : ∀ j ∈ s, ∀ k ∉ s, c ≤ (Λ • p k).rapidity n - (Λ • p j).rapidity n) :
    c ≤ rapidityGap p Λ n := by
  obtain ⟨j, hj, hjmax⟩ := s.exists_max_image (fun l => (Λ • p l).rapidity n) s.toFinite hs
  obtain ⟨k, hk, hkmin⟩ := sᶜ.exists_min_image (fun l => (Λ • p l).rapidity n) sᶜ.toFinite hsc
  refine (h j hj k hk).trans (sub_le_rapidityGap_of_disjoint le_rfl le_rfl fun l hl => ?_)
  by_cases hl' : l ∈ s
  · exact (hjmax l hl').not_gt hl.1
  · exact (hkmin l hl').not_gt hl.2

/-- **The rapidity gap is invariant under boosts along the axis.** Composing the frame `Λ` with a
boost of speed `β`, `|β| < 1`, along the coordinate axis `i` does not change the rapidity gap
along that axis, provided every particle lies inside the light cone along the axis in the frame
`Λ`, `|pⁱ| < |p⁰|`: the boost shifts every rapidity by `-artanh β`. -/
theorem rapidityGap_boost_mul (i : Fin d) {β : ℝ} (hβ : |β| < 1) (Λ : LorentzGroup d)
    {p : ι → Lorentz.Vector d}
    (hp : ∀ j, |(Λ • p j) (Sum.inr i)| < |(Λ • p j) (Sum.inl 0)|) :
    rapidityGap p (LorentzGroup.boost i β hβ * Λ) (EuclideanSpace.single i 1) =
      rapidityGap p Λ (EuclideanSpace.single i 1) := by
  rw [rapidityGap_mul, rapidityGap_def, rapidityGap_def]
  convert maxGap_preimage_add_const _ (Real.artanh β) using 2
  rw [← image_add_right', ← range_comp]
  congr 1
  funext j
  rw [Function.comp_apply, Lorentz.Vector.rapidity_boost_single i hβ (hp j), sub_eq_add_neg]

end Kinematics
end Diffractive
end DIS
end Scattering
end QFT
end EpsilonEridani
