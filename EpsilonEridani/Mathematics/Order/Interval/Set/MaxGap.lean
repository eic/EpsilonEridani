/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Finite
public import Mathlib.Algebra.Order.Interval.Set.Monoid
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# The largest gap of a set of reals

The *largest gap* `Set.maxGap s` of a set `s ⊆ ℝ` is the supremum of its *gap lengths*
`Set.gapLengths s`, the lengths `b - a` of the open intervals `(a, b)` whose endpoints `a ≤ b` lie
in `s` and which contain no point of `s`.
For a finite set these are the lengths of the intervals between consecutive points, together with
`0`, the length of the empty interval `(a, a)` at a point `a` of `s` if `s` is nonempty; the
largest gap is the length of the longest of them. It is the length of the largest interval free
of points of `s` that lies between two points of `s`: an interval reaching beyond the least or the
greatest point of `s` is free of points of `s` however long it is, so only intervals within the
range of `s` are compared.

For a finite nonempty set the supremum is attained by two points of `s` with no point of `s`
between them (`Set.exists_maxGap_eq`), and it bounds the length of every open interval free of
points of `s` that lies between two points of `s` (`Set.sub_le_maxGap_of_disjoint`); together, it
is the greatest such length (`Set.isGreatest_maxGap`). Any nonnegative bound on the gap lengths
bounds the largest gap (`Set.maxGap_le`). The largest gap is unchanged by a translation of the
set (`Set.maxGap_preimage_add_const`) and by its reflection `-s` (`Set.maxGap_neg`). For the
empty set and for a singleton it is `0`.

This is the shape of the rapidity gap of a scattering event: the largest interval of rapidity
containing no final-state particle, which does not depend on the rapidity origin.

## Main declarations

* `Set.gapLengths s`: the lengths of the gaps of a set of reals.
* `Set.maxGap s`: the largest gap of a set of reals, the supremum of `Set.gapLengths s`.
* `Set.isGreatest_maxGap`: for a finite nonempty set, the largest gap is the greatest length of
  an open interval free of points of the set and lying between two of its points.
* `Set.maxGap_preimage_add_const`: the largest gap is invariant under translations.
* `Set.maxGap_neg`: the largest gap is invariant under reflection.
-/

public section

noncomputable section

namespace Set

open scoped Pointwise

/-- The *gap lengths* of a set `s` of reals: the lengths `b - a` of the open intervals `(a, b)`
with endpoints `a ≤ b` in `s` containing no point of `s`. For a finite set these are the lengths
of the intervals between consecutive points of `s`, together with `0` (the empty interval `(a, a)`)
if `s` is nonempty. Its supremum is the largest gap `Set.maxGap s`. -/
def gapLengths (s : Set ℝ) : Set ℝ :=
  {δ | ∃ a ∈ s, ∃ b ∈ s, a ≤ b ∧ Disjoint (Ioo a b) s ∧ b - a = δ}

/-- Membership in `Set.gapLengths`: `δ` is the length `b - a` of an open interval `(a, b)` with
endpoints `a ≤ b` in `s` containing no point of `s`. -/
@[simp]
theorem mem_gapLengths {s : Set ℝ} {δ : ℝ} :
    δ ∈ s.gapLengths ↔ ∃ a ∈ s, ∃ b ∈ s, a ≤ b ∧ Disjoint (Ioo a b) s ∧ b - a = δ :=
  Iff.rfl

/-- The gap lengths of a finite set form a finite set: they are differences of two of its
points. -/
theorem Finite.gapLengths {s : Set ℝ} (hs : s.Finite) : s.gapLengths.Finite :=
  (hs.sub hs).subset fun _ hδ =>
    let ⟨a, ha, b, hb, _, _, hδ⟩ := mem_gapLengths.1 hδ
    ⟨b, hb, a, ha, hδ⟩

/-- A nonempty set has a gap length: the length `0` of the empty interval `(a, a)` at any of its
points `a`. -/
theorem Nonempty.gapLengths {s : Set ℝ} (hs : s.Nonempty) : s.gapLengths.Nonempty :=
  let ⟨a, ha⟩ := hs
  ⟨0, mem_gapLengths.2 ⟨a, ha, a, ha, le_rfl, by simp, sub_self a⟩⟩

/-- The empty set has no gap lengths. -/
@[simp]
theorem gapLengths_empty : (∅ : Set ℝ).gapLengths = ∅ := by
  ext
  simp

/-- The only gap length of a singleton is `0`, the length of the empty interval `(a, a)`. -/
@[simp]
theorem gapLengths_singleton (a : ℝ) : ({a} : Set ℝ).gapLengths = {0} := by
  ext
  simp [eq_comm]

/-- The gap lengths are nonnegative. -/
theorem nonneg_of_mem_gapLengths {s : Set ℝ} {δ : ℝ} (hδ : δ ∈ s.gapLengths) : 0 ≤ δ :=
  let ⟨_, _, _, _, hab, _, hδ⟩ := mem_gapLengths.1 hδ
  hδ ▸ sub_nonneg.2 hab

/-- **The gap lengths are invariant under translations**: pulling `s` back along the
translation `x ↦ x + c` does not change its gap lengths. -/
@[simp]
theorem gapLengths_preimage_add_const (s : Set ℝ) (c : ℝ) :
    ((fun x => x + c) ⁻¹' s).gapLengths = s.gapLengths := by
  ext δ
  simp only [mem_gapLengths, mem_preimage, ← disjoint_image_left, image_add_const_Ioo]
  constructor
  · rintro ⟨a, ha, b, hb, hab, h, rfl⟩
    exact ⟨a + c, ha, b + c, hb, by linarith, h, by ring⟩
  · rintro ⟨a, ha, b, hb, hab, h, rfl⟩
    exact ⟨a - c, by simpa, b - c, by simpa, by linarith, by simpa, by ring⟩

/-- **The gap lengths are invariant under translations**, for the translation `x ↦ c + x`
written on the left, the form `simp` gives a left-translated set (`Set.image_add_left`). -/
@[simp]
theorem gapLengths_preimage_const_add (s : Set ℝ) (c : ℝ) :
    ((fun x => c + x) ⁻¹' s).gapLengths = s.gapLengths := by
  simp_rw [add_comm c]
  exact gapLengths_preimage_add_const s c

/-- **The gap lengths are invariant under reflection**: the reflection `-s` of `s` has the gap
lengths of `s`, the gap `(a, b)` of `-s` being the reflection of the gap `(-b, -a)` of `s`. -/
@[simp]
theorem gapLengths_neg (s : Set ℝ) : (-s).gapLengths = s.gapLengths := by
  suffices h : ∀ t : Set ℝ, (-t).gapLengths ⊆ t.gapLengths from
    (h s).antisymm (by simpa using h (-s))
  rintro t _ ⟨a, ha, b, hb, hab, h, rfl⟩
  refine ⟨-b, Set.mem_neg.1 hb, -a, Set.mem_neg.1 ha, neg_le_neg hab,
    Set.disjoint_left.2 fun c hc hct => ?_, by ring⟩
  have hc' : -c ∈ Ioo a b := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  exact Set.disjoint_left.1 h hc' (by simpa using hct)

/-- The *largest gap* of a set `s` of reals: the supremum of its gap lengths `Set.gapLengths s`,
the lengths `b - a` of the open intervals `(a, b)` with endpoints `a ≤ b` in `s` containing no
point of `s`. For a finite nonempty set it is attained (`Set.exists_maxGap_eq`) and is the
greatest length of an open interval free of points of `s` lying between two points of `s`
(`Set.isGreatest_maxGap`). For the empty set, and for an infinite set whose gaps are unbounded,
it is the junk value `0` of `Real.sSup`. -/
def maxGap (s : Set ℝ) : ℝ :=
  sSup s.gapLengths

/-- Defining expression for `Set.maxGap`. -/
theorem maxGap_def (s : Set ℝ) : s.maxGap = sSup s.gapLengths :=
  (rfl)

/-- The largest gap is nonnegative. -/
theorem maxGap_nonneg (s : Set ℝ) : 0 ≤ s.maxGap := by
  rw [maxGap_def]
  exact Real.sSup_nonneg fun _ => nonneg_of_mem_gapLengths

/-- The empty set has largest gap `0`. -/
@[simp]
theorem maxGap_empty : (∅ : Set ℝ).maxGap = 0 := by
  simp [maxGap_def]

/-- A singleton has largest gap `0`: its only gap is the empty interval `(a, a)`. -/
@[simp]
theorem maxGap_singleton (a : ℝ) : ({a} : Set ℝ).maxGap = 0 := by
  simp [maxGap_def]

/-- For a set whose gap lengths are bounded above, for instance a finite set
(`Set.Finite.gapLengths`), every gap is at most the largest gap: if `a`, `b` are points of `s`
and the open interval `(a, b)` contains no point of `s`, then `b - a ≤ s.maxGap`. For `b < a` this
holds because the largest gap is nonnegative. -/
theorem sub_le_maxGap {s : Set ℝ} (hs : BddAbove s.gapLengths) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s)
    (h : Disjoint (Ioo a b) s) : b - a ≤ s.maxGap := by
  rcases le_or_gt a b with hab | hba
  · rw [maxGap_def]
    exact le_csSup hs (mem_gapLengths.2 ⟨a, ha, b, hb, hab, h, rfl⟩)
  · exact (sub_neg.2 hba).le.trans (maxGap_nonneg s)

/-- **An upper bound on the largest gap.** If every gap length of `s` is at most `c`, then so is
the largest gap, provided `0 ≤ c`: this covers the empty set, whose largest gap is `0`. No
finiteness is needed. -/
theorem maxGap_le {s : Set ℝ} {c : ℝ} (h : ∀ δ ∈ s.gapLengths, δ ≤ c) (hc : 0 ≤ c) :
    s.maxGap ≤ c := by
  rw [maxGap_def]
  exact Real.sSup_le h hc

/-- The largest gap of a pair of ordered points is their difference. -/
theorem maxGap_pair {a b : ℝ} (h : a ≤ b) : ({a, b} : Set ℝ).maxGap = b - a := by
  apply le_antisymm
  · refine maxGap_le (fun δ hδ => ?_) (sub_nonneg.mpr h)
    obtain ⟨x, hx, y, hy, _, _, rfl⟩ := mem_gapLengths.mp hδ
    simp only [mem_insert_iff, mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> linarith
  · refine sub_le_maxGap ((finite_singleton b).insert a).gapLengths.bddAbove
      (by simp) (by simp) (disjoint_left.2 ?_)
    intro x hx hx'
    simp only [mem_insert_iff, mem_singleton_iff] at hx'
    rcases hx' with rfl | rfl
    · exact lt_irrefl _ hx.1
    · exact lt_irrefl _ hx.2

/-- **The largest gap of a finite set is attained.** For a finite nonempty set `s` there are
points `a ≤ b` of `s` with no point of `s` strictly between them and `b - a = s.maxGap`. -/
theorem exists_maxGap_eq {s : Set ℝ} (hs : s.Finite) (hne : s.Nonempty) :
    ∃ a ∈ s, ∃ b ∈ s, a ≤ b ∧ Disjoint (Ioo a b) s ∧ b - a = s.maxGap := by
  rw [maxGap_def, ← mem_gapLengths]
  exact hne.gapLengths.csSup_mem hs.gapLengths

/-- **The largest gap bounds every interval free of points of the set.** For a finite set `s`,
an open interval `(a, b)` that contains no point of `s` and lies between two points `a₀ ≤ a` and
`b ≤ b₀` of `s` has length at most `s.maxGap`. The endpoints `a`, `b` need not lie
in `s`: the interval is contained in the gap between the last point of `s` at or below `a` and the
first point of `s` at or above `b`. -/
theorem sub_le_maxGap_of_disjoint {s : Set ℝ} (hs : s.Finite) {a₀ b₀ a b : ℝ} (ha₀ : a₀ ∈ s)
    (hb₀ : b₀ ∈ s) (ha₀a : a₀ ≤ a) (hbb₀ : b ≤ b₀) (h : Disjoint (Ioo a b) s) :
    b - a ≤ s.maxGap := by
  -- the last point `a'` of `s` at or below `a`, and the first point `b'` of `s` at or above `b`
  have hA : (s ∩ Iic a).Nonempty := ⟨a₀, ha₀, ha₀a⟩
  have hB : (s ∩ Ici b).Nonempty := ⟨b₀, hb₀, hbb₀⟩
  have ha' := hA.csSup_mem (hs.inter_of_left _)
  have hb' := hB.csInf_mem (hs.inter_of_left _)
  have hdisj : Disjoint (Ioo (sSup (s ∩ Iic a)) (sInf (s ∩ Ici b))) s := by
    refine Set.disjoint_left.2 fun c hc hcs => ?_
    rcases le_or_gt c a with hca | hac
    · exact (le_csSup (hs.inter_of_left _).bddAbove ⟨hcs, hca⟩).not_gt hc.1
    rcases le_or_gt b c with hbc | hcb
    · exact (csInf_le (hs.inter_of_left _).bddBelow ⟨hcs, hbc⟩).not_gt hc.2
    exact Set.disjoint_left.1 h ⟨hac, hcb⟩ hcs
  have ha'a : sSup (s ∩ Iic a) ≤ a := ha'.2
  have hbb' : b ≤ sInf (s ∩ Ici b) := hb'.2
  have hle := sub_le_maxGap hs.gapLengths.bddAbove ha'.1 hb'.1 hdisj
  linarith

/-- **The largest gap is the largest interval free of points of the set.** For a finite nonempty
set `s`, `s.maxGap` is the greatest length `b - a` of an open interval `(a, b)`, `a ≤ b`,
containing no point of `s` and lying between two points of `s`. -/
theorem isGreatest_maxGap {s : Set ℝ} (hs : s.Finite) (hne : s.Nonempty) :
    IsGreatest {δ | ∃ a b, (∃ a₀ ∈ s, a₀ ≤ a) ∧ (∃ b₀ ∈ s, b ≤ b₀) ∧ a ≤ b ∧
      Disjoint (Ioo a b) s ∧ b - a = δ} s.maxGap := by
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha, b, hb, hab, h, hδ⟩ := exists_maxGap_eq hs hne
    exact ⟨a, b, ⟨a, ha, le_rfl⟩, ⟨b, hb, le_rfl⟩, hab, h, hδ⟩
  · rintro _ ⟨a, b, ⟨a₀, ha₀, ha₀a⟩, ⟨b₀, hb₀, hbb₀⟩, -, h, rfl⟩
    exact sub_le_maxGap_of_disjoint hs ha₀ hb₀ ha₀a hbb₀ h

/-- **The largest gap is invariant under translations**: pulling `s` back along the translation
`x ↦ x + c`, which translates every point of `s` by `-c`, does not change its largest gap. The
preimage is the form a right-translated set takes under `simp` (`Set.image_add_right`); see
`Set.maxGap_preimage_const_add` for the left translation. -/
@[simp]
theorem maxGap_preimage_add_const (s : Set ℝ) (c : ℝ) :
    ((fun x => x + c) ⁻¹' s).maxGap = s.maxGap := by
  rw [maxGap_def, maxGap_def, gapLengths_preimage_add_const]

/-- **The largest gap is invariant under translations**, for the translation `x ↦ c + x` written
on the left, the form `simp` gives a left-translated set (`Set.image_add_left`). -/
@[simp]
theorem maxGap_preimage_const_add (s : Set ℝ) (c : ℝ) :
    ((fun x => c + x) ⁻¹' s).maxGap = s.maxGap := by
  rw [maxGap_def, maxGap_def, gapLengths_preimage_const_add]

/-- **The largest gap is invariant under reflection**: the reflection `-s` of `s` has the
largest gap of `s`. -/
@[simp]
theorem maxGap_neg (s : Set ℝ) : (-s).maxGap = s.maxGap := by
  rw [maxGap_def, maxGap_def, gapLengths_neg]

end Set
