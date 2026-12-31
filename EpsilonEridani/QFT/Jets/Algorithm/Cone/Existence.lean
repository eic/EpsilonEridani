/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Cone.Basic

/-!
# Existence of stable cones

For a symmetric `g` nonpositive on spatial momenta and an opening radius in `[0, π)`, a stable
cone exists exactly when some input momentum has nonzero spatial norm. For any `g` admitting the
frame, a radius of at least `π` puts every particle in every cone, so existence then depends on
the spatial norm of the total momentum.

The variational argument follows [J. Thaler, *Separated at Birth: Jet Maximization, Axis
Minimization, and Stable Cone Finding*](https://arxiv.org/abs/1506.07876), Phys. Rev. D 92 (2015)
074001, § III, building on [H. Georgi, *A Simple Alternative to Jet-Clustering
Algorithms*](https://arxiv.org/abs/1408.1161). We maximize `‖∑ p‖ - cos R * ∑ ‖p‖` over
submultisets. The score uses frame spatial norms in place of the constituent energies in
Thaler's spherical jet function. For a maximizing sum direction, projected weights are
nonnegative inside the cone and nonpositive outside. The closed cone includes boundary
particles, which have zero projected weight. Particles of zero spatial norm also have zero
projected weight, so their inclusion is determined by the angular filter. The cone still
maximizes the score, with a sum pointing in the chosen direction.

For the cone definition, see G. P. Salam and G. Soyez, *A practical seedless infrared-safe
cone jet algorithm*, JHEP 05 (2007) 086.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Jets.Frame

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)

variable {V : Type} [AddCommGroup V] [Module ℝ V] {g : Bilin V}
  (F : Frame g) (hg : g.IsSymm) (hs : ∀ p, g (F.spatialPart p) (F.spatialPart p) ≤ 0)

private def coneScore (R : ℝ) (t : Multiset V) : ℝ :=
  F.spatialNorm t.sum - Real.cos R * (t.map F.spatialNorm).sum

private def coneWeight (R : ℝ) (n p : V) : ℝ :=
  -g (F.spatialPart p) (F.spatialPart n) -
    Real.cos R * F.spatialNorm n * F.spatialNorm p

private theorem sum_coneWeight (R : ℝ) (n : V) (t : Multiset V) :
    (t.map (F.coneWeight R n)).sum =
      -g (F.spatialPart t.sum) (F.spatialPart n) -
        Real.cos R * F.spatialNorm n * (t.map F.spatialNorm).sum := by
  let L : V →ₗ[ℝ] ℝ := -(g.flip (F.spatialPart n)).comp F.spatialPart
  have hL (p : V) : L p = -g (F.spatialPart p) (F.spatialPart n) := by simp [L]
  have hw : F.coneWeight R n = fun p => L p - (Real.cos R * F.spatialNorm n) *
      F.spatialNorm p := by
    funext p
    rw [coneWeight, hL]
  rw [hw, Multiset.sum_map_sub, Multiset.sum_map_mul_left, ← map_multiset_sum, hL]

include hg hs

private theorem sum_coneWeight_le (R : ℝ) (n : V) (t : Multiset V) :
    (t.map (F.coneWeight R n)).sum ≤ F.spatialNorm n * F.coneScore R t := by
  have h := (neg_le_abs _).trans (F.abs_apply_spatialPart_le (hg.restrict _) hs t.sum n)
  rw [F.sum_coneWeight, coneScore]
  linarith only [h]

omit hg in
private theorem sum_coneWeight_self (R : ℝ) (t : Multiset V) :
    (t.map (F.coneWeight R t.sum)).sum = F.spatialNorm t.sum * F.coneScore R t := by
  rw [F.sum_coneWeight, coneScore, ← F.spatialNorm_sq (hs t.sum)]
  ring

private theorem coneWeight_eq (R : ℝ) (n p : V) :
    F.coneWeight R n p = (F.cosAngle p n - Real.cos R) * F.spatialNorm n * F.spatialNorm p := by
  rw [coneWeight, ← F.cosAngle_mul_spatialNorm_mul_spatialNorm (hg.restrict _) hs p n]
  ring

private theorem coneWeight_nonneg_iff {R : ℝ} (hR : 0 ≤ R) (hπ : R ≤ Real.pi)
    {n p : V} (hn : F.spatialNorm n ≠ 0) (hp : F.spatialNorm p ≠ 0) :
    0 ≤ F.coneWeight R n p ↔ F.angle p n ≤ R := by
  have hn' := lt_of_le_of_ne (F.spatialNorm_nonneg n) hn.symm
  have hp' := lt_of_le_of_ne (F.spatialNorm_nonneg p) hp.symm
  rw [F.coneWeight_eq hg hs R n p, mul_nonneg_iff_of_pos_right hp',
    mul_nonneg_iff_of_pos_right hn', sub_nonneg, ← F.cos_angle (hg.restrict _) hs]
  exact Real.strictAntiOn_cos.le_iff_ge ⟨hR, hπ⟩ ⟨F.angle_nonneg p n, F.angle_le_pi p n⟩

private theorem spatialNorm_sum_ne_zero_of_coneScore_max {R : ℝ} (hR : 0 ≤ R) (hπ : R < Real.pi)
    {s t : Multiset V} (ht : t ≤ s)
    (hmax : ∀ u ≤ s, F.coneScore R u ≤ F.coneScore R t)
    {p : V} (hp : p ∈ t) (hn : F.spatialNorm p ≠ 0) :
    F.spatialNorm t.sum ≠ 0 := by
  classical
  intro ht0
  -- Removing a particle from a cancelling sum exposes its opposite spatial momentum.
  have hsum : (t.erase p).sum + p = t.sum := (add_comm _ _).trans (Multiset.sum_erase hp)
  have hl := F.spatialNorm_add_le (hg.restrict _) hs (a := -(t.erase p).sum) (b := t.sum)
  rw [spatialNorm_neg, ht0, add_zero, ← hsum, neg_add_cancel_left] at hl
  have hmax' := hmax (t.erase p) ((Multiset.erase_le p t).trans ht)
  have hparts := (Multiset.sum_map_erase (f := F.spatialNorm) hp).symm
  rw [coneScore, coneScore, ht0, hparts] at hmax'
  have hc : -1 < Real.cos R := by
    simpa using Real.strictAntiOn_cos ⟨hR, hπ.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hπ
  have hpos := mul_pos (lt_of_le_of_ne (F.spatialNorm_nonneg p) hn.symm)
    (show 0 < 1 + Real.cos R by linarith)
  nlinarith only [hl, hmax', hpos]

private theorem exists_coneScore_max {R : ℝ} (hR : 0 ≤ R) (hπ : R < Real.pi)
    {s : Multiset V} {p : V} (hp : p ∈ s) (hn : F.spatialNorm p ≠ 0) :
    ∃ t ≤ s, F.spatialNorm t.sum ≠ 0 ∧ ∀ u ≤ s, F.coneScore R u ≤ F.coneScore R t := by
  obtain ⟨t, ht, hmax⟩ := Multiset.exists_max_image (F.coneScore R) (s := s.powerset)
    (fun h => by simpa [h] using Multiset.zero_mem_powerset s)
  have hm u (hu : u ≤ s) := hmax u (Multiset.mem_powerset.mpr hu)
  have hts := Multiset.mem_powerset.mp ht
  -- If the maximizer contains only spatially zero momenta, a nonzero singleton ties it.
  by_cases ht0 : F.spatialNorm t.sum = 0
  · have hzero q (hq : q ∈ t) : F.spatialNorm q = 0 := by
      by_contra hq0
      exact F.spatialNorm_sum_ne_zero_of_coneScore_max hg hs hR hπ hts hm hq hq0 ht0
    have hc : F.coneScore R t = 0 := by
      rw [coneScore, ht0, Multiset.sum_eq_zero (Multiset.forall_mem_map_iff.2 hzero)]
      ring
    refine ⟨{p}, Multiset.singleton_le.mpr hp, by simpa using hn, fun u hu => ?_⟩
    refine (hm u hu).trans ?_
    rw [hc, coneScore, Multiset.sum_singleton, Multiset.map_singleton, Multiset.sum_singleton,
      sub_nonneg]
    exact mul_le_of_le_one_left (F.spatialNorm_nonneg p) (Real.cos_le_one R)
  exact ⟨t, hts, ht0, hm⟩

private theorem sum_coneWeight_le_sum_cone {R : ℝ} (hR : 0 ≤ R) (hπ : R ≤ Real.pi)
    {n : V} (hn : F.spatialNorm n ≠ 0) {s t : Multiset V} (ht : t ≤ s) :
    (t.map (F.coneWeight R n)).sum ≤ ((F.cone R n s).map (F.coneWeight R n)).sum := by
  classical
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp ht
  rw [F.cone_add, Multiset.map_add, Multiset.sum_add]
  have hin (v : Multiset V) :
      0 ≤ ((F.cone R n v).map (F.coneWeight R n)).sum := by
    refine Multiset.sum_nonneg (Multiset.forall_mem_map_iff.2 fun p hp => ?_)
    by_cases hz : F.spatialNorm p = 0
    · simp [F.coneWeight_eq hg hs R n p, hz]
    exact (F.coneWeight_nonneg_iff hg hs hR hπ hn hz).2 ((F.mem_cone.1 hp).2)
  have hout : ((t.filter fun p => ¬ F.angle p n ≤ R).map (F.coneWeight R n)).sum ≤ 0 := by
    refine (Multiset.sum_le_card_nsmul _ 0
      (Multiset.forall_mem_map_iff.2 fun p hp => ?_)).trans_eq (nsmul_zero _)
    by_cases hz : F.spatialNorm p = 0
    · simp [F.coneWeight_eq hg hs R n p, hz]
    exact le_of_not_ge ((F.coneWeight_nonneg_iff hg hs hR hπ hn hz).not.mpr
      (Multiset.mem_filter.1 hp).2)
  have hpart := congrArg (fun v => (v.map (F.coneWeight R n)).sum)
    (Multiset.filter_add_not (s := t) (F.angle · n ≤ R))
  simp only [Multiset.map_add, Multiset.sum_add, ← cone_def] at hpart
  linarith only [hpart, hin u, hout]

private theorem coneWeight_nonneg_of_mem_max {R : ℝ} {s t : Multiset V} (ht : t ≤ s)
    (hmax : ∀ u ≤ s, F.coneScore R u ≤ F.coneScore R t) {q : V} (hq : q ∈ t) :
    0 ≤ F.coneWeight R t.sum q := by
  classical
  have hle := (F.sum_coneWeight_le hg hs R t.sum (t.erase q)).trans
    (mul_le_mul_of_nonneg_left (hmax _ ((Multiset.erase_le q t).trans ht))
      (F.spatialNorm_nonneg _))
  rw [← F.sum_coneWeight_self hs] at hle
  have hsum := Multiset.sum_map_erase (f := F.coneWeight R t.sum) hq
  linarith only [hle, hsum]

/-- For a symmetric `g` nonpositive on spatial momenta and a radius in `[0, π)`, a stable axis
can be chosen as the sum of an input submultiset whenever the input contains a momentum of nonzero
spatial norm. -/
theorem exists_isStableCone_sum_of_mem {R : ℝ} (hR : 0 ≤ R) (hπ : R < Real.pi)
    {s : Multiset V} {p : V} (hp : p ∈ s) (hn : F.spatialNorm p ≠ 0) :
    ∃ t ≤ s, F.IsStableCone R t.sum s := by
  obtain ⟨t, ht, ht0, hmax⟩ := F.exists_coneScore_max hg hs hR hπ hp hn
  let c := F.cone R t.sum s
  have hc : c ≤ s := F.cone_le R t.sum s
  -- The cone maximizes the projected weights, while the unprojected score bounds them.
  have hlow := F.sum_coneWeight_le_sum_cone hg hs hR hπ.le ht0 ht
  have hhigh := F.sum_coneWeight_le hg hs R t.sum c
  rw [F.sum_coneWeight_self hs] at hlow
  have htpos := lt_of_le_of_ne (F.spatialNorm_nonneg t.sum) ht0.symm
  have hmc : F.coneScore R c = F.coneScore R t := by
    exact (hmax c hc).antisymm (le_of_mul_le_mul_left (hlow.trans hhigh) htpos)
  have hproj := hhigh.antisymm (by simpa only [hmc] using hlow)
  -- A nonzero spatial constituent of the maximizer belongs to the closed cone.
  obtain ⟨q, hq, hq0⟩ :=
    F.exists_mem_spatialNorm_ne_zero_of_spatialNorm_sum_ne_zero (hg.restrict _) hs ht0
  have hqc : q ∈ c := F.mem_cone.2 ⟨Multiset.mem_of_le ht hq,
    (F.coneWeight_nonneg_iff hg hs hR hπ.le ht0 hq0).1
      (F.coneWeight_nonneg_of_mem_max hg hs ht hmax hq)⟩
  have hc0 := F.spatialNorm_sum_ne_zero_of_coneScore_max hg hs hR hπ hc
    (fun u hu => by simpa only [hmc] using hmax u hu) hqc hq0
  have heq : -g (F.spatialPart c.sum) (F.spatialPart t.sum) =
      F.spatialNorm c.sum * F.spatialNorm t.sum := by
    rw [F.sum_coneWeight, coneScore] at hproj
    linarith only [hproj]
  refine ⟨t, ht, F.isStableCone_def.2 (F.angle_eq_zero_iff.mpr ?_)⟩
  rw [F.cosAngle_def, heq, div_self (mul_ne_zero hc0 ht0)]

/-- For a symmetric `g` nonpositive on spatial momenta and a radius smaller than `π`, a stable
cone exists exactly when the radius is nonnegative and some input momentum has nonzero spatial
norm. -/
theorem exists_isStableCone_iff_of_lt_pi {R : ℝ} (hπ : R < Real.pi) {s : Multiset V} :
    (∃ n, F.IsStableCone R n s) ↔ 0 ≤ R ∧ ∃ p ∈ s, F.spatialNorm p ≠ 0 := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨p, hp, hp0⟩ :=
      F.exists_mem_spatialNorm_ne_zero_of_spatialNorm_sum_ne_zero (hg.restrict _) hs
        hn.spatialNorm_sum_ne_zero
    obtain ⟨hps, hangle⟩ := F.mem_cone.1 hp
    exact ⟨(F.angle_nonneg p n).trans hangle, p, hps, hp0⟩
  · rintro ⟨hR, p, hp, hp0⟩
    obtain ⟨t, _, ht⟩ := F.exists_isStableCone_sum_of_mem hg hs hR hπ hp hp0
    exact ⟨t.sum, ht⟩

omit hg hs in
/-- When the radius is at least `π`, a stable cone exists exactly when the total
momentum has nonzero spatial norm. -/
theorem exists_isStableCone_iff_of_pi_le {R : ℝ} (hR : Real.pi ≤ R) {s : Multiset V} :
    (∃ n, F.IsStableCone R n s) ↔ F.spatialNorm s.sum ≠ 0 := by
  exact ⟨fun ⟨n, hn⟩ => F.cone_eq_self_of_pi_le hR n s ▸ hn.spatialNorm_sum_ne_zero,
    fun h => ⟨s.sum, F.isStableCone_def.2 (by rw [F.cone_eq_self_of_pi_le hR, F.angle_self h])⟩⟩

end EpsilonEridani.QFT.Jets.Frame
