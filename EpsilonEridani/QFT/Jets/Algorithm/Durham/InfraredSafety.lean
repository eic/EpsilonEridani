/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Jets.Algorithm.Durham.Basic

/-!
# The soft limit of Durham merge scales

At a hard event with positive initial pair distances, a sufficiently soft extra momentum
first recombines with a hard particle. There are finitely many possible partners. Along each
such branch, the recombined event tends to the same hard event. Distinct hard pseudojets,
nonvanishing spatial norms, and a unique closest pair let us follow each hard merge before
the reported one. The reported scale is the minimum of finitely many continuous pair
distances and allows ties. The soft merge also allows ties among hard partners.

The Durham distance and the momentum-sum recombination used here are those of Catani,
Dokshitzer, Olsson, Turnock and Webber, Phys. Lett. B **269** (1991), 432–438.
-/

public section

namespace EpsilonEridani.QFT.Jets.Frame

open EpsilonEridani.QFT.Scattering.DIS.Kinematics (Bilin)
open Filter Relation Topology

variable {V : Type} [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V]
  {g : Bilin V} (F : Frame g) (hg : g.IsSymm)
  (hs : ∀ v, g (F.spatialPart v) (F.spatialPart v) ≤ 0) (Q2 : ℝ) (hQ2 : 0 ≤ Q2)

private theorem tendsto_durhamDist {X : Type*} {l : Filter X} {a b : X → V} {p q : V}
    (ha : Tendsto a l (𝓝 p)) (hb : Tendsto b l (𝓝 q))
    (hp : F.spatialNorm p ≠ 0) (hq : F.spatialNorm q ≠ 0) :
    Tendsto (fun x => F.durhamDist Q2 (a x) (b x)) l (𝓝 (F.durhamDist Q2 p q)) :=
  (F.continuousAt_durhamDist Q2 hp hq).tendsto.comp (ha.prodMk_nhds hb)

omit [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V] in
/-- The unordered pair of momenta minimizing the Durham distance is unique whenever
two pseudojets can be selected. Pair distances above the minimum may tie. -/
def IsDurhamMinPairUnique (P : Multiset V) : Prop :=
  ∀ a b r, a ::ₘ b ::ₘ r = P →
    (∀ c d r', c ::ₘ d ::ₘ r' = P → F.durhamDist Q2 a b ≤ F.durhamDist Q2 c d) →
    ∀ c d r', c ::ₘ d ::ₘ r' = P → F.durhamDist Q2 a b = F.durhamDist Q2 c d →
      s(a, b) = s(c, d)

private theorem eventually_forall_pairs {α X : Type*} {l : Filter X} {P : Multiset α}
    {q : X → α → α → Prop}
    (h : ∀ a b r, a ::ₘ b ::ₘ r = P → ∀ᶠ x in l, q x a b) :
    ∀ᶠ x in l, ∀ a b r, a ::ₘ b ::ₘ r = P → q x a b := by
  classical
  have hp : ∀ᶠ x in l, ∀ a ∈ P.toFinset, ∀ b ∈ P.toFinset, a ::ₘ {b} ≤ P → q x a b := by
    refine (Filter.eventually_all_finset _).2 fun a _ => ?_
    refine (Filter.eventually_all_finset _).2 fun b _ => ?_
    by_cases hab : a ::ₘ {b} ≤ P
    · obtain ⟨r, hr⟩ := Multiset.exists_cons_cons_eq_iff.2 hab
      exact (h a b r hr).mono fun _ hx _ => hx
    · exact .of_forall fun _ h' => (hab h').elim
  filter_upwards [hp] with x hx a b r hr
  exact hx a (Multiset.mem_toFinset.2 (hr ▸ Multiset.mem_cons_self _ _))
    b (Multiset.mem_toFinset.2 (hr ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
    (Multiset.exists_cons_cons_eq_iff.1 ⟨r, hr⟩)

private theorem eventually_lt_other_durhamDist {X : Type*} {l : Filter X}
    {s : Multiset (X → V)} {p : (X → V) → V} {a b : X → V} (ha : a ∈ s) (hb : b ∈ s)
    (ht : ∀ c ∈ s, Tendsto c l (𝓝 (p c))) (hn : ∀ c ∈ s, F.spatialNorm (p c) ≠ 0)
    (hmin : ∀ c d r, c ::ₘ d ::ₘ r = s → s(a, b) ≠ s(c, d) →
      F.durhamDist Q2 (p a) (p b) < F.durhamDist Q2 (p c) (p d)) :
    ∀ᶠ x in l, ∀ c d r, c ::ₘ d ::ₘ r = s → s(a, b) ≠ s(c, d) →
      F.durhamDist Q2 (a x) (b x) < F.durhamDist Q2 (c x) (d x) := by
  apply eventually_forall_pairs
  intro c d r hr
  by_cases hpair : s(a, b) = s(c, d)
  · exact .of_forall fun _ hne => (hne hpair).elim
  have hc : c ∈ s := hr ▸ Multiset.mem_cons_self _ _
  have hd : d ∈ s := hr ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
  exact ((F.tendsto_durhamDist Q2 (ht a ha) (ht b hb) (hn a ha) (hn b hb)).eventually_lt
    (F.tendsto_durhamDist Q2 (ht c hc) (ht d hd) (hn c hc) (hn d hd))
      (hmin c d r hr hpair)).mono fun _ hx _ => hx

omit [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V] in
/-- Strict comparison against every other pair forces the same first merge in every
nearby nonempty history, regardless of the choice of cut. -/
private theorem eventually_durhamHistory_merge {X : Type*} {l : Filter X}
    {a b : X → V} {r : Multiset (X → V)}
    (hcmp : ∀ᶠ x in l, ∀ c d r', c ::ₘ d ::ₘ r' = a ::ₘ b ::ₘ r →
      s(a, b) ≠ s(c, d) → F.durhamDist Q2 (a x) (b x) < F.durhamDist Q2 (c x) (d x)) :
    ∀ᶠ x in l, ∀ (cut : ℝ) (J : Multiset V) (u : ClusterState V) (ys : List ℝ),
    ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut)
      ⟨(a ::ₘ b ::ₘ r).map (fun f => f x), J⟩ ys u → ys ≠ [] →
    ∃ ys', ys = F.durhamDist Q2 (a x) (b x) :: ys' ∧
      ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 cut) (eScheme V) (↑cut)
        ⟨((a + b) ::ₘ r).map (fun f => f x), J⟩ ys' u := by
  filter_upwards [hcmp] with x hx cut J u ys hys hne'
  obtain ⟨c, d, r', ys', hr', hmin', _, hl', htail'⟩ :=
    hys.exists_merge_of_ne_nil (fun _ => by simp) hne'
  obtain ⟨c', d', R, hR, rfl, rfl, rfl⟩ :=
    Multiset.exists_cons_cons_eq_of_cons_cons_eq_map hr'
  have hpair : s(c', d') = s(a, b) := by
    by_contra hn'
    exact (hx c' d' R hR (Ne.symm hn')).not_ge (by
      simpa using hmin' (a x) (b x) (r.map (fun f => f x)) (by simp))
  have heq := (eScheme (X → V)).merge_cons_eq_merge_cons_of_sym2_eq hR hpair
  refine ⟨ys', ?_, ?_⟩
  · have hpair' : s(c' x, d' x) = s(a x, b x) := by
      simpa only [Sym2.map_mk] using congrArg (Sym2.map (fun f : X → V => f x)) hpair
    have hdist := (F.durhamMeasure hg hs Q2 hQ2 cut).pairDist_eq_of_sym2_eq hpair'
    rw [hl', hdist, durhamMeasure_pairDist]
  · have heq' : (eScheme V).merge (c' x) (d' x) ::ₘ R.map (fun f => f x) =
        ((a + b) ::ₘ r).map (fun f => f x) := by
      simpa only [eScheme_merge, Multiset.map_cons, Pi.add_apply] using
        congrArg (Multiset.map (fun f => f x)) heq
    rw [heq'] at htail'
    exact htail'

private theorem eventually_dist_getElem_durhamHistory {X : Type*} {l : Filter X}
    {s t : ClusterState V} {scales : List ℝ} {B : ℝ}
    (h : ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B) s scales t)
    {n k : ℕ} (hi : n < scales.length) (hcard : n + k < s.pseudojets.card)
    (hgood : ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B)) s u →
      k < u.pseudojets.card →
        (∀ p ∈ u.pseudojets, F.spatialNorm p ≠ 0) ∧
          (k + 1 < u.pseudojets.card →
            u.pseudojets.Nodup ∧ F.IsDurhamMinPairUnique Q2 u.pseudojets))
    {P : Multiset (X → V)} {x₀ : X} (hP : P.map (fun a => a x₀) = s.pseudojets)
    (ht : ∀ a ∈ P, Tendsto a l (𝓝 (a x₀)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in l, ∀ (b : ℝ) (J : Multiset V) (u : ClusterState V) (ys : List ℝ),
      ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b)
        ⟨P.map (fun a => a x), J⟩ ys u →
      ∀ hys : n < ys.length, dist ys[n] scales[n] < ε := by
  let : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  induction n using Nat.strong_induction_on generalizing s scales P with
  | ind n ih =>
    have hne : scales ≠ [] := by rintro rfl; simp at hi
    obtain ⟨a₀, b₀, r₀, tail, hr₀, hmin, hcut, rfl, htail⟩ :=
      h.exists_merge_of_ne_nil (fun _ => by simp) hne
    -- Lift the closest pair to two trajectories in the perturbed event.
    obtain ⟨a, b, r, rfl, ha₀, hb₀, hr⟩ :=
      Multiset.exists_cons_cons_eq_of_cons_cons_eq_map (hr₀.trans hP.symm)
    subst a₀
    subst b₀
    subst r₀
    obtain ⟨hn, huniq⟩ := hgood s .refl (by omega)
    have ha := Multiset.mem_cons_self a (b ::ₘ r)
    have hb := Multiset.mem_cons_of_mem (Multiset.mem_cons_self b r) (b := a)
    have hpa (c : X → V) (hc : c ∈ a ::ₘ b ::ₘ r) : c x₀ ∈ s.pseudojets :=
      hP ▸ Multiset.mem_map_of_mem _ hc
    have hmap (c d : X → V) (r' : Multiset (X → V)) (hcd : c ::ₘ d ::ₘ r' = a ::ₘ b ::ₘ r) :
        c x₀ ::ₘ d x₀ ::ₘ r'.map (fun f => f x₀) = s.pseudojets := by
      simpa only [Multiset.map_cons] using
        (congrArg (Multiset.map (fun f => f x₀)) hcd).trans hP
    cases n with
    | zero =>
      -- Each minimum is bounded above by the other minimum's pair, evaluated in its own event.
      have hclose : ∀ᶠ x in l, ∀ c d r', c ::ₘ d ::ₘ r' = a ::ₘ b ::ₘ r →
          dist (F.durhamDist Q2 (c x) (d x)) (F.durhamDist Q2 (c x₀) (d x₀)) < ε := by
        apply eventually_forall_pairs
        intro c d r' hcd
        have hc : c ∈ a ::ₘ b ::ₘ r := hcd ▸ Multiset.mem_cons_self _ _
        have hd : d ∈ a ::ₘ b ::ₘ r :=
          hcd ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
        exact (Metric.tendsto_nhds.1
          (F.tendsto_durhamDist Q2 (ht c hc) (ht d hd) (hn _ (hpa c hc)) (hn _ (hpa d hd)))) ε hε
      filter_upwards [hclose] with x hx cut J u ys hys hlen
      obtain ⟨c, d, r', ys', hcd, hmin', _, rfl, _⟩ :=
        hys.exists_merge_of_ne_nil (fun _ => by simp) (by rintro rfl; simp at hlen)
      obtain ⟨c', d', R, hR, rfl, rfl, rfl⟩ :=
        Multiset.exists_cons_cons_eq_of_cons_cons_eq_map hcd
      have hlow := hmin _ _ _ (hmap c' d' R hR)
      have hupp := hmin' (a x) (b x) (r.map (fun f => f x)) (by simp)
      have hc := hx c' d' R hR
      have hab := hx a b r rfl
      simp only [durhamMeasure_pairDist] at hlow hupp
      simp only [durhamMeasure_pairDist, List.getElem_cons_zero, Real.dist_eq, abs_lt] at hc hab ⊢
      exact ⟨hc.1.trans_le (sub_le_sub_left hlow _), (sub_le_sub_right hupp _).trans_lt hab.2⟩
    | succ n =>
      obtain ⟨hnd, hsep⟩ := huniq (by omega)
      have hstrict : ∀ c d r', c ::ₘ d ::ₘ r' = a ::ₘ b ::ₘ r → s(a, b) ≠ s(c, d) →
          F.durhamDist Q2 (a x₀) (b x₀) < F.durhamDist Q2 (c x₀) (d x₀) := by
        intro c d r' hcd hne'
        have hcd₀ := hmap c d r' hcd
        refine lt_of_le_of_ne (by simpa using hmin _ _ _ hcd₀) fun heq => hne' ?_
        have hc : c ∈ a ::ₘ b ::ₘ r := hcd ▸ Multiset.mem_cons_self _ _
        have hd : d ∈ a ::ₘ b ::ₘ r :=
          hcd ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
        have hinj := Multiset.inj_on_of_nodup_map (hP.symm ▸ hnd)
        have hpair := hsep _ _ _ hr₀ (by simpa using hmin) _ _ _ hcd₀ heq
        rcases Sym2.eq_iff.1 hpair with ⟨hac, hbd⟩ | ⟨had, hbc⟩
        · exact Sym2.eq_iff.2 (Or.inl ⟨hinj a ha c hc hac, hinj b hb d hd hbd⟩)
        · exact Sym2.eq_iff.2 (Or.inr ⟨hinj a ha d hd had, hinj b hb c hc hbc⟩)
      have hcmp := F.eventually_lt_other_durhamDist Q2 ha hb ht (fun c hc => hn _ (hpa c hc))
        hstrict
      have hfirst := F.eventually_durhamHistory_merge hg hs Q2 hQ2 hcmp
      have hstep := ClusterStep.merge (R := eScheme V) (a x₀) (b x₀) (r.map (fun f => f x₀))
        s.jets (fun c d rest' hcd => hmin c d rest' (hcd.trans hr₀))
        (fun _ _ => by simpa using hcut.le) hcut
      have hstate :
          (⟨a x₀ ::ₘ b x₀ ::ₘ r.map (fun f => f x₀), s.jets⟩ : ClusterState V) = s :=
        ClusterState.ext hr₀ rfl
      rw [hstate] at hstep
      -- After recombination the sum trajectory still tends to the hard pseudojet.
      have hnext : ∀ c ∈ (a + b) ::ₘ r, Tendsto c l (𝓝 (c x₀)) := by
        intro c hc
        rcases Multiset.mem_cons.1 hc with rfl | hc
        · exact (ht a ha).add (ht b hb)
        · exact ht c (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hc))
      have hcard' : n + k < ((eScheme V).merge (a x₀) (b x₀) ::ₘ
          r.map (fun f => f x₀)).card := by
        rw [← hr₀] at hcard
        simp only [Multiset.card_cons] at hcard ⊢
        omega
      have hfollow := ih n (Nat.lt_succ_self n) htail (by simpa using hi) hcard'
        (fun u hu => hgood u (.head hstep hu))
        (P := (a + b) ::ₘ r) (by simp [eScheme_merge]) hnext
      filter_upwards [hfirst, hfollow] with x hx hrec cut J u ys hys hlen
      obtain ⟨ys', rfl, hys'⟩ := hx cut J u ys hys (by rintro rfl; simp at hlen)
      simpa using hrec cut J u ys' hys' (by simpa using hlen)

omit [Module.Finite ℝ V] in
private theorem eventually_durhamDist_soft_lt {s : Multiset V}
    (hpos : ∀ a b r, a ::ₘ b ::ₘ r = s → 0 < F.durhamDist Q2 a b) :
    ∀ᶠ x in 𝓝 (0 : V), ∀ a b r, a ::ₘ b ::ₘ r = s →
      4 * F.energy x ^ 2 / Q2 < F.durhamDist Q2 a b := by
  have he := ((F.continuous_energy.tendsto' 0 0 (map_zero _)).pow 2 |>.const_mul 4).div_const Q2
  simp only [zero_pow two_ne_zero, mul_zero, zero_div] at he
  exact eventually_forall_pairs fun a b r hr => he.eventually_lt_const (hpos a b r hr)

omit [TopologicalSpace V] [IsModuleTopology ℝ V] [Module.Finite ℝ V] in
include hg hs hQ2 in
private theorem exists_soft_partner_of_durham_min {s : Multiset V} {x a b : V} {r : Multiset V}
    (hr : a ::ₘ b ::ₘ r = x ::ₘ s) (h : s ≠ 0)
    (hgap : ∀ c d r', c ::ₘ d ::ₘ r' = s → 4 * F.energy x ^ 2 / Q2 < F.durhamDist Q2 c d)
    (hmin : ∀ c d r', c ::ₘ d ::ₘ r' = x ::ₘ s →
      F.durhamDist Q2 a b ≤ F.durhamDist Q2 c d) :
    ∃ p R, p ::ₘ R = s ∧ (a + b) ::ₘ r = (x + p) ::ₘ R := by
  rcases Multiset.cons_eq_cons.1 hr with ⟨rfl, hrest⟩ | ⟨_, rest, hrest, hs'⟩
  · exact ⟨b, r, hrest, rfl⟩
  rcases Multiset.cons_eq_cons.1 hrest with ⟨rfl, rfl⟩ | ⟨_, rest', rfl, rfl⟩
  · exact ⟨a, r, hs'.symm, by rw [add_comm]⟩
  exfalso
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hp
  have hbound := (F.durhamDist_le_four_mul_min_div hg hs hQ2 x p).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) hQ2)
  exact (hgap a b rest' (by rw [hs'])).not_ge
    ((hmin x p R (by rw [hR])).trans hbound)

/-- The Durham scale for the merge to `k` jets is infrared safe at hard events whose initial
pair distances are positive. At arbitrarily large cuts with beam distance equal to the cut,
the hard pseudojets have nonzero spatial norms through the reported merge. Each preceding
merge has distinct pseudojets and a unique closest pair. For inputs with at most `k`
particles the soft estimate suffices on its own. -/
theorem tendsto_durhamMergeScale_cons_of_uniqueMinPairs {s : Multiset V} {k : ℕ}
    (hpos : ∀ a b r, a ::ₘ b ::ₘ r = s → 0 < F.durhamDist Q2 a b)
    (hgood : ∃ᶠ B : ℝ in atTop, ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B)) (.init s) u →
      k < u.pseudojets.card →
        (∀ p ∈ u.pseudojets, F.spatialNorm p ≠ 0) ∧
          (k + 1 < u.pseudojets.card →
            u.pseudojets.Nodup ∧ F.IsDurhamMinPairUnique Q2 u.pseudojets)) :
    Tendsto (fun x => F.durhamMergeScale hg hs Q2 hQ2 k (x ::ₘ s)) (𝓝 0)
      (𝓝 (F.durhamMergeScale hg hs Q2 hQ2 k s)) := by
  classical
  let : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  rcases k.eq_zero_or_pos with rfl | hk
  · simpa only [durhamMergeScale_zero] using tendsto_const_nhds
  by_cases hs' : s.card ≤ k
  · exact F.tendsto_durhamMergeScale_cons hg hs Q2 hQ2 hs'
  have hc : k < s.card := Nat.lt_of_not_ge hs'
  have hs₀ : s ≠ 0 := by rintro rfl; simp at hc
  obtain ⟨B, hB, t, ht, _, _⟩ :=
    (hgood.and_eventually
      (F.eventually_exists_clusterHistory_durhamMergeScales hg hs Q2 hQ2 s)).exists
  let n := s.card - (k + 1)
  have hn : n < (F.durhamMergeScales hg hs Q2 hQ2 s).length := by
    rw [length_durhamMergeScales]
    dsimp [n]
    omega
  have hcard : n + k < (ClusterState.init s).pseudojets.card := by
    rw [ClusterState.init_pseudojets]
    dsimp [n]
    omega
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  -- Take a common neighbourhood for every choice of hard partner for the soft momentum.
  have hnear : ∀ᶠ x in 𝓝 (0 : V), ∀ p ∈ s.toFinset,
      ∀ (b : ℝ) (J : Multiset V) (u : ClusterState V) (ys : List ℝ),
        ClusterHistory (F.durhamMeasure hg hs Q2 hQ2 b) (eScheme V) (↑b)
          ⟨(x + p) ::ₘ s.erase p, J⟩ ys u →
        ∀ hys : n < ys.length, dist ys[n] (F.durhamMergeScales hg hs Q2 hQ2 s)[n] < ε := by
    refine (Filter.eventually_all_finset _).2 fun p hp => ?_
    let P : Multiset (V → V) := (fun x => x + p) ::ₘ (s.erase p).map (fun q _ => q)
    have hmap (x : V) : P.map (fun a => a x) = (x + p) ::ₘ s.erase p := by
      simp [P, Multiset.map_map]
    have hP : P.map (fun a => a 0) = (ClusterState.init s).pseudojets := by
      rw [hmap, zero_add, Multiset.cons_erase (Multiset.mem_toFinset.1 hp),
        ClusterState.init_pseudojets]
    have hlim : ∀ a ∈ P, Tendsto a (𝓝 0) (𝓝 (a 0)) := by
      intro a ha
      rcases Multiset.mem_cons.1 ha with rfl | ha
      · exact (continuous_id.add continuous_const).tendsto 0
      · obtain ⟨_, _, rfl⟩ := Multiset.mem_map.1 ha
        exact tendsto_const_nhds
    simpa only [hmap] using F.eventually_dist_getElem_durhamHistory hg hs Q2 hQ2
      ht hn hcard hB hP hlim hε
  filter_upwards [F.eventually_durhamDist_soft_lt Q2 hpos, hnear] with x hx hnear'
  have hxcard : k < (x ::ₘ s).card := by simp; omega
  -- The extra merge shifts the index of the requested scale by one.
  have hindex : (x ::ₘ s).card - (k + 1) = n + 1 := by simp [n]; omega
  have hlen : n + 1 < (F.durhamMergeScales hg hs Q2 hQ2 (x ::ₘ s)).length := by
    rw [← hindex, length_durhamMergeScales]
    simp
    omega
  obtain ⟨_, ⟨u, hu, _, _⟩⟩ :=
    (F.eventually_exists_clusterHistory_durhamMergeScales hg hs Q2 hQ2 (x ::ₘ s)).exists
  obtain ⟨a, b, r, ys, hr, hmin, _, hys, hy⟩ :=
    hu.exists_merge_of_ne_nil (fun _ => by simp) (by intro hnil; simp [hnil] at hlen)
  obtain ⟨p, R, hR, hmerge⟩ :=
    F.exists_soft_partner_of_durham_min hg hs Q2 hQ2
      (by simpa using hr) hs₀ hx (by simpa using hmin)
  have hp : p ∈ s := hR ▸ Multiset.mem_cons_self _ _
  have hR' : R = s.erase p := by rw [← hR, Multiset.erase_cons_head]
  rw [eScheme_merge, hmerge, hR'] at hy
  rw [F.durhamMergeScale_eq_getElem hg hs Q2 hQ2 hk hc,
    F.durhamMergeScale_eq_getElem hg hs Q2 hQ2 hk hxcard]
  simp only [hindex, hys, List.getElem_cons_succ]
  exact hnear' p (Multiset.mem_toFinset.2 hp) _ _ _ _ hy _

/-- Adding a soft momentum leaves the Durham three-to-two scale unchanged in the limit under
positive initial hard pair distances and nonzero hard spatial norms through the three-to-two
merge at arbitrarily large cuts. The earlier hard merges require distinct pseudojets and a
unique closest pair. -/
theorem tendsto_durhamY23_cons_of_uniqueMinPairs {s : Multiset V}
    (hpos : ∀ a b r, a ::ₘ b ::ₘ r = s → 0 < F.durhamDist Q2 a b)
    (hgood : ∃ᶠ B : ℝ in atTop, ∀ u,
      ReflTransGen (ClusterStep (F.durhamMeasure hg hs Q2 hQ2 B) (eScheme V) (↑B)) (.init s) u →
      2 < u.pseudojets.card →
        (∀ p ∈ u.pseudojets, F.spatialNorm p ≠ 0) ∧
          (3 < u.pseudojets.card → u.pseudojets.Nodup ∧ F.IsDurhamMinPairUnique Q2 u.pseudojets)) :
    Tendsto (fun x => F.durhamY23 hg hs Q2 hQ2 (x ::ₘ s)) (𝓝 0)
      (𝓝 (F.durhamY23 hg hs Q2 hQ2 s)) :=
  F.tendsto_durhamMergeScale_cons_of_uniqueMinPairs hg hs Q2 hQ2 hpos hgood

end EpsilonEridani.QFT.Jets.Frame
