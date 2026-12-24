/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.Process.StoppedValue
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# First-entrance laws of Markov chains

After time zero, a first entrance at step `n + 1` consists of `n` transitions into the
complement followed by a transition into the target. Restricting the transition kernel to the
two sets gives the corresponding subprobability law of the endpoint. The proof uses
Tau Ceti's `markovChainLaw_dirac_preimage_shift_iterate` to condition on the first transition.
Summing these endpoint laws gives the stopped-state law on the event of finite entrance.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace EpsilonEridani

variable {α : Type*} [MeasurableSpace α] (κ : Kernel α α) [IsMarkovKernel κ]
  {A B : Set α}

omit [MeasurableSpace α] in
private lemma hittingAfter_one_eq_one_iff {ω : ℕ → α} :
    Function.hittingAfter ω A 1 = ↑(1 : ℕ) ↔ ω 1 ∈ A := by
  refine ⟨fun h => ?_, Function.hittingAfter_eq_start⟩
  have hmem := Function.hittingAfter_mem_of_ne_top
    (f := ω) (A := A) (t₀ := 1) (by simp [h])
  simpa [h] using hmem

omit [MeasurableSpace α] in
private lemma hittingAfter_one_eq_succ_succ_iff {ω : ℕ → α} (n : ℕ) :
    Function.hittingAfter ω A 1 = ↑(n + 1 + 1) ↔
      ω 1 ∉ A ∧ Function.hittingAfter (shift α ω) A 1 = ↑(n + 1) := by
  have hshift := hittingAfter_coord_add A 1 1 ω
  rw [Function.iterate_one] at hshift
  have hstep (hm : ω 1 ∉ A) : Function.hittingAfter ω A 1 =
      Function.hittingAfter (shift α ω) A 1 + ↑(1 : ℕ) :=
    (hittingAfter_succ_of_notMem (u := fun j (w : ℕ → α) => w j) (m := 1) hm).symm.trans hshift
  constructor
  · intro ht
    have hm : ω 1 ∉ A :=
      Function.notMem_of_lt_hittingAfter le_rfl (by rw [ht]; exact_mod_cast by omega)
    rw [hstep hm, Nat.cast_add] at ht
    exact ⟨hm, (WithTop.add_right_inj (WithTop.coe_ne_top (a := (1 : ℕ)))).mp ht⟩
  · rintro ⟨hm, ht⟩
    rw [hstep hm, ht, Nat.cast_add (n + 1) 1]

/-- The state at the first entrance after time zero, restricted to paths whose entrance
occurs at step `n + 1`, has the law of `n` transitions into the complement followed by
one transition into the target. -/
theorem markovChainLaw_dirac_hittingAfter_eq_succ (hA : MeasurableSet A) (hB : MeasurableSet B)
    (n : ℕ) (x : α) :
    markovChainLaw (Measure.dirac x) κ
        {ω | Function.hittingAfter ω A 1 = ↑(n + 1) ∧ ω (n + 1) ∈ B} =
      ((κ.restrict hA) ∘ₖ ((κ.restrict hA.compl) ^ n)) x B := by
  induction n generalizing x with
  | zero =>
    have hevent : {ω : ℕ → α | Function.hittingAfter ω A 1 = ↑(0 + 1 : ℕ) ∧
        ω (0 + 1) ∈ B} = (fun ω : ℕ → α => ω 1) ⁻¹' (B ∩ A) := by
      ext ω
      simp only [zero_add, mem_ofPred_eq, mem_preimage, mem_inter_iff,
        hittingAfter_one_eq_one_iff, and_comm]
    rw [hevent, ← Measure.map_apply (measurable_pi_apply 1) (hB.inter hA),
      markovChainLaw_dirac_map_eval_one, pow_zero, ← Kernel.mul_def, mul_one,
      Kernel.restrict_apply' _ _ _ hB]
  | succ n ih =>
    -- After rejecting step one, the shifted path must first enter at step n + 1.
    let E : Set (ℕ → α) :=
      {ω | Function.hittingAfter ω A 1 = ↑(n + 1) ∧ ω (n + 1) ∈ B}
    have hE : MeasurableSet E := (measurableSet_eq_fun
      (measurable_hittingAfter_coord hA 1) measurable_const).inter
      (hB.preimage (measurable_pi_apply (n + 1)))
    have hevent : {ω : ℕ → α | Function.hittingAfter ω A 1 = ↑(n + 1 + 1) ∧
        ω (n + 1 + 1) ∈ B} = (shift α)^[1] ⁻¹' (E ∩ (fun ω => ω 0) ⁻¹' Aᶜ) := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_compl_iff, E,
        Function.iterate_one, shift_apply, zero_add, hittingAfter_one_eq_succ_succ_iff]
      tauto
    -- Condition on the first state and retain only transitions into the complement.
    rw [hevent, markovChainLaw_dirac_preimage_shift_iterate κ 1
      (hE.inter (hA.compl.preimage (measurable_pi_apply 0))), pow_one,
      pow_succ, Kernel.mul_def, ← Kernel.comp_assoc, Kernel.comp_apply' _ _ _ hB,
      Kernel.restrict_apply]
    rw [← lintegral_indicator hA.compl]
    apply lintegral_congr
    intro y
    have hae := markovChainLaw_dirac_ae_apply_zero_mem_iff κ hA.compl y
    by_cases hy : y ∈ Aᶜ
    · rw [indicator_of_mem hy, ← ih]
      exact measure_congr (hae.mono fun ω h => by
        simp only [mem_inter_iff, mem_preimage, h.mpr hy, and_true, E])
    · rw [indicator_of_notMem hy]
      exact (measure_congr (t := ∅) (hae.mono fun ω h => by
        simp only [mem_inter_iff, mem_preimage, mt h.mp hy, and_false, mem_empty_iff_false])).trans
        measure_empty

/-- On paths that enter the target after time zero, the stopped state has the sum of the
laws for each possible number of transitions into the complement before the entrance. -/
theorem map_restrict_markovChainLaw_dirac_stoppedValue_hittingAfter
    (hA : MeasurableSet A) (x : α) :
    ((markovChainLaw (Measure.dirac x) κ).restrict
        {ω | Function.hittingAfter ω A 1 ≠ ⊤}).map
        (stoppedValue (fun n (ω : ℕ → α) => ω n) (fun ω => Function.hittingAfter ω A 1)) =
      (Kernel.sum fun n : ℕ => κ.restrict hA ∘ₖ ((κ.restrict hA.compl) ^ n)) x := by
  let τ : (ℕ → α) → WithTop ℕ := fun ω => Function.hittingAfter ω A 1
  let E (n : ℕ) := τ ⁻¹' {↑(n + 1)}
  change ((markovChainLaw (Measure.dirac x) κ).restrict {ω | τ ω ≠ ⊤}).map
    (stoppedValue (fun n ω => ω n) τ) = _
  have hτ : Measurable τ := measurable_hittingAfter_coord hA 1
  have hE (n : ℕ) : MeasurableSet (E n) :=
    (measurableSet_singleton _).preimage hτ
  have hdisj : Pairwise (fun i j => Disjoint (E i) (E j)) :=
    (pairwise_disjoint_fiber τ).comp_of_injective
      (fun _ _ h => Nat.add_right_cancel (WithTop.coe_injective h))
  have hunion : {ω | τ ω ≠ ⊤} = ⋃ n, E n := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, E, mem_preimage, mem_singleton_iff]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
      have hle : (1 : WithTop ℕ) ≤ τ ω := Function.start_le_hittingAfter ω A 1
      rw [← hn, WithTop.one_le_coe] at hle
      exact ⟨n - 1, by rw [Nat.sub_add_cancel hle]; exact hn.symm⟩
    · rintro ⟨n, hn⟩
      exact hn.trans_ne WithTop.coe_ne_top
  rw [hunion, Measure.restrict_iUnion hdisj hE, Measure.map_sum
    (measurable_stoppedValue_of_countable measurable_pi_apply hτ).aemeasurable, Kernel.sum_apply]
  congr 1
  funext n
  calc
    _ = ((markovChainLaw (Measure.dirac x) κ).restrict (E n)).map (fun ω => ω (n + 1)) := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem (hE n)] with ω hω
      exact stoppedValue_of_eq hω
    _ = _ := by
      ext s hs
      rw [Measure.map_apply (measurable_pi_apply _) hs,
        Measure.restrict_apply (hs.preimage (measurable_pi_apply _)), inter_comm]
      have hevent : E n ∩ (fun ω : ℕ → α => ω (n + 1)) ⁻¹' s =
          {ω | Function.hittingAfter ω A 1 = ↑(n + 1) ∧ ω (n + 1) ∈ s} := by
        ext ω
        simp only [E, τ, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      rw [hevent, markovChainLaw_dirac_hittingAfter_eq_succ κ hA hs n x]

end EpsilonEridani
