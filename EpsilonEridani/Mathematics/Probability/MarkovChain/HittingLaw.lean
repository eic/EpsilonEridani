/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.PathLaw.Filtration
import TauCeti.Probability.Process.HittingTime.Basic

/-!
# First-entrance laws of Markov chains

After time zero, a first entrance at step `n + 1` consists of `n` transitions into the
complement followed by a transition into the target. Restricting the transition kernel to the
two sets gives the corresponding subprobability law of the endpoint. The proof uses
Tau Ceti's `markovChainLaw_dirac_preimage_shift_iterate` to condition on the first transition.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability

namespace EpsilonEridani

variable {α : Type*} [MeasurableSpace α] (κ : Kernel α α) [IsMarkovKernel κ]
  {A B : Set α}

omit [MeasurableSpace α] in
private lemma hittingAfter_succ_eq_of_notMem {ω : ℕ → α} (h : ω 1 ∉ A) :
    Function.hittingAfter ω A 1 = Function.hittingAfter ω A 2 := by
  symm
  refine Function.hittingAfter_eq_of_le_hittingAfter (by decide) (Function.le_hittingAfter ?_)
  intro j hj hjA
  have hj2 : 2 ≤ j := by
    by_contra! hj2
    obtain rfl : j = 1 := by omega
    exact h hjA
  exact WithTop.coe_le_coe.mpr hj2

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
      simp only [zero_add, mem_ofPred_eq, mem_preimage, mem_inter_iff]
      exact ⟨fun ⟨h, hb⟩ => ⟨hb, by
        have hmem := Function.hittingAfter_mem_of_ne_top
          (f := ω) (A := A) (t₀ := 1) (by simp [h])
        simpa [h] using hmem⟩, fun ⟨hb, ha⟩ => ⟨Function.hittingAfter_eq_start ha, hb⟩⟩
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
      have hshift := hittingAfter_coord_add A 1 1 ω
      have hmiss : Function.hittingAfter ω A 1 = ↑(n + 1 + 1) → ω 1 ∉ A :=
        fun h => Function.notMem_of_lt_hittingAfter le_rfl (by rw [h]; exact_mod_cast by omega)
      simp only [mem_ofPred_eq, mem_preimage, mem_inter_iff, mem_compl_iff, E,
        Function.iterate_one, shift_apply, zero_add]
      constructor
      · rintro ⟨ht, hb⟩
        refine ⟨⟨?_, hb⟩, hmiss ht⟩
        rw [hittingAfter_succ_eq_of_notMem (hmiss ht), hshift, Nat.cast_add] at ht
        simpa only [Function.iterate_one] using
          (WithTop.add_right_inj (WithTop.coe_ne_top (a := (1 : ℕ)))).mp ht
      · rintro ⟨⟨ht, hb⟩, hm⟩
        refine ⟨?_, hb⟩
        rw [hittingAfter_succ_eq_of_notMem hm, hshift, Function.iterate_one, ht,
          Nat.cast_add (n + 1) 1]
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

end EpsilonEridani
