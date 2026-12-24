/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.Shower.Veto
public import TauCeti.Probability.Process.MarkovChain
public import Mathlib.Probability.Process.HittingTime
import EpsilonEridani.Mathematics.MeasureTheory.Integral.IntervalIntegral.Basic
import EpsilonEridani.Mathematics.Probability.MarkovChain.HittingLaw

/-!
# The veto algorithm stopped at first acceptance

Each transition draws a Sudakov proposal from the current scale and an independent uniform
variate. The new proposal is the current scale for the next trial. The first-entrance time
into the acceptance set stops this trajectory. Time zero carries the initial scale, so the
first trial is at time one.

The trajectory uses Tau Ceti's `markovChainLaw`, the Ionescu–Tulcea law of a homogeneous
chain. The path events with a given number of rejections recover the branches of
`vetoBranchKernel`. With probability-valued proposals and measurable rates `0 ≤ K ≤ G`
with locally integrable `G`, the stopped scale on the finite-acceptance event has law
`vetoLaw K G T`. When both rates are continuous and the integrated true intensity diverges
as the scale falls, first acceptance is almost surely finite and the stopped scale has the
Sudakov law `emissionLaw K T`.

See T. Sjöstrand, *A model for initial state parton showers*, Phys. Lett. B 157 (1985) 321,
and S. Plätzer and M. Sjödahl, *The Sudakov veto algorithm reloaded*,
Eur. Phys. J. Plus 127 (2012) 26.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability

namespace EpsilonEridani.QFT.Shower

/-- A transition from a state `(t, u)` proposes a new scale from `thinnedKernel G G t`
and draws a fresh independent standard uniform variate. For measurable, locally integrable
`G`, the proposal law is `emissionLaw G t` by `vetoTrialKernel_apply`. -/
noncomputable def vetoTrialKernel (G : ℝ → ℝ) : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  ((thinnedKernel G G) ×ₖ Kernel.const ℝ (uniformMeasure 0 1)).prodMkRight ℝ

/-- The trial kernel is the product of the proposal kernel and the uniform kernel,
with input given by the current scale. -/
theorem vetoTrialKernel_def (G : ℝ → ℝ) :
    vetoTrialKernel G =
      ((thinnedKernel G G) ×ₖ Kernel.const ℝ (uniformMeasure 0 1)).prodMkRight ℝ :=
  (rfl)

variable {K G : ℝ → ℝ}

/-- The transition out of a state is the acceptance–rejection trial law with a Sudakov
proposal from the state's scale. -/
theorem vetoTrialKernel_apply (hGm : Measurable G)
    (hGi : ∀ a b, IntervalIntegrable G volume a b) (p : ℝ × ℝ) :
    vetoTrialKernel G p = AcceptReject.trialLaw (emissionLaw G p.1) (fun _ => 1) := by
  rw [vetoTrialKernel_def, Kernel.prodMkRight_apply, Kernel.prod_apply, Kernel.const_apply,
    thinnedKernel_self hGm hGi, AcceptReject.trialLaw_one]

/-- Probability-valued emission laws give a Markov transition kernel for the veto trials. -/
theorem isMarkovKernel_vetoTrialKernel (hGm : Measurable G)
    (hGi : ∀ a b, IntervalIntegrable G volume a b)
    (hprob : ∀ t, IsProbabilityMeasure (emissionLaw G t)) :
    IsMarkovKernel (vetoTrialKernel G) := by
  constructor
  intro p
  have := hprob p.1
  rw [vetoTrialKernel_apply hGm hGi]
  infer_instance

/-- A continuous non-negative proposal intensity gives probability-valued proposals
when its integral diverges as the scale falls. -/
theorem isMarkovKernel_vetoTrialKernel_of_tendsto (hG : Continuous G)
    (hG0 : ∀ t, 0 ≤ G t) {T : ℝ}
    (hdiv : Tendsto (fun t => ∫ s in t..T, G s) atBot atTop) :
    IsMarkovKernel (vetoTrialKernel G) :=
  isMarkovKernel_vetoTrialKernel hG.measurable hG.intervalIntegrable fun U =>
    isProbabilityMeasure_emissionLaw_of_continuousOn hG.continuousOn (fun t _ => hG0 t)
      (tendsto_integral_atBot_atTop_of_upper
        (fun t _ => hG.intervalIntegrable t T) (hG.intervalIntegrable T U) hdiv)

/-- A continuous proposal intensity dominating a continuous non-negative true intensity
gives probability-valued proposals when the integral of the true intensity diverges. -/
theorem isMarkovKernel_vetoTrialKernel_of_le_of_tendsto (hK : Continuous K) (hG : Continuous G)
    (hK0 : ∀ t, 0 ≤ K t) (hKG : ∀ t, K t ≤ G t) {T : ℝ}
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    IsMarkovKernel (vetoTrialKernel G) :=
  isMarkovKernel_vetoTrialKernel_of_tendsto hG (fun t => (hK0 t).trans (hKG t))
    (tendsto_integral_atBot_atTop_mono
      (fun t _ => hK.intervalIntegrable t T) (fun t _ => hG.intervalIntegrable t T)
      (fun t _ => hKG t) hdiv)

variable (K) in
/-- The first trial `n ≥ 1` whose uniform variate is at most `K(t) / G(t)` at its
proposed scale `t`, or `⊤` if no trial is accepted. -/
noncomputable def vetoAcceptanceTime (G : ℝ → ℝ) (ω : ℕ → ℝ × ℝ) : WithTop ℕ :=
  Function.hittingAfter ω (AcceptReject.acceptSet (fun t => K t / G t) (fun _ => 1) 1) 1

/-- Acceptance first occurs when the observed trial belongs to the acceptance set. -/
theorem vetoAcceptanceTime_def (ω : ℕ → ℝ × ℝ) :
    vetoAcceptanceTime K G ω = Function.hittingAfter ω
      (AcceptReject.acceptSet (fun t => K t / G t) (fun _ => 1) 1) 1 :=
  (rfl)

/-- First acceptance is a stopping time for the filtration generated by the trials. -/
theorem isStoppingTime_vetoAcceptanceTime (hK : Measurable K) (hG : Measurable G) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => ℝ × ℝ)) (vetoAcceptanceTime K G) :=
  Filtration.adapted_piLE.isStoppingTime_hittingAfter
    (AcceptReject.measurableSet_acceptSet 1 (hK.div hG) measurable_const)

private lemma measurable_vetoStoppedScale (hK : Measurable K) (hG : Measurable G) :
    Measurable (stoppedValue (fun n (ω : ℕ → ℝ × ℝ) => (ω n).1)
      (vetoAcceptanceTime K G)) :=
  measurable_stoppedValue_of_countable (fun n => measurable_fst.comp (measurable_pi_apply n))
    (isStoppingTime_vetoAcceptanceTime hK hG).measurable'

private theorem prodMkRight_comp_eq_comp_fst {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (η : Kernel β δ) (κ : Kernel α (β × γ)) :
    η.prodMkRight γ ∘ₖ κ = η ∘ₖ κ.fst := by
  ext x s hs
  rw [Kernel.comp_apply' _ _ _ hs, Kernel.comp_apply' _ _ _ hs, Kernel.fst_eq,
    Kernel.lintegral_map _ measurable_fst _ (η.measurable_coe hs)]
  simp only [Kernel.prodMkRight_apply']

/-- After `n` rejections followed by an acceptance, the first marginal of the composed
trial transitions is the veto branch kernel evaluated at the starting scale. -/
theorem fst_restrict_vetoTrialKernel_comp_pow_eq_vetoBranchKernel
    (hK : Measurable K) (hG : Measurable G) (hGi : ∀ a b, IntervalIntegrable G volume a b)
    (hK0 : ∀ t, 0 ≤ K t) (hKG : ∀ t, K t ≤ G t) (n : ℕ) :
    let A := AcceptReject.acceptSet (fun t => K t / G t) (fun _ => 1) 1
    let hA : MeasurableSet A :=
      AcceptReject.measurableSet_acceptSet 1 (hK.div hG) measurable_const
    ((vetoTrialKernel G).restrict hA ∘ₖ (((vetoTrialKernel G).restrict hA.compl) ^ n)).fst =
      (vetoBranchKernel K G n).prodMkRight ℝ := by
  intro A hA
  let a := (vetoTrialKernel G).restrict hA
  let r := (vetoTrialKernel G).restrict hA.compl
  have ha : a.fst = (thinnedKernel G K).prodMkRight ℝ := by
    ext p : 1
    rw [Kernel.fst_apply, Kernel.restrict_apply, Kernel.prodMkRight_apply,
      vetoTrialKernel_apply hG hGi]
    exact (thinnedKernel_apply_eq_fst_restrict_trialLaw_acceptSet hK hG hGi hK0 hKG p.1).symm
  have hr : r.fst = (thinnedKernel G (fun t => G t - K t)).prodMkRight ℝ := by
    ext p : 1
    rw [Kernel.fst_apply, Kernel.restrict_apply, Kernel.prodMkRight_apply,
      vetoTrialKernel_apply hG hGi]
    exact (thinnedKernel_sub_apply_eq_fst_restrict_trialLaw_acceptSet_compl
      hK hG hGi hK0 hKG p.1).symm
  change (a ∘ₖ (r ^ n)).fst = _
  induction n with
  | zero => simpa only [pow_zero, ← Kernel.mul_def, mul_one, vetoBranchKernel_zero] using ha
  | succ n ih =>
    rw [pow_succ, Kernel.mul_def, ← Kernel.comp_assoc, Kernel.fst_comp, ih,
      prodMkRight_comp_eq_comp_fst, hr]
    have hsucc : vetoBranchKernel K G (n + 1) =
        vetoBranchKernel K G n ∘ₖ thinnedKernel G (fun t => G t - K t) := by
      rw [vetoBranchKernel_def, vetoBranchKernel_def, pow_succ, Kernel.mul_def, Kernel.comp_assoc]
    rw [hsucc]
    ext p s hs
    simp only [Kernel.comp_apply' _ _ _ hs, Kernel.prodMkRight_apply]

section Trajectory

variable [IsMarkovKernel (vetoTrialKernel G)]

variable (G) in
/-- The trajectory of successive proposals and uniform variates, started at scale `T`.
The time-zero variate is ignored. -/
noncomputable def vetoTrajectory (T : ℝ) : Measure (ℕ → ℝ × ℝ) :=
  markovChainLaw (Measure.dirac (T, 0)) (vetoTrialKernel G)

/-- The trajectory starts at the prescribed state and uses the veto transition at each step. -/
theorem vetoTrajectory_def (T : ℝ) :
    vetoTrajectory G T = markovChainLaw (Measure.dirac (T, 0)) (vetoTrialKernel G) :=
  (rfl)

/-- The trial trajectory is a probability measure. -/
instance (T : ℝ) : IsProbabilityMeasure (vetoTrajectory G T) := by
  rw [vetoTrajectory_def]
  infer_instance

/-- The proposal at the first acceptance, restricted to trajectories with exactly `n`
rejections, has the kernel-composition law of that branch. -/
theorem map_restrict_vetoTrajectory_vetoAcceptanceTime_eq_vetoBranchKernel
    (hK : Measurable K) (hG : Measurable G)
    (hGi : ∀ a b, IntervalIntegrable G volume a b) (hK0 : ∀ t, 0 ≤ K t)
    (hKG : ∀ t, K t ≤ G t) (T : ℝ) (n : ℕ) :
    ((vetoTrajectory G T).restrict {ω | vetoAcceptanceTime K G ω = ↑(n + 1)}).map
        (fun ω => (ω (n + 1)).1) = vetoBranchKernel K G n T := by
  let A := AcceptReject.acceptSet (fun t => K t / G t) (fun _ => 1) 1
  have hA : MeasurableSet A :=
    AcceptReject.measurableSet_acceptSet 1 (hK.div hG) measurable_const
  ext s hs
  have hm : Measurable fun ω : ℕ → ℝ × ℝ => (ω (n + 1)).1 := by fun_prop
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hs.preimage hm),
    inter_comm, vetoTrajectory_def]
  have hevent : {ω | vetoAcceptanceTime K G ω = ↑(n + 1)} ∩
      (fun ω : ℕ → ℝ × ℝ => (ω (n + 1)).1) ⁻¹' s =
      {ω | Function.hittingAfter ω A 1 = ↑(n + 1) ∧ ω (n + 1) ∈ Prod.fst ⁻¹' s} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, vetoAcceptanceTime_def, A]
  rw [hevent, markovChainLaw_dirac_hittingAfter_eq_succ (vetoTrialKernel G) hA
    (hs.preimage measurable_fst)]
  rw [← Kernel.map_apply' _ measurable_fst (T, 0) hs, ← Kernel.fst_eq,
    fst_restrict_vetoTrialKernel_comp_pow_eq_vetoBranchKernel hK hG hGi hK0 hKG,
    Kernel.prodMkRight_apply]

/-- The law of the first accepted scale on the event that the veto algorithm accepts.
This version keeps the restriction to finite acceptance times explicitly. -/
theorem map_restrict_vetoTrajectory_stoppedValue (hK : Measurable K) (hG : Measurable G)
    (hGi : ∀ a b, IntervalIntegrable G volume a b) (hK0 : ∀ t, 0 ≤ K t)
    (hKG : ∀ t, K t ≤ G t) (T : ℝ) :
    ((vetoTrajectory G T).restrict {ω | vetoAcceptanceTime K G ω ≠ ⊤}).map
      (stoppedValue (fun n (ω : ℕ → ℝ × ℝ) => (ω n).1) (vetoAcceptanceTime K G)) =
      vetoLaw K G T := by
  let A := AcceptReject.acceptSet (fun t => K t / G t) (fun _ => 1) 1
  have hA : MeasurableSet A :=
    AcceptReject.measurableSet_acceptSet 1 (hK.div hG) measurable_const
  have hm : Measurable (stoppedValue (fun n (ω : ℕ → ℝ × ℝ) => ω n)
      (vetoAcceptanceTime K G)) :=
    measurable_stoppedValue_of_countable measurable_pi_apply
      (isStoppingTime_vetoAcceptanceTime hK hG).measurable'
  change ((vetoTrajectory G T).restrict {ω | vetoAcceptanceTime K G ω ≠ ⊤}).map
    (Prod.fst ∘ stoppedValue (fun n ω => ω n) (vetoAcceptanceTime K G)) = _
  rw [← Measure.map_map measurable_fst hm, vetoTrajectory_def]
  change (((markovChainLaw (Measure.dirac (T, 0)) (vetoTrialKernel G)).restrict
    {ω | Function.hittingAfter ω A 1 ≠ ⊤}).map
      (stoppedValue (fun n (ω : ℕ → ℝ × ℝ) => ω n)
        (fun ω => Function.hittingAfter ω A 1))).map Prod.fst = _
  rw [map_restrict_markovChainLaw_dirac_stoppedValue_hittingAfter (vetoTrialKernel G) hA,
    Kernel.sum_apply, Measure.map_sum measurable_fst.aemeasurable, vetoLaw_def, Kernel.sum_apply]
  congr 1
  funext n
  rw [← Kernel.fst_apply,
    fst_restrict_vetoTrialKernel_comp_pow_eq_vetoBranchKernel hK hG hGi hK0 hKG,
    Kernel.prodMkRight_apply]

/-- For continuous rates `0 ≤ K ≤ G`, the veto algorithm accepts after finitely many
trials almost surely when the integrated true intensity diverges as the scale falls. -/
theorem ae_vetoAcceptanceTime_ne_top (hK : Continuous K) (hG : Continuous G)
    (hK0 : ∀ t, 0 ≤ K t) (hKG : ∀ t, K t ≤ G t) {T : ℝ}
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    ∀ᵐ ω ∂vetoTrajectory G T, vetoAcceptanceTime K G ω ≠ ⊤ := by
  have hlaw := map_restrict_vetoTrajectory_stoppedValue hK.measurable hG.measurable
    (fun a b => hG.intervalIntegrable a b) hK0 hKG T
  have hprob := isProbabilityMeasure_vetoLaw hK hG hK0 hKG hdiv
  have hτ := (isStoppingTime_vetoAcceptanceTime hK.measurable hG.measurable).measurable'
  have hmeas : MeasurableSet {ω | vetoAcceptanceTime K G ω ≠ ⊤} :=
    (measurableSet_eq_fun hτ measurable_const).compl
  have hmass := congrArg (fun μ : Measure ℝ => μ univ) hlaw
  rw [Measure.map_apply (measurable_vetoStoppedScale hK.measurable hG.measurable)
      MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, measure_univ] at hmass
  exact (mem_ae_iff_prob_eq_one hmeas).2 hmass

/-- For continuous rates `0 ≤ K ≤ G` with divergent integrated true intensity, the
scale at first acceptance has the Sudakov emission law of the true rate. -/
theorem hasLaw_stoppedValue_vetoAcceptanceTime (hK : Continuous K) (hG : Continuous G)
    (hK0 : ∀ t, 0 ≤ K t) (hKG : ∀ t, K t ≤ G t) {T : ℝ}
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    HasLaw (stoppedValue (fun n (ω : ℕ → ℝ × ℝ) => (ω n).1) (vetoAcceptanceTime K G))
      (emissionLaw K T) (vetoTrajectory G T) := by
  refine ⟨(measurable_vetoStoppedScale hK.measurable hG.measurable).aemeasurable, ?_⟩
  have hlaw := map_restrict_vetoTrajectory_stoppedValue hK.measurable hG.measurable
    (fun a b => hG.intervalIntegrable a b) hK0 hKG T
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_vetoAcceptanceTime_ne_top hK hG hK0 hKG hdiv),
    vetoLaw_apply hK hG hK0 hKG] at hlaw

end Trajectory

end EpsilonEridani.QFT.Shower
