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
import EpsilonEridani.Mathematics.Probability.Process.HittingTime
import Mathlib.Probability.Kernel.Composition.CompMap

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
`vetoLaw K G T`. If this law has mass one, first acceptance is almost surely finite.
For continuous rates with divergent integrated true intensity, the stopped scale has the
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
      (tendsto_integral_atBot_atTop_of_intervalIntegrable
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

/-- A trial is accepted when its uniform variate is at most the true-to-proposal rate ratio
at its proposed scale. -/
noncomputable def vetoAcceptSet (K G : ℝ → ℝ) : Set (ℝ × ℝ) :=
  AcceptReject.acceptSet (fun t => K t / G t) (fun _ => 1) 1

/-- Membership in the veto acceptance set is the acceptance inequality on the trial coordinates. -/
@[simp] theorem mem_vetoAcceptSet {p : ℝ × ℝ} :
    p ∈ vetoAcceptSet K G ↔ p.2 ≤ K p.1 / G p.1 := by
  simp [vetoAcceptSet]

/-- The veto acceptance set is measurable for measurable rates. -/
theorem measurableSet_vetoAcceptSet (hK : Measurable K) (hG : Measurable G) :
    MeasurableSet (vetoAcceptSet K G) :=
  AcceptReject.measurableSet_acceptSet 1 (hK.div hG) measurable_const

/-- The first trial `n ≥ 1` whose uniform variate is at most `K(t) / G(t)` at its
proposed scale `t`, or `⊤` if no trial is accepted. -/
noncomputable def vetoAcceptanceTime (K G : ℝ → ℝ) (ω : ℕ → ℝ × ℝ) : WithTop ℕ :=
  Function.hittingAfter ω (vetoAcceptSet K G) 1

/-- The first acceptance time is the first entrance into the veto acceptance set. -/
theorem vetoAcceptanceTime_def (ω : ℕ → ℝ × ℝ) :
    vetoAcceptanceTime K G ω = Function.hittingAfter ω (vetoAcceptSet K G) 1 :=
  (rfl)

/-- Time zero carries the initial state, so the first acceptance time is at least one. -/
theorem one_le_vetoAcceptanceTime (ω : ℕ → ℝ × ℝ) : 1 ≤ vetoAcceptanceTime K G ω := by
  rw [vetoAcceptanceTime_def]
  exact Function.start_le_hittingAfter ω (vetoAcceptSet K G) 1

/-- First acceptance at trial `n + 1` means that trials `1` through `n` were rejected and
trial `n + 1` was accepted. -/
theorem vetoAcceptanceTime_eq_coe_succ_iff (ω : ℕ → ℝ × ℝ) (n : ℕ) :
    vetoAcceptanceTime K G ω = ↑(n + 1) ↔
      (∀ k ∈ Icc 1 n, K (ω k).1 / G (ω k).1 < (ω k).2) ∧
        (ω (n + 1)).2 ≤ K (ω (n + 1)).1 / G (ω (n + 1)).1 := by
  have hhit : Function.hittingAfter ω (vetoAcceptSet K G) 1 = ↑(n + 1) ↔
      1 ≤ n + 1 ∧ (∀ k ∈ Ico 1 (n + 1), ω k ∉ vetoAcceptSet K G) ∧
        ω (n + 1) ∈ vetoAcceptSet K G := hittingAfter_eq_coe_iff
  rw [vetoAcceptanceTime_def, hhit]
  simp only [Nat.le_add_left, true_and, mem_Ico, mem_Icc, Nat.lt_succ_iff,
    mem_vetoAcceptSet, not_le]

/-- First acceptance is infinite exactly when every trial from step one onward is rejected. -/
theorem vetoAcceptanceTime_eq_top_iff (ω : ℕ → ℝ × ℝ) :
    vetoAcceptanceTime K G ω = ⊤ ↔ ∀ k ≥ 1, K (ω k).1 / G (ω k).1 < (ω k).2 := by
  simp only [vetoAcceptanceTime_def, Function.hittingAfter_eq_top_iff, mem_vetoAcceptSet, not_le]

/-- First acceptance is a stopping time for the filtration generated by the trials. -/
theorem isStoppingTime_vetoAcceptanceTime (hK : Measurable K) (hG : Measurable G) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ => ℝ × ℝ)) (vetoAcceptanceTime K G) :=
  Filtration.adapted_piLE.isStoppingTime_hittingAfter
    (measurableSet_vetoAcceptSet hK hG)

private lemma measurable_vetoStoppedScale (hK : Measurable K) (hG : Measurable G) :
    Measurable (stoppedValue (fun n (ω : ℕ → ℝ × ℝ) => (ω n).1)
      (vetoAcceptanceTime K G)) :=
  measurable_stoppedValue_of_countable (fun n => measurable_fst.comp (measurable_pi_apply n))
    (isStoppingTime_vetoAcceptanceTime hK hG).measurable'

/-- After `n` rejections followed by an acceptance, the first marginal of the composed
trial transitions is the veto branch kernel evaluated at the starting scale. -/
theorem fst_restrict_vetoTrialKernel_comp_pow_eq_prodMkRight_vetoBranchKernel
    (hK : Measurable K) (hG : Measurable G) (hGi : ∀ a b, IntervalIntegrable G volume a b)
    (hK0 : ∀ t, 0 ≤ K t) (hKG : ∀ t, K t ≤ G t) (n : ℕ) :
    ((vetoTrialKernel G).restrict (measurableSet_vetoAcceptSet hK hG) ∘ₖ
      (((vetoTrialKernel G).restrict (measurableSet_vetoAcceptSet hK hG).compl) ^ n)).fst =
      (vetoBranchKernel K G n).prodMkRight ℝ := by
  set a := (vetoTrialKernel G).restrict (measurableSet_vetoAcceptSet hK hG)
  set r := (vetoTrialKernel G).restrict (measurableSet_vetoAcceptSet hK hG).compl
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
  induction n with
  | zero => simpa only [pow_zero, ← Kernel.mul_def, mul_one, vetoBranchKernel_zero] using ha
  | succ n ih =>
    rw [pow_succ, Kernel.mul_def, ← Kernel.comp_assoc, Kernel.fst_comp, ih, vetoBranchKernel_succ]
    ext p s hs
    simp only [Kernel.comp_apply' _ _ _ hs, Kernel.prodMkRight_apply]
    rw [← Kernel.lintegral_fst r p ((vetoBranchKernel K G n).measurable_coe hs), hr,
      Kernel.prodMkRight_apply]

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
  simp only [vetoTrajectory_def, vetoAcceptanceTime_def]
  refine (Measure.map_map (f := fun ω : ℕ → ℝ × ℝ => ω (n + 1)) measurable_fst
    (measurable_pi_apply (n + 1))).symm.trans ?_
  rw [map_restrict_markovChainLaw_dirac_hittingAfter_eq_succ (vetoTrialKernel G)
      (measurableSet_vetoAcceptSet hK hG), ← Kernel.fst_apply,
    fst_restrict_vetoTrialKernel_comp_pow_eq_prodMkRight_vetoBranchKernel hK hG hGi hK0 hKG,
    Kernel.prodMkRight_apply]

/-- The law of the first accepted scale on the event that the veto algorithm accepts.
This version keeps the restriction to finite acceptance times explicitly. -/
theorem map_restrict_vetoTrajectory_stoppedValue_eq_vetoLaw
    (hK : Measurable K) (hG : Measurable G) (hGi : ∀ a b, IntervalIntegrable G volume a b)
    (hK0 : ∀ t, 0 ≤ K t) (hKG : ∀ t, K t ≤ G t) (T : ℝ) :
    ((vetoTrajectory G T).restrict {ω | vetoAcceptanceTime K G ω ≠ ⊤}).map
      (stoppedValue (fun n (ω : ℕ → ℝ × ℝ) => (ω n).1) (vetoAcceptanceTime K G)) =
      vetoLaw K G T := by
  have hm : Measurable (stoppedValue (fun n (ω : ℕ → ℝ × ℝ) => ω n)
      (vetoAcceptanceTime K G)) :=
    measurable_stoppedValue_of_countable measurable_pi_apply
      (isStoppingTime_vetoAcceptanceTime hK hG).measurable'
  have hτ : vetoAcceptanceTime K G = fun ω => Function.hittingAfter ω (vetoAcceptSet K G) 1 :=
    funext vetoAcceptanceTime_def
  have hfst :
      stoppedValue (fun n (ω : ℕ → ℝ × ℝ) => (ω n).1) (vetoAcceptanceTime K G) =
        Prod.fst ∘ stoppedValue (fun n ω => ω n) (vetoAcceptanceTime K G) :=
    stoppedValue_comp Prod.fst
  rw [hfst, ← Measure.map_map measurable_fst hm, vetoTrajectory_def, hτ,
    map_restrict_markovChainLaw_dirac_stoppedValue_hittingAfter (vetoTrialKernel G)
      (measurableSet_vetoAcceptSet hK hG),
    Kernel.sum_apply, Measure.map_sum measurable_fst.aemeasurable, vetoLaw_def, Kernel.sum_apply]
  congr 1
  funext n
  rw [← Kernel.fst_apply,
    fst_restrict_vetoTrialKernel_comp_pow_eq_prodMkRight_vetoBranchKernel hK hG hGi hK0 hKG,
    Kernel.prodMkRight_apply]

/-- The veto algorithm accepts almost surely if the sum of its finite-acceptance branches
has mass one. -/
theorem ae_vetoAcceptanceTime_ne_top_of_isProbabilityMeasure
    (hK : Measurable K) (hG : Measurable G) (hGi : ∀ a b, IntervalIntegrable G volume a b)
    (hK0 : ∀ t, 0 ≤ K t) (hKG : ∀ t, K t ≤ G t) {T : ℝ}
    [IsProbabilityMeasure (vetoLaw K G T)] :
    ∀ᵐ ω ∂vetoTrajectory G T, vetoAcceptanceTime K G ω ≠ ⊤ := by
  have hlaw := map_restrict_vetoTrajectory_stoppedValue_eq_vetoLaw hK hG hGi hK0 hKG T
  have hτ := (isStoppingTime_vetoAcceptanceTime hK hG).measurable'
  have hmeas : MeasurableSet {ω | vetoAcceptanceTime K G ω ≠ ⊤} :=
    (measurableSet_eq_fun hτ measurable_const).compl
  have hmass := congrArg (fun μ : Measure ℝ => μ univ) hlaw
  rw [Measure.map_apply (measurable_vetoStoppedScale hK hG)
      MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ, measure_univ] at hmass
  exact (mem_ae_iff_prob_eq_one hmeas).2 hmass

/-- When the veto law has mass one and equals `μ`, the scale at first acceptance has law `μ`
under the full trajectory measure. -/
theorem hasLaw_stoppedValue_vetoAcceptanceTime_of_isProbabilityMeasure
    (hK : Measurable K) (hG : Measurable G) (hGi : ∀ a b, IntervalIntegrable G volume a b)
    (hK0 : ∀ t, 0 ≤ K t) (hKG : ∀ t, K t ≤ G t) {T : ℝ}
    [IsProbabilityMeasure (vetoLaw K G T)] {μ : Measure ℝ} (hμ : vetoLaw K G T = μ) :
    HasLaw (stoppedValue (fun n (ω : ℕ → ℝ × ℝ) => (ω n).1) (vetoAcceptanceTime K G)) μ
      (vetoTrajectory G T) := by
  refine ⟨(measurable_vetoStoppedScale hK hG).aemeasurable, ?_⟩
  have hlaw := map_restrict_vetoTrajectory_stoppedValue_eq_vetoLaw hK hG hGi hK0 hKG T
  rwa [Measure.restrict_eq_self_of_ae_mem
    (ae_vetoAcceptanceTime_ne_top_of_isProbabilityMeasure hK hG hGi hK0 hKG), hμ] at hlaw

end Trajectory

/-- For continuous rates `0 ≤ K ≤ G`, the veto algorithm accepts after finitely many
trials almost surely when the integrated true intensity diverges as the scale falls. -/
theorem ae_vetoAcceptanceTime_ne_top (hK : Continuous K) (hG : Continuous G)
    (hK0 : ∀ t, 0 ≤ K t) (hKG : ∀ t, K t ≤ G t) {T : ℝ}
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    ∀ᵐ ω ∂(@vetoTrajectory G
      (isMarkovKernel_vetoTrialKernel_of_le_of_tendsto hK hG hK0 hKG hdiv) T),
      vetoAcceptanceTime K G ω ≠ ⊤ := by
  let := isMarkovKernel_vetoTrialKernel_of_le_of_tendsto hK hG hK0 hKG hdiv
  let := isProbabilityMeasure_vetoLaw hK hG hK0 hKG hdiv
  exact ae_vetoAcceptanceTime_ne_top_of_isProbabilityMeasure hK.measurable hG.measurable
    hG.intervalIntegrable hK0 hKG

/-- For continuous rates `0 ≤ K ≤ G` with divergent integrated true intensity, the
scale at first acceptance has the Sudakov emission law of the true rate. -/
theorem hasLaw_stoppedValue_vetoAcceptanceTime (hK : Continuous K) (hG : Continuous G)
    (hK0 : ∀ t, 0 ≤ K t) (hKG : ∀ t, K t ≤ G t) {T : ℝ}
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    HasLaw (stoppedValue (fun n (ω : ℕ → ℝ × ℝ) => (ω n).1) (vetoAcceptanceTime K G))
      (emissionLaw K T) (@vetoTrajectory G
        (isMarkovKernel_vetoTrialKernel_of_le_of_tendsto hK hG hK0 hKG hdiv) T) := by
  let := isMarkovKernel_vetoTrialKernel_of_le_of_tendsto hK hG hK0 hKG hdiv
  let := isProbabilityMeasure_vetoLaw hK hG hK0 hKG hdiv
  exact hasLaw_stoppedValue_vetoAcceptanceTime_of_isProbabilityMeasure hK.measurable hG.measurable
    hG.intervalIntegrable hK0 hKG (vetoLaw_apply hK hG hK0 hKG T)

end EpsilonEridani.QFT.Shower
