/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.WithDensity
public import EpsilonEridani.Mathematics.Probability.AcceptReject
public import EpsilonEridani.QFT.Shower.Emission.Scale
public import TauCeti.MeasureTheory.Measure.Mixture.Basic
public import TauCeti.Probability.Kernel.Composition.Power
import EpsilonEridani.Mathematics.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The law of the veto algorithm

The veto algorithm samples the Sudakov emission law `emissionLaw K T` of a kernel `K` through an
overestimate `G ≥ K` whose emission law can be sampled directly. From the current scale `T` it
proposes a scale `s` from `emissionLaw G T`, draws an independent standard uniform variate `u`,
and accepts `s` when `u ≤ K s / G s`; on rejection it repeats from `s`, the rejected scale, not
from `T`. This file proves that the kernel-composition model of the algorithm, summed over the
number of rejections, has law `emissionLaw K T`, for every continuous overestimate `G ≥ K ≥ 0` of a
continuous kernel. In `QFT/Shower/FirstAcceptance.lean`,
`EpsilonEridani.QFT.Shower.hasLaw_stoppedValue_vetoAcceptanceTime` proves that this is the law
of the scale at first acceptance when the integrated true intensity diverges.

The algorithm is written as a composition of Markov kernels on the scales, in the sense of
`ProbabilityTheory.Kernel.comp`. One trial from the scale `T` splits the proposal law
`emissionLaw G T` into an accepted part and a rejected part. Both are instances of
`thinnedKernel G h`, the kernel whose value at `T` has density `h t * sudakov G t T` on the scales
below `T`: the accepted part is `thinnedKernel G K` and the rejected part is
`thinnedKernel G (G - K)`. That these are the two halves of the trial — the
acceptance–rejection trial `AcceptReject.trialLaw` with proposal `emissionLaw G T`, restricted to
its acceptance event `u ≤ K s / G s` and to the complement — is
`thinnedKernel_apply_eq_fst_restrict_trialLaw_acceptSet` and
`thinnedKernel_sub_apply_eq_fst_restrict_trialLaw_acceptSet_compl`. These one-trial statements
need only a measurable, locally integrable overestimate. Then

* the power `thinnedKernel G (G - K) ^ n`, in the composition monoid of kernels, composes `n`
  rejected trials: its value at `T` models the law of the `n`-th rejected scale on the event that
  the first `n` trials are all rejected;
* `vetoBranchKernel K G n` follows those with one accepted trial: its value at `T` models the law
  of the accepted scale on the event that exactly `n` proposals are rejected before it;
* `vetoLaw K G` sums `vetoBranchKernel K G n` over the number of rejections `n`, modelling the law
  of the accepted scale on the event that the algorithm stops.

In `QFT/Shower/FirstAcceptance.lean`, `EpsilonEridani.QFT.Shower.vetoTrajectory` constructs
the trial process.
`EpsilonEridani.QFT.Shower.map_restrict_vetoTrajectory_stoppedValue_eq_vetoLaw` identifies
`vetoLaw` with the law of its stopped scale on the finite-acceptance event.

The densities of these kernels are the terms of the veto series (`thinnedKernel_sub_pow_succ_apply`,
`vetoBranchKernel_apply`): with exactly `n` rejections, the accepted scale `t` has density
`K t * vetoWeight (∫ G) (∫ G - ∫ K) n`, the integrals running from `t` to `T`. This is where the
measure-theoretic content of the algorithm lives: composing one rejected trial after another
produces exactly the recursion `OrderedSimplex.orderedProdIntegral_succ` of the ordered integral of
`G - K`, since the Sudakov factors of adjacent scale intervals multiply (`sudakov_mul_sudakov`), and
`vetoWeight_eq_ordered` evaluates that ordered integral. Summing over `n` by `sudakov_veto_eq` gives
the main theorem, `vetoLaw_apply`: the sum over `n` of the composed-trial kernels is
`emissionLaw K T`, the overestimate `G` having dropped out. When the integrated kernel diverges as
the scale falls, that sum is a probability measure (`isProbabilityMeasure_vetoLaw`): the masses of
the branches with `n` rejections add up to one, so `vetoLaw K G T` has no defect.

The densities take both kernels continuous, which is what the ordered-integral identity
`EpsilonEridani.OrderedSimplex.orderedProdIntegral_eq` needs, with `0 ≤ K ≤ G` at every scale.
The identification with `emissionLaw` for a merely measurable kernel under a measurable
overestimate with a primitive remains open. For continuous rates with divergent integrated true
intensity, `EpsilonEridani.QFT.Shower.ae_vetoAcceptanceTime_ne_top` in
`QFT/Shower/FirstAcceptance.lean` proves almost-sure termination of the trajectory.

## Main definitions

* `EpsilonEridani.QFT.Shower.thinnedKernel`: the kernel with density `h t * sudakov G t T`
  below `T`.
* `EpsilonEridani.QFT.Shower.vetoBranchKernel`, `EpsilonEridani.QFT.Shower.vetoLaw`: `n` rejected
  trials followed by an accepted one, and the sum over `n`.

## Main results

* `EpsilonEridani.QFT.Shower.isMarkovKernel_thinnedKernel_self`: the proposal step is a Markov
  kernel when the integral of its rate diverges.
* `EpsilonEridani.QFT.Shower.thinnedKernel_apply_eq_fst_restrict_trialLaw_acceptSet` and
  `EpsilonEridani.QFT.Shower.thinnedKernel_sub_apply_eq_fst_restrict_trialLaw_acceptSet_compl`:
  the accepted and the rejected part of one trial.
* `EpsilonEridani.QFT.Shower.thinnedKernel_sub_pow_succ_apply` and
  `EpsilonEridani.QFT.Shower.vetoBranchKernel_apply`: their densities, through `vetoWeight`.
* `EpsilonEridani.QFT.Shower.vetoLaw_apply`: **the sum over the number of rejections of the
  composed-trial kernels is the Sudakov emission law of the true kernel, for every continuous
  overestimate `G ≥ K ≥ 0` of a continuous kernel.**
* `EpsilonEridani.QFT.Shower.isProbabilityMeasure_vetoLaw`: the masses of the branches with `n`
  rejections add up to one when the integrated kernel diverges.

## References

* T. Sjöstrand, *A model for initial state parton showers*, Phys. Lett. B 157 (1985) 321, for
  the veto algorithm.
* S. Plätzer and M. Sjödahl, *The Sudakov veto algorithm reloaded*, Eur. Phys. J. Plus 127
  (2012) 26, for its proof by summing over the number of rejections, the route taken here.
-/

public section

open MeasureTheory Measure Set Filter ProbabilityTheory TauCeti.Probability

open scoped ENNReal

namespace EpsilonEridani

namespace QFT

namespace Shower

/-! ### One trial -/

private theorem measurable_uncurry_thinnedDensity {G h : ℝ → ℝ}
    (hGi : ∀ a b, IntervalIntegrable G volume a b) (hh : Measurable h) :
    Measurable (Function.uncurry fun T t =>
      (Iic T).indicator (fun t => ENNReal.ofReal (h t * sudakov G t T)) t) := by
  have heq : (Function.uncurry fun T t =>
      (Iic T).indicator (fun t => ENNReal.ofReal (h t * sudakov G t T)) t) =
      {p : ℝ × ℝ | p.2 ≤ p.1}.indicator
        fun p => ENNReal.ofReal (h p.2 * Function.uncurry (sudakov G) p.swap) := by
    funext ⟨T, t⟩
    simp [indicator_apply]
  rw [heq]
  refine Measurable.indicator ?_ (measurableSet_le measurable_snd measurable_fst)
  exact ENNReal.measurable_ofReal.comp ((hh.comp measurable_snd).mul
    ((continuous_uncurry_sudakov hGi).measurable.comp measurable_swap))

/-- The kernel on the scales whose value at `T` has density `h t * sudakov G t T` against
Lebesgue measure on the scales `t ≤ T`. For `h = G` it is the Sudakov emission law of `G`
(`thinnedKernel_self`); for `0 ≤ h ≤ G` it is the part of that law kept when a proposal `t` is
retained with probability `h t / G t`
(`thinnedKernel_apply_eq_fst_restrict_trialLaw_acceptSet`). -/
noncomputable def thinnedKernel (G h : ℝ → ℝ) : Kernel ℝ ℝ :=
  (Kernel.const ℝ volume).withDensity fun T t =>
    (Iic T).indicator (fun t => ENNReal.ofReal (h t * sudakov G t T)) t

theorem thinnedKernel_def (G h : ℝ → ℝ) :
    thinnedKernel G h = (Kernel.const ℝ volume).withDensity fun T t =>
      (Iic T).indicator (fun t => ENNReal.ofReal (h t * sudakov G t T)) t :=
  (rfl)

/-- `thinnedKernel G h` is s-finite: it has a finite density against the s-finite kernel
`Kernel.const ℝ volume`. -/
instance (G h : ℝ → ℝ) : IsSFiniteKernel (thinnedKernel G h) := by
  rw [thinnedKernel_def]
  exact Kernel.IsSFiniteKernel.withDensity _ fun _ t =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (indicator_le_self _ _ t)

variable {K G h : ℝ → ℝ}

/-- The value of `thinnedKernel G h` at the scale `T`: the density `h t * sudakov G t T` on the
scales below `T`. -/
theorem thinnedKernel_apply (hGi : ∀ a b, IntervalIntegrable G volume a b) (hh : Measurable h)
    (T : ℝ) :
    thinnedKernel G h T =
      (volume.restrict (Iic T)).withDensity fun t => ENNReal.ofReal (h t * sudakov G t T) := by
  rw [thinnedKernel_def, Kernel.withDensity_apply _ (measurable_uncurry_thinnedDensity hGi hh),
    Kernel.const_apply, withDensity_indicator measurableSet_Iic]

/-- The kernel thinned to the full rate `G` is the Sudakov emission law of `G`: the proposal
law of the veto algorithm. -/
theorem thinnedKernel_self (hGm : Measurable G) (hGi : ∀ a b, IntervalIntegrable G volume a b)
    (T : ℝ) : thinnedKernel G G T = emissionLaw G T := by
  rw [thinnedKernel_apply hGi hGm, emissionLaw_def]

/-- The kernel thinned to the full rate is a Markov kernel, for a measurable, non-negative and
locally integrable rate whose integral diverges as the scale falls. Divergence of the integral up
to one scale `T` is enough. -/
theorem isMarkovKernel_thinnedKernel_self (hGm : Measurable G)
    (hGi : ∀ a b, IntervalIntegrable G volume a b) (hG0 : ∀ t, 0 ≤ G t) {T : ℝ}
    (hdiv : Tendsto (fun t => ∫ s in t..T, G s) atBot atTop) :
    IsMarkovKernel (thinnedKernel G G) := by
  refine ⟨fun S => ?_⟩
  rw [thinnedKernel_self hGm hGi]
  exact isProbabilityMeasure_emissionLaw (fun t _ => hG0 t) (fun t _ => hGi t S)
    (tendsto_integral_atBot_atTop_of_intervalIntegrable (fun t _ => hGi t T) (hGi T S) hdiv)

/-- Thinning the Sudakov emission law of `K` by the excess `c K - K` of the overestimate `c K`
scales it by `c - 1`. -/
theorem thinnedKernel_const_mul_sub (hKm : Measurable K)
    (hKi : ∀ a b, IntervalIntegrable K volume a b) (c T : ℝ) (hK0 : ∀ t ≤ T, 0 ≤ K t) :
    thinnedKernel K (fun t => c * K t - K t) T = ENNReal.ofReal (c - 1) • emissionLaw K T := by
  have hS : Measurable fun t => sudakov K t T :=
    (continuous_sudakov_of_intervalIntegrable hKi T).measurable
  rw [thinnedKernel_apply hKi (by fun_prop), emissionLaw_def, ← withDensity_smul _ (by fun_prop)]
  refine withDensity_congr_ae (ae_restrict_of_forall_mem measurableSet_Iic fun t ht => ?_)
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul' (mul_sudakov_nonneg (hK0 t ht) T)]
  dsimp only
  congr 1
  ring

/-- The mass `thinnedKernel G h T` gives to a measurable set. -/
theorem thinnedKernel_apply' (hGi : ∀ a b, IntervalIntegrable G volume a b) (hh : Measurable h)
    (T : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    thinnedKernel G h T s = ∫⁻ t in s ∩ Iic T, ENNReal.ofReal (h t * sudakov G t T) := by
  rw [thinnedKernel_apply hGi hh, withDensity_apply _ hs, Measure.restrict_restrict hs]

/-- The mass `thinnedKernel G h T` gives to a measurable set `s` is at most the integral of `h`
over the scales of `s` below `T`, for a non-negative rate `G`: the Sudakov factor `sudakov G t T`
is at most one. -/
theorem thinnedKernel_apply_le (hGi : ∀ a b, IntervalIntegrable G volume a b) (hh : Measurable h)
    (T : ℝ) (hG0 : ∀ t ≤ T, 0 ≤ G t) {s : Set ℝ} (hs : MeasurableSet s) :
    thinnedKernel G h T s ≤ ∫⁻ t in s ∩ Iic T, ENNReal.ofReal (h t) := by
  rw [thinnedKernel_apply' hGi hh T hs]
  refine setLIntegral_mono' (hs.inter measurableSet_Iic) fun t ht =>
    ENNReal.ofReal_le_ofReal_iff'.2 ?_
  rcases le_total 0 (h t) with hh0 | hh0
  · exact Or.inl (mul_le_of_le_one_right hh0
      (sudakov_le_one (intervalIntegral.integral_nonneg ht.2 fun u hu => hG0 u hu.2)))
  · exact Or.inr (mul_nonpos_of_nonpos_of_nonneg hh0 (sudakov_pos G t T).le)

/-- The density identities of the two halves of a trial: for `0 ≤ k ≤ g`, thinning the rate `g`
by the acceptance fraction `min (k / g) 1` leaves `k`, and by the rejection fraction
`min (1 - k / g) 1` leaves `g - k`. -/
private theorem mul_min_div_one {k g : ℝ} (hk : 0 ≤ k) (hkg : k ≤ g) :
    g * min (k / g) 1 = k ∧ g * min (1 - k / g) 1 = g - k := by
  rcases (hk.trans hkg).eq_or_lt with hg0 | hgpos
  · have hk0 : k = 0 := le_antisymm (hg0 ▸ hkg) hk
    simp [hk0, ← hg0]
  · rw [min_eq_left ((div_le_one hgpos).2 hkg),
      min_eq_left (sub_le_self _ (div_nonneg hk hgpos.le))]
    constructor <;> field_simp

/-- **The accepted part of one trial.** Propose `s` from the Sudakov emission law of the
overestimate `G`, draw an independent standard uniform variate `u`, and accept when
`u ≤ K s / G s`: the acceptance–rejection trial `AcceptReject.trialLaw` with proposal
`emissionLaw G T` and acceptance ratio `K / G`. The accepted trials, projected to their proposal,
form `thinnedKernel G K T`. -/
theorem thinnedKernel_apply_eq_fst_restrict_trialLaw_acceptSet (hK : Measurable K)
    (hGm : Measurable G)
    (hGi : ∀ a b, IntervalIntegrable G volume a b) (hK0 : ∀ t, 0 ≤ K t) (hKG : ∀ t, K t ≤ G t)
    (T : ℝ) :
    thinnedKernel G K T = ((AcceptReject.trialLaw (emissionLaw G T) fun _ => 1).restrict
      (AcceptReject.acceptSet (fun t => K t / G t) (fun _ => 1) 1)).fst := by
  have hS : Measurable fun t => sudakov G t T :=
    (continuous_sudakov_of_intervalIntegrable hGi T).measurable
  rw [AcceptReject.fst_restrict_trialLaw_acceptSet (f := fun t => K t / G t) one_pos
      (hK.div hGm) measurable_const, emissionLaw_def,
    ← withDensity_mul _ (by fun_prop) (by fun_prop), thinnedKernel_apply hGi hK]
  congr 1
  funext t
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (mul_sudakov_nonneg ((hK0 t).trans (hKG t)) T),
    mul_one, div_one, mul_right_comm, (mul_min_div_one (hK0 t) (hKG t)).1]

/-- **The rejected part of one trial.** The trials of
`thinnedKernel_apply_eq_fst_restrict_trialLaw_acceptSet` outside the acceptance event, those with
`K s / G s < u`, projected to their proposal, form `thinnedKernel G (G - K) T`. -/
theorem thinnedKernel_sub_apply_eq_fst_restrict_trialLaw_acceptSet_compl (hK : Measurable K)
    (hGm : Measurable G)
    (hGi : ∀ a b, IntervalIntegrable G volume a b) (hK0 : ∀ t, 0 ≤ K t) (hKG : ∀ t, K t ≤ G t)
    (T : ℝ) :
    thinnedKernel G (fun t => G t - K t) T =
      ((AcceptReject.trialLaw (emissionLaw G T) fun _ => 1).restrict
        (AcceptReject.acceptSet (fun t => K t / G t) (fun _ => 1) 1)ᶜ).fst := by
  have hS : Measurable fun t => sudakov G t T :=
    (continuous_sudakov_of_intervalIntegrable hGi T).measurable
  rw [AcceptReject.fst_restrict_trialLaw_acceptSet_compl (f := fun t => K t / G t) one_pos
      (hK.div hGm) measurable_const, emissionLaw_def,
    ← withDensity_mul _ (by fun_prop) (by fun_prop),
    thinnedKernel_apply hGi (hGm.fun_sub hK)]
  congr 1
  funext t
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (mul_sudakov_nonneg ((hK0 t).trans (hKG t)) T),
    div_one, mul_right_comm, (mul_min_div_one (hK0 t) (hKG t)).2]

/-! ### Composing trials -/

/-- The veto algorithm with exactly `n` rejections: `n` rejected trials, the `n`-th power
`thinnedKernel G (G - K) ^ n` of the rejected part of a trial in the composition monoid of kernels,
followed by an accepted one. The value at `T` is the kernel-composition model of the law of the
accepted scale on the event that exactly `n` proposals from `T` are rejected before it. -/
noncomputable def vetoBranchKernel (K G : ℝ → ℝ) (n : ℕ) : Kernel ℝ ℝ :=
  thinnedKernel G K ∘ₖ (thinnedKernel G (fun t => G t - K t) ^ n)

/-- The kernel-composition model of the law of the scale accepted by the veto algorithm with true
kernel `K` and overestimate `G`, started from the scale `T`, on the event that the algorithm
stops: the sum over the number of rejections of `vetoBranchKernel K G n`. -/
noncomputable def vetoLaw (K G : ℝ → ℝ) : Kernel ℝ ℝ :=
  Kernel.sum (vetoBranchKernel K G)

theorem vetoBranchKernel_def (K G : ℝ → ℝ) (n : ℕ) :
    vetoBranchKernel K G n = thinnedKernel G K ∘ₖ (thinnedKernel G (fun t => G t - K t) ^ n) :=
  (rfl)

theorem vetoLaw_def (K G : ℝ → ℝ) : vetoLaw K G = Kernel.sum (vetoBranchKernel K G) :=
  (rfl)

/-- `vetoBranchKernel K G n` is s-finite: it composes s-finite kernels. -/
instance (K G : ℝ → ℝ) (n : ℕ) : IsSFiniteKernel (vetoBranchKernel K G n) := by
  rw [vetoBranchKernel_def]
  infer_instance

/-- `vetoLaw K G` is s-finite: it is a countable sum of s-finite kernels. -/
instance (K G : ℝ → ℝ) : IsSFiniteKernel (vetoLaw K G) := by
  rw [vetoLaw_def]
  infer_instance

/-- With no rejection, the veto algorithm keeps the first proposal when it is accepted. -/
@[simp]
theorem vetoBranchKernel_zero (K G : ℝ → ℝ) : vetoBranchKernel K G 0 = thinnedKernel G K := by
  rw [vetoBranchKernel_def, pow_zero]
  exact Kernel.comp_id _

/-- The branch with one more rejection first takes a rejected transition, then the
branch with `n` rejections. -/
theorem vetoBranchKernel_succ (K G : ℝ → ℝ) (n : ℕ) :
    vetoBranchKernel K G (n + 1) =
      vetoBranchKernel K G n ∘ₖ thinnedKernel G (fun t => G t - K t) := by
  rw [vetoBranchKernel_def, vetoBranchKernel_def, pow_succ, Kernel.mul_def, Kernel.comp_assoc]

/-! ### The densities of the composed trials

The composition of trials is computed with the ordered integral
`OrderedSimplex.orderedProdIntegral (fun s => G s - K s) T n t` of the excess rate, which is
`vetoWeight` once the Sudakov factor of `G` is put in front (`vetoWeight_eq_ordered`). -/

section Densities

open OrderedSimplex

variable (hK : Continuous K) (hG : Continuous G) (hK0 : ∀ t, 0 ≤ K t) (hKG : ∀ t, K t ≤ G t)

/-- The Sudakov factors of a rejected scale `u` and of the trial that follows it combine over
`t ≤ u ≤ T`, leaving the integrand `x * p` of `orderedProdIntegral_succ` times a factor that does
not depend on `u`. -/
private theorem ofReal_mul_sudakov_mul_ofReal_mul_sudakov (hG : Continuous G) {x p y : ℝ}
    (hx : 0 ≤ x) (hp : 0 ≤ p) (hy : 0 ≤ y) (t u T : ℝ) :
    ENNReal.ofReal (x * (sudakov G u T * p)) * ENNReal.ofReal (y * sudakov G t u) =
      ENNReal.ofReal (y * sudakov G t T) * ENNReal.ofReal (x * p) := by
  rw [← ENNReal.ofReal_mul (mul_nonneg hx (mul_nonneg (sudakov_pos G u T).le hp)),
    ← ENNReal.ofReal_mul (mul_nonneg hy (sudakov_pos G t T).le),
    ← sudakov_mul_sudakov (hG.intervalIntegrable t u) (hG.intervalIntegrable u T)]
  congr 1
  ring

include hK hG hKG in
/-- **One more trial.** A rejected scale distributed with the density of `n + 1` rejections,
followed by one trial whose kept part has rate `h`, gives the density
`h t * sudakov G t T * orderedProdIntegral (G - K) T (n + 1) t`: integrating out the rejected
scale `u` between `t` and `T` is one step of the recursion `orderedProdIntegral_succ`. -/
private theorem bind_thinnedKernel {h : ℝ → ℝ} (hh : Continuous h) (hh0 : ∀ t, 0 ≤ h t)
    (T : ℝ) (n : ℕ) :
    ((volume.restrict (Iic T)).withDensity fun u => ENNReal.ofReal
        ((G u - K u) * (sudakov G u T * orderedProdIntegral (fun s => G s - K s) T n u))).bind
      (thinnedKernel G h) =
    (volume.restrict (Iic T)).withDensity fun t => ENNReal.ofReal
        (h t * (sudakov G t T * orderedProdIntegral (fun s => G s - K s) T (n + 1) t)) := by
  set P := orderedProdIntegral (fun s => G s - K s) T n
  have hP : Continuous P := continuous_orderedProdIntegral (hG.fun_sub hK) T n
  have hGi : ∀ a b, IntervalIntegrable G volume a b := fun a b => hG.intervalIntegrable a b
  -- Each trial has a density against Lebesgue measure, so the mixture has the integrated one.
  have hker : ∀ u, thinnedKernel G h u = volume.withDensity
      ((Iic u).indicator fun t => ENNReal.ofReal (h t * sudakov G t u)) := fun u => by
    rw [thinnedKernel_def, Kernel.withDensity_apply _
      (measurable_uncurry_thinnedDensity hGi hh.measurable), Kernel.const_apply]
  rw [funext hker,
    Measure.bind_withDensity _ _ (measurable_uncurry_thinnedDensity hGi hh.measurable).aemeasurable]
  conv_rhs => rw [← withDensity_indicator measurableSet_Iic]
  congr 1
  funext t
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (measurable_uncurry_thinnedDensity hGi hh.measurable).of_uncurry_right]
  -- The trial from `u` reaches `t` only for `t ≤ u ≤ T`.
  have hind : ∀ u, ((fun u => ENNReal.ofReal ((G u - K u) * (sudakov G u T * P u))) *
      fun u => (Iic u).indicator (fun t => ENNReal.ofReal (h t * sudakov G t u)) t) u =
      (Ici t).indicator (fun u => ENNReal.ofReal ((G u - K u) * (sudakov G u T * P u)) *
        ENNReal.ofReal (h t * sudakov G t u)) u := fun u => by
    by_cases htu : t ≤ u <;> simp [indicator_apply, htu]
  simp_rw [hind]
  rw [lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    Ici_inter_Iic]
  by_cases htT : t ≤ T
  · have hpt : ∀ u ∈ Icc t T, ENNReal.ofReal ((G u - K u) * (sudakov G u T * P u)) *
        ENNReal.ofReal (h t * sudakov G t u) = ENNReal.ofReal (h t * sudakov G t T) *
          ENNReal.ofReal ((G u - K u) * P u) := fun u hu =>
      ofReal_mul_sudakov_mul_ofReal_mul_sudakov hG (sub_nonneg.2 (hKG u))
        (orderedProdIntegral_nonneg hu.2 (fun s _ => sub_nonneg.2 (hKG s)) n)
        (hh0 t) t u T
    rw [setLIntegral_congr_fun measurableSet_Icc hpt,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_orderedProdIntegral_succ (hG.fun_sub hK) htT (fun s _ => sub_nonneg.2 (hKG s)),
      ← ENNReal.ofReal_mul (mul_nonneg (hh0 t) (sudakov_pos G t T).le), mul_assoc,
      indicator_of_mem (show t ∈ Iic T from htT)]
  · rw [Icc_eq_empty htT, Measure.restrict_empty, lintegral_zero_measure,
      indicator_of_notMem (show t ∉ Iic T from htT)]

include hK hG hKG in
/-- The density of `n + 1` rejected trials, through the ordered integral of the excess rate. -/
private theorem thinnedKernel_sub_pow_succ_apply_orderedProdIntegral (T : ℝ) (n : ℕ) :
    (thinnedKernel G (fun t => G t - K t) ^ (n + 1)) T =
      (volume.restrict (Iic T)).withDensity fun t => ENNReal.ofReal ((G t - K t) *
        (sudakov G t T * orderedProdIntegral (fun s => G s - K s) T n t)) := by
  induction n generalizing T with
  | zero =>
    rw [zero_add, pow_one,
      thinnedKernel_apply (fun a b => hG.intervalIntegrable a b) (hG.fun_sub hK).measurable]
    simp
  | succ n ih =>
    rw [add_comm (n + 1) 1, Kernel.pow_add, pow_one, Kernel.comp_apply, ih,
      bind_thinnedKernel hK hG hKG (hG.fun_sub hK) (fun t => sub_nonneg.2 (hKG t))]

include hK hG hK0 hKG in
/-- The density of the accepted scale after exactly `n` rejections, through the ordered integral
of the excess rate. -/
private theorem vetoBranchKernel_apply_orderedProdIntegral (T : ℝ) (n : ℕ) :
    vetoBranchKernel K G n T = (volume.restrict (Iic T)).withDensity fun t =>
      ENNReal.ofReal (K t * (sudakov G t T * orderedProdIntegral (fun s => G s - K s) T n t)) := by
  cases n with
  | zero =>
    rw [vetoBranchKernel_zero, thinnedKernel_apply (fun a b => hG.intervalIntegrable a b)
      hK.measurable]
    simp
  | succ n =>
    rw [vetoBranchKernel_def, Kernel.comp_apply,
      thinnedKernel_sub_pow_succ_apply_orderedProdIntegral hK hG hKG,
      bind_thinnedKernel hK hG hKG hK hK0]

include hK hG hKG in
/-- **The composite of `n + 1` rejected trials.** The `(n + 1)`-th power of the rejected part of a
trial, the model of the law of the last rejected scale on the event that the first `n + 1` trials
from `T` are all rejected, has density `(G t - K t) * vetoWeight (∫ G) (∫ G - ∫ K) n` at the scale
`t` below `T`, the integrals running from `t` to `T`. -/
theorem thinnedKernel_sub_pow_succ_apply (T : ℝ) (n : ℕ) :
    (thinnedKernel G (fun t => G t - K t) ^ (n + 1)) T =
      (volume.restrict (Iic T)).withDensity fun t =>
      ENNReal.ofReal ((G t - K t) *
        vetoWeight (∫ s in t..T, G s) ((∫ s in t..T, G s) - ∫ s in t..T, K s) n) := by
  rw [thinnedKernel_sub_pow_succ_apply_orderedProdIntegral hK hG hKG]
  simp_rw [vetoWeight_eq_ordered hK hG]

include hK hG hK0 hKG in
/-- **The composite of exactly `n` rejections and one acceptance.** `vetoBranchKernel K G n`, the
model of the law of the accepted scale on the event that exactly `n` proposals from `T` are
rejected, has density `K t * vetoWeight (∫ G) (∫ G - ∫ K) n` at the scale `t` below `T`, the
integrals running from `t` to `T`: the `n`-th term of the veto series of `sudakov_veto_eq`, times
the true kernel. -/
theorem vetoBranchKernel_apply (T : ℝ) (n : ℕ) :
    vetoBranchKernel K G n T = (volume.restrict (Iic T)).withDensity fun t =>
      ENNReal.ofReal (K t *
        vetoWeight (∫ s in t..T, G s) ((∫ s in t..T, G s) - ∫ s in t..T, K s) n) := by
  rw [vetoBranchKernel_apply_orderedProdIntegral hK hG hK0 hKG]
  simp_rw [vetoWeight_eq_ordered hK hG]

include hK hG hKG in
/-- **Summing the veto series under a rate.** For a measurable rate `h`, non-negative below `T`,
the measures with densities `h t * vetoWeight (∫ G) (∫ G - ∫ K) n` below `T`, the integrals running
from `t` to `T`, add up over `n` to `thinnedKernel K h T`, of density `h t * sudakov K t T`: the
series `sudakov_veto_eq` summed under the factor `h t`. With `h = K` it gives the law of the
accepted scale (`vetoLaw_apply`), with `h = G - K` the intensity of the rejected ones. -/
theorem sum_withDensity_vetoWeight {h : ℝ → ℝ} (hh : Measurable h) (T : ℝ)
    (hh0 : ∀ t ≤ T, 0 ≤ h t) :
    Measure.sum (fun n => (volume.restrict (Iic T)).withDensity fun t => ENNReal.ofReal (h t *
      vetoWeight (∫ s in t..T, G s) ((∫ s in t..T, G s) - ∫ s in t..T, K s) n)) =
      thinnedKernel K h T := by
  have hmeas : ∀ n, Measurable fun t => ENNReal.ofReal (h t *
      vetoWeight (∫ s in t..T, G s) ((∫ s in t..T, G s) - ∫ s in t..T, K s) n) := by
    intro n
    have hGc := continuous_integral_lower hG T
    have hKc := continuous_integral_lower hK T
    fun_prop
  rw [← withDensity_tsum hmeas,
    thinnedKernel_apply (fun a b => hK.intervalIntegrable a b) hh]
  refine withDensity_congr_ae (ae_restrict_of_forall_mem measurableSet_Iic fun t ht => ?_)
  have hd : 0 ≤ (∫ s in t..T, G s) - ∫ s in t..T, K s := by
    rw [← intervalIntegral.integral_sub (hG.intervalIntegrable _ _) (hK.intervalIntegrable _ _)]
    exact intervalIntegral.integral_nonneg ht fun s _ => sub_nonneg.2 (hKG s)
  rw [ENNReal.tsum_apply, ← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (hh0 t ht) (vetoWeight_nonneg hd n))
      ((vetoWeight_summable _ _).mul_left _),
    tsum_mul_left, sudakov_veto_eq]

include hK hG hK0 hKG in
/-- **The kernel-composition model of the veto algorithm has the Sudakov emission law of the true
kernel.** For continuous kernels with `0 ≤ K ≤ G`, the sum over the number of rejections of the
composed-trial kernels `vetoBranchKernel K G n` at `T` is `emissionLaw K T`, independently of
the overestimate `G`. In `QFT/Shower/FirstAcceptance.lean`,
`EpsilonEridani.QFT.Shower.hasLaw_stoppedValue_vetoAcceptanceTime` gives the corresponding
law at first acceptance when the integrated true intensity diverges. -/
theorem vetoLaw_apply (T : ℝ) : vetoLaw K G T = emissionLaw K T := by
  rw [vetoLaw_def, Kernel.sum_apply]
  simp_rw [vetoBranchKernel_apply hK hG hK0 hKG T]
  rw [sum_withDensity_vetoWeight hK hG hKG hK.measurable T fun t _ => hK0 t,
    thinnedKernel_self hK.measurable (fun a b => hK.intervalIntegrable a b)]

include hK hG hK0 hKG in
/-- **`vetoLaw K G T` has no defect** when the integrated kernel diverges as the
scale falls: the masses of the branches with `n` rejections then add up to one, so `vetoLaw K G T`
is a probability measure. In `QFT/Shower/FirstAcceptance.lean`,
`EpsilonEridani.QFT.Shower.ae_vetoAcceptanceTime_ne_top` uses this result to prove the
trajectory accepts almost surely. -/
theorem isProbabilityMeasure_vetoLaw {T : ℝ}
    (hdiv : Tendsto (fun t => ∫ s in t..T, K s) atBot atTop) :
    IsProbabilityMeasure (vetoLaw K G T) := by
  rw [vetoLaw_apply hK hG hK0 hKG]
  exact isProbabilityMeasure_emissionLaw_of_continuousOn hK.continuousOn (fun t _ => hK0 t) hdiv

include hK hG hK0 hKG in
/-- `vetoLaw K G T` has total mass at most one, whether or not the integrated kernel diverges as
the scale falls. -/
theorem vetoLaw_apply_univ_le_one (T : ℝ) : vetoLaw K G T univ ≤ 1 := by
  rw [vetoLaw_apply hK hG hK0 hKG]
  exact emissionLaw_univ_le_one (fun t _ => hK0 t)
    fun t _ => hK.intervalIntegrable t T

end Densities

end Shower

end QFT

end EpsilonEridani
