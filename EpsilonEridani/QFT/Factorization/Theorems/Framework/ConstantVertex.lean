/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Theorems.Framework.Hadronic
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Integrals.Reciprocal
import EpsilonEridani.Mathematics.MeasureTheory.Integral.ProdExtensions
import EpsilonEridani.SpaceAndTime.Space.Integrals.BasicExtensions

/-!
# Collinear factorisation fails for a constant hadron vertex

The passage from partonic to hadronic factorisation (`SoftHadronVertex.factorizesToAllOrders`)
assumes that the vertex by which a hadron couples to its partons falls off with the virtuality and
the transverse momentum of the parton. This module shows that the assumption cannot be dropped. It
evaluates one parton model for two kinds of vertex. For a soft vertex the hadronic observable
factorises. A nonzero constant vertex, as of a point-like hadron, is not soft
(`not_softHadronVertex_const`). The observable is then finite at each hard scale `Q` but grows with
the logarithm of `Q`. It does not factorise with order-zero coefficient functionals that do not
depend on the scale and densities that obey an evolution equation whose kernels start at order one
in the coupling. The hard scattering, the propagators and the phase space are the same in both
cases, so the difference is due to the vertex alone.

In the model a hadron of light-like momentum `P` emits a scalar parton of momentum fraction `ξ`,
virtuality `k²` and transverse momentum `kT`. The two propagators of the parton, in the amplitude
and in its conjugate, give the factor `1 / (k² - m²)²`. What remains of the hadron has invariant
mass squared `-((1 - ξ) k² + kT²) / ξ`, which must not be negative, so that `kT² ≤ -(1 - ξ) k²` and
the virtuality is spacelike. The hard scattering is the Born term `e² δ(1 - z)`, cut off at
`|k²| ≤ Q²`. The cut is a correction of relative order `(|k²| + kT²) / Q²`, which the partonic
theorem allows. At fixed virtuality the integral over `kT` gives the area `π (1 - ξ) |k²|` of a
disc, and `∫ d|k²| |k²| / (|k²| + m²)²` diverges logarithmically unless the vertex cuts it off.

## Main definitions

* `spectatorWeight m k2 kT ξ`: the propagators and the phase space of the parton.
* `virtualityCutChargeSq e a Q`: the squared charge of a parton in the state `a`, cut off at
  virtuality `Q²`.
* `spectatorModel e m V`: the observable on a hadron with vertices `V`.

## Main results

* `SoftHadronVertex.factorizesToAllOrders_spectatorModel`: for vertices of fall-off power at least
  two the observable factorises, with a remainder suppressed by two powers of `Λ / Q`.
* `setIntegral_spectatorWeight`: the density of the partons with virtuality up to `Q²`, for a
  constant vertex of unit norm, is `π (1 - ξ) (log (1 + Q² / m²) - Q² / (Q² + m²))`.
* `spectatorModel_const_zero_order`, `tendsto_spectatorModel_const_sub_log`: the observable for
  constant vertices, and its growth with `log (Q² / m²)`.
* `not_factorizesToAllOrders_spectatorModel_const_of_isBigO`: for constant vertices the observable
  does not factorise when the factorised expression is bounded at order zero.
* `not_factorizesToAllOrders_spectatorModel_const`: in particular the conclusion of
  `SoftHadronVertex.factorizesToAllOrders_spectatorModel` fails.
* `not_factorizesToAllOrders_spectatorModel_const_of_hasDerivWithinAt`: nor does the observable
  factorise with densities that evolve, above some scale, with kernels starting at order one in the
  coupling, when the order-zero coefficient functionals do not depend on the scale there.

## Implementation notes

The integral over parton states that defines the density in the factorised expression diverges for a
constant vertex, and the Bochner integral then has the value zero. The failure does not rest on this
convention, since `not_factorizesToAllOrders_spectatorModel_const_of_isBigO` excludes all
coefficient functionals and densities whose order-zero convolution at `x` stays bounded in `Q`.

The density of the quarks in a photon has a logarithm of this origin at order zero. Its evolution
equation has an inhomogeneous term of order zero in the strong coupling, so it is not of the form
assumed here.

## References

* J. C. Collins, D. E. Soper and G. Sterman, *Factorization of hard processes in QCD*,
  Adv. Ser. Direct. High Energy Phys. 5 (1989) 1, §§1–4.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 6.
* E. Witten, *Anomalous cross section for photon-photon scattering in gauge theories*,
  Nucl. Phys. B 120 (1977) 189, for the point-like density of a photon.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology Asymptotics
open scoped BoundedContinuousFunction

namespace EpsilonEridani.QFT.Factorization

open CoefficientFunctional EpsilonEridani.QFT.Factorization.Convolution

/-! ## Propagators and phase space of the struck parton -/

/-- The propagators and the phase space of a scalar parton of mass `m`, virtuality `k2`, transverse
momentum magnitude `kT` and momentum fraction `ξ` in a hadron of light-like momentum. The factor
`1 / (k² - m²)²` is the product of the propagators in the amplitude and its conjugate. The condition
`kT² ≤ -(1 - ξ) k²` says that the invariant mass squared of the rest of the hadron is not negative,
for `0 < ξ`. Factors that depend on `ξ` alone are left to the vertex. -/
def spectatorWeight (m k2 kT ξ : ℝ) : ℝ :=
  if kT ^ 2 ≤ -(1 - ξ) * k2 then ((k2 - m ^ 2) ^ 2)⁻¹ else 0

/-- Defining equation of `spectatorWeight`. -/
theorem spectatorWeight_def (m k2 kT ξ : ℝ) :
    spectatorWeight m k2 kT ξ =
      if kT ^ 2 ≤ -(1 - ξ) * k2 then ((k2 - m ^ 2) ^ 2)⁻¹ else 0 :=
  (rfl)

variable {m k2 ξ x Q : ℝ}

/-- The spectator weight is nonnegative. -/
theorem spectatorWeight_nonneg (m k2 kT ξ : ℝ) : 0 ≤ spectatorWeight m k2 kT ξ := by
  rw [spectatorWeight_def]
  positivity

/-- For `ξ < 1` the parton cannot have timelike virtuality. -/
theorem spectatorWeight_of_pos (m kT : ℝ) (hξ : ξ < 1) (hk : 0 < k2) :
    spectatorWeight m k2 kT ξ = 0 := by
  rw [spectatorWeight_def, ite_eq_right]
  nlinarith [sq_nonneg kT, mul_pos (sub_pos.2 hξ) hk]

/-- For `ξ < 1` the spectator weight is at most `1 / m ^ 4`. -/
theorem spectatorWeight_le (hm : 0 < m) (k2 kT : ℝ) (hξ : ξ < 1) :
    spectatorWeight m k2 kT ξ ≤ (m ^ 4)⁻¹ := by
  rcases lt_or_ge 0 k2 with hk | hk
  · rw [spectatorWeight_of_pos m kT hξ hk]
    positivity
  · rw [spectatorWeight_def]
    split_ifs
    · refine inv_anti₀ (by positivity) ?_
      nlinarith [sq_nonneg m, sq_nonneg k2, mul_nonneg (neg_nonneg.2 hk) (sq_nonneg m)]
    · positivity

/-- The spectator weight is jointly measurable. -/
@[fun_prop]
theorem measurable_spectatorWeight (m ξ : ℝ) :
    Measurable fun p : ℝ × ℝ => spectatorWeight m p.1 p.2 ξ := by
  simp only [spectatorWeight_def]
  exact Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

/-- The integral of the spectator weight over transverse momentum, at a virtuality `k2 ≤ 0`, is the
area `π (1 - ξ) |k²|` of the allowed disc times the propagators. -/
theorem integral_spectatorWeight (m : ℝ) (hξ : ξ < 1) (hk : k2 ≤ 0) :
    ∫ kT : Space 2, spectatorWeight m k2 ‖kT‖ ξ =
      Real.pi * (1 - ξ) * (-k2 / (k2 - m ^ 2) ^ 2) := by
  have h0 : 0 ≤ -(1 - ξ) * k2 := by nlinarith
  have heq : (fun kT : Space 2 => spectatorWeight m k2 ‖kT‖ ξ) =
      (Metric.closedBall 0 √(-(1 - ξ) * k2)).indicator fun _ => ((k2 - m ^ 2) ^ 2)⁻¹ := by
    ext kT
    simp only [spectatorWeight_def, indicator, mem_closedBall_zero_iff,
      Real.le_sqrt (norm_nonneg kT) h0]
  rw [heq, integral_indicator_const _ Metric.isClosed_closedBall.measurableSet,
    Space.volume_real_closedBall_two _ (Real.sqrt_nonneg _), Real.sq_sqrt h0, smul_eq_mul]
  ring

/-- The spectator weight is integrable over the parton states with virtuality up to `Q ^ 2`. -/
theorem integrableOn_spectatorWeight (hm : 0 < m) (hξ : ξ < 1) (Q : ℝ) :
    IntegrableOn (fun k : ℝ × Space 2 => spectatorWeight m k.1 ‖k.2‖ ξ) {k | |k.1| ≤ Q ^ 2} := by
  have hs : MeasurableSet {k : ℝ × Space 2 | |k.1| ≤ Q ^ 2} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have hmeas : Measurable fun k : ℝ × Space 2 => spectatorWeight m k.1 ‖k.2‖ ξ :=
    (measurable_spectatorWeight m ξ).comp
      (by fun_prop : Measurable fun k : ℝ × Space 2 => (k.1, ‖k.2‖))
  -- On this set the weight vanishes outside a bounded region.
  set t : Set (ℝ × Space 2) :=
    Icc (-Q ^ 2) (Q ^ 2) ×ˢ Metric.closedBall 0 √((1 - ξ) * Q ^ 2)
  have htfin : volume t < ⊤ :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).measure_lt_top
  have hbd : IntegrableOn (fun k : ℝ × Space 2 => spectatorWeight m k.1 ‖k.2‖ ξ) t :=
    Measure.integrableOn_of_bounded htfin.ne hmeas.aestronglyMeasurable (M := (m ^ 4)⁻¹)
      (.of_forall fun k => by
        rw [Real.norm_of_nonneg (spectatorWeight_nonneg _ _ _ _)]
        exact spectatorWeight_le hm _ _ hξ)
  refine hbd.of_forall_sdiff_eq_zero hs fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := hk
  rw [spectatorWeight_def, ite_eq_right]
  intro hle
  refine hk2 ⟨abs_le.1 hk1, ?_⟩
  rw [mem_closedBall_zero_iff]
  refine Real.le_sqrt_of_sq_le (hle.trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left (neg_le_of_abs_le hk1) (sub_pos.2 hξ).le]

/-- **The density of a point-like hadron.** The integral of the spectator weight over the parton
states with virtuality up to `Q²` is `π (1 - ξ) (log (1 + Q² / m²) - Q² / (Q² + m²))`. It grows with
the logarithm of `Q`. -/
theorem setIntegral_spectatorWeight (hm : 0 < m) (hξ : ξ < 1) (Q : ℝ) :
    ∫ k : ℝ × Space 2 in {k | |k.1| ≤ Q ^ 2}, spectatorWeight m k.1 ‖k.2‖ ξ =
      Real.pi * (1 - ξ) * (Real.log (1 + Q ^ 2 / m ^ 2) - Q ^ 2 / (Q ^ 2 + m ^ 2)) := by
  have hset : {k : ℝ × Space 2 | |k.1| ≤ Q ^ 2} = Icc (-Q ^ 2) (Q ^ 2) ×ˢ univ := by
    ext k
    simp [abs_le]
  have hint := integrableOn_spectatorWeight hm hξ Q
  rw [hset] at hint ⊢
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint]
  simp only [Measure.restrict_univ]
  -- Only spacelike virtualities contribute.
  have hsub : Icc (-Q ^ 2) 0 ⊆ Icc (-Q ^ 2) (Q ^ 2) := Icc_subset_Icc_right (sq_nonneg Q)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hsub fun k2 hk => ?_]
  swap
  · have : 0 < k2 := by
      by_contra h
      exact hk.2 ⟨hk.1.1, not_lt.1 h⟩
    simp [spectatorWeight_of_pos m _ hξ this]
  have hdiv (k2 : ℝ) : -k2 / (k2 - m ^ 2) ^ 2 = -(k2 / (m ^ 2 - k2) ^ 2) := by
    rw [neg_div, sub_sq_comm]
  have hm2 : m ^ 2 ∉ uIcc (-Q ^ 2) 0 := by
    rw [uIcc_of_le (neg_nonpos.2 (sq_nonneg Q))]
    exact fun h => (pow_pos hm 2).not_ge h.2
  have hlog : m ^ 2 / (m ^ 2 + Q ^ 2) = (1 + Q ^ 2 / m ^ 2)⁻¹ := by
    field_simp
  rw [setIntegral_congr_fun measurableSet_Icc fun k2 hk => integral_spectatorWeight m hξ hk.2,
    integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_nonpos.2 (sq_nonneg Q))]
  simp only [hdiv]
  rw [intervalIntegral.integral_neg, integral_div_sq_sub hm2, sub_zero, sub_neg_eq_add, hlog,
    Real.log_inv]
  field_simp
  ring

/-! ## The spectator model -/

variable {Flavor : Type*}

/-- The Born weight of a parton in the state `a`: the squared charge `e j ^ 2` of its flavour if its
virtuality is at most `Q²` in magnitude, and zero otherwise. -/
def virtualityCutChargeSq (e : Flavor → ℝ) (a : PartonState Flavor) (Q : ℝ) : ℝ :=
  if |a.2.1| ≤ Q ^ 2 then e a.1 ^ 2 else 0

/-- Defining equation of `virtualityCutChargeSq`. -/
theorem virtualityCutChargeSq_def (e : Flavor → ℝ) (a : PartonState Flavor) (Q : ℝ) :
    virtualityCutChargeSq e a Q = if |a.2.1| ≤ Q ^ 2 then e a.1 ^ 2 else 0 :=
  (rfl)

/-- The cut on the virtuality is a correction to the squared charge of relative order `μ² / Q²`,
with `μ² = |k²| + kT²` the scale of the parton. -/
theorem abs_virtualityCutChargeSq_sub_le (e : Flavor → ℝ) (a : PartonState Flavor) (hQ : 0 < Q) :
    |virtualityCutChargeSq e a Q - e a.1 ^ 2| ≤
      e a.1 ^ 2 * (offShellScale a.2.1 ‖a.2.2‖ / Q) ^ 2 := by
  rw [virtualityCutChargeSq_def]
  split_ifs with h
  · rw [sub_self, abs_zero]
    positivity
  · rw [zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)]
    refine le_mul_of_one_le_right (sq_nonneg _) ?_
    rw [div_pow, offShellScale_sq, one_le_div (by positivity)]
    linarith [not_le.1 h, sq_nonneg ‖a.2.2‖]

variable [Fintype Flavor] [MeasurableSpace Flavor] {𝓥 : Type*} [SeminormedAddCommGroup 𝓥]

/-- The observable on a hadron that couples to scalar partons of mass `m` through the vertices `V`.
At order zero the hard scattering on a parton is `δ(1 - z)` with the squared charge
`virtualityCutChargeSq e`, and there are no higher orders. The parton has the momentum-fraction
density `spectatorWeight m k² kT ξ * ‖V j k² kT ξ‖ ^ 2`. -/
def spectatorModel (e : Flavor → ℝ) (m : ℝ) (V : Flavor → ℝ → Space 2 → ℝ →ᵇ 𝓥) (n : ℕ)
    (x Q : ℝ) : ℝ :=
  hadronicConvolution (fun a => if n = 0 then deltaAtOne (virtualityCutChargeSq e a Q) else 0)
    (fun a ξ => spectatorWeight m a.2.1 ‖a.2.2‖ ξ * ‖V a.1 a.2.1 a.2.2 ξ‖ ^ 2) x

omit [Fintype Flavor] in
/-- Defining equation of `spectatorModel`. -/
theorem spectatorModel_def (e : Flavor → ℝ) (m : ℝ) (V : Flavor → ℝ → Space 2 → ℝ →ᵇ 𝓥) (n : ℕ)
    (x Q : ℝ) :
    spectatorModel e m V n x Q =
      hadronicConvolution (fun a => if n = 0 then deltaAtOne (virtualityCutChargeSq e a Q) else 0)
        (fun a ξ => spectatorWeight m a.2.1 ‖a.2.2‖ ξ * ‖V a.1 a.2.1 a.2.2 ξ‖ ^ 2) x :=
  (rfl)

omit [Fintype Flavor] in
/-- The spectator model has no contributions beyond order zero. -/
@[simp]
theorem spectatorModel_of_ne_zero (e : Flavor → ℝ) (m : ℝ) (V : Flavor → ℝ → Space 2 → ℝ →ᵇ 𝓥)
    {n : ℕ} (hn : n ≠ 0) (x Q : ℝ) : spectatorModel e m V n x Q = 0 := by
  simp [spectatorModel_def, hadronicConvolution_def, hn]

variable [MeasurableSingletonClass Flavor] {e : Flavor → ℝ} {Λ p : ℝ} {N : ℕ}

/-- **The spectator model factorises for a soft vertex.** For jointly measurable vertices of
fall-off power at least two, the observable is `∑ j, e j ^ 2 * f j x` up to a remainder suppressed
by two powers of `Λ / Q`, where the density `f j x` is the integral of the squared vertex with the
spectator weight over virtuality and transverse momentum. -/
theorem SoftHadronVertex.factorizesToAllOrders_spectatorModel
    {V : Flavor → ℝ → Space 2 → ℝ →ᵇ 𝓥} (hV : ∀ j, SoftHadronVertex (V j) Λ N) (hN : 2 ≤ N)
    (hVm : ∀ j, AEStronglyMeasurable (fun k : ℝ × Space 2 => V j k.1 k.2)) (hm : 0 < m)
    (e : Flavor → ℝ) :
    FactorizesToAllOrders (spectatorModel e m V)
      (fun k i _ => if k = 0 then deltaAtOne (e i ^ 2) else 0)
      (fun l i x _ => if l = 0 then
        ∫ k : ℝ × Space 2, spectatorWeight m k.1 ‖k.2‖ x * ‖V i k.1 k.2 x‖ ^ 2 else 0) Λ 2 := by
  refine SoftHadronVertex.factorizesToAllOrders_born (h := virtualityCutChargeSq e)
    (w := fun a ξ => spectatorWeight m a.2.1 ‖a.2.2‖ ξ) (r := ∑ j, e j ^ 2) (Q₀ := 1)
    (B := fun _ => (m ^ 4)⁻¹) hV hN hVm (fun a ξ hξ => ?_) (fun a Q hQ => ?_) (fun j ξ => ?_)
    fun j Q => ?_
  · rw [abs_of_nonneg (spectatorWeight_nonneg _ _ _ _)]
    exact spectatorWeight_le hm _ _ hξ.2
  · refine (abs_virtualityCutChargeSq_sub_le e a (one_pos.trans_le hQ)).trans ?_
    gcongr
    exact Finset.single_le_sum (f := fun j => e j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ _)
  · exact ((measurable_spectatorWeight m ξ).comp
      (by fun_prop : Measurable fun k : ℝ × Space 2 => (k.1, ‖k.2‖))).aestronglyMeasurable
  · simp only [virtualityCutChargeSq_def]
    exact (Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_const
      measurable_const).aestronglyMeasurable

/-- The order-zero observable of the spectator model with constant vertices `g j`, which depend on
the momentum fraction only. -/
theorem spectatorModel_const_zero_order (hm : 0 < m) (e : Flavor → ℝ) (g : Flavor → ℝ →ᵇ 𝓥)
    (hx : x < 1) (Q : ℝ) :
    spectatorModel e m (fun j _ _ => g j) 0 x Q =
      Real.pi * (1 - x) * (∑ j, e j ^ 2 * ‖g j x‖ ^ 2) *
        (Real.log (1 + Q ^ 2 / m ^ 2) - Q ^ 2 / (Q ^ 2 + m ^ 2)) := by
  have hs : MeasurableSet {k : ℝ × Space 2 | |k.1| ≤ Q ^ 2} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have heq (j : Flavor) : (fun k : ℝ × Space 2 => virtualityCutChargeSq e (j, k) Q *
      (spectatorWeight m k.1 ‖k.2‖ x * ‖g j x‖ ^ 2)) =
      fun k => (e j ^ 2 * ‖g j x‖ ^ 2) *
        {k : ℝ × Space 2 | |k.1| ≤ Q ^ 2}.indicator (fun k => spectatorWeight m k.1 ‖k.2‖ x) k := by
    ext k
    simp only [virtualityCutChargeSq_def, Set.indicator_apply, mem_ofPred_eq]
    split_ifs <;> ring
  simp only [spectatorModel_def, ite_true]
  rw [hadronicConvolution_deltaAtOne _ _ hx.le, integral_count_prod fun j => ?_]
  · simp only [heq, integral_const_mul, integral_indicator hs, setIntegral_spectatorWeight hm hx]
    rw [← Finset.sum_mul]
    ring
  · simp only [heq]
    exact ((integrableOn_spectatorWeight hm hx Q).integrable_indicator hs).const_mul _

/-- **Logarithmic growth.** For constant vertices `g j` the order-zero observable of the spectator
model is `K (log (Q² / m²) - 1)` up to a term that vanishes as `Q → ∞`, with
`K = π (1 - x) ∑ j, e j ^ 2 * ‖g j x‖ ^ 2`. -/
theorem tendsto_spectatorModel_const_sub_log (hm : 0 < m) (e : Flavor → ℝ) (g : Flavor → ℝ →ᵇ 𝓥)
    (hx : x < 1) :
    Tendsto (fun Q => spectatorModel e m (fun j _ _ => g j) 0 x Q -
        Real.pi * (1 - x) * (∑ j, e j ^ 2 * ‖g j x‖ ^ 2) * Real.log (Q ^ 2 / m ^ 2)) atTop
      (𝓝 (-(Real.pi * (1 - x) * ∑ j, e j ^ 2 * ‖g j x‖ ^ 2))) := by
  set K := Real.pi * (1 - x) * ∑ j, e j ^ 2 * ‖g j x‖ ^ 2
  have hinv : Tendsto (fun Q : ℝ => m ^ 2 / Q ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  have hone : Tendsto (fun Q : ℝ => 1 + m ^ 2 / Q ^ 2) atTop (𝓝 1) := by
    simpa using hinv.const_add 1
  have hlim : Tendsto (fun Q : ℝ => K * (Real.log (1 + m ^ 2 / Q ^ 2) - (1 + m ^ 2 / Q ^ 2)⁻¹))
      atTop (𝓝 (-K)) := by
    simpa using ((hone.log one_ne_zero).sub (hone.inv₀ one_ne_zero)).const_mul K
  refine hlim.congr' ((eventually_gt_atTop 0).mono fun Q hQ => ?_)
  have h : 1 + Q ^ 2 / m ^ 2 = (Q ^ 2 / m ^ 2) * (1 + m ^ 2 / Q ^ 2) := by
    field_simp
    ring
  simp only [spectatorModel_const_zero_order hm e g hx, h]
  rw [Real.log_mul (by positivity) (by positivity)]
  field_simp
  ring

omit [Fintype Flavor] in
/-- For constant vertices, if a charged flavour has a nonzero vertex at `x < 1`, the order-zero
observable of the spectator model grows without bound. -/
theorem tendsto_spectatorModel_const_atTop [Finite Flavor] (hm : 0 < m) {g : Flavor → ℝ →ᵇ 𝓥}
    (hx : x < 1) {j : Flavor} (he : e j ≠ 0) (hg : ‖g j x‖ ≠ 0) :
    Tendsto (spectatorModel e m (fun j _ _ => g j) 0 x) atTop atTop := by
  cases nonempty_fintype Flavor
  have hK : 0 < Real.pi * (1 - x) * ∑ j, e j ^ 2 * ‖g j x‖ ^ 2 :=
    mul_pos (mul_pos Real.pi_pos (sub_pos.2 hx)) (Finset.sum_pos' (fun _ _ => by positivity)
      ⟨j, Finset.mem_univ j, by positivity⟩)
  have hlog : Tendsto (fun Q : ℝ => Real.log (Q ^ 2 / m ^ 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by positivity))
  simpa using (tendsto_spectatorModel_const_sub_log hm e g hx).add_atTop (hlog.const_mul_atTop hK)

/-- **Factorisation fails for a constant vertex.** Let the hadron couple to its partons through
constant vertices `g j`, and let a charged flavour have a nonzero vertex at `x ∈ (0, 1)`. Then the
observable of the spectator model does not factorise, at any positive power of `Λ / Q`, with
coefficient functionals and densities whose order-zero convolution at `x` stays bounded as
`Q → ∞`. -/
theorem not_factorizesToAllOrders_spectatorModel_const_of_isBigO (hm : 0 < m) {g : Flavor → ℝ →ᵇ 𝓥}
    (hx : x ∈ Ioo (0 : ℝ) 1) {j : Flavor} (he : e j ≠ 0) (hg : ‖g j x‖ ≠ 0) (hΛ : 0 < Λ)
    (hp : 0 < p) {C : ℕ → Flavor → ℝ → CoefficientFunctional} {f : ℕ → Flavor → ℝ → ℝ → ℝ}
    (hCf : orderConvolution C f 0 x =O[atTop] fun _ => (1 : ℝ)) :
    ¬ FactorizesToAllOrders (spectatorModel e m fun j _ _ => g j) C f Λ p := by
  intro h
  have hsub := (h.tendsto_sub_zero hΛ hp 0 hx).isBigO_one ℝ
  have hF : spectatorModel e m (fun j _ _ => g j) 0 x =O[atTop] fun _ => (1 : ℝ) := by
    simpa using hsub.add hCf
  exact not_isBoundedUnder_of_tendsto_atTop
    (tendsto_norm_atTop_atTop.comp (tendsto_spectatorModel_const_atTop hm hx.2 he hg))
    ((isBigO_one_iff ℝ).1 hF)

/-- The conclusion of `SoftHadronVertex.factorizesToAllOrders_spectatorModel` fails for constant
vertices, at every positive power of `Λ / Q`, if a charged flavour has a nonzero vertex at some
`x ∈ (0, 1)`. -/
theorem not_factorizesToAllOrders_spectatorModel_const (hm : 0 < m) {g : Flavor → ℝ →ᵇ 𝓥}
    (hx : x ∈ Ioo (0 : ℝ) 1) {j : Flavor} (he : e j ≠ 0) (hg : ‖g j x‖ ≠ 0) (hΛ : 0 < Λ)
    (hp : 0 < p) :
    ¬ FactorizesToAllOrders (spectatorModel e m fun j _ _ => g j)
      (fun k i _ => if k = 0 then deltaAtOne (e i ^ 2) else 0)
      (fun l i x _ => if l = 0 then
        ∫ k : ℝ × Space 2, spectatorWeight m k.1 ‖k.2‖ x * ‖g i x‖ ^ 2 else 0) Λ p := by
  refine not_factorizesToAllOrders_spectatorModel_const_of_isBigO hm hx he hg hΛ hp
    ((isBigO_const_const (∑ i, e i ^ 2 * ∫ k : ℝ × Space 2,
      spectatorWeight m k.1 ‖k.2‖ x * ‖g i x‖ ^ 2) one_ne_zero atTop).congr_left fun Q => ?_)
  rw [orderConvolution_deltaAtOne _ _ _ _ _ hx.2.le]
  simp

/-- **No perturbative evolution equation reproduces the logarithm.** Under the conditions of
`not_factorizesToAllOrders_spectatorModel_const_of_isBigO`, the observable does not factorise with
densities that obey, for the logarithm `t` of the hard scale above some `t₀`, an evolution equation
whose kernels `P i` start at order one in the coupling, when the order-zero coefficient functionals
do not depend on the scale there. Only the order-zero equation is used. -/
theorem not_factorizesToAllOrders_spectatorModel_const_of_hasDerivWithinAt (hm : 0 < m)
    {g : Flavor → ℝ →ᵇ 𝓥} (hx : x ∈ Ioo (0 : ℝ) 1) {j : Flavor} (he : e j ≠ 0)
    (hg : ‖g j x‖ ≠ 0) (hΛ : 0 < Λ) (hp : 0 < p) {C : ℕ → Flavor → ℝ → CoefficientFunctional}
    {t₀ : ℝ} (hC : ∀ i, ∀ Q > Real.exp t₀, ∀ Q' > Real.exp t₀, C 0 i Q = C 0 i Q')
    {f : ℕ → Flavor → ℝ → ℝ → ℝ}
    {P : Flavor → ℕ → Flavor → ℝ → CoefficientFunctional} (hP : ∀ i, P i 0 = 0)
    (hf : ∀ i, ∀ ξ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioi t₀,
      HasDerivWithinAt (fun s => f 0 i ξ (Real.exp s))
        (orderConvolution (P i) f 0 ξ (Real.exp t)) (Ioi t₀) t) :
    ¬ FactorizesToAllOrders (spectatorModel e m fun j _ _ => g j) C f Λ p := by
  refine not_factorizesToAllOrders_spectatorModel_const_of_isBigO hm hx he hg hΛ hp
    ((isBigO_const_const (orderConvolution C f 0 x (Real.exp (t₀ + 1))) one_ne_zero
      atTop).congr' ?_ .rfl)
  -- Above `exp t₀` the order-zero convolution equals its value at the scale `exp (t₀ + 1)`.
  filter_upwards [(Real.tendsto_log_atTop.eventually_gt_atTop t₀).and (eventually_gt_atTop 0)]
    with Q ⟨ht, hQ⟩
  have ht₁ : t₀ < t₀ + 1 := lt_add_one t₀
  rw [← Real.exp_log hQ, orderConvolution_zero_order, orderConvolution_zero_order]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hC i _ (Real.exp_lt_exp.2 ht₁) _ (Real.exp_lt_exp.2 ht)]
  exact convolve_congr_of_eqOn _ (fun ξ hξ =>
    eq_of_hasDerivWithinAt_orderConvolution_zero_order hP (convex_Ioi t₀) hf i hξ ht₁ ht) hx.1

end EpsilonEridani.QFT.Factorization
