/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak.CouplingFlow
public import EpsilonEridani.QFT.PerturbationTheory.DimensionalRegularization.Basic

/-!
# Electroweak couplings at a renormalisation scale

In a mass-independent renormalisation scheme the weak mixing angle is derived from the running
hypercharge and weak-isospin couplings. `RunningCouplings` carries both the subtraction scheme
(MS or MS-bar) and the strictly positive renormalisation scale squared in its type. Its
`mixingAngle` is a `RunningWeakMixingAngle` indexed by the same scheme and scale, carrying
`sin² θ_W ∈ [0, 1]`. Coupling space includes either decoupling limit, but excludes simultaneous
vanishing of both gauge couplings, where the angle is undefined.

The analytic flow is `couplingFlow`. Here `RunningCouplings.evolve` uses that solution between
physical scales, with evolution time `log (ν²) - log (μ²) = log (ν² / μ²)`. Its domain is the
connected branch through the reference scale before either Landau pole, expressed by positive
one-loop denominators. The coefficients of the beta functions are inputs, held fixed over the
interval (in particular, there is no threshold matching). Evolution preserves the scheme. The
composition law and transport of differences in the mixing angle use the exact one-loop
solution. The scheme index distinguishes MS from MS-bar initial data even though the one-loop
beta coefficients agree. This construction applies to the running angle, while the on-shell
angle defined from pole masses is a separate parameter.

## References

* H. Georgi, H. R. Quinn and S. Weinberg, *Hierarchy of interactions in unified gauge theories*,
  Phys. Rev. Lett. 33 (1974) 451.
* Particle Data Group, *Electroweak model and constraints on new physics*, for the MS-bar
  definition of the weak mixing angle.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak

open EpsilonEridani.QFT.PerturbationTheory.DimensionalRegularization (RenormalizationScheme)
open EpsilonEridani.QFT.Factorization.Evolution
open Set Real

/-- A squared sine of the running weak mixing angle in a specified mass-independent scheme
and at a specified positive renormalisation scale squared. -/
@[ext]
structure RunningWeakMixingAngle (scheme : RenormalizationScheme) (scaleSq : Ioi (0 : ℝ)) where
  /-- The squared sine of the weak mixing angle. -/
  sin2ThetaW : ℝ
  /-- The squared sine is nonnegative. -/
  nonneg : 0 ≤ sin2ThetaW
  /-- The squared sine is at most one. -/
  le_one : sin2ThetaW ≤ 1

/-- The gauge couplings `a₁ = g'² / (16 π²)` and `a₂ = g² / (16 π²)` in the specified
mass-independent renormalisation scheme at scale squared `scaleSq`. At least one of the
couplings is positive so that their ratio defining the weak mixing angle is meaningful. -/
@[ext]
structure RunningCouplings (scheme : RenormalizationScheme) (scaleSq : Ioi (0 : ℝ)) where
  /-- Hypercharge and weak-isospin coupling, in the normalisation of `couplingFlow`. -/
  values : ℝ × ℝ
  /-- The squared hypercharge coupling is nonnegative. -/
  fst_nonneg : 0 ≤ values.1
  /-- The squared weak-isospin coupling is nonnegative. -/
  snd_nonneg : 0 ≤ values.2
  /-- At least one of the couplings is nonzero. -/
  sum_pos : 0 < values.1 + values.2

namespace RunningCouplings

variable {scheme : RenormalizationScheme} {μ ν ρ : Ioi (0 : ℝ)}
variable (a : RunningCouplings scheme μ) {b₁ b₂ : ℝ}

/-- The mixing angle at the scale and in the scheme of the coupling vector. -/
def mixingAngle : RunningWeakMixingAngle scheme μ where
  sin2ThetaW := couplingSin2ThetaW a.values
  nonneg := by
    rw [couplingSin2ThetaW_def]
    exact div_nonneg a.fst_nonneg a.sum_pos.le
  le_one := by
    rw [couplingSin2ThetaW_def, div_le_one a.sum_pos]
    linarith [a.snd_nonneg]

/-- The value of the tagged angle is the squared sine computed from the couplings. -/
@[simp]
theorem mixingAngle_sin2ThetaW : a.mixingAngle.sin2ThetaW = couplingSin2ThetaW a.values :=
  (rfl)

/-- The destination scale `ν` belongs to the branch of the one-loop solution through `μ`
where both one-loop denominators remain positive. -/
def CanEvolve (b₁ b₂ : ℝ) (ν : Ioi (0 : ℝ)) : Prop :=
  0 < 1 + b₁ * a.values.1 * (log (ν : ℝ) - log (μ : ℝ)) ∧
  0 < 1 + b₂ * a.values.2 * (log (ν : ℝ) - log (μ : ℝ))

/-- Admissibility is equivalent to positivity of both endpoint denominators. -/
theorem canEvolve_iff : a.CanEvolve b₁ b₂ ν ↔
    0 < 1 + b₁ * a.values.1 * (log (ν : ℝ) - log (μ : ℝ)) ∧
    0 < 1 + b₂ * a.values.2 * (log (ν : ℝ) - log (μ : ℝ)) :=
  Iff.rfl

/-- The reference scale belongs to the branch through itself. -/
@[simp]
theorem canEvolve_self (b₁ b₂ : ℝ) : a.CanEvolve b₁ b₂ μ := by
  simp [canEvolve_iff]

/-- The endpoint test is equivalent to positivity of the two denominators throughout the
closed interval of relative log-scales between the reference and destination. -/
theorem canEvolve_iff_forall_mem_uIcc : a.CanEvolve b₁ b₂ ν ↔
    ∀ t ∈ uIcc 0 (log (ν : ℝ) - log (μ : ℝ)),
      0 < 1 + b₁ * a.values.1 * t ∧ 0 < 1 + b₂ * a.values.2 * t := by
  have hconv (c : ℝ) : Convex ℝ {t : ℝ | 0 < 1 + c * t} := by
    have heq : {t : ℝ | 0 < 1 + c * t} = {t : ℝ | -1 < c * t} := by
      ext t
      simp only [mem_ofPred_eq]
      constructor <;> intro ht <;> linarith
    rw [heq]
    exact convex_halfSpace_gt (LinearMap.mulLeft ℝ c).isLinear (-1)
  have hc : Convex ℝ {t : ℝ | 0 < 1 + b₁ * a.values.1 * t ∧ 0 < 1 + b₂ * a.values.2 * t} :=
    (hconv (b₁ * a.values.1)).inter (hconv (b₂ * a.values.2))
  constructor
  · intro h t ht
    exact hc.ordConnected.uIcc_subset (by simp) ((a.canEvolve_iff).mp h) ht
  · intro h
    exact (a.canEvolve_iff).mpr (h _ right_mem_uIcc)

/-- The one-loop flow of the reference couplings solves the electroweak ODE throughout
the log-scale interval to any admissible destination. -/
theorem isCouplingFlowSolution_uIcc (h : a.CanEvolve b₁ b₂ ν) :
    IsCouplingFlowSolution b₁ b₂ (uIcc 0 (log (ν : ℝ) - log (μ : ℝ)))
      (couplingFlow b₁ b₂ a.values) :=
  (isCouplingFlowSolution_couplingFlow_setOf_one_add_mul_pos b₁ b₂ a.values).mono
    ((a.canEvolve_iff_forall_mem_uIcc).mp h)

/-- Evolve the couplings to another admissible renormalisation scale, in the same scheme.
This evaluates the one-loop flow with coefficients `b₁`, `b₂` at the logarithm of the ratio
of squared scales. -/
def evolve (h : a.CanEvolve b₁ b₂ ν) : RunningCouplings scheme ν where
  values := couplingFlow b₁ b₂ a.values (log (ν : ℝ) - log (μ : ℝ))
  fst_nonneg := by
    rw [couplingFlow_fst, oneLoopA4LogScale_def]
    exact div_nonneg a.fst_nonneg h.1.le
  snd_nonneg := by
    rw [couplingFlow_snd, oneLoopA4LogScale_def]
    exact div_nonneg a.snd_nonneg h.2.le
  sum_pos := by
    rw [couplingFlow_fst, couplingFlow_snd, oneLoopA4LogScale_def, oneLoopA4LogScale_def]
    rcases lt_or_ge 0 a.values.1 with h₁ | h₁
    · exact add_pos_of_pos_of_nonneg (div_pos h₁ h.1) (div_nonneg a.snd_nonneg h.2.le)
    · exact add_pos_of_nonneg_of_pos (div_nonneg a.fst_nonneg h.1.le)
        (div_pos (by linarith [a.sum_pos]) h.2)

/-- The evolved values are those of the one-loop solution at the relative log-scale. -/
@[simp]
theorem evolve_values (h : a.CanEvolve b₁ b₂ ν) :
    (a.evolve h).values = couplingFlow b₁ b₂ a.values (log (ν : ℝ) - log (μ : ℝ)) :=
  (rfl)

/-- Evolution to the reference scale gives the original couplings. -/
@[simp]
theorem evolve_self (h : a.CanEvolve b₁ b₂ μ) : a.evolve h = a := by
  ext <;> simp

/-- Re-referencing at any admissible intermediate scale leaves the domain of evolution
unchanged. -/
@[simp]
theorem canEvolve_evolve_iff (h : a.CanEvolve b₁ b₂ ν) :
    (a.evolve h).CanEvolve b₁ b₂ ρ ↔ a.CanEvolve b₁ b₂ ρ := by
  have hlog : log (ρ : ℝ) - log (ν : ℝ) =
      (log (ρ : ℝ) - log (μ : ℝ)) - (log (ν : ℝ) - log (μ : ℝ)) := by ring
  obtain ⟨h₁, h₂⟩ := (a.canEvolve_iff).mp h
  simp only [canEvolve_iff, evolve_values, couplingFlow_fst, couplingFlow_snd]
  -- Shift the time origin to the new reference scale in each denominator.
  conv_lhs => rw [hlog, one_add_mul_oneLoopA4LogScale_sub h₁.ne',
    one_add_mul_oneLoopA4LogScale_sub h₂.ne']
  simp [div_pos_iff_of_pos_right, h₁, h₂]

/-- Evolution through an intermediate scale agrees with direct evolution. -/
@[simp]
theorem evolve_evolve (h : a.CanEvolve b₁ b₂ ν) (h' : (a.evolve h).CanEvolve b₁ b₂ ρ) :
    (a.evolve h).evolve h' = a.evolve ((a.canEvolve_evolve_iff h).mp h') := by
  apply RunningCouplings.ext
  simp only [evolve_values]
  have hlog : log (ρ : ℝ) - log (ν : ℝ) =
      (log (ρ : ℝ) - log (μ : ℝ)) - (log (ν : ℝ) - log (μ : ℝ)) := by ring
  obtain ⟨h₁, h₂⟩ := (a.canEvolve_iff).mp h
  rw [hlog, couplingFlow_couplingFlow_sub h₁.ne' h₂.ne']

/-- The evolved couplings are the values of any solution of the one-loop electroweak ODE
on a preconnected interval of log-scales containing the initial and final log-scales,
with the specified reference couplings. -/
theorem evolve_values_eq_of_isCouplingFlowSolution (h : a.CanEvolve b₁ b₂ ν)
    {s : Set ℝ} {f : ℝ → ℝ × ℝ} (hf : IsCouplingFlowSolution b₁ b₂ s f)
    (hs : IsPreconnected s) (hμ : log (μ : ℝ) ∈ s) (hν : log (ν : ℝ) ∈ s)
    (ha : f (log (μ : ℝ)) = a.values) :
    (a.evolve h).values = f (log (ν : ℝ)) := by
  rw [evolve_values, hf.eqOn_couplingFlow hs hμ hν, ha]

/-- The squared sine at the destination scale is the closed one-loop expression in the
reference mixing angle and electromagnetic coupling, in the same renormalisation scheme. -/
theorem evolve_mixingAngle_sin2ThetaW (h : a.CanEvolve b₁ b₂ ν) :
    (a.evolve h).mixingAngle.sin2ThetaW =
      runningSin2ThetaW b₁ b₂ a.mixingAngle.sin2ThetaW (emA4 a.values)
        (log (ν : ℝ) - log (μ : ℝ)) := by
  obtain ⟨h₁, h₂⟩ := (a.canEvolve_iff).mp h
  simpa only [mixingAngle_sin2ThetaW, evolve_values] using
    couplingSin2ThetaW_couplingFlow h₁.ne' h₂.ne' a.sum_pos.ne'

/-- Two determinations in the same scheme and at the same reference scale, with equal
reference electromagnetic coupling, have their mixing-angle difference transported by the
inverse one-loop denominator of the electromagnetic coupling. -/
theorem evolve_mixingAngle_sub (a' : RunningCouplings scheme μ)
    (h : a.CanEvolve b₁ b₂ ν) (h' : a'.CanEvolve b₁ b₂ ν)
    (he : emA4 a.values = emA4 a'.values) :
    (a.evolve h).mixingAngle.sin2ThetaW - (a'.evolve h').mixingAngle.sin2ThetaW =
      (1 + (b₁ + b₂) * emA4 a.values * (log (ν : ℝ) - log (μ : ℝ)))⁻¹ *
        (a.mixingAngle.sin2ThetaW - a'.mixingAngle.sin2ThetaW) := by
  rw [evolve_mixingAngle_sin2ThetaW, evolve_mixingAngle_sin2ThetaW, ← he,
    runningSin2ThetaW_sub_runningSin2ThetaW]

end RunningCouplings

end EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak
