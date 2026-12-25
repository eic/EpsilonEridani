/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Integrable moments under a power-law tail

Let `E` be a finite-dimensional real normed space of dimension `d` with an additive Haar measure
`μ`. An a.e. strongly measurable function `f` whose `k`-th moment `‖x‖ ^ k • f x` is integrable
on a ball of radius `R > 0`, and which is bounded by `C ‖x‖ ^ (-p)` beyond it with `k + d < p`,
has an integrable `k`-th moment on all of `E`
(`MeasureTheory.integrable_norm_pow_smul_of_norm_le_rpow`). Outside the ball the moment is
dominated by `C ‖x‖ ^ (k - p)`, which is integrable there exactly when `k - p < -d`
(`TauCeti.integrableOn_norm_rpow_compl_closedBall_iff`).
-/

public section

open Set Metric Real

namespace MeasureTheory

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Integrable moment under a power-law tail.** If `f` is a.e. strongly measurable for `μ`, its
`k`-th moment `‖x‖ ^ k • f x` is integrable on a ball of radius `R > 0`, and
`‖f x‖ ≤ C ‖x‖ ^ (-p)` beyond it with `k + dim E < p`, then the `k`-th moment is integrable. -/
theorem integrable_norm_pow_smul_of_norm_le_rpow {f : E → F} (hf : AEStronglyMeasurable f μ)
    {k : ℕ} {R C p : ℝ} (hR : 0 < R) (hp : k + (Module.finrank ℝ E : ℝ) < p)
    (hball : IntegrableOn (fun x ↦ ‖x‖ ^ k • f x) (closedBall 0 R) μ)
    (hdecay : ∀ x, R < ‖x‖ → ‖f x‖ ≤ C * ‖x‖ ^ (-p)) :
    Integrable (fun x ↦ ‖x‖ ^ k • f x) μ := by
  rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : E) R)]
  refine hball.union ?_
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- On the zero space the ball is everything.
    have hempty : (closedBall (0 : E) R)ᶜ = ∅ := by
      ext x
      simp [Subsingleton.elim x 0, hR.le]
    simp [hempty]
  -- Outside the ball the moment is dominated by `C ‖x‖ ^ (k - p)`, integrable there since
  -- `k - p < -dim E`.
  have hbound : IntegrableOn (fun x : E ↦ C * ‖x‖ ^ ((k : ℝ) - p)) (closedBall 0 R)ᶜ μ :=
    ((TauCeti.integrableOn_norm_rpow_compl_closedBall_iff hR).2 (by linarith)).const_mul C
  refine hbound.mono' ((continuous_norm.pow k).aestronglyMeasurable.smul hf).restrict
    ((ae_restrict_iff' measurableSet_closedBall.compl).2 (.of_forall fun x hx ↦ ?_))
  have hx : R < ‖x‖ := by simpa using hx
  have hx0 : 0 < ‖x‖ := hR.trans hx
  rw [norm_smul, norm_pow, norm_norm]
  calc ‖x‖ ^ k * ‖f x‖ ≤ ‖x‖ ^ k * (C * ‖x‖ ^ (-p)) := by gcongr; exact hdecay x hx
    _ = C * ‖x‖ ^ ((k : ℝ) - p) := by
      rw [sub_eq_add_neg, rpow_add hx0, rpow_natCast]
      ring

end MeasureTheory
