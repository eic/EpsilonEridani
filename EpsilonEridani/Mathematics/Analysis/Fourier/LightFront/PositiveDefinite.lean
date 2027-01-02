/-
Copyright (c) 2026 witeg4, wdconinc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, wdconinc
-/
module

public import EpsilonEridani.Mathematics.Analysis.Fourier.LightFront.Basic
public import TauCeti.Analysis.PositiveDefinite.AddGroup
import TauCeti.Analysis.Bochner.Fourier.Criterion

/-!
# Positivity of the light-front Fourier transform

Positivity for continuous positive-definite profiles follows from Tau Ceti's Fourier positivity
criterion.
-/

public section

namespace EpsilonEridani

open scoped ComplexOrder

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]

/-- The light-front Fourier transform of a positive-definite profile continuous at the origin
is nonnegative. -/
theorem lightFrontFourier_nonneg_of_isPositiveDefiniteSub {φ : ℝ × D → ℂ}
    (hc : ContinuousAt φ 0) (hφ : TauCeti.IsPositiveDefiniteSub φ) (kPlus : ℝ) (kT : D) :
    0 ≤ lightFrontFourier kPlus kT φ := by
  -- `ℝ × D` carries the sup norm; the Fourier theory lives on the `L²` product.
  have hpd := (TauCeti.IsPositiveDefiniteSub.comp_addEquiv_iff
    (WithLp.addEquiv 2 (ℝ × D))).mpr hφ
  simp only [WithLp.coe_addEquiv] at hpd
  rw [lightFrontFourier_eq_fourier_withLp, WithLp.coe_addEquiv]
  exact TauCeti.fourier_nonneg_of_isPositiveDefiniteSub
    ((hφ.continuous_of_continuousAt_zero hc).comp (WithLp.prod_continuous_ofLp 2 ℝ D)) hpd _

end EpsilonEridani
