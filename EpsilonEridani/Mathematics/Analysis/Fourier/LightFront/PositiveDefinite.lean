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

/-- The light-front Fourier transform of a continuous positive-definite profile is non-negative. -/
theorem lightFrontFourier_nonneg_of_isPositiveDefiniteSub {φ : ℝ × D → ℂ}
    (hc : Continuous φ) (hφ : TauCeti.IsPositiveDefiniteSub φ) (kPlus : ℝ) (kT : D) :
    0 ≤ lightFrontFourier kPlus kT φ := by
  -- `ℝ × D` carries the sup norm; the Fourier theory lives on the `L²` product.
  let V := WithLp 2 (ℝ × D)
  have hpd : TauCeti.IsPositiveDefiniteSub fun v : V => φ v.ofLp :=
    hφ.comp_addMonoidHom (WithLp.linearEquiv 2 ℝ (ℝ × D)).toAddMonoidHom
  rw [lightFrontFourier_eq_fourier_withLp, WithLp.coe_addEquiv]
  exact TauCeti.fourier_nonneg_of_isPositiveDefiniteSub
    (hc.comp (WithLp.prod_continuous_ofLp 2 ℝ D)) hpd _

end EpsilonEridani
