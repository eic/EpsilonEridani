/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Basic.Real.Basic

/-!
# The eight leading-twist quark TMDs at one point

At fixed flavour, momentum fraction `x`, transverse momentum `k_T` and gauge-link path, a
spin-1/2 target has eight leading-twist quark transverse-momentum-dependent distributions,

  `f₁, g_{1L}, h₁, f_{1T}^⊥, h₁^⊥, g_{1T}, h_{1L}^⊥, h_{1T}^⊥`.

`LeadingTwist` records their values under the Mulders-Tangerman names. It is a definitions-only
module, so that statements about these eight values do not have to import their positivity
theory (`EpsilonEridani.Particles.Parton.TMD.Positivity`).

## References

* P. J. Mulders and R. D. Tangerman, *The complete tree-level result up to order `1/Q` for
  polarized deep-inelastic leptoproduction*, Nucl. Phys. B **461** (1996) 197,
  arXiv:hep-ph/9510301.
-/

public section

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace TMD

/-- The values of the eight leading-twist quark transverse-momentum-dependent distributions of a
spin-1/2 target at one flavour, one momentum fraction `x`, one transverse momentum `k_T` and one
gauge-link path, named after Mulders and Tangerman. The field `h1` is the transversity
`h₁ = h_{1T} + (k_T² / 2M²) h_{1T}^⊥`. -/
@[ext]
structure LeadingTwist where
  /-- The unpolarised distribution `f₁`. -/
  f1 : ℝ
  /-- The helicity distribution `g_{1L}`. -/
  g1L : ℝ
  /-- The transversity distribution `h₁`. -/
  h1 : ℝ
  /-- The Sivers function `f_{1T}^⊥` (T-odd). -/
  f1Tperp : ℝ
  /-- The Boer-Mulders function `h₁^⊥` (T-odd). -/
  h1perp : ℝ
  /-- The worm-gear function `g_{1T}`. -/
  g1T : ℝ
  /-- The worm-gear function `h_{1L}^⊥`. -/
  h1Lperp : ℝ
  /-- The pretzelosity function `h_{1T}^⊥`. -/
  h1Tperp : ℝ

end TMD
end Parton
end Particles
end EpsilonEridani
