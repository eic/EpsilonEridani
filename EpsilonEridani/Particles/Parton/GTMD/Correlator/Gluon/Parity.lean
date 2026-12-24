/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Gluon.Covariance

/-!
# Light-front parity of gluon correlators

Light-front parity is reflection in a transverse line, leaving the two light-cone
components fixed. The antisymmetric gluon helicity projection changes sign under this
reflection, with the fields, links and external states transported by the parity action.

## References

* C. Lorcé and B. Pasquini, *Structure analysis of the generalized correlator of quark
  and gluon for a spin-1/2 target*, JHEP 09 (2013) 138, §3.2.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GTMD

open MeasureTheory Lorentz.Vector LightFront Matrix
open scoped Matrix ComplexConjugate PauliMatrix

variable {c H G : Type*} [Fintype c] [DecidableEq c] [AddCommGroup H] [Module ℂ H]
  [Group G]
  {W W' : TMD.GaugeLink Lorentz.Vector G} (ρ : G →* unitaryGroup c ℂ)
  {F F' : Lorentz.Vector → Fin 2 → H →ₗ[ℂ] Matrix c c ℂ}
  (L : GluonLinkTopology) (U : H →ₗ[ℂ] H)

variable {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p p' : Lorentz.Vector}
  (Λ : ℝ) (n : Transverse)

local notation "R[" n "]" => Submodule.reflection ((ℝ ∙ n)ᗮ)
local notation "F[" n "]" => transverseIsometry (R[n])

variable (hW : ∀ a b, W' (F[n] a) (F[n] b) = W a b)
  (hF : ∀ a i w, F' (F[n] a) i (U w) =
    ∑ j : Fin 2, transverseIsometryMatrix (R[n]) i j • F a j w)
  (hU : ∀ a w, T (Multiplicative.ofAdd (F[n] a)) (U w) =
    U (T (Multiplicative.ofAdd a) w))

local notation "transport" =>
  fun {q : Lorentz.Vector} (w : MomentumEigenstate T q) =>
    w.mapLorentz (F[n]) (minkowskiProduct_transverseIsometry (R[n])) U hU

/-- Light-front parity, reflection of the transverse plane in the line orthogonal to a nonzero
vector `n`, reverses the antisymmetric helicity projection. -/
theorem regularGluonCorrelatorContract_σ2_lightFrontParity {ι κ : Type*}
    (hn : n ≠ 0)
    (vs : ι → MomentumEigenstate T p') (us : κ → MomentumEigenstate T p)
    (h : ∀ i j a b, Integrable (gluonLightFrontProfile W ρ F L Λ (vs a) (us b) i j))
    (x : ℝ) (kT : Transverse) :
    regularGluonCorrelatorContract W' ρ F' L Λ (fun a => transport (vs a))
        (fun b => transport (us b)) σ2
        (fun i j a b => integrable_gluonLightFrontProfile_transverseIsometry ρ L (R[n]) U hW hF hU
          Λ (vs a) (us b) (fun s t => h s t a b) i j) x (R[n] kT) =
      -regularGluonCorrelatorContract W ρ F L Λ vs us σ2 h x kT := by
  rw [regularGluonCorrelatorContract_σ2_transverseIsometry ρ L (R[n]) U hW hF hU Λ vs us h x kT,
    Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hn]
  simp

end EpsilonEridani.Particles.Parton.GTMD
