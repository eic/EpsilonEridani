/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Physlib.QFT.PerturbationTheory.FeynmanDiagrams.Basic
public import EpsilonEridani.QFT.QCD.Basic
public import EpsilonEridani.QFT.PerturbationTheory.FeynmanDiagrams.YangMillsGaugeData
public import EpsilonEridani.QFT.PerturbationTheory.DimensionalRegularization.OneLoopScalars
public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.Instances.Complex
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Pow.AsymptoticsExtensions

/-!
# Feynman diagram extensions

## Standard Model Gauge Sectors

This module provides Feynman rules for all three Standard Model gauge sectors:
- U(1): massless photon / hypercharge boson propagator + Abelian vertex
- SU(2): W-boson propagator + non-abelian vertices
- SU(N): general non-abelian gauge boson + matter-fermion vertices

Regularization is developed from first principles in this file:
propagators are explicit complex-valued $i\varepsilon$ families.

Vertex organization remains contract-based for now, allowing later
replacement by explicit perturbative derivations.

This module extends `Physlib.QFT.PerturbationTheory.FeynmanDiagrams.Basic`, which is
currently a near-empty work in progress; none of the declarations below are ported
from that module.
-/

@[expose] public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace PerturbationTheory
namespace FeynmanDiagrams

open scoped InnerProductSpace
open scoped Lorentz.Vector

/-! ### Field and Index Types -/

/-- Lorentz index (0=time, 1,2,3=spatial). -/
def LorentzIndex := Fin 4

instance : DecidableEq LorentzIndex := by
  unfold LorentzIndex
  infer_instance

/-- Spacetime 4-momentum (in units of energy). -/
abbrev Momentum : Type := Lorentz.Vector 3

namespace Momentum

/-- Construct a momentum from its four components. -/
def mk (E p₁ p₂ p₃ : ℝ) : Momentum := ⟨fun
  | Sum.inl 0 => E
  | Sum.inr 0 => p₁
  | Sum.inr 1 => p₂
  | Sum.inr 2 => p₃⟩

end Momentum

/-- Color index in fundamental or adjoint representation. -/
structure ColorIndex (ColorDim : ℕ) : Type where
  /-- Representation label (fundamental or adjoint). -/
  rep : Bool  -- true = fundamental, false = adjoint
  /-- Index value in [0, ColorDim). -/
  idx : Fin ColorDim

/-- Flavor index for quarks and ghosts. -/
structure FlavorIndex (NumFlavors : ℕ) : Type where
  /-- Flavor value. -/
  f : Fin NumFlavors

variable {NumColors NumFlavors : ℕ} [Fact (1 < NumColors)] [Fact (0 < NumFlavors)]

/-! ### Propagators -/

/-- Euclidean spatial norm-squared of the spatial momentum components. -/
def spatialNormSq (k : Momentum) : ℝ :=
  ⟪Lorentz.Vector.spatialPart k, Lorentz.Vector.spatialPart k⟫_ℝ

/-- Minkowski momentum square with $(+,-,-,-)$ signature. -/
@[no_expose] def minkowskiSquare (k : Momentum) : ℝ :=
  ⟪k, k⟫ₘ

/-- The Minkowski momentum square is the Minkowski bilinear form evaluated on the momentum
twice. -/
lemma minkowskiSquare_eq_minkowskiProduct_toBilinForm (k : Momentum) :
    minkowskiSquare k = (Lorentz.Vector.minkowskiProduct (d := 3)).toBilinForm k k := by
  simp only [minkowskiSquare, ContinuousLinearMap.toBilinForm_apply]

/-- Mass-shell polynomial $k^2 - m^2$. -/
def massShellPolynomial (k : Momentum) (mass : ℝ) : ℝ :=
  minkowskiSquare k - mass ^ 2

/-- Complex denominator implementing the $+i\varepsilon$ prescription. -/
def regularizedDenominator (x ε : ℝ) : ℂ :=
  (x : ℂ) + Complex.I * (ε : ℂ)

/-- The real part of the regularized denominator is its real input. -/
@[simp] lemma regularizedDenominator_re (x ε : ℝ) : (regularizedDenominator x ε).re = x := by
  simp [regularizedDenominator]

/-- The imaginary part of the regularized denominator is the regulator. -/
@[simp] lemma regularizedDenominator_im (x ε : ℝ) : (regularizedDenominator x ε).im = ε := by
  simp [regularizedDenominator]

open Asymptotics in
/-- Along any filter, the regularized denominator is of the same asymptotic order as the
pair of its real input and regulator. It is `O(g)` exactly when both components are. -/
theorem isTheta_regularizedDenominator_prod {α : Type*} (l : Filter α) (x ε : α → ℝ) :
    (fun a ↦ regularizedDenominator (x a) (ε a)) =Θ[l] fun a ↦ (x a, ε a) := by
  let e := Complex.equivRealProdCLM
  have he : ∀ a, e (regularizedDenominator (x a) (ε a)) = (x a, ε a) := by
    intro a
    simp only [e, Complex.equivRealProdCLM_apply, regularizedDenominator_re,
      regularizedDenominator_im]
  exact ⟨(e.isBigO_comp_rev _ l).congr_right he, (e.isBigO_comp _ l).congr_left he⟩

open Asymptotics in
private theorem isBigO_prod_of_isBigO {α E : Type*} [Norm E] {l : Filter α}
    {x ε : α → ℝ} {g : α → E} (hx : x =O[l] g) (hε : ε =O[l] g) :
    (fun a ↦ (x a, ε a)) =O[l] g := by
  have hprod : (fun a ↦ (x a, ε a)) =O[l] fun a ↦ ‖x a‖ + ‖ε a‖ := by
    apply isBigO_of_le
    intro a
    rw [Prod.norm_def, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  exact hprod.trans ((isBigO_norm_left.mpr hx).add (isBigO_norm_left.mpr hε))

open Asymptotics in
/-- If the real input is `Θ(g)`, the regularized denominator is `Θ(g)` exactly when its
regulator is `O(g)`. -/
theorem isTheta_regularizedDenominator_iff_of_isTheta_re {α E : Type*}
    [Norm E] {l : Filter α} {x ε : α → ℝ} {g : α → E} (hx : x =Θ[l] g) :
    (fun a ↦ regularizedDenominator (x a) (ε a)) =Θ[l] g ↔ ε =O[l] g := by
  rw [(isTheta_regularizedDenominator_prod l x ε).isTheta_congr_left]
  exact ⟨fun h ↦ isBigO_snd_prod.trans h.isBigO,
    fun hε ↦ ⟨isBigO_prod_of_isBigO hx.isBigO hε, hx.symm.isBigO.prod_rightl ε⟩⟩

open Asymptotics in
/-- If the regulator is `Θ(g)`, the regularized denominator is `Θ(g)` exactly when its
real input is `O(g)`. -/
theorem isTheta_regularizedDenominator_iff_of_isTheta_im {α E : Type*}
    [Norm E] {l : Filter α} {x ε : α → ℝ} {g : α → E} (hε : ε =Θ[l] g) :
    (fun a ↦ regularizedDenominator (x a) (ε a)) =Θ[l] g ↔ x =O[l] g := by
  rw [(isTheta_regularizedDenominator_prod l x ε).isTheta_congr_left]
  exact ⟨fun h ↦ isBigO_fst_prod.trans h.isBigO,
    fun hx ↦ ⟨isBigO_prod_of_isBigO hx hε.isBigO, hε.symm.isBigO.prod_rightr x⟩⟩

open Asymptotics Topology in
/-- If the real input and regulator have orders `Θ(Q² * lam ^ a)` and `Θ(Q² * lam ^ r)`,
the denominator has order `Θ(Q² * lam ^ min a r)`. -/
theorem isTheta_regularizedDenominator_rpow {x ε : ℝ → ℝ} {Q a r : ℝ}
    (hx : x =Θ[𝓝[>] 0] fun lam ↦ Q ^ 2 * lam ^ a)
    (hε : ε =Θ[𝓝[>] 0] fun lam ↦ Q ^ 2 * lam ^ r) :
    (fun lam ↦ regularizedDenominator (x lam) (ε lam)) =Θ[𝓝[>] 0]
      fun lam ↦ Q ^ 2 * lam ^ min a r := by
  rcases le_total r a with hr | hr
  · rw [min_eq_right hr]
    exact (isTheta_regularizedDenominator_iff_of_isTheta_im hε).mpr
      (hx.isBigO.trans (IsBigO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_le _ hr))
  · rw [min_eq_left hr]
    exact (isTheta_regularizedDenominator_iff_of_isTheta_re hx).mpr
      (hε.isBigO.trans (IsBigO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_le _ hr))

/-- The $+i\varepsilon$ denominator is nonzero for all $\varepsilon > 0$. -/
lemma regularizedDenominator_ne_zero (x ε : ℝ) (hε : 0 < ε) :
    regularizedDenominator x ε ≠ 0 := by
  intro h
  have hz : (regularizedDenominator x ε).im = 0 := by
    simp [h]
  have hε0 : ε = 0 := by
    simpa only [regularizedDenominator_im] using hz
  exact hε.ne' hε0

/-- The massless denominator for gluon/ghost lines is nonzero for $\varepsilon > 0$. -/
lemma masslessDenominator_ne_zero (k : Momentum) (ε : ℝ) (hε : 0 < ε) :
    regularizedDenominator (minkowskiSquare k) ε ≠ 0 :=
  regularizedDenominator_ne_zero (minkowskiSquare k) ε hε

/-- The massive quark denominator is nonzero for $\varepsilon > 0$. -/
lemma massiveDenominator_ne_zero (k : Momentum) (mass ε : ℝ) (hε : 0 < ε) :
    regularizedDenominator (massShellPolynomial k mass) ε ≠ 0 :=
  regularizedDenominator_ne_zero (massShellPolynomial k mass) ε hε

/-! ### Boundary-Value Layer ($\varepsilon \to 0^+$) -/

/-- Advanced denominator implementing the $-i\varepsilon$ prescription. -/
def advancedDenominator (x ε : ℝ) : ℂ :=
  (x : ℂ) - Complex.I * (ε : ℂ)

/-- Generic right-limit (approach from positive side) at the origin. -/
def rightLimitAtZero (F : ℝ → ℂ) (L : ℂ) : Prop :=
  Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds L)

/-- Boundary-value set at $\varepsilon \to 0^+$ for a regularized family. -/
def boundaryValuesAtZeroPlus (F : ℝ → ℂ) : Set ℂ :=
  {L | rightLimitAtZero F L}

/-- Massless regularized family viewed as a total function of $\varepsilon$. -/
def masslessRegularizedFamily (k : Momentum) : ℝ → ℂ :=
  fun ε =>
    if _hε : 0 < ε then
      1 / regularizedDenominator (minkowskiSquare k) ε
    else
      0

/-- Massive regularized family viewed as a total function of $\varepsilon$. -/
def massiveRegularizedFamily (k : Momentum) (mass : ℝ) : ℝ → ℂ :=
  fun ε =>
    if _hε : 0 < ε then
      1 / regularizedDenominator (massShellPolynomial k mass) ε
    else
      0

/-! ### Causality Symmetry for $\pm i\varepsilon$ -/

/-- Complex conjugation maps $+i\varepsilon$ to $-i\varepsilon$. -/
lemma regularizedDenominator_conj (x ε : ℝ) :
    star (regularizedDenominator x ε) = advancedDenominator x ε := by
  simp [regularizedDenominator, advancedDenominator, sub_eq_add_neg]

/-- Complex conjugation maps $-i\varepsilon$ to $+i\varepsilon$. -/
lemma advancedDenominator_conj (x ε : ℝ) :
    star (advancedDenominator x ε) = regularizedDenominator x ε := by
  simp [regularizedDenominator, advancedDenominator]

/-- The real part of the advanced denominator is its real input. -/
@[simp] lemma advancedDenominator_re (x ε : ℝ) : (advancedDenominator x ε).re = x := by
  rw [← regularizedDenominator_conj]
  simp only [Complex.star_def, Complex.conj_re, regularizedDenominator_re]

/-- The imaginary part of the advanced denominator is the negated regulator. -/
@[simp] lemma advancedDenominator_im (x ε : ℝ) : (advancedDenominator x ε).im = -ε := by
  rw [← regularizedDenominator_conj]
  simp only [Complex.star_def, Complex.conj_im, regularizedDenominator_im]

/-- Placeholder for gluon propagator in momentum space with gauge-choice data.
    In covariant gauges: D_μν(k) = -g_μν / (k² + iε) + gauge-dependent term.
    Later replaced by explicit expression from quantization. -/
def gluonPropagator (k : Momentum) (_μ _ν : LorentzIndex) (_ξ ε : ℝ) (_hε : 0 < ε) : ℂ :=
  1 / regularizedDenominator (minkowskiSquare k) ε

/-- Placeholder for quark propagator in momentum space.
    S_ab(k) = [γ_μ k^μ - m] / (k² - m² + iε) with color δ_ab.
    Later replaced by explicit Dirac structure from quantization. -/
def quarkPropagator (k : Momentum) (mass ε : ℝ) (_hε : 0 < ε) : ℂ :=
  1 / regularizedDenominator (massShellPolynomial k mass) ε

/-- Placeholder for ghost propagator in momentum space.
    G(k) = 1 / (k² + iε) = 1 / ((k^0)² - k² + iε).
    Later replaced by explicit expression from gauge fixing. -/
def ghostPropagator (k : Momentum) (ε : ℝ) (_hε : 0 < ε) : ℂ :=
  1 / regularizedDenominator (minkowskiSquare k) ε

/-! ### Numerator-Lifted Propagator Forms -/

/-- Minkowski metric with $(+,-,-,-)$ signature. -/
def minkowskiMetric (μ ν : LorentzIndex) : ℝ :=
  if _h : μ = ν then
    if μ.val = 0 then 1 else -1
  else
    0

/-- Contravariant momentum component. -/
def momentumComponent (k : Momentum) (μ : LorentzIndex) : ℝ :=
  match μ.val with
  | 0 => k (Sum.inl 0)
  | 1 => k (Sum.inr 0)
  | 2 => k (Sum.inr 1)
  | _ => k (Sum.inr 2)

/-- Minimal Dirac numerator container for $\gamma\!\cdot\!k + m$. -/
structure DiracNumerator where
  /-- Scalar coefficient multiplying the identity in Dirac space. -/
  scalarPart : ℂ
  /-- Vector coefficients multiplying gamma matrices. -/
  vectorPart : LorentzIndex → ℂ

/-- Quark Dirac numerator $\gamma\!\cdot\!k + m$ as coefficients. -/
def quarkDiracNumerator (k : Momentum) (mass : ℝ) : DiracNumerator where
  scalarPart := (mass : ℂ)
  vectorPart := fun μ => (momentumComponent k μ : ℂ)

/-- Tensor-lifted gluon propagator (scalar denominator with $g_{\mu\nu}$ numerator). -/
def gluonPropagatorTensor (k : Momentum) (μ ν : LorentzIndex) (ξ ε : ℝ) (hε : 0 < ε) : ℂ :=
  (minkowskiMetric μ ν : ℂ) * gluonPropagator k μ ν ξ ε hε

/-- Numerator-lifted quark propagator data. -/
structure QuarkPropagatorWithNumerator where
  /-- Dirac numerator coefficients. -/
  numerator : DiracNumerator
  /-- Scalar denominator factor. -/
  denominator : ℂ

/-- Quark propagator written as numerator data over the regularized denominator. -/
def quarkPropagatorLifted (k : Momentum) (mass ε : ℝ) (_hε : 0 < ε) :
    QuarkPropagatorWithNumerator where
  numerator := quarkDiracNumerator k mass
  denominator := regularizedDenominator (massShellPolynomial k mass) ε

/-! ### Vertex Functions (Color-Stripped) -/

/-- Numerical data attached to a gauge-fermion (matter-boson) vertex.
    Generic form: `V^μ = -i g γ^μ T^a` where `T^a` is a representation generator.
    Applies to quark-gluon (SU(3)), lepton-W (SU(2)), and fermion-B (U(1)) vertices.

    This record carries only the coupling and a Lorentz-structure flag.  It makes no
    gauge-covariance claim: stating gauge covariance of a vertex needs a formalized
    gauge theory (path integral / BRST), which this library does not yet have. -/
structure GaugeFermionVertexData where
  /-- Coupling strength times representation-generator factor. -/
  colorCoupling : ℝ
  /-- Lorentz-structure flag (Dirac γ^μ term present). -/
  lorentzStructure : Bool

/-- Backward-compatible alias: quark-gluon vertex contract. -/
abbrev QuarkGluonVertexData := GaugeFermionVertexData

/-- Numerical data attached to a 3-gauge-boson vertex.
    Generic form: `V^(3) ∝ g f^abc` where `f^abc` are the Lie algebra structure constants.
    Zero for U(1) (abelian); present for SU(2), SU(3), and any non-abelian factor.

    Only the coupling strength is recorded.  The structure-constant and kinematic-factor
    content of the vertex is not asserted: the vertex itself is not represented as a
    tensor here, so there is nothing for such a claim to be about. -/
structure ThreeGaugeBosonVertexData where
  /-- Coupling strength (proportional to `g`). -/
  couplingStrength : ℝ

/-- Backward-compatible alias: 3-gluon vertex contract. -/
abbrev ThreeGluonVertexData := ThreeGaugeBosonVertexData

/-- Numerical data attached to a 4-gauge-boson vertex.
    Comes from the `[Dμ, Dν]²` term in the covariant-derivative expansion.
    Zero for U(1); present for SU(2) and SU(3).

    Only the coupling strength is recorded; the color-tensor and cyclic-permutation
    content of the vertex is not asserted, for the same reason as in the 3-boson case. -/
structure FourGaugeBosonVertexData where
  /-- Coupling strength (∝ g²). -/
  couplingStrength : ℝ

/-- Backward-compatible alias: 4-gluon vertex contract. -/
abbrev FourGluonVertexData := FourGaugeBosonVertexData

/-- Numerical data attached to a ghost-gauge-boson vertex.
    Generic form: `V = -g f^abc ∂^μ`; absent in U(1), present in SU(2) and SU(3).

    The Faddeev-Popov identity itself is not asserted here: it is a statement about
    the gauge-fixed path-integral measure, which this library does not formalize. -/
structure GhostGaugeBosonVertexData where
  /-- Coupling strength (proportional to `g`). -/
  couplingStrength : ℝ
  /-- Color structure: fully antisymmetric structure constants `f^abc`. -/
  colorStructure : Bool
  /-- Derivative coupling (vertex is momentum-dependent). -/
  isDeri : Bool

/-- Backward-compatible alias: ghost-gluon vertex contract. -/
abbrev GhostGluonVertexData := GhostGaugeBosonVertexData

/-! ### Generic Gauge-Theory Feynman Rules Bundle -/

/-- Bundled gauge-theory Feynman rules, parameterised by gauge sector.

This structure is sector-agnostic: it covers U(1) (photon / hypercharge),
SU(2) (W bosons), and SU(N) (gluons). The vertex contracts encode which
interactions are present for a given sector. -/
structure GaugeFeynmanRules where
  /-- Gauge-boson propagator (massless in covariant gauge). -/
  gaugePropagator : ∀ (_k : Momentum) (_μ _ν : LorentzIndex) (_ξ ε : ℝ), 0 < ε → ℂ
  /-- Matter-fermion propagator. -/
  matterPropagator : ∀ (_k : Momentum) (_mass ε : ℝ), 0 < ε → ℂ
  /-- Ghost propagator (trivial for U(1), Faddeev-Popov for non-abelian). -/
  ghostPropagator : ∀ (_k : Momentum) (ε : ℝ), 0 < ε → ℂ
  /-- Gauge-fermion vertex contract. -/
  gaugeFermionVertex : GaugeFermionVertexData
  /-- 3-boson vertex contract (coupling = 0 for abelian sectors). -/
  threeBosonVertex : ThreeGaugeBosonVertexData
  /-- 4-boson vertex contract (coupling = 0 for abelian sectors). -/
  fourBosonVertex : FourGaugeBosonVertexData
  /-- Ghost-boson vertex contract (trivial for abelian sectors). -/
  ghostBosonVertex : GhostGaugeBosonVertexData
  /-- Running coupling at scale μ. -/
  runningCoupling : ℝ → ℝ

/-- Backward-compatible alias: QCD Feynman rules = generic gauge Feynman rules. -/
abbrev QCDFeynmanRules := GaugeFeynmanRules

/-- Standard non-abelian gauge rules with coupling `g` (e.g. SU(3) or SU(2)). -/
def nonAbelianGaugeRules (g : ℝ) : GaugeFeynmanRules where
  gaugePropagator := gluonPropagator
  matterPropagator := quarkPropagator
  ghostPropagator := ghostPropagator
  gaugeFermionVertex := ⟨g,    true⟩
  threeBosonVertex := ⟨g⟩
  fourBosonVertex := ⟨g^2⟩
  ghostBosonVertex := ⟨g,   true, true⟩
  runningCoupling := fun _ => g

/-- Standard minimal-subtraction non-abelian rules; alias for SU(3) (QCD). -/
def qcdStandardRules (g_s : ℝ) : GaugeFeynmanRules := nonAbelianGaugeRules g_s

/-- U(1) Abelian gauge rules with coupling `g` (e.g. hypercharge or QED).

For an abelian gauge sector the 3- and 4-boson self-coupling constants are zero
and there are no Faddeev-Popov ghost interactions. -/
def u1AbelianGaugeRules (g : ℝ) : GaugeFeynmanRules where
  gaugePropagator := gluonPropagator   -- same denominator form as any massless boson
  matterPropagator := quarkPropagator
  ghostPropagator := ghostPropagator
  gaugeFermionVertex := ⟨g, true⟩
  threeBosonVertex := ⟨0⟩            -- no cubic self-coupling
  fourBosonVertex := ⟨0⟩            -- no quartic self-coupling
  ghostBosonVertex := ⟨0, false, false⟩    -- ghosts decouple
  runningCoupling := fun _ => g

/-- SU(2) weak-isospin gauge rules with coupling `g_w`. -/
def su2GaugeRules (g_w : ℝ) : GaugeFeynmanRules := nonAbelianGaugeRules g_w

/-! ### Diagram Assembly Theorems -/

/-- Contract: one-loop gauge diagram requiring regularization.

`needsRegularization` is a bare `Prop` parameter: instantiating it with `True` satisfies
the contract, so the structure asserts nothing about the diagram on its own.  It is
retained because `QFT.Scattering.DIS.PVES.Examples.Moller.Basic` projects it; stating it
properly needs a representation of the loop integrand, which this module does not have. -/
structure OneLoopGaugeDiagramAssumptions (rules : GaugeFeynmanRules)
  (k_in k_out : Momentum) : Type where
  /-- Requires regularization (iε or dimensional). -/
  needsRegularization : Prop
  /-- Witness that regularization is required. -/
  hNeedsRegularization : needsRegularization

-- `simpNF` false positive: with the witness fields of both sides in context, `simp [*]` turns
-- both sides of the generated `mk.injEq` into `True`, so it reports the lemma as provable.
attribute [nolint simpNF] OneLoopGaugeDiagramAssumptions.mk.injEq

/-- Backward-compatible alias. -/
abbrev OneLoopBoxDiagramAssumptions := OneLoopGaugeDiagramAssumptions

/-- Lemma: one-loop gauge diagram requires regularization for pole extraction. -/
lemma oneLoopGauge_requiresRegularization (rules : GaugeFeynmanRules)
    (k_in k_out : Momentum) (diag_asm : OneLoopGaugeDiagramAssumptions rules k_in k_out) :
    diag_asm.needsRegularization := diag_asm.hNeedsRegularization

/-- Backward-compatible alias. -/
lemma oneLoopBox_requiresRegularization (rules : GaugeFeynmanRules)
    (k_in k_out : Momentum) (diag_asm : OneLoopGaugeDiagramAssumptions rules k_in k_out) :
    diag_asm.needsRegularization :=
  oneLoopGauge_requiresRegularization rules k_in k_out diag_asm

/-! ### Concrete One-Loop Self-Energy Diagram Classes -/

open EpsilonEridani.QFT.PerturbationTheory.DimensionalRegularization.OneLoopScalars

/-- Concrete one-loop gauge-boson self-energy diagram data. -/
structure GaugeBosonSelfEnergyDiagram (rules : GaugeFeynmanRules) : Type where
  /-- External momentum carried by the two-point function. -/
  externalMomentum : Momentum
  /-- Underlying one-loop regularization witness. -/
  loopAssumptions : OneLoopGaugeDiagramAssumptions rules externalMomentum externalMomentum

/-- Concrete one-loop ghost self-energy diagram data. -/
structure GhostSelfEnergyDiagram (rules : GaugeFeynmanRules) : Type where
  /-- External momentum carried by the ghost two-point function. -/
  externalMomentum : Momentum
  /-- Underlying one-loop regularization witness. -/
  loopAssumptions : OneLoopGaugeDiagramAssumptions rules externalMomentum externalMomentum

/-- Concrete one-loop fermion self-energy diagram data. -/
structure FermionSelfEnergyDiagram (rules : GaugeFeynmanRules) : Type where
  /-- External momentum carried by the fermion two-point function. -/
  externalMomentum : Momentum
  /-- Underlying one-loop regularization witness. -/
  loopAssumptions : OneLoopGaugeDiagramAssumptions rules externalMomentum externalMomentum

/-- A bundled collection of the three one-loop self-energy diagram classes used by the
beta-function proof: gauge-boson, ghost, and fermion loops. -/
structure OneLoopSelfEnergyDiagramBundle (rules : GaugeFeynmanRules) : Type where
  /-- Gauge-boson self-energy diagram. -/
  gaugeBoson : GaugeBosonSelfEnergyDiagram rules
  /-- Ghost self-energy diagram. -/
  ghost : GhostSelfEnergyDiagram rules
  /-- Fermion self-energy diagram. -/
  fermion : FermionSelfEnergyDiagram rules

/-- Gauge-boson self-energy diagrams require regularization. -/
lemma GaugeBosonSelfEnergyDiagram.needsRegularization
    {rules : GaugeFeynmanRules} (diag : GaugeBosonSelfEnergyDiagram rules) :
    diag.loopAssumptions.needsRegularization :=
  oneLoopGauge_requiresRegularization
    rules diag.externalMomentum diag.externalMomentum diag.loopAssumptions

/-- Ghost self-energy diagrams require regularization. -/
lemma GhostSelfEnergyDiagram.needsRegularization
    {rules : GaugeFeynmanRules} (diag : GhostSelfEnergyDiagram rules) :
    diag.loopAssumptions.needsRegularization :=
  oneLoopGauge_requiresRegularization
    rules diag.externalMomentum diag.externalMomentum diag.loopAssumptions

/-- Fermion self-energy diagrams require regularization. -/
lemma FermionSelfEnergyDiagram.needsRegularization
    {rules : GaugeFeynmanRules} (diag : FermionSelfEnergyDiagram rules) :
    diag.loopAssumptions.needsRegularization :=
  oneLoopGauge_requiresRegularization
    rules diag.externalMomentum diag.externalMomentum diag.loopAssumptions

/-- Diagram-evaluation assumptions identifying the scalar masters extracted from a
bundle of concrete self-energy diagrams. -/
structure OneLoopSelfEnergyEvaluationAssumptions
    {rules : GaugeFeynmanRules}
  (bundle : OneLoopSelfEnergyDiagramBundle rules) : Type where
  /-- Scalar master extracted from the gauge-boson self-energy diagram. -/
  gaugeBosonMaster : ScalarMasterIntegral
  /-- Scalar master extracted from the ghost self-energy diagram. -/
  ghostMaster : ScalarMasterIntegral
  /-- Scalar master extracted from the fermion self-energy diagram. -/
  fermionMaster : ScalarMasterIntegral
  /-- In the standard one-loop normalization, the gauge-boson diagram evaluates to the
  canonical gauge-boson self-energy master. -/
  hGaugeBosonMaster : gaugeBosonMaster = gaugeBosonSelfEnergyMaster
  /-- In the standard one-loop normalization, the ghost diagram evaluates to the
  canonical ghost self-energy master. -/
  hGhostMaster : ghostMaster = ghostSelfEnergyMaster
  /-- In the standard one-loop normalization, the fermion diagram evaluates to the
  canonical fermion self-energy master. -/
  hFermionMaster : fermionMaster = fermionSelfEnergyMaster

-- `simpNF` false positive: the equation fields of both sides rewrite every master to the same
-- canonical one, so `simp [*]` reduces the generated `mk.injEq` to `True`.
attribute [nolint simpNF] OneLoopSelfEnergyEvaluationAssumptions.mk.injEq

end FeynmanDiagrams
end PerturbationTheory
end QFT
end EpsilonEridani
