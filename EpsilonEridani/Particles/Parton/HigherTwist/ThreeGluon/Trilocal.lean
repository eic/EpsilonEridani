/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.QFT.QCD.CubicColor
public import EpsilonEridani.Particles.Parton.TMD.LinkPath.Basic

/-!
# Gauge-linked twist-three three-gluon operators

The two colour channels of the three-gluon operator are obtained by transporting the
fields to a common point along two chosen paths, then contracting with the symmetric
or antisymmetric cubic colour tensor. The colour contractions follow Beppu, Koike, Tanaka
and Yoshida, Phys. Rev. D **82** (2010), 054005, equations (1)–(2).

The field components are colour matrices with entries in a complex operator algebra.
The two orientations of the colour trace preserve the insertion order of the operators.
For generators in the defining representation with `Tr(Tᵃ Tᵇ) = δᵃᵇ / 2`, the weights are
the standard QCD `dᵃᵇᶜ` and `i fᵃᵇᶜ` in the common generator basis at the anchor, after
transport. In general the weights are given by `CubicColorChannel.contract`.

The transport uses an external classical (c-number) gauge link `W` acting through the
complex colour representation `ρ`. This models the transport of the QCD operator with
classical links. Staple displacements are `Λ • n` or `(-Λ) • n` at finite cutoff `Λ`.
For lightlike `n`, this is a light-cone cutoff.
The operator accepts arbitrary insertion points and matrix-valued fields.
The twist-three application takes the insertions on a common lightlike line and chooses
the `F^{+i}` components. When the collinear links are trivial in axial gauge,
`trilocal_eq_contract_of_isAxialGauge` gives the link-free QCD colour contraction.
-/

public section

namespace EpsilonEridani.Particles.Parton.HigherTwist.ThreeGluon

open Matrix GeneralLinearGroup EpsilonEridani.QFT.QCD

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A]

variable {V G : Type*} [AddCommGroup V] [Module ℝ V] [Group G]

/-- Gauge-linked trilocal colour contraction of three matrix-valued fields at `x, y, z`.
The external classical (c-number) gauge link `W` acts through `ρ` to transport the second and
third fields to `x` along `L₁` and `L₂`, respectively. Staple displacements are
`Λ • n` or `(-Λ) • n`, with finite cutoff `Λ`. This is a light-cone cutoff for lightlike `n`.
Straight paths are independent of `n` and `Λ`.
In the twist-three application the insertions lie on a lightlike line and the fields are
`F^{+i}` components. For trivial
collinear links, `trilocal_eq_contract_of_isAxialGauge` gives the link-free contraction.
The operator is complex-linear in each field. -/
def trilocal (c : CubicColorChannel) (W : TMD.GaugeLink V G) (ρ : G →* GeneralLinearGroup ι ℂ)
    (L₁ L₂ : TMD.LinkPath) (n : V) (Λ : ℝ) :
    (V → Matrix ι ι A) →ₗ[ℂ] (V → Matrix ι ι A) →ₗ[ℂ] (V → Matrix ι ι A) →ₗ[ℂ]
      (V → V → V → A) := by
  let transport (L : TMD.LinkPath) (x p : V) : (V → Matrix ι ι A) →ₗ[ℂ] Matrix ι ι A :=
    (conjAlgAutOfAlgebraMap ℂ (ρ (W.pathLink (L.cutoffPath n Λ x p)))).toLinearMap.comp
      (LinearMap.proj p)
  refine LinearMap.mk₂ ℂ (fun F₁ F₂ ↦
    LinearMap.pi fun x ↦ LinearMap.pi fun y ↦ LinearMap.pi fun z ↦
      (c.contract (F₁ x) (transport L₁ x y F₂)).comp (transport L₂ x z)) ?_ ?_ ?_ ?_
  · intro F₁ F₁' F₂
    ext F₃ x y z
    simp
  · intro r F₁ F₂
    ext F₃ x y z
    simp
  · intro F₁ F₂ F₂'
    ext F₃ x y z
    simp
  · intro r F₁ F₂
    ext F₃ x y z
    simp

-- Prefer the gauge-transformation and straight-path rules before expanding the link transports.
/-- The trilocal contraction with its two realized link transports. -/
@[simp 50]
theorem trilocal_apply (c : CubicColorChannel) (W : TMD.GaugeLink V G)
    (ρ : G →* GeneralLinearGroup ι ℂ) (L₁ L₂ : TMD.LinkPath) (n : V) (Λ : ℝ)
    (F₁ F₂ F₃ : V → Matrix ι ι A) (x y z : V) :
    trilocal c W ρ L₁ L₂ n Λ F₁ F₂ F₃ x y z =
      c.contract (F₁ x) (conjAlgAutOfAlgebraMap ℂ (ρ (W.pathLink (L₁.cutoffPath n Λ x y))) (F₂ y))
        (conjAlgAutOfAlgebraMap ℂ (ρ (W.pathLink (L₂.cutoffPath n Λ x z))) (F₃ z)) := by
  simp only [trilocal, LinearMap.mk₂_apply, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, AlgEquiv.toLinearMap_apply]

-- Simplify gauge transformations before evaluating straight links.
/-- With two straight paths the operator uses the direct links from the insertion points. -/
@[simp low]
theorem trilocal_straight (c : CubicColorChannel) (W : TMD.GaugeLink V G)
    (ρ : G →* GeneralLinearGroup ι ℂ) (n : V) (Λ : ℝ) (F₁ F₂ F₃ : V → Matrix ι ι A) (x y z : V) :
    trilocal c W ρ .straight .straight n Λ F₁ F₂ F₃ x y z =
      c.contract (F₁ x) (conjAlgAutOfAlgebraMap ℂ (ρ (W x y)) (F₂ y))
        (conjAlgAutOfAlgebraMap ℂ (ρ (W x z)) (F₃ z)) := by
  simp [trilocal_apply]

/-- For collinear insertions in the path direction, both links reduce to straight links. -/
theorem trilocal_of_sub_mem_span_singleton (c : CubicColorChannel)
    (W : TMD.GaugeLink V G) (ρ : G →* GeneralLinearGroup ι ℂ) (L₁ L₂ : TMD.LinkPath)
    (n : V) (Λ : ℝ) (F₁ F₂ F₃ : V → Matrix ι ι A) (x y z : V)
    (hy : y - x ∈ ℝ ∙ n) (hz : z - x ∈ ℝ ∙ n) :
    trilocal c W ρ L₁ L₂ n Λ F₁ F₂ F₃ x y z =
      trilocal c W ρ .straight .straight n Λ F₁ F₂ F₃ x y z := by
  rw [trilocal_straight, trilocal_apply,
    TMD.LinkPath.pathLink_cutoffPath_of_sub_mem_span_singleton W L₁ hy,
    TMD.LinkPath.pathLink_cutoffPath_of_sub_mem_span_singleton W L₂ hz]

/-- The three-gluon operator is invariant under a simultaneous local gauge transformation
of the link and all three inserted fields. -/
@[simp↓]
theorem trilocal_gaugeLink_smul (c : CubicColorChannel) (W : TMD.GaugeLink V G)
    (ρ : G →* GeneralLinearGroup ι ℂ) (L₁ L₂ : TMD.LinkPath) (n : V) (Λ : ℝ) (Ω : V → G)
    (F₁ F₂ F₃ : V → Matrix ι ι A) (x y z : V) :
    trilocal c (Ω • W) ρ L₁ L₂ n Λ
      (fun p ↦ conjAlgAutOfAlgebraMap ℂ (ρ (Ω p)) (F₁ p))
      (fun p ↦ conjAlgAutOfAlgebraMap ℂ (ρ (Ω p)) (F₂ p))
      (fun p ↦ conjAlgAutOfAlgebraMap ℂ (ρ (Ω p)) (F₃ p)) x y z =
      trilocal c W ρ L₁ L₂ n Λ F₁ F₂ F₃ x y z := by
  simp only [trilocal_apply, ← AlgEquiv.mul_apply, ← map_mul (conjAlgAutOfAlgebraMap ℂ),
    TMD.LinkPath.map_pathLink_cutoffPath_smul_mul]
  simp only [map_mul, AlgEquiv.mul_apply, CubicColorChannel.contract_conjAlgAutOfAlgebraMap]

/-- On the line through the anchor in direction `n`, the gauge-linked operator reduces to
the direct colour contraction in axial gauge. For lightlike `n` this is light-cone gauge. -/
theorem trilocal_eq_contract_of_isAxialGauge (c : CubicColorChannel) {W : TMD.GaugeLink V G}
    (ρ : G →* GeneralLinearGroup ι ℂ) (L₁ L₂ : TMD.LinkPath) {n : V} (hW : W.IsAxialGauge n)
    (Λ : ℝ) (F₁ F₂ F₃ : V → Matrix ι ι A) (x y z : V)
    (hy : y - x ∈ ℝ ∙ n) (hz : z - x ∈ ℝ ∙ n) :
    trilocal c W ρ L₁ L₂ n Λ F₁ F₂ F₃ x y z = c.contract (F₁ x) (F₂ y) (F₃ z) := by
  rw [trilocal_of_sub_mem_span_singleton c W ρ L₁ L₂ n Λ F₁ F₂ F₃ x y z hy hz,
    trilocal_straight, hW.apply_eq_one_of_sub_mem_span_singleton hy,
    hW.apply_eq_one_of_sub_mem_span_singleton hz]
  simp

end EpsilonEridani.Particles.Parton.HigherTwist.ThreeGluon
