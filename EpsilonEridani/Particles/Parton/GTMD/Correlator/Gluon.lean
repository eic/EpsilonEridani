/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
import EpsilonEridani.Mathematics.MeasureTheory.Group.IntegralExtensions

/-!
# Gluon correlators with two staple links

The gluon correlator contains two field-strength insertions with transverse indices open,
joined by two fundamental Wilson lines in a colour trace. The Weizsäcker–Williams topology
uses two staples to the same light-cone infinity, while the dipole topology uses staples to
opposite infinities. Each topology also has a reversed orientation.

We treat the leading-twist components `F^{+i}` as linear field maps from external states
to colour matrices, with a classical unitary gauge link, as in the model of
`GTMD.regularQuarkCorrelator`. The colour trace pairs the outgoing and incoming field amplitudes,
with one link on each side of the incoming amplitude. The staples are realized at finite
light-cone cutoff. The Fourier integral is over the separation on the light front, with
the gluon normalization `2 / (x P⁺)` multiplying the colour trace and measure
`dz⁻ d²z_T / (2π)³` (generators normalized by `Tr(tᵃ tᵇ) = δᵃᵇ / 2`).

The open transverse indices permit the unpolarized trace and the antisymmetric helicity
projection of the gluon correlator. Hermiticity exchanges both the external states and
the field-strength indices, preserving the link topology and orientation.

## References

* F. Dominguez, C. Marquet, B.-W. Xiao and F. Yuan, *Universality of unintegrated gluon
  distributions at small x*, Phys. Rev. D 83 (2011) 105005, arXiv:1101.0715.
* C. Lorcé and B. Pasquini, *Structure analysis of the generalized correlator of quark
  and gluon for a spin-1/2 target*, JHEP 09 (2013) 138, arXiv:1307.4497.
-/

public section

noncomputable section

namespace EpsilonEridani.Particles.Parton.GTMD

open MeasureTheory Lorentz.Vector LightFront Matrix
open scoped InnerProductSpace ComplexConjugate Matrix PauliMatrix

/-- The two staple-link topologies of gluon GTMDs, with the orientation of the first
staple specified by `future` (true for the future-pointing staple). -/
inductive GluonLinkTopology where
  /-- Both staples extend towards the same light-cone infinity. -/
  | weizsaeckerWilliams (future : Bool)
  /-- The staples extend towards opposite light-cone infinities. -/
  | dipole (future : Bool)
  deriving DecidableEq

namespace GluonLinkTopology

/-- The link from the outgoing to the incoming field insertion. -/
def firstPath : GluonLinkTopology → TMD.LinkPath
  | .weizsaeckerWilliams true | .dipole true => .stapleFuture
  | .weizsaeckerWilliams false | .dipole false => .staplePast

/-- The link from the incoming to the outgoing field insertion. -/
def secondPath : GluonLinkTopology → TMD.LinkPath
  | .weizsaeckerWilliams future => firstPath (.weizsaeckerWilliams future)
  | .dipole future => (firstPath (.dipole future)).reverse

@[simp]
lemma firstPath_weizsaeckerWilliams (future : Bool) :
    (weizsaeckerWilliams future).firstPath =
      if future then .stapleFuture else .staplePast := by cases future <;> rfl

@[simp]
lemma firstPath_dipole (future : Bool) :
    (dipole future).firstPath = if future then .stapleFuture else .staplePast := by
  cases future <;> rfl

@[simp]
lemma secondPath_weizsaeckerWilliams (future : Bool) :
    (weizsaeckerWilliams future).secondPath = (weizsaeckerWilliams future).firstPath := (rfl)

@[simp]
lemma secondPath_dipole (future : Bool) :
    (dipole future).secondPath = (dipole future).firstPath.reverse := (rfl)

/-- The dipole topology always uses two distinct staple paths. -/
lemma firstPath_ne_secondPath_dipole (future : Bool) :
    (dipole future).firstPath ≠ (dipole future).secondPath := by
  cases future <;> simp

/-- Light-cone reversal reverses both staples and preserves the topology. -/
def reverse : GluonLinkTopology → GluonLinkTopology
  | .weizsaeckerWilliams future => .weizsaeckerWilliams (!future)
  | .dipole future => .dipole (!future)

@[simp]
lemma reverse_weizsaeckerWilliams (future : Bool) :
    (weizsaeckerWilliams future).reverse = weizsaeckerWilliams (!future) := (rfl)

@[simp]
lemma reverse_dipole (future : Bool) :
    (dipole future).reverse = dipole (!future) := (rfl)

@[simp]
lemma reverse_reverse (L : GluonLinkTopology) : L.reverse.reverse = L := by
  cases L <;> simp

@[simp]
lemma firstPath_reverse (L : GluonLinkTopology) :
    L.reverse.firstPath = L.firstPath.reverse := by
  cases L <;> rename_i f <;> cases f <;> simp

@[simp]
lemma secondPath_reverse (L : GluonLinkTopology) :
    L.reverse.secondPath = L.secondPath.reverse := by
  cases L <;> rename_i f <;> cases f <;> simp

end GluonLinkTopology

variable {c H : Type*} [Fintype c] [DecidableEq c] [AddCommGroup H] [Module ℂ H]
  (W : TMD.GaugeLink Lorentz.Vector (unitaryGroup c ℂ))
  (F : Lorentz.Vector → Fin 2 → H →ₗ[ℂ] Matrix c c ℂ)
  (L : GluonLinkTopology)

/-- A gluon bilocal with open transverse field-strength indices `i, j`, between
outgoing state `v` and incoming state `u`. The two links follow the opposite directions
around the colour trace, with their staple paths determined by `L`. -/
def gluonBilocal (n : Lorentz.Vector) (Λ : ℝ) (a b : Lorentz.Vector)
    (i j : Fin 2) (v u : H) : ℂ :=
  trace ((F a i v)ᴴ * (W.pathLink (L.firstPath.cutoffPath n Λ a b) : Matrix c c ℂ) *
    F b j u * (W.pathLink (L.secondPath.cutoffPath n Λ b a) : Matrix c c ℂ))

lemma gluonBilocal_def (n : Lorentz.Vector) (Λ : ℝ) (a b : Lorentz.Vector)
    (i j : Fin 2) (v u : H) :
    gluonBilocal W F L n Λ a b i j v u =
      trace ((F a i v)ᴴ * (W.pathLink (L.firstPath.cutoffPath n Λ a b) : Matrix c c ℂ) *
        F b j u * (W.pathLink (L.secondPath.cutoffPath n Λ b a) : Matrix c c ℂ)) := (rfl)

/-- Exchanging the insertions and external states conjugates the bilocal while preserving
both staple paths. -/
theorem gluonBilocal_swap (n : Lorentz.Vector) (Λ : ℝ) (a b : Lorentz.Vector)
    (i j : Fin 2) (v u : H) :
    gluonBilocal W F L n Λ b a j i u v = conj (gluonBilocal W F L n Λ a b i j v u) := by
  rw [gluonBilocal_def, gluonBilocal_def, ← Complex.star_def, ← trace_conjTranspose,
    TMD.LinkPath.pathLink_cutoffPath_swap_eq_inv W L.firstPath n Λ a b,
    TMD.LinkPath.pathLink_cutoffPath_swap_eq_inv W L.secondPath n Λ b a]
  simp only [UnitaryGroup.inv_val, star_eq_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose]
  conv_rhs => rw [trace_mul_comm]
  simp only [Matrix.mul_assoc]

variable {F} in
/-- Simultaneous gauge transformation of the field strengths by local colour conjugation
and of both links by their endpoint transformations preserves the bilocal. -/
theorem gluonBilocal_gaugeLink_smul (Ω : Lorentz.Vector → unitaryGroup c ℂ)
    {F' : Lorentz.Vector → Fin 2 → H →ₗ[ℂ] Matrix c c ℂ}
    (hF : ∀ a i v, F' a i v = (Ω a : Matrix c c ℂ) * F a i v *
      (Ω a : Matrix c c ℂ)ᴴ)
    (n : Lorentz.Vector) (Λ : ℝ) (a b : Lorentz.Vector) (i j : Fin 2) (v u : H) :
    gluonBilocal (Ω • W) F' L n Λ a b i j v u = gluonBilocal W F L n Λ a b i j v u := by
  simp only [gluonBilocal_def, hF, TMD.LinkPath.pathLink_cutoffPath_smul,
    UnitaryGroup.mul_val, UnitaryGroup.inv_val, star_eq_conjTranspose, conjTranspose_mul,
    conjTranspose_conjTranspose]
  let A : Matrix c c ℂ := Ω a
  let B : Matrix c c ℂ := Ω b
  let U : Matrix c c ℂ := W.pathLink (L.firstPath.cutoffPath n Λ a b)
  let V : Matrix c c ℂ := W.pathLink (L.secondPath.cutoffPath n Λ b a)
  have ha : Aᴴ * A = 1 := UnitaryGroup.star_mul_self (Ω a)
  have hb : Bᴴ * B = 1 := UnitaryGroup.star_mul_self (Ω b)
  -- Regroup the products so each pair of endpoint matrices cancels.
  calc
    _ = trace (A * ((F a i v)ᴴ * (Aᴴ * A) * U * (Bᴴ * B) * F b j u *
        (Bᴴ * B) * V) * Aᴴ) := by
      congr 1
      dsimp only [A, B, U, V]
      noncomm_ring
    _ = trace ((F a i v)ᴴ * U * F b j u * V) := by
      rw [ha, hb]
      simp only [mul_one]
      rw [trace_mul_cycle, ha, one_mul]
    _ = _ := rfl

/-- At separation along the staple direction, both links collapse onto the straight
segments, giving the same bilocal independently of the link topology. -/
theorem gluonBilocal_of_sub_mem_span_singleton {n a b : Lorentz.Vector}
    (h : b - a ∈ ℝ ∙ n) (Λ : ℝ) (i j : Fin 2) (v u : H) :
    gluonBilocal W F L n Λ a b i j v u =
      trace ((F a i v)ᴴ * (W a b : Matrix c c ℂ) * F b j u * (W b a : Matrix c c ℂ)) := by
  have h' : a - b ∈ ℝ ∙ n := by
    rw [← neg_sub]
    exact Submodule.neg_mem _ h
  rw [gluonBilocal_def, TMD.LinkPath.pathLink_cutoffPath_of_sub_mem_span_singleton W _ h,
    TMD.LinkPath.pathLink_cutoffPath_of_sub_mem_span_singleton W _ h']

variable {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p p' : Lorentz.Vector}
  (Λ : ℝ) (v : MomentumEigenstate T p') (u : MomentumEigenstate T p)

/-- The gluon bilocal at light-front separation `z = (0, z⁻, z_T)`, with the fields at
`-z/2` and `z/2` and both staple legs parallel to the minus direction. -/
def gluonLightFrontProfile (i j : Fin 2) (z : ℝ × Transverse) : ℂ :=
  gluonBilocal W F L (ofLightFront 0 1 0) Λ
    (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2)))
    (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)) i j v.val u.val

lemma gluonLightFrontProfile_def (i j : Fin 2) (z : ℝ × Transverse) :
    gluonLightFrontProfile W F L Λ v u i j z =
      gluonBilocal W F L (ofLightFront 0 1 0) Λ
        (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2)))
        (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)) i j v.val u.val := (rfl)

variable {F} in
/-- The light-front profile is invariant under the simultaneous gauge transformation of
the field strengths and the two links. -/
theorem gluonLightFrontProfile_gaugeLink_smul (Ω : Lorentz.Vector → unitaryGroup c ℂ)
    {F' : Lorentz.Vector → Fin 2 → H →ₗ[ℂ] Matrix c c ℂ}
    (hF : ∀ a i v, F' a i v = (Ω a : Matrix c c ℂ) * F a i v *
      (Ω a : Matrix c c ℂ)ᴴ) (i j : Fin 2) (z : ℝ × Transverse) :
    gluonLightFrontProfile (Ω • W) F' L Λ v u i j z =
      gluonLightFrontProfile W F L Λ v u i j z :=
  gluonBilocal_gaugeLink_smul W L Ω hF _ Λ _ _ i j v.val u.val

/-- Exchanging the external states and transverse indices conjugates and reflects the profile. -/
theorem gluonLightFrontProfile_swap (i j : Fin 2) (z : ℝ × Transverse) :
    gluonLightFrontProfile W F L Λ u v j i z =
      conj (gluonLightFrontProfile W F L Λ v u i j (-z)) := by
  simp only [gluonLightFrontProfile_def, Prod.fst_neg, Prod.snd_neg, neg_div, neg_neg,
    _root_.smul_neg]
  exact gluonBilocal_swap W F L _ Λ _ _ i j v.val u.val

/-- Exchanging the states and transverse indices preserves profile integrability. -/
theorem integrable_gluonLightFrontProfile_swap {i j : Fin 2}
    (h : Integrable (gluonLightFrontProfile W F L Λ v u i j)) :
    Integrable (gluonLightFrontProfile W F L Λ u v j i) :=
  h.of_eq_conj_neg (gluonLightFrontProfile_swap W F L Λ v u i j)

/-- The regular finite-cutoff gluon correlator with the specified link topology.
The transverse momentum `kT` is the parton transverse momentum in the light-front frame
with staple direction `ofLightFront 0 1 0`. When `transversePart (p + p') = 0`, `x` and `kT`
are the GTMD variables (`regularGluonCorrelator_ofMomenta`). The profile must be integrable.
At `x P⁺ = 0` the value is zero by the total-division convention. -/
def regularGluonCorrelator (i j : Fin 2)
    (_h : Integrable (gluonLightFrontProfile W F L Λ v u i j)) (x : ℝ) (kT : Transverse) : ℂ :=
  (↑(4 * Real.pi ^ 3 * (x * plusComponent ((2⁻¹ : ℝ) • (p + p'))) : ℝ) : ℂ)⁻¹ *
    lightFrontFourier (x * plusComponent ((2⁻¹ : ℝ) • (p + p'))) kT
      (gluonLightFrontProfile W F L Λ v u i j)

lemma regularGluonCorrelator_def (i j : Fin 2)
    (h : Integrable (gluonLightFrontProfile W F L Λ v u i j)) (x : ℝ) (kT : Transverse) :
    regularGluonCorrelator W F L Λ v u i j h x kT =
      (↑(4 * Real.pi ^ 3 * (x * plusComponent ((2⁻¹ : ℝ) • (p + p'))) : ℝ) : ℂ)⁻¹ *
        lightFrontFourier (x * plusComponent ((2⁻¹ : ℝ) • (p + p'))) kT
          (gluonLightFrontProfile W F L Λ v u i j) := (rfl)

/-- In a frame with no average transverse hadron momentum, the momentum fraction and
relative transverse momentum in the GTMD kinematics are the Fourier arguments of the
gluon correlator. -/
theorem regularGluonCorrelator_ofMomenta (i j : Fin 2)
    (h : Integrable (gluonLightFrontProfile W F L Λ v u i j)) (k : Lorentz.Vector)
    (hT : transversePart (p + p') = 0) :
    regularGluonCorrelator W F L Λ v u i j h (Kinematics.ofMomenta p p' k).x
        (Kinematics.ofMomenta p p' k).kT =
      regularGluonCorrelator W F L Λ v u i j h
        (plusComponent k / plusComponent ((2⁻¹ : ℝ) • (p + p'))) (transversePart k) := by
  rw [regularGluonCorrelator_def, regularGluonCorrelator_def, lightFrontFourier_ofMomenta p p' k hT,
    Kinematics.x_ofMomenta_eq_div]

/-- Hermiticity of the regular gluon correlator, for either topology and orientation. -/
theorem regularGluonCorrelator_swap {i j : Fin 2}
    (h : Integrable (gluonLightFrontProfile W F L Λ v u i j)) (x : ℝ) (kT : Transverse) :
    regularGluonCorrelator W F L Λ u v j i
        (integrable_gluonLightFrontProfile_swap W F L Λ v u h) x kT =
      conj (regularGluonCorrelator W F L Λ v u i j h x kT) := by
  rw [regularGluonCorrelator_def, regularGluonCorrelator_def, add_comm p' p, map_mul,
    lightFrontFourier_eq_conj_of_eq_conj_neg (gluonLightFrontProfile_swap W F L Λ v u i j)]
  simp only [← Complex.ofReal_inv, Complex.conj_ofReal]

variable {F} in
/-- Profile integrability is preserved by simultaneous gauge transformations. -/
theorem integrable_gluonLightFrontProfile_gaugeLink_smul
    (Ω : Lorentz.Vector → unitaryGroup c ℂ)
    {F' : Lorentz.Vector → Fin 2 → H →ₗ[ℂ] Matrix c c ℂ}
    (hF : ∀ a i v, F' a i v = (Ω a : Matrix c c ℂ) * F a i v *
      (Ω a : Matrix c c ℂ)ᴴ) {i j : Fin 2}
    (h : Integrable (gluonLightFrontProfile W F L Λ v u i j)) :
    Integrable (gluonLightFrontProfile (Ω • W) F' L Λ v u i j) := by
  convert h using 1
  funext z
  exact gluonLightFrontProfile_gaugeLink_smul W L Λ v u Ω hF i j z

variable {F} in
/-- Gauge invariance of the regular gluon correlator for either link topology. -/
theorem regularGluonCorrelator_gaugeLink_smul (Ω : Lorentz.Vector → unitaryGroup c ℂ)
    {F' : Lorentz.Vector → Fin 2 → H →ₗ[ℂ] Matrix c c ℂ}
    (hF : ∀ a i v, F' a i v = (Ω a : Matrix c c ℂ) * F a i v *
      (Ω a : Matrix c c ℂ)ᴴ) {i j : Fin 2}
    (h : Integrable (gluonLightFrontProfile W F L Λ v u i j)) (x : ℝ) (kT : Transverse) :
    regularGluonCorrelator (Ω • W) F' L Λ v u i j
        (integrable_gluonLightFrontProfile_gaugeLink_smul W L Λ v u Ω hF h) x kT =
      regularGluonCorrelator W F L Λ v u i j h x kT := by
  simp only [regularGluonCorrelator_def, lightFrontFourier_def,
    gluonLightFrontProfile_gaugeLink_smul W L Λ v u Ω hF]

variable {ι κ : Type*}

/-- The regular gluon correlator as a hadron-helicity matrix, for each pair of transverse
field-strength indices. The two hadron helicity index types are `Fin 2` for spin-1/2. -/
def regularGluonCorrelatorMatrix (v : ι → MomentumEigenstate T p')
    (u : κ → MomentumEigenstate T p) (i j : Fin 2)
    (h : ∀ a b, Integrable (gluonLightFrontProfile W F L Λ (v a) (u b) i j))
    (x : ℝ) (kT : Transverse) :
    Matrix ι κ ℂ :=
  Matrix.of fun a b => regularGluonCorrelator W F L Λ (v a) (u b) i j (h a b) x kT

@[simp]
lemma regularGluonCorrelatorMatrix_apply (v : ι → MomentumEigenstate T p')
    (u : κ → MomentumEigenstate T p) (i j : Fin 2)
    (h : ∀ a b, Integrable (gluonLightFrontProfile W F L Λ (v a) (u b) i j))
    (x : ℝ) (kT : Transverse)
    (a : ι) (b : κ) :
    regularGluonCorrelatorMatrix W F L Λ v u i j h x kT a b =
      regularGluonCorrelator W F L Λ (v a) (u b) i j (h a b) x kT := (rfl)

/-- Hadron-helicity hermiticity of the gluon correlator also transposes the two gluon
field-strength indices. -/
theorem regularGluonCorrelatorMatrix_swap (v : ι → MomentumEigenstate T p')
    (u : κ → MomentumEigenstate T p) (i j : Fin 2)
    (h : ∀ a b, Integrable (gluonLightFrontProfile W F L Λ (v a) (u b) i j))
    (x : ℝ) (kT : Transverse) :
    regularGluonCorrelatorMatrix W F L Λ u v j i
        (fun a b => integrable_gluonLightFrontProfile_swap W F L Λ (v b) (u a) (h b a))
        x kT =
      (regularGluonCorrelatorMatrix W F L Λ v u i j h x kT)ᴴ := by
  ext a b
  simp only [regularGluonCorrelatorMatrix_apply, conjTranspose_apply, Complex.star_def]
  exact regularGluonCorrelator_swap W F L Λ (v b) (u a) (h b a) x kT

/-- Exchanging the hadrons and reversing the GTMD kinematics conjugate-transposes the
helicity matrix, with the transverse field-strength indices exchanged. -/
theorem regularGluonCorrelatorMatrix_swap_ofMomenta (v : ι → MomentumEigenstate T p')
    (u : κ → MomentumEigenstate T p) (i j : Fin 2)
    (h : ∀ a b, Integrable (gluonLightFrontProfile W F L Λ (v a) (u b) i j))
    (k : Lorentz.Vector) :
    regularGluonCorrelatorMatrix W F L Λ u v j i
        (fun a b => integrable_gluonLightFrontProfile_swap W F L Λ (v b) (u a) (h b a))
        (Kinematics.ofMomenta p p' k).reverse.x (Kinematics.ofMomenta p p' k).reverse.kT =
      (regularGluonCorrelatorMatrix W F L Λ v u i j h (Kinematics.ofMomenta p p' k).x
        (Kinematics.ofMomenta p p' k).kT)ᴴ := by
  simpa only [Kinematics.x_reverse, Kinematics.kT_reverse] using
    regularGluonCorrelatorMatrix_swap W F L Λ v u i j h
      (Kinematics.ofMomenta p p' k).x (Kinematics.ofMomenta p p' k).kT

variable {F} in
/-- The helicity matrix is invariant under simultaneous gauge transformations of the
field strengths and both gauge links. -/
theorem regularGluonCorrelatorMatrix_gaugeLink_smul (Ω : Lorentz.Vector → unitaryGroup c ℂ)
    {F' : Lorentz.Vector → Fin 2 → H →ₗ[ℂ] Matrix c c ℂ}
    (hF : ∀ a i v, F' a i v = (Ω a : Matrix c c ℂ) * F a i v * (Ω a : Matrix c c ℂ)ᴴ)
    (v : ι → MomentumEigenstate T p') (u : κ → MomentumEigenstate T p) (i j : Fin 2)
    (h : ∀ a b, Integrable (gluonLightFrontProfile W F L Λ (v a) (u b) i j))
    (x : ℝ) (kT : Transverse) :
    regularGluonCorrelatorMatrix (Ω • W) F' L Λ v u i j
        (fun a b => integrable_gluonLightFrontProfile_gaugeLink_smul W L Λ (v a) (u b) Ω hF
          (h a b)) x kT =
      regularGluonCorrelatorMatrix W F L Λ v u i j h x kT := by
  ext a b
  exact regularGluonCorrelator_gaugeLink_smul W L Λ (v a) (u b) Ω hF (h a b) x kT

/-- Contract the two gluon field-strength indices against a transverse polarization
matrix `A`. The unpolarized and helicity projections use respectively the identity and
the Pauli matrix `σ₂` (whose entries are `-i εᵢⱼ` for `ε₀₁ = 1`). -/
def regularGluonCorrelatorContract (v : ι → MomentumEigenstate T p')
    (u : κ → MomentumEigenstate T p) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ i j a b, Integrable (gluonLightFrontProfile W F L Λ (v a) (u b) i j))
    (x : ℝ) (kT : Transverse) :
    Matrix ι κ ℂ :=
  ∑ i, ∑ j, A i j • regularGluonCorrelatorMatrix W F L Λ v u i j (h i j) x kT

lemma regularGluonCorrelatorContract_def (v : ι → MomentumEigenstate T p')
    (u : κ → MomentumEigenstate T p) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ i j a b, Integrable (gluonLightFrontProfile W F L Λ (v a) (u b) i j))
    (x : ℝ) (kT : Transverse) :
    regularGluonCorrelatorContract W F L Λ v u A h x kT =
      ∑ i, ∑ j, A i j • regularGluonCorrelatorMatrix W F L Λ v u i j (h i j) x kT := (rfl)

/-- Contracting with the identity gives the sum of the two diagonal transverse components. -/
@[simp]
lemma regularGluonCorrelatorContract_one (v : ι → MomentumEigenstate T p')
    (u : κ → MomentumEigenstate T p)
    (h : ∀ i j a b, Integrable (gluonLightFrontProfile W F L Λ (v a) (u b) i j))
    (x : ℝ) (kT : Transverse) :
    regularGluonCorrelatorContract W F L Λ v u 1 h x kT =
      ∑ i, regularGluonCorrelatorMatrix W F L Λ v u i i (h i i) x kT := by
  simp [regularGluonCorrelatorContract_def, Matrix.one_apply]

/-- Contracting with the second Pauli matrix selects the antisymmetric helicity component. -/
lemma regularGluonCorrelatorContract_σ2 (v : ι → MomentumEigenstate T p')
    (u : κ → MomentumEigenstate T p)
    (h : ∀ i j a b, Integrable (gluonLightFrontProfile W F L Λ (v a) (u b) i j))
    (x : ℝ) (kT : Transverse) :
    regularGluonCorrelatorContract W F L Λ v u σ2 h x kT =
      Complex.I • (regularGluonCorrelatorMatrix W F L Λ v u 1 0 (h 1 0) x kT -
        regularGluonCorrelatorMatrix W F L Λ v u 0 1 (h 0 1) x kT) := by
  rw [regularGluonCorrelatorContract_def, show σ2 = !![0, -Complex.I; Complex.I, 0] from rfl]
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_smul, zero_add, add_zero]
  module

/-- Hermiticity extends to transverse contractions, with the adjoint polarization matrix
on the exchanged states. In particular Hermitian polarizations preserve hermiticity. -/
theorem regularGluonCorrelatorContract_swap (v : ι → MomentumEigenstate T p')
    (u : κ → MomentumEigenstate T p) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ i j a b, Integrable (gluonLightFrontProfile W F L Λ (v a) (u b) i j))
    (x : ℝ) (kT : Transverse) :
    regularGluonCorrelatorContract W F L Λ u v Aᴴ
        (fun i j a b => integrable_gluonLightFrontProfile_swap W F L Λ (v b) (u a) (h j i b a))
        x kT =
      (regularGluonCorrelatorContract W F L Λ v u A h x kT)ᴴ := by
  simp only [regularGluonCorrelatorContract_def, conjTranspose_sum, conjTranspose_smul,
    conjTranspose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [regularGluonCorrelatorMatrix_swap W F L Λ v u i j (h i j) x kT]

/-- At the reversed GTMD kinematics, exchanging hadrons and taking the adjoint
polarization conjugate-transposes the contracted correlator. -/
theorem regularGluonCorrelatorContract_swap_ofMomenta (v : ι → MomentumEigenstate T p')
    (u : κ → MomentumEigenstate T p) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ i j a b, Integrable (gluonLightFrontProfile W F L Λ (v a) (u b) i j))
    (k : Lorentz.Vector) :
    regularGluonCorrelatorContract W F L Λ u v Aᴴ
        (fun i j a b => integrable_gluonLightFrontProfile_swap W F L Λ (v b) (u a) (h j i b a))
        (Kinematics.ofMomenta p p' k).reverse.x (Kinematics.ofMomenta p p' k).reverse.kT =
      (regularGluonCorrelatorContract W F L Λ v u A h (Kinematics.ofMomenta p p' k).x
        (Kinematics.ofMomenta p p' k).kT)ᴴ := by
  simpa only [Kinematics.x_reverse, Kinematics.kT_reverse] using
    regularGluonCorrelatorContract_swap W F L Λ v u A h
      (Kinematics.ofMomenta p p' k).x (Kinematics.ofMomenta p p' k).kT

variable {F} in
/-- Gauge invariance holds for every transverse polarization contraction. -/
theorem regularGluonCorrelatorContract_gaugeLink_smul (Ω : Lorentz.Vector → unitaryGroup c ℂ)
    {F' : Lorentz.Vector → Fin 2 → H →ₗ[ℂ] Matrix c c ℂ}
    (hF : ∀ a i v, F' a i v = (Ω a : Matrix c c ℂ) * F a i v * (Ω a : Matrix c c ℂ)ᴴ)
    (v : ι → MomentumEigenstate T p') (u : κ → MomentumEigenstate T p)
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ i j a b, Integrable (gluonLightFrontProfile W F L Λ (v a) (u b) i j))
    (x : ℝ) (kT : Transverse) :
    regularGluonCorrelatorContract (Ω • W) F' L Λ v u A
        (fun i j a b => integrable_gluonLightFrontProfile_gaugeLink_smul W L Λ (v a) (u b) Ω hF
          (h i j a b)) x kT =
      regularGluonCorrelatorContract W F L Λ v u A h x kT := by
  simp only [regularGluonCorrelatorContract_def]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [regularGluonCorrelatorMatrix_gaugeLink_smul W L Λ Ω hF v u i j (h i j) x kT]

/-- The Weizsäcker–Williams gluon correlator, with both gauge links pointing to
the infinity selected by `future`. -/
def weizsaeckerWilliamsCorrelator (future : Bool) (v : ι → MomentumEigenstate T p')
    (u : κ → MomentumEigenstate T p) (i j : Fin 2)
    (h : ∀ a b, Integrable
      (gluonLightFrontProfile W F (.weizsaeckerWilliams future) Λ (v a) (u b) i j))
    (x : ℝ) (kT : Transverse) :
    Matrix ι κ ℂ :=
  regularGluonCorrelatorMatrix W F (.weizsaeckerWilliams future) Λ v u i j h x kT

@[simp]
lemma weizsaeckerWilliamsCorrelator_def (future : Bool) (v : ι → MomentumEigenstate T p')
    (u : κ → MomentumEigenstate T p) (i j : Fin 2)
    (h : ∀ a b, Integrable
      (gluonLightFrontProfile W F (.weizsaeckerWilliams future) Λ (v a) (u b) i j))
    (x : ℝ) (kT : Transverse) :
    weizsaeckerWilliamsCorrelator W F Λ future v u i j h x kT =
      regularGluonCorrelatorMatrix W F (.weizsaeckerWilliams future) Λ v u i j h x kT := (rfl)

variable {F} in
/-- Gauge invariance of the Weizsäcker–Williams gluon correlator. -/
theorem weizsaeckerWilliamsCorrelator_gaugeLink_smul (Ω : Lorentz.Vector → unitaryGroup c ℂ)
    {F' : Lorentz.Vector → Fin 2 → H →ₗ[ℂ] Matrix c c ℂ}
    (hF : ∀ a i v, F' a i v = (Ω a : Matrix c c ℂ) * F a i v * (Ω a : Matrix c c ℂ)ᴴ)
    (future : Bool) (v : ι → MomentumEigenstate T p') (u : κ → MomentumEigenstate T p)
    (i j : Fin 2) (h : ∀ a b, Integrable
      (gluonLightFrontProfile W F (.weizsaeckerWilliams future) Λ (v a) (u b) i j))
    (x : ℝ) (kT : Transverse) :
    weizsaeckerWilliamsCorrelator (Ω • W) F' Λ future v u i j
        (fun a b => integrable_gluonLightFrontProfile_gaugeLink_smul W (.weizsaeckerWilliams future)
          Λ (v a) (u b) Ω hF (h a b)) x kT =
      weizsaeckerWilliamsCorrelator W F Λ future v u i j h x kT := by
  simpa only [weizsaeckerWilliamsCorrelator_def] using
    regularGluonCorrelatorMatrix_gaugeLink_smul W (.weizsaeckerWilliams future) Λ Ω hF
      v u i j h x kT

/-- The dipole gluon correlator, with the first gauge link pointing to the infinity
selected by `future` and the second pointing to the opposite infinity. -/
def dipoleCorrelator (future : Bool) (v : ι → MomentumEigenstate T p')
    (u : κ → MomentumEigenstate T p) (i j : Fin 2)
    (h : ∀ a b, Integrable (gluonLightFrontProfile W F (.dipole future) Λ (v a) (u b) i j))
    (x : ℝ) (kT : Transverse) :
    Matrix ι κ ℂ :=
  regularGluonCorrelatorMatrix W F (.dipole future) Λ v u i j h x kT

@[simp]
lemma dipoleCorrelator_def (future : Bool) (v : ι → MomentumEigenstate T p')
    (u : κ → MomentumEigenstate T p) (i j : Fin 2)
    (h : ∀ a b, Integrable (gluonLightFrontProfile W F (.dipole future) Λ (v a) (u b) i j))
    (x : ℝ) (kT : Transverse) :
    dipoleCorrelator W F Λ future v u i j h x kT =
      regularGluonCorrelatorMatrix W F (.dipole future) Λ v u i j h x kT := (rfl)

variable {F} in
/-- Gauge invariance of the dipole gluon correlator. -/
theorem dipoleCorrelator_gaugeLink_smul (Ω : Lorentz.Vector → unitaryGroup c ℂ)
    {F' : Lorentz.Vector → Fin 2 → H →ₗ[ℂ] Matrix c c ℂ}
    (hF : ∀ a i v, F' a i v = (Ω a : Matrix c c ℂ) * F a i v * (Ω a : Matrix c c ℂ)ᴴ)
    (future : Bool) (v : ι → MomentumEigenstate T p') (u : κ → MomentumEigenstate T p)
    (i j : Fin 2) (h : ∀ a b, Integrable
      (gluonLightFrontProfile W F (.dipole future) Λ (v a) (u b) i j))
    (x : ℝ) (kT : Transverse) :
    dipoleCorrelator (Ω • W) F' Λ future v u i j
        (fun a b => integrable_gluonLightFrontProfile_gaugeLink_smul W (.dipole future)
          Λ (v a) (u b) Ω hF (h a b)) x kT =
      dipoleCorrelator W F Λ future v u i j h x kT := by
  simpa only [dipoleCorrelator_def] using
    regularGluonCorrelatorMatrix_gaugeLink_smul W (.dipole future) Λ Ω hF v u i j h x kT

end EpsilonEridani.Particles.Parton.GTMD
