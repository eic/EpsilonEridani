/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import EpsilonEridani.Particles.Parton.GTMD.Correlator.Gluon.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Transverse covariance and light-front parity of gluon correlators

The two transverse indices of the field-strength correlator transform as vector indices
under the transverse orthogonal group. Light-front parity is its reflection in a transverse
line, with the two light-cone components fixed. Both staple paths are preserved, since their
legs parallel to the minus direction are fixed and their transverse connectors are transported
by the reflection.

We derive covariance from the transformation laws of the individual field strengths and
straight links, and from the intertwining law for translations on the external states.
The result holds for the two link topologies at finite staple cutoff, including their
forward TMD specialization at equal external momenta. The unpolarized trace is invariant
under parity and the antisymmetric helicity projection reverses sign. The original and transformed
backgrounds agree in a parity-invariant model.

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
  (L : GluonLinkTopology) (R : Transverse ≃ₗᵢ[ℝ] Transverse) (U : H →ₗ[ℂ] H)

-- The real entries of the orthogonal transformation in the Cartesian transverse basis,
-- regarded as complex scalars on the colour matrices.
local notation "r[" i "," a "]" =>
  ((R (EuclideanSpace.basisFun (Fin 2) ℝ a) i : ℝ) : ℂ)

variable (hW : ∀ a b, W' (transverseIsometry R a) (transverseIsometry R b) = W a b)
  (hF : ∀ a i w, F' (transverseIsometry R a) i (U w) =
    ∑ j : Fin 2, ((R (EuclideanSpace.basisFun (Fin 2) ℝ j) i : ℝ) : ℂ) • F a j w)

include hW hF in
/-- Transverse covariance of the gluon bilocal. Each field index transforms with the
Cartesian matrix of the transverse isometry, and both links follow their transported paths. -/
theorem gluonBilocal_transverseIsometry (n : Lorentz.Vector) (Λ : ℝ) (a b : Lorentz.Vector)
    (i j : Fin 2) (v u : H) :
    gluonBilocal W' ρ F' L (transverseIsometry R n) Λ
        (transverseIsometry R a) (transverseIsometry R b) i j (U v) (U u) =
      ∑ s : Fin 2, ∑ t : Fin 2, (r[i,s] * r[j,t]) *
        gluonBilocal W ρ F L n Λ a b s t v u := by
  have hLink (P : TMD.LinkPath) (a b : Lorentz.Vector) :
      W'.pathLink (P.cutoffPath (transverseIsometry R n) Λ
        (transverseIsometry R a) (transverseIsometry R b)) =
        W.pathLink (P.cutoffPath n Λ a b) := by
    have hm : List.map (transverseIsometry R) (P.cutoffPath n Λ a b) =
        P.cutoffPath (transverseIsometry R n) Λ (transverseIsometry R a)
          (transverseIsometry R b) :=
      P.map_cutoffPath (transverseIsometry R).toLinearMap n Λ a b
    rw [← hm]
    exact W.pathLink_map W' (transverseIsometry R) hW _
  simp only [gluonBilocal_def, hLink, hF, conjTranspose_sum, conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, Finset.sum_mul, Matrix.mul_sum, Matrix.trace_sum,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_assoc]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

variable {T : Representation ℂ (Multiplicative Lorentz.Vector) H} {p p' : Lorentz.Vector}
  (hU : ∀ a w, T (Multiplicative.ofAdd (transverseIsometry R a)) (U w) =
    U (T (Multiplicative.ofAdd a) w))
  (Λ : ℝ) (v : MomentumEigenstate T p') (u : MomentumEigenstate T p)

local notation "transport" =>
  fun {q : Lorentz.Vector} (w : MomentumEigenstate T q) =>
    w.mapLorentz (transverseIsometry R) (minkowskiProduct_transverseIsometry R) U hU

include hW hF in
/-- At the transformed transverse separation the gluon profile is the two-index
transformation of the original profile. The longitudinal separation is unchanged. -/
theorem gluonLightFrontProfile_transverseIsometry (i j : Fin 2) (z : ℝ × Transverse) :
    gluonLightFrontProfile W' ρ F' L Λ (transport v) (transport u) i j (z.1, R z.2) =
      ∑ s : Fin 2, ∑ t : Fin 2, (r[i,s] * r[j,t]) *
        gluonLightFrontProfile W ρ F L Λ v u s t z := by
  simp only [gluonLightFrontProfile_def, MomentumEigenstate.val_mapLorentz]
  convert gluonBilocal_transverseIsometry ρ L R U hW hF (ofLightFront 0 1 0) Λ
    (ofLightFront 0 (-(z.1 / 2)) (-((2 : ℝ)⁻¹ • z.2)))
    (ofLightFront 0 (z.1 / 2) ((2 : ℝ)⁻¹ • z.2)) i j v.val u.val using 1
  simp [transverseIsometry_apply]

include hW hF in
/-- Integrability of the four original field-index profiles yields integrability of
each transformed profile. -/
theorem integrable_gluonLightFrontProfile_transverseIsometry
    (h : ∀ i j, Integrable (gluonLightFrontProfile W ρ F L Λ v u i j)) (i j : Fin 2) :
    Integrable (gluonLightFrontProfile W' ρ F' L Λ (transport v) (transport u) i j) := by
  let e := (MeasurableEquiv.refl ℝ).prodCongr R.toMeasurableEquiv
  have he : MeasurePreserving (Prod.map (id : ℝ → ℝ) R) volume volume :=
    (MeasurePreserving.id volume).prod R.measurePreserving
  apply (he.integrable_comp_emb e.measurableEmbedding).mp
  have heq : gluonLightFrontProfile W' ρ F' L Λ (transport v) (transport u) i j ∘
      Prod.map id R = fun z => ∑ s : Fin 2, ∑ t : Fin 2, (r[i,s] * r[j,t]) *
          gluonLightFrontProfile W ρ F L Λ v u s t z :=
    funext (gluonLightFrontProfile_transverseIsometry ρ L R U hW hF hU Λ v u i j)
  rw [heq]
  exact integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => (h s t).const_mul _

/-- The gluon correlator transforms as a tensor with two transverse vector indices.
The momentum fraction, staple topology and cutoff are preserved. -/
theorem regularGluonCorrelator_transverseIsometry
    (h : ∀ i j, Integrable (gluonLightFrontProfile W ρ F L Λ v u i j))
    (i j : Fin 2) (x : ℝ) (kT : Transverse) :
    regularGluonCorrelator W' ρ F' L Λ (transport v) (transport u) i j
        (integrable_gluonLightFrontProfile_transverseIsometry ρ L R U hW hF hU Λ v u h i j)
        x (R kT) =
      ∑ s : Fin 2, ∑ t : Fin 2, (r[i,s] * r[j,t]) *
        regularGluonCorrelator W ρ F L Λ v u s t (h s t) x kT := by
  simp only [regularGluonCorrelator_def, plusComponent_smul, plusComponent_add,
    plusComponent_transverseIsometry, lightFrontFourier_transverseIsometry,
    gluonLightFrontProfile_transverseIsometry ρ L R U hW hF hU Λ v u]
  rw [lightFrontFourier_finsetSum _ _ _ _
    (fun s _ => integrable_finsetSum _ fun t _ => (h s t).const_mul _)]
  simp only [lightFrontFourier_finsetSum _ _ _ _ (fun t _ => (h _ t).const_mul _),
    lightFrontFourier_const_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Transverse tensor covariance of the helicity matrix, with the external states
transported by the same state action. -/
theorem regularGluonCorrelatorMatrix_transverseIsometry {ι κ : Type*}
    (vs : ι → MomentumEigenstate T p') (us : κ → MomentumEigenstate T p)
    (h : ∀ i j a b, Integrable (gluonLightFrontProfile W ρ F L Λ (vs a) (us b) i j))
    (i j : Fin 2) (x : ℝ) (kT : Transverse) :
    regularGluonCorrelatorMatrix W' ρ F' L Λ (fun a => transport (vs a))
        (fun b => transport (us b)) i j
        (fun a b => integrable_gluonLightFrontProfile_transverseIsometry ρ L R U hW hF hU
          Λ (vs a) (us b) (fun s t => h s t a b) i j) x (R kT) =
      ∑ s : Fin 2, ∑ t : Fin 2, (r[i,s] * r[j,t]) •
        regularGluonCorrelatorMatrix W ρ F L Λ vs us s t (h s t) x kT := by
  ext a b
  simp only [regularGluonCorrelatorMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact regularGluonCorrelator_transverseIsometry ρ L R U hW hF hU Λ (vs a) (us b)
    (fun s t => h s t a b) i j x kT

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "B" => RingHom.mapMatrix Complex.ofRealHom
  (LinearMap.toMatrix (OrthonormalBasis.toBasis e) (OrthonormalBasis.toBasis e) R.toLinearMap)

/-- Transverse covariance of any polarization contraction. The polarization matrix
in the original frame is the congruence by the real orthogonal matrix of the isometry. -/
theorem regularGluonCorrelatorContract_transverseIsometry {ι κ : Type*}
    (vs : ι → MomentumEigenstate T p') (us : κ → MomentumEigenstate T p)
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ i j a b, Integrable (gluonLightFrontProfile W ρ F L Λ (vs a) (us b) i j))
    (x : ℝ) (kT : Transverse) :
    regularGluonCorrelatorContract W' ρ F' L Λ (fun a => transport (vs a))
        (fun b => transport (us b)) A
        (fun i j a b => integrable_gluonLightFrontProfile_transverseIsometry ρ L R U hW hF hU
          Λ (vs a) (us b) (fun s t => h s t a b) i j) x (R kT) =
      regularGluonCorrelatorContract W ρ F L Λ vs us (Bᵀ * A * B) h x kT := by
  have hB (i j : Fin 2) : B i j = r[i,j] := by
    simp [RingHom.mapMatrix_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply]
  ext a b
  simp only [regularGluonCorrelatorContract_def,
    regularGluonCorrelatorMatrix_transverseIsometry ρ L R U hW hF hU Λ vs us h,
    Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    transpose_apply, hB, Fin.sum_univ_two]
  ring

/-- The unpolarized trace of the gluon correlator is invariant under every transverse
isometry, in particular under light-front parity. -/
theorem regularGluonCorrelatorContract_one_transverseIsometry {ι κ : Type*}
    (vs : ι → MomentumEigenstate T p') (us : κ → MomentumEigenstate T p)
    (h : ∀ i j a b, Integrable (gluonLightFrontProfile W ρ F L Λ (vs a) (us b) i j))
    (x : ℝ) (kT : Transverse) :
    regularGluonCorrelatorContract W' ρ F' L Λ (fun a => transport (vs a))
        (fun b => transport (us b)) 1
        (fun i j a b => integrable_gluonLightFrontProfile_transverseIsometry ρ L R U hW hF hU
          Λ (vs a) (us b) (fun s t => h s t a b) i j) x (R kT) =
      regularGluonCorrelatorContract W ρ F L Λ vs us 1 h x kT := by
  rw [regularGluonCorrelatorContract_transverseIsometry ρ L R U hW hF hU Λ vs us _ h x kT,
    Matrix.mul_one]
  have hO := Matrix.mem_unitaryGroup_iff'.mp (R.toMatrix_mem_unitaryGroup e e)
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hO
  have hB : Bᵀ * B = 1 := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M.map Complex.ofRealHom) hO
    simpa only [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.transpose_map,
      Matrix.map_one, map_zero, map_one] using hh
  rw [hB]

/-- The antisymmetric gluon helicity projection acquires the orientation sign of the
transverse isometry. In particular every transverse reflection has the minus sign. -/
theorem regularGluonCorrelatorContract_σ2_transverseIsometry {ι κ : Type*}
    (vs : ι → MomentumEigenstate T p') (us : κ → MomentumEigenstate T p)
    (h : ∀ i j a b, Integrable (gluonLightFrontProfile W ρ F L Λ (vs a) (us b) i j))
    (x : ℝ) (kT : Transverse) :
    regularGluonCorrelatorContract W' ρ F' L Λ (fun a => transport (vs a))
        (fun b => transport (us b)) σ2
        (fun i j a b => integrable_gluonLightFrontProfile_transverseIsometry ρ L R U hW hF hU
          Λ (vs a) (us b) (fun s t => h s t a b) i j) x (R kT) =
      (↑(LinearMap.det R.toLinearMap) : ℂ) •
        regularGluonCorrelatorContract W ρ F L Λ vs us σ2 h x kT := by
  rw [regularGluonCorrelatorContract_transverseIsometry ρ L R U hW hF hU Λ vs us _ h x kT]
  have hdet : Matrix.det B = (↑(LinearMap.det R.toLinearMap) : ℂ) := by
    rw [← Complex.ofRealHom.map_det, LinearMap.det_toMatrix, Complex.ofRealHom_eq_coe]
  have hB : Bᵀ * σ2 * B = Matrix.det B • σ2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, PauliMatrix.pauliMatrix] <;>
      ring
  rw [hB, hdet]
  simp only [regularGluonCorrelatorContract_def, Matrix.smul_apply, Finset.smul_sum,
    smul_smul, smul_eq_mul]

/-- Light-front parity reverses the antisymmetric helicity projection. Reflection in the
line normal to a nonzero transverse vector has determinant minus one. -/
theorem regularGluonCorrelatorContract_σ2_lightFrontParity {ι κ : Type*}
    (n : Transverse) (hn : n ≠ 0) (hR : R = (ℝ ∙ n)ᗮ.reflection)
    (vs : ι → MomentumEigenstate T p') (us : κ → MomentumEigenstate T p)
    (h : ∀ i j a b, Integrable (gluonLightFrontProfile W ρ F L Λ (vs a) (us b) i j))
    (x : ℝ) (kT : Transverse) :
    regularGluonCorrelatorContract W' ρ F' L Λ (fun a => transport (vs a))
        (fun b => transport (us b)) σ2
        (fun i j a b => integrable_gluonLightFrontProfile_transverseIsometry ρ L R U hW hF hU
          Λ (vs a) (us b) (fun s t => h s t a b) i j) x (R kT) =
      -regularGluonCorrelatorContract W ρ F L Λ vs us σ2 h x kT := by
  rw [regularGluonCorrelatorContract_σ2_transverseIsometry ρ L R U hW hF hU Λ vs us h x kT,
    hR, Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hn]
  simp

end EpsilonEridani.Particles.Parton.GTMD
