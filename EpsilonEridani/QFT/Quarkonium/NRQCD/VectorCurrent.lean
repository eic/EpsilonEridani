/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.NRQCD.Matching
public import EpsilonEridani.Relativity.Tensors.RealTensor.Vector.MassShell
public import EpsilonEridani.Relativity.PauliMatrices.BasicExtensions
public import EpsilonEridani.Relativity.CliffordAlgebraExtensions
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Tree-level matching of the heavy-quark vector current

For the charge-stripped electromagnetic current at order `αs⁰`, consider an equal-mass free
quark-antiquark pair in its centre-of-momentum frame. The colour identity is common to the QCD
and Pauli currents and is suppressed. Write `p` for the quark's spatial momentum in units of its
mass `m > 0` and `E = √(1 + |p|²)` for the energy in the same units. The usual Dirac spinors
have a factor `√(m (E + 1))` on each leg. Dividing the matrix element by `2 m E` converts the
two external legs from relativistic to nonrelativistic normalization.

The resulting spatial current is a matrix on the external Pauli spin labels.
`treeVectorCurrent_eq` gives the exact difference from `σᵢ`, and
`isBigO_treeVectorCurrent_sub_pauliMatrix` bounds it by order `‖p‖²` in all momentum directions.
The two real diagonal spin amplitudes of the third current component then determine a unique
coefficient for the leading operator `ψ† σᵢ χ`.

## References

* M. Beneke, A. Signer and V. A. Smirnov, *Two-loop correction to the leptonic decay of
  quarkonium*, Phys. Rev. Lett. 80 (1998) 2535, arXiv:hep-ph/9712302, Eq. (3).
* B. A. Kniehl, J. H. Piclum and M. Steinhauser, *Two-loop matching coefficients for heavy
  quark currents*, Phys. Lett. B 638 (2006) 209, arXiv:hep-ph/0604072, Eq. (2).
* G. T. Bodwin, E. Braaten and G. P. Lepage, *Rigorous QCD analysis of inclusive annihilation and
  production of heavy quarkonium*, Phys. Rev. D 51 (1995) 1125, Section II.
-/

public section

noncomputable section

open Asymptotics Complex Filter Matrix PauliMatrix Topology
open scoped PauliMatrix

namespace EpsilonEridani.QFT.Quarkonium

/-- Spatial component `i` of the tree-level heavy-quark current between two Pauli spin labels.
The upper Pauli block of the quark spinor is the identity and its lower block is
`D = σ·p / (E + 1)`. The antiquark has spatial momentum `-p`, so its corresponding blocks
are `-D` and the identity. Both external-state factors are included in `(E + 1)/(2 E)`. -/
def treeVectorCurrent (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let E := onShellEnergy 1 p
  let D := ((↑(E + 1) : ℂ)⁻¹) • vectorMatrix p.ofLp
  let U := fromRows 1 D
  let V := fromRows (-D) 1
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  Matrix.of fun a b => (↑((E + 1) / (2 * E)) : ℂ) *
    spaceTime.diracBilinear (fun k => U (e.symm k) a) (spaceTime.γ i.succ)
      (fun k => V (e.symm k) b)

/-- The current is the Dirac bilinear of the external quark and antiquark spinors,
multiplied by their joint nonrelativistic normalization factor. -/
theorem treeVectorCurrent_def (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    treeVectorCurrent p i =
      let E := onShellEnergy 1 p
      let D := ((↑(E + 1) : ℂ)⁻¹) • vectorMatrix p.ofLp
      let U := fromRows 1 D
      let V := fromRows (-D) 1
      let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
      Matrix.of fun a b => (↑((E + 1) / (2 * E)) : ℂ) *
        spaceTime.diracBilinear (fun k => U (e.symm k) a) (spaceTime.γ i.succ)
          (fun k => V (e.symm k) b) := (rfl)

private theorem treeVectorCurrent_eq_pauli_sandwich (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    treeVectorCurrent p i =
      (↑((onShellEnergy 1 p + 1) / (2 * onShellEnergy 1 p)) : ℂ) •
        (pauliMatrix (Sum.inr i) - ((↑(onShellEnergy 1 p + 1) : ℂ)⁻¹) ^ 2 •
          (vectorMatrix p.ofLp * pauliMatrix (Sum.inr i) * vectorMatrix p.ofLp)) := by
  let E := onShellEnergy 1 p
  let S := vectorMatrix p.ofLp
  let D := ((↑(E + 1) : ℂ)⁻¹) • S
  let U := fromRows (1 : Matrix (Fin 2) (Fin 2) ℂ) D
  let V := fromRows (-D) (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let J := spaceTime.γ0 * spaceTime.γ i.succ
  have hbilinear : treeVectorCurrent p i =
      (↑((E + 1) / (2 * E)) : ℂ) • (Uᴴ * (J.submatrix e e * V)) := by
    ext a b
    have hreindex : spaceTime.diracBilinear ((fun k => U k a) ∘ e.symm) (spaceTime.γ i.succ)
        ((fun k => V k b) ∘ e.symm) =
        (fun k => star (U k a)) ⬝ᵥ (J.submatrix e e *ᵥ fun k => V k b) := by
      have hstar : star ((fun k => U k a) ∘ e.symm) = (fun k => star (U k a)) ∘ e.symm := by
        funext k
        simp only [Pi.star_apply, Function.comp_apply]
      dsimp only [J]
      rw [spaceTime.diracBilinear_def, hstar, comp_equiv_symm_dotProduct, submatrix_mulVec_equiv]
    simpa only [treeVectorCurrent_def, of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      conjTranspose_apply, dotProduct, mulVec, Function.comp_def, E, S, D, U, V, e] using
      congrArg (fun z : ℂ => (↑((E + 1) / (2 * E)) : ℂ) * z) hreindex
  rw [hbilinear]
  dsimp only [D, U, V, J, e]
  rw [γ0_mul_γ_succ_submatrix, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  simp [E, S, conjTranspose_smul, pow_two, mul_assoc, sub_eq_add_neg, smul_smul]

/-- The nonrelativistically normalized current differs from the Pauli current by the explicit
longitudinal correction `-pᵢ (σ·p) / (E (E + 1))`. -/
theorem treeVectorCurrent_eq (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    treeVectorCurrent p i = pauliMatrix (Sum.inr i) -
      (↑(p i / (onShellEnergy 1 p * (onShellEnergy 1 p + 1))) : ℂ) • vectorMatrix p.ofLp := by
  rw [treeVectorCurrent_eq_pauli_sandwich]
  set E := onShellEnergy 1 p with hEdef
  set S := vectorMatrix p.ofLp
  set P := pauliMatrix (Sum.inr i)
  have hE : 0 < E := hEdef ▸ onShellEnergy_pos_of_mass_ne_zero one_ne_zero p
  have hsandwich : S * P * S = (↑(2 * p i) : ℂ) • S - (↑(‖p‖ ^ 2) : ℂ) • P := by
    have h := vectorMatrix_mul_vectorMatrix_mul_self p.ofLp (Pi.single i 1)
    rw [dotProduct_single_one, vectorMatrix_single] at h
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [S, P, dotProduct, pow_two] using h
  rw [hsandwich]
  have hEsqC : (‖p‖ : ℂ) ^ 2 = (E : ℂ) ^ 2 - 1 := by
    rw [hEdef]
    exact_mod_cast (by linarith only [sq_onShellEnergy 1 p] : ‖p‖ ^ 2 = onShellEnergy 1 p ^ 2 - 1)
  have hEC : (E : ℂ) ≠ 0 := ofReal_ne_zero.mpr hE.ne'
  have hE1C : (E : ℂ) + 1 ≠ 0 := by exact_mod_cast (show E + 1 ≠ 0 by positivity)
  let c : ℂ := (↑E + 1) / (2 * ↑E)
  let d : ℂ := ((E : ℂ) + 1)⁻¹ ^ 2
  have hPauli : c * (1 + d * (‖p‖ : ℂ) ^ 2) = 1 := by
    dsimp only [c, d]
    rw [hEsqC]
    field_simp [hEC, hE1C]
    ring
  have hCorrection : c * (d * (2 * p i)) = (p i : ℂ) / (↑E * (↑E + 1)) := by
    dsimp only [c, d]
    field_simp [hEC, hE1C]
  calc
    _ = (c * (1 + d * (‖p‖ : ℂ) ^ 2)) • P - (c * (d * (2 * p i))) • S := by
      push_cast
      simp only [c, d, smul_sub, smul_smul, mul_add, mul_one, add_smul]
      abel
    _ = _ := by
      rw [hPauli, hCorrection, one_smul]
      simp only [ofReal_div, ofReal_mul, ofReal_add, ofReal_one]

/-- At threshold the normalized Dirac current is exactly the Pauli current. -/
@[simp]
theorem treeVectorCurrent_zero (i : Fin 3) :
    treeVectorCurrent 0 i = pauliMatrix (Sum.inr i) := by
  simp [treeVectorCurrent_eq]

/-- Each spatial current matrix is Hermitian, so its diagonal spin amplitudes are real. -/
theorem isHermitian_treeVectorCurrent (p : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (treeVectorCurrent p i).IsHermitian := by
  rw [treeVectorCurrent_eq, Matrix.IsHermitian]
  simp [conjTranspose_sub, conjTranspose_smul, pauliMatrix_selfAdjoint, conjTranspose_vectorMatrix]

/-- Each tree-level current entry differs from its Pauli counterpart by order `‖p‖²`
as the momentum tends to zero, uniformly in its direction. -/
theorem isBigO_treeVectorCurrent_sub_pauliMatrix (i : Fin 3) (a b : Fin 2) :
    (fun p : EuclideanSpace ℝ (Fin 3) =>
      treeVectorCurrent p i a b - pauliMatrix (Sum.inr i) a b)
      =O[𝓝 0] (fun p => ‖p‖ ^ 2) := by
  have hcoord (j : Fin 3) :
      (fun p : EuclideanSpace ℝ (Fin 3) => (p j : ℂ)) =O[𝓝 0] (fun p => ‖p‖) := by
    apply isBigO_of_le
    intro p
    simpa only [Complex.norm_real, norm_norm] using PiLp.norm_apply_le p j
  have hPauli : (fun p : EuclideanSpace ℝ (Fin 3) => vectorMatrix p.ofLp a b)
      =O[𝓝 0] (fun p => ‖p‖) := by
    simp only [vectorMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact IsBigO.fun_sum fun j _ =>
      ((hcoord j).const_mul_left (pauliMatrix (Sum.inr j) a b)).congr_left (fun _ => mul_comm _ _)
  let R (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
    (↑(onShellEnergy 1 p * (onShellEnergy 1 p + 1)) : ℂ)⁻¹
  have hR : ContinuousAt R 0 := by
    apply ContinuousAt.inv₀
    · exact Complex.continuous_ofReal.continuousAt.comp
        ((continuous_onShellEnergy 1).mul ((continuous_onShellEnergy 1).add
          continuous_const)).continuousAt
    · simp
  have hbound : R =O[𝓝 0] (fun _ => (1 : ℝ)) :=
    isBigO_const_of_tendsto hR one_ne_zero
  refine ((((hcoord i).mul hPauli).mul hbound).neg_left).congr ?_ ?_
  · intro p
    simp [treeVectorCurrent_eq, Matrix.sub_apply, Matrix.smul_apply, R, div_eq_mul_inv,
      mul_right_comm]
  · intro p
    simp [pow_two]

/-- Along a fixed momentum ray `p = v • q` the quadratic remainder is `O(v²)` as
`v → 0⁺`. -/
theorem isBigO_treeVectorCurrent_sub_pauliMatrix_smul
    (q : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) (a b : Fin 2) :
    (fun v : ℝ => treeVectorCurrent (v • q) i a b - pauliMatrix (Sum.inr i) a b)
      =O[𝓝[>] (0 : ℝ)] (fun v => v ^ 2) := by
  have hq : Tendsto (fun v : ℝ => v • q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Continuous (fun v : ℝ => v • q) := continuous_id.smul continuous_const
    simpa only [zero_smul] using (h.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  apply IsBigO.of_const_mul_right (c := ‖q‖ ^ 2)
  refine ((isBigO_treeVectorCurrent_sub_pauliMatrix i a b).comp_tendsto hq).congr_right ?_
  intro v
  simp [norm_smul, mul_pow, sq_abs, mul_comm]

/-- The basis generated by the leading spin-triplet pair current. Each Pauli field counts as
`v^(3/2)`, so the bilinear has velocity degree three and inverse-mass degree zero. All three
spatial components share the same coefficient. -/
def vectorCurrentPowerCounting : PowerCounting Unit :=
  PowerCounting.ofFinite (fun _ => (3, 0)) (fun _ => by norm_num [totalDegree_apply])

@[simp]
theorem vectorCurrentPowerCounting_deg (b : Unit) : vectorCurrentPowerCounting.deg b = (3, 0) := by
  simp [vectorCurrentPowerCounting]

private theorem vectorCurrent_totalDegree (o : FreeMonoid Unit) :
    totalDegree (compositeDeg vectorCurrentPowerCounting.deg o) = 3 * o.toList.length := by
  rw [totalDegree_compositeDeg]
  simp [totalDegree_apply, List.sum_replicate, Nat.mul_comm]

/-- At velocity degree three the sole basis element is the one-current word. -/
@[simp]
theorem vectorCurrentPowerCounting_totalDegreePiece_three :
    vectorCurrentPowerCounting.totalDegreePiece 3 = {FreeMonoid.of ()} := by
  ext o
  simp only [PowerCounting.mem_totalDegreePiece, vectorCurrent_totalDegree, Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp (by omega : o.toList.length = 1)
    exact FreeMonoid.ext (by simpa using hb)
  · rintro rfl
    simp

/-- Two real matching probes, the diagonal spin entries of the third Pauli current. The identity
operator has zero vacuum-to-pair matrix element. For this matching truncation the assignment is
extended by zero away from the single-current word. -/
def vectorCurrentMatrixElement (a : Fin 2) (o : FreeMonoid Unit) : ℝ := by
  classical
  exact if o = FreeMonoid.of () then (σ3 a a).re else 0

@[simp]
theorem vectorCurrentMatrixElement_of (a : Fin 2) :
    vectorCurrentMatrixElement a (FreeMonoid.of ()) = (σ3 a a).re := by
  simp [vectorCurrentMatrixElement]

@[simp]
theorem vectorCurrentMatrixElement_eq_zero_of_ne (a : Fin 2) {o : FreeMonoid Unit}
    (ho : o ≠ FreeMonoid.of ()) : vectorCurrentMatrixElement a o = 0 := by
  simp [vectorCurrentMatrixElement, ho]

/-- The leading-current column consists of `+1` and `-1`, so the degree-three matching matrix
has full column rank. -/
theorem rank_matchingMatrix_vectorCurrentMatrixElement :
    (vectorCurrentPowerCounting.matchingMatrix vectorCurrentMatrixElement 3).rank =
      (vectorCurrentPowerCounting.totalDegreePiece 3).card := by
  rw [← Fintype.card_coe, Matrix.rank_eq_card_iff_mulVec_injective]
  let w : vectorCurrentPowerCounting.totalDegreePiece 3 :=
    ⟨FreeMonoid.of (), by simp⟩
  have hw (o : vectorCurrentPowerCounting.totalDegreePiece 3) : o = w :=
    Subtype.ext (by simpa [w] using o.property)
  intro x y h
  have hw' : ∀ o : vectorCurrentPowerCounting.totalDegreePiece 3, o ∈ ({w} : Finset _) :=
    fun o => Finset.mem_singleton.mpr (hw o)
  have he := congrFun h (0 : Fin 2)
  simp only [PowerCounting.matchingMatrix_mulVec_apply] at he
  rw [← Finset.eq_univ_of_forall hw'] at he
  have hxy : x w = y w := by simpa [w, pauliMatrix] using he
  exact funext fun o => by rw [hw o, hxy]

private theorem vectorCurrent_effectiveAmplitude_three (a : Fin 2) (c : FreeMonoid Unit → ℝ)
    (v : ℝ) :
    vectorCurrentPowerCounting.effectiveAmplitude 3 (vectorCurrentMatrixElement a) c v =
      c (FreeMonoid.of ()) * (σ3 a a).re * v ^ 3 := by
  rw [PowerCounting.effectiveAmplitude_def, Finset.sum_eq_single (FreeMonoid.of ())]
  · simp [totalDegree_apply]
  · intro o _ ho
    simp [ho]
  · intro h
    exact (h (by simp [totalDegree_apply])).elim

/-- The tree-level vector-current coefficient is one. The two diagonal spin probes match
through velocity degree three precisely for this value. The reduced spinor remainder is
`O(v²)`. Multiplying by `v³` accounts for the two Pauli fields in the grading. -/
theorem isMatching_treeVectorCurrent_iff (q : EuclideanSpace ℝ (Fin 3))
    (c : FreeMonoid Unit → ℝ) :
    vectorCurrentPowerCounting.IsMatching 3
      (fun a v => (treeVectorCurrent (v • q) 2 a a).re * v ^ 3)
      vectorCurrentMatrixElement c ↔ c (FreeMonoid.of ()) = 1 := by
  have hmatch (c' : FreeMonoid Unit → ℝ) (hc' : c' (FreeMonoid.of ()) = 1) :
      vectorCurrentPowerCounting.IsMatching 3
        (fun a v => (treeVectorCurrent (v • q) 2 a a).re * v ^ 3)
        vectorCurrentMatrixElement c' := by
    rw [PowerCounting.isMatching_def]
    intro a
    have hcomplex := isBigO_treeVectorCurrent_sub_pauliMatrix_smul q 2 a a
    have hre : (fun v : ℝ => (treeVectorCurrent (v • q) 2 a a - σ3 a a).re)
        =O[𝓝[>] (0 : ℝ)] (fun v => treeVectorCurrent (v • q) 2 a a - σ3 a a) :=
      isBigO_of_le _ fun v => by
        simpa only [Real.norm_eq_abs] using
          abs_re_le_norm (treeVectorCurrent (v • q) 2 a a - σ3 a a)
    have hreal := hre.trans hcomplex
    have h := hreal.mul (isBigO_refl (fun v : ℝ => v ^ 3) (𝓝[>] (0 : ℝ)))
    have h₅ : ApproximatesToOrder (fun v => (treeVectorCurrent (v • q) 2 a a).re * v ^ 3)
        (vectorCurrentPowerCounting.effectiveAmplitude 3 (vectorCurrentMatrixElement a) c') 5 :=
      approximatesToOrder_def.mpr <| h.congr
        (fun v => by rw [vectorCurrent_effectiveAmplitude_three, hc', one_mul, sub_re, sub_mul])
        (fun v => (pow_add v 2 3).symm)
    exact h₅.mono (by decide)
  refine ⟨fun h => ?_, hmatch c⟩
  exact h.eqOn_totalDegreePiece (hmatch (fun _ => 1) rfl) le_rfl
    rank_matchingMatrix_vectorCurrentMatrixElement (by simp)

end EpsilonEridani.QFT.Quarkonium
