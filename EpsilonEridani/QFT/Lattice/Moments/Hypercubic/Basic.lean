/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import PhyslibAlpha.CondensedMatter.Crystal.PointGroup.Hypercubic
public import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal
import EpsilonEridani.Mathematics.RepresentationTheory.Semisimple
import EpsilonEridani.Mathematics.RingTheory.MvPolynomial.HarmonicExtensions
import EpsilonEridani.Mathematics.RingTheory.MvPolynomial.Homogeneous.PDerivExtensions
import Mathlib.RepresentationTheory.Maschke
import TauCeti.RingTheory.Derivation.Basic

/-!
# Spin overlap under hypercubic symmetry

Homogeneous harmonic polynomials realize complex symmetric traceless tensors. The hypercubic group
acts by restricting TauCeti's orthogonal-group representation along the signed permutation matrices.
For at least two axes and spin `n ≥ 4`, the sum of the fourth coordinate derivatives gives a
nonzero intertwiner from spin `n` to spin `n - 4`. By Maschke's theorem, it restricts to an
injection on some irreducible subrepresentation. In the lattice-operator interpretation, a shared
constituent permits mixing under hypercubic symmetry between operators of these spins, which can
differ in mass dimension. At spin four, `fourthDerivativeIntertwiner_four_val` evaluates the
resulting constant as `24` times the sum of the polynomial's values at the coordinate unit vectors.

The lattice point stabilizer and its signed-permutation characterization come from PhyslibAlpha's
`CondensedMatter.Crystal.mem_pointStabilizer_hypercubic_iff`. The polynomial realization uses
TauCeti's `MvPolynomial.harmonicRep` and the isotropic-power lemma
`X_add_C_mul_X_pow_mem_harmonicSubmodule_of_ne`, which extends TauCeti's two-variable result.

## References

* M. Göckeler, R. Horsley, E.-M. Ilgenfritz, H. Perlt, P. Rakow, G. Schierholz and A. Schiller,
  *Lattice operators for moments of the structure functions and their transformation under the
  hypercubic group*, [Phys. Rev. D 54 (1996) 5705–5714](https://doi.org/10.1103/PhysRevD.54.5705).
  This gives the operator classification and mixing context. The argument here uses the
  fourth-derivative intertwiner to establish the common constituent.
-/

public section

namespace EpsilonEridani.QFT.Lattice.Hypercubic

open CondensedMatter.Crystal MvPolynomial
open scoped BigOperators Matrix

noncomputable section

local notation "PointGroup" d => PeriodicGraph.pointStabilizer (hypercubicGraph d)
local notation "Harmonics" d "," n => harmonicSubmodule (Fin d) ℂ n

private def pointGroupMatrix {d : ℕ} (g : PointGroup d) : Matrix (Fin d) (Fin d) ℂ :=
  fun j i => ((Multiplicative.toAdd g.val) (Pi.single i 1) j : ℤ)

private theorem pointGroupMatrix_apply_of_signedPerm {d : ℕ} {g : PointGroup d}
    {π : Equiv.Perm (Fin d)} {ε : Fin d → Bool}
    (hg : Multiplicative.toAdd g.val = signedPerm π ε) (j i : Fin d) :
    pointGroupMatrix g j i = if j = π i then (signOf (ε (π i)) : ℂ) else 0 := by
  simp [pointGroupMatrix, hg, signedPerm_single, Pi.single_apply, Int.cast_ite]

/-- The signed permutation matrix of a hypercubic point symmetry, acting on complex coordinates. -/
def pointGroupToOrthogonalGroup (d : ℕ) :
    (PointGroup d) →* Matrix.orthogonalGroup (Fin d) ℂ where
  toFun g := ⟨pointGroupMatrix g, by
    obtain ⟨π, ε, h⟩ := (mem_pointStabilizer_hypercubic_iff g.val).mp g.property
    apply (Matrix.mem_orthogonalGroup_iff' (Fin d) ℂ).mpr
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, pointGroupMatrix_apply_of_signedPerm h]
    rw [Finset.sum_eq_single (π i)]
    · by_cases hij : i = j
      · subst j
        simp [← Int.cast_mul, signOf_mul_self]
      · simp [hij]
    · intro k _ hki
      simp [hki]
    · simp⟩
  map_one' := by
    apply Subtype.ext
    ext j i
    simp [pointGroupMatrix, Pi.single_apply, Matrix.one_apply]
  map_mul' g h := by
    apply Subtype.ext
    ext j i
    have hm : pointGroupMatrix (g * h) j i = (pointGroupMatrix g * pointGroupMatrix h) j i := by
      simpa [pointGroupMatrix, Matrix.mul_apply, mul_comm, Int.cast_sum, Int.cast_mul] using
        congrArg (Int.castRingHom ℂ)
          (apply_eq_sum_single (Multiplicative.toAdd g.val)
            (Multiplicative.toAdd h.val (Pi.single i 1)) j)
    exact hm

private theorem coe_pointGroupToOrthogonalGroup {d : ℕ} (g : PointGroup d) :
    (pointGroupToOrthogonalGroup d g : Matrix (Fin d) (Fin d) ℂ) = pointGroupMatrix g := rfl

/-- The `(j, i)` entry is the `j`-th coordinate of the image of the `i`-th basis vector. -/
@[simp]
theorem pointGroupToOrthogonalGroup_apply {d : ℕ} (g : PointGroup d) (j i : Fin d) :
    (pointGroupToOrthogonalGroup d g : Matrix (Fin d) (Fin d) ℂ) j i =
      ((Multiplicative.toAdd g.val) (Pi.single i 1) j : ℤ) := by
  rw [coe_pointGroupToOrthogonalGroup, pointGroupMatrix]

/-- The action of the hypercubic point stabilizer on the spin-`n` harmonic tensors,
obtained by restricting the orthogonal-group representation. -/
def harmonicRepresentation (d n : ℕ) :
    Representation ℂ (PointGroup d) (Harmonics d,n) :=
  (harmonicRep (Fin d) ℂ n).comp (pointGroupToOrthogonalGroup d)

/-- The hypercubic representation is the restriction of the orthogonal-group harmonic
representation along the signed permutation matrix homomorphism. -/
theorem harmonicRepresentation_def (d n : ℕ) :
    harmonicRepresentation d n = (harmonicRep (Fin d) ℂ n).comp (pointGroupToOrthogonalGroup d) :=
  (rfl)

/-- The action on a harmonic polynomial is substitution along the transpose of the
point symmetry's matrix. -/
@[simp]
theorem harmonicRepresentation_apply {d n : ℕ} (g : PointGroup d) (p : Harmonics d,n) :
    (harmonicRepresentation d n g p).val =
      linearSubst (pointGroupToOrthogonalGroup d g : Matrix (Fin d) (Fin d) ℂ)ᵀ p.val :=
  coe_harmonicRep_apply _ p

/-- The action of a signed permutation is the substitution
`X i ↦ signOf (ε (π i)) • X (π i)`. -/
theorem harmonicRepresentation_apply_of_signedPerm {d n : ℕ} {g : PointGroup d}
    {π : Equiv.Perm (Fin d)} {ε : Fin d → Bool}
    (hg : Multiplicative.toAdd g.val = signedPerm π ε) (p : Harmonics d,n) :
    (harmonicRepresentation d n g p).val =
      aeval (fun i => C ((signOf (ε (π i)) : ℤ) : ℂ) * X (π i)) p.val := by
  rw [harmonicRepresentation_apply, coe_pointGroupToOrthogonalGroup, linearSubst_eq_aeval]
  refine congrArg (fun f : Fin d → MvPolynomial (Fin d) ℂ => aeval f p.val) (funext fun i => ?_)
  simp only [Matrix.transpose_apply, pointGroupMatrix_apply_of_signedPerm hg]
  rw [Finset.sum_eq_single (π i)]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem iterate_pderiv_linearSubst_of_signedPerm {d : ℕ} {g : PointGroup d}
    {π : Equiv.Perm (Fin d)} {ε : Fin d → Bool}
    (hg : Multiplicative.toAdd g.val = signedPerm π ε) (i : Fin d) (k : ℕ)
    (p : MvPolynomial (Fin d) ℂ) :
    let S := linearSubst (pointGroupToOrthogonalGroup d g : Matrix (Fin d) (Fin d) ℂ)ᵀ
    (pderiv (π i))^[k] (S p) =
      C (((signOf (ε (π i)) : ℤ) : ℂ) ^ k) * S ((pderiv i)^[k] p) := by
  simp only [coe_pointGroupToOrthogonalGroup]
  have h (q : MvPolynomial (Fin d) ℂ) :
      pderiv (π i) (linearSubst (pointGroupMatrix g)ᵀ q) =
        C ((signOf (ε (π i)) : ℤ) : ℂ) *
          linearSubst (pointGroupMatrix g)ᵀ (pderiv i q) := by
    rw [pderiv_linearSubst, Finset.sum_eq_single i]
    · simp [pointGroupMatrix_apply_of_signedPerm hg]
    · intro j _ hj
      have hπ : π i ≠ π j := fun hp => hj (π.injective hp).symm
      simp [pointGroupMatrix_apply_of_signedPerm hg, hπ]
    · simp
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pderiv_C_mul, h,
      pow_succ, map_mul, mul_assoc]

private theorem sum_iterate_pderiv_linearSubst {d : ℕ} (g : PointGroup d)
    {k : ℕ} (hk : Even k) (p : MvPolynomial (Fin d) ℂ) :
    let S := linearSubst (pointGroupToOrthogonalGroup d g : Matrix (Fin d) (Fin d) ℂ)ᵀ
    (∑ i, (pderiv i)^[k] (S p)) = S (∑ i, (pderiv i)^[k] p) := by
  dsimp only
  obtain ⟨π, ε, h⟩ := (mem_pointStabilizer_hypercubic_iff g.val).mp g.property
  rw [map_sum]
  refine (Equiv.sum_comp π _).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iterate_pderiv_linearSubst_of_signedPerm h]
  have hs : ((signOf (ε (π i)) : ℤ) : ℂ) ^ k = 1 := by
    cases ε (π i) <;> simp [signOf, hk.neg_pow]
  simp [hs]

private def fourthDerivatives (d : ℕ) :
    Module.End ℂ (MvPolynomial (Fin d) ℂ) :=
  ∑ i, ((pderiv i).toLinearMap) ^ 4

private theorem fourthDerivatives_apply {d : ℕ} (p : MvPolynomial (Fin d) ℂ) :
    fourthDerivatives d p = ∑ i, (pderiv i)^[4] p := by
  simp [fourthDerivatives, pow_apply_eq_iterate]

private theorem fourthDerivatives_mem_harmonics {d n : ℕ} {p : MvPolynomial (Fin d) ℂ}
    (hp : p ∈ Harmonics d,n) : fourthDerivatives d p ∈ Harmonics d,(n - 4) := by
  obtain ⟨hdeg, hΔ⟩ := mem_harmonicSubmodule_iff.mp hp
  rw [fourthDerivatives_apply]
  refine mem_harmonicSubmodule_iff.mpr ⟨IsHomogeneous.sum _ _ _ (fun i _ => ?_), ?_⟩
  · simpa [Function.iterate_succ_apply', Nat.sub_sub] using
      (((hdeg.pderiv (i := i)).pderiv (i := i)).pderiv (i := i)).pderiv (i := i)
  · simp [Function.iterate_succ_apply', map_sum, laplacian_pderiv, hΔ]

private def fourthDerivativeRestriction (d n : ℕ) : (Harmonics d,n) →ₗ[ℂ] (Harmonics d,(n - 4)) :=
  (fourthDerivatives d).restrict fun _ hp => fourthDerivatives_mem_harmonics hp

private theorem fourthDerivativeRestriction_apply {d n : ℕ} (p : Harmonics d,n) :
    (fourthDerivativeRestriction d n p).val = fourthDerivatives d p.val := (rfl)

/-- The sum of the fourth coordinate derivatives maps spin `n` to spin `n - 4` and
intertwines their hypercubic actions. -/
def fourthDerivativeIntertwiner (d n : ℕ) :
    (harmonicRepresentation d n).IntertwiningMap (harmonicRepresentation d (n - 4)) where
  toLinearMap := fourthDerivativeRestriction d n
  isIntertwining' g := by
    refine LinearMap.ext fun p => Subtype.ext ?_
    simpa only [LinearMap.comp_apply, fourthDerivativeRestriction_apply,
      harmonicRepresentation_apply, fourthDerivatives_apply] using
      sum_iterate_pderiv_linearSubst g (by decide : Even 4) p.val

@[simp]
theorem fourthDerivativeIntertwiner_apply {d n : ℕ} (p : Harmonics d,n) :
    (fourthDerivativeIntertwiner d n p).val = ∑ i, (pderiv i)^[4] p.val :=
  (fourthDerivativeRestriction_apply p).trans (fourthDerivatives_apply p.val)

/-- The spin-four to spin-zero intertwiner sends each harmonic quartic to the constant
polynomial whose coefficient is `24` times the sum of its values at the coordinate unit vectors. -/
@[simp↓] theorem fourthDerivativeIntertwiner_four_val {d : ℕ} (p : Harmonics d,4) :
    (fourthDerivativeIntertwiner d 4 p).val =
      C (24 * ∑ i, eval (Pi.single i 1) p.val) := by
  have hhom := (mem_harmonicSubmodule_iff.mp p.property).1
  simp only [fourthDerivativeIntertwiner_apply, hhom.iterate_pderiv_eq_C,
    ← map_sum, ← Finset.mul_sum]
  norm_num [Nat.factorial]

private theorem eval_fourthDerivatives_X_add_I_mul_X_pow {d n : ℕ} {i j : Fin d}
    (hij : i ≠ j) :
    eval (Pi.single i (1 : ℂ)) (fourthDerivatives d ((X i + C Complex.I * X j) ^ n)) =
      2 * (n.descFactorial 4 : ℂ) := by
  classical
  let L : MvPolynomial (Fin d) ℂ := X i + C Complex.I * X j
  have hpart (k : Fin d) : pderiv k L =
      (if k = i then 1 else 0) + C Complex.I * (if k = j then 1 else 0) := by
    simp [L, pderiv_X, Pi.single_apply, eq_comm]
  have hLval : eval (Pi.single i (1 : ℂ)) L = 1 := by
    simp [L, Ne.symm hij]
  have hterm (k : Fin d) :
      eval (Pi.single i (1 : ℂ)) ((pderiv k)^[4] (L ^ n)) =
        (if k = i then (n.descFactorial 4 : ℂ) else 0) +
          (if k = j then (n.descFactorial 4 : ℂ) else 0) := by
    have hconst : pderiv k (pderiv k L) = 0 := by
      rw [hpart]
      split_ifs <;> simp
    rw [(pderiv k).iterate_apply_pow_of_apply_apply_eq_zero hconst, hpart]
    by_cases hki : k = i
    · simp [hki, hij, hLval, nsmul_eq_mul]
    by_cases hkj : k = j
    · simp [hkj, Ne.symm hij, hLval, nsmul_eq_mul]
    · simp [hki, hkj]
  calc
    _ = ∑ k, eval (Pi.single i (1 : ℂ)) ((pderiv k)^[4] (L ^ n)) := by
      rw [fourthDerivatives_apply, map_sum]
    _ = _ := by
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        two_mul]

/-- In dimension at least two the fourth-derivative intertwiner is nonzero for every spin
`n ≥ 4`. -/
theorem fourthDerivativeIntertwiner_ne_zero {d n : ℕ} (hd : 2 ≤ d) (hn : 4 ≤ n) :
    fourthDerivativeIntertwiner d n ≠ 0 := by
  let i := Fin.castLE hd 0
  let j := Fin.castLE hd 1
  have hij : i ≠ j := fun h => by simpa using (Fin.castLE_injective hd h)
  let p : Harmonics d,n :=
    ⟨_, X_add_C_mul_X_pow_mem_harmonicSubmodule_of_ne Complex.I_sq hij n⟩
  intro hz
  have hzero := congrArg (fun f => eval (Pi.single i 1) (f p).val) hz
  have hval : eval (Pi.single i 1) (fourthDerivativeIntertwiner d n p).val =
      2 * (n.descFactorial 4 : ℂ) := by
    simpa only [fourthDerivativeIntertwiner_apply, fourthDerivatives_apply]
      using eval_fourthDerivatives_X_add_I_mul_X_pow (n := n) hij
  rw [hval] at hzero
  simp only [Representation.IntertwiningMap.coe_zero, Pi.zero_apply, ZeroMemClass.coe_zero,
    map_zero] at hzero
  exact (mul_ne_zero (by norm_num) (by exact_mod_cast (Nat.descFactorial_pos.mpr hn).ne')) hzero

/-- For at least two lattice axes and spin `n ≥ 4`, spin `n` has an irreducible
hypercubic subrepresentation that also embeds in spin `n - 4`. -/
theorem exists_shared_irreducible {d n : ℕ} (hd : 2 ≤ d) (hn : 4 ≤ n) :
    ∃ U : Subrepresentation (harmonicRepresentation d n),
      IsAtom U ∧
        ∃ f : U.toRepresentation.IntertwiningMap (harmonicRepresentation d (n - 4)),
          Function.Injective f := by
  let : Finite (PointGroup d) :=
    Finite.of_equiv _ (pointStabilizerEquivSignedPerm (d := d))
  obtain ⟨U, hU, hinj⟩ :=
    exists_isAtom_injective_comp_subtype (fourthDerivativeIntertwiner_ne_zero hd hn)
  exact ⟨U, hU, _, hinj⟩

end

end EpsilonEridani.QFT.Lattice.Hypercubic
