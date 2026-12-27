/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4, Codex
-/
module

public import Mathlib.Analysis.Complex.Basic
public import PhyslibAlpha.CondensedMatter.Crystal.PointGroup.Hypercubic
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RingTheory.MvPolynomial.Harmonic
import Mathlib.RepresentationTheory.Maschke
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.Derivation.Basic

/-!
# Spin overlap under hypercubic symmetry

Homogeneous harmonic polynomials realize complex symmetric traceless tensors. The hypercubic group
acts on these polynomials by signed permutations of the coordinate generators. For at least two
axes and spin `n ≥ 4`, the sum of the fourth coordinate derivatives gives a nonzero intertwiner
from spin `n` to spin `n - 4`. Maschke's theorem splits the kernel, so an irreducible
subrepresentation of a complement embeds into the lower-spin representation. The common
constituent is a channel in which hypercubic symmetry allows lower-dimensional mixing.

The lattice point stabilizer and its signed-permutation characterization come from PhyslibAlpha's
`CondensedMatter.Crystal.mem_pointStabilizer_hypercubic_iff`. The polynomial realization uses
TauCeti's `MvPolynomial.harmonicSubmodule` and its isotropic-power lemma
`MvPolynomial.X_add_C_mul_X_pow_mem_harmonicSubmodule`.
-/

public section

namespace EpsilonEridani.QFT.Lattice.Hypercubic

open CondensedMatter.Crystal MvPolynomial
open scoped BigOperators

noncomputable section

local notation "PointGroup" d => PeriodicGraph.pointStabilizer (hypercubicGraph d)
local notation "Harmonics" d "," n => harmonicSubmodule (Fin d) ℂ n

private def polynomialAction {d : ℕ} (g : PointGroup d) :
    MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin d) ℂ :=
  aeval fun i => ∑ j, C (((Multiplicative.toAdd g.val) (Pi.single i 1) j : ℤ) : ℂ) * X j

private theorem polynomialAction_eq_aeval {d : ℕ} {g : PointGroup d}
    {π : Equiv.Perm (Fin d)} {ε : Fin d → Bool}
    (hg : Multiplicative.toAdd g.val = signedPerm π ε) :
    polynomialAction g = aeval fun i => C ((signOf (ε (π i)) : ℤ) : ℂ) * X (π i) := by
  classical
  apply MvPolynomial.algHom_ext
  intro i
  simp only [polynomialAction, aeval_X, hg, signedPerm_single, Pi.single_apply]
  rw [Finset.sum_eq_single (π i)]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem polynomialAction_one (d : ℕ) :
    polynomialAction (1 : PointGroup d) = AlgHom.id ℂ _ := by
  classical
  apply MvPolynomial.algHom_ext
  intro i
  simp [polynomialAction, Pi.single_apply]

private theorem polynomialAction_mul {d : ℕ} (g h : PointGroup d) :
    polynomialAction (g * h) = (polynomialAction g).comp (polynomialAction h) := by
  classical
  apply MvPolynomial.algHom_ext
  intro i
  simp only [polynomialAction, aeval_X, AlgHom.comp_apply, map_sum, map_mul, aeval_C,
    algebraMap_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum, ← Int.cast_mul,
    ← Int.cast_sum]
  congr 3
  exact apply_eq_sum_single (Multiplicative.toAdd g.val)
    (Multiplicative.toAdd h.val (Pi.single i 1)) j

private theorem iterate_pderiv_polynomialAction {d : ℕ}
    (π : Equiv.Perm (Fin d)) (ε : Fin d → Bool) (i : Fin d) (k : ℕ)
    (p : MvPolynomial (Fin d) ℂ) :
    let a : Fin d → ℂ := fun j => (signOf (ε (π j)) : ℤ)
    let S := aeval fun j => C (a j) * X (π j)
    (pderiv (π i))^[k] (S p) = C (a i ^ k) * S ((pderiv i)^[k] p) := by
  classical
  dsimp only
  have h (q : MvPolynomial (Fin d) ℂ) :
      pderiv (π i) (aeval (fun j => C ((signOf (ε (π j)) : ℤ) : ℂ) * X (π j)) q) =
        C ((signOf (ε (π i)) : ℤ) : ℂ) *
          aeval (fun j => C ((signOf (ε (π j)) : ℤ) : ℂ) * X (π j)) (pderiv i q) := by
    rw [pderiv_aeval, Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro j _ hj
      simp [pderiv_X_of_ne (fun h => hj (π.injective h))]
    · simp
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pderiv_C_mul, h,
      pow_succ, map_mul, mul_assoc]

private theorem sum_iterate_pderiv_polynomialAction {d : ℕ} (g : PointGroup d)
    {k : ℕ} (hk : Even k) (p : MvPolynomial (Fin d) ℂ) :
    (∑ i, (pderiv i)^[k] (polynomialAction g p)) =
      polynomialAction g (∑ i, (pderiv i)^[k] p) := by
  obtain ⟨π, ε, h⟩ := (mem_pointStabilizer_hypercubic_iff g.val).1 g.property
  rw [polynomialAction_eq_aeval h, map_sum]
  refine (Equiv.sum_comp π _).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iterate_pderiv_polynomialAction]
  have hs : ((signOf (ε (π i)) : ℤ) : ℂ) ^ k = 1 := by
    cases ε (π i) <;> simp [signOf, hk.neg_pow]
  simp [hs]

private theorem polynomialAction_mem_harmonics {d n : ℕ} (g : PointGroup d)
    {p : MvPolynomial (Fin d) ℂ} (hp : p ∈ Harmonics d,n) :
    polynomialAction g p ∈ Harmonics d,n := by
  obtain ⟨hdeg, hΔ⟩ := mem_harmonicSubmodule_iff.mp hp
  refine mem_harmonicSubmodule_iff.mpr ⟨?_, ?_⟩
  · obtain ⟨π, ε, h⟩ := (mem_pointStabilizer_hypercubic_iff g.val).1 g.property
    rw [polynomialAction_eq_aeval h, ← one_mul n]
    exact hdeg.aeval _ fun i => isHomogeneous_C_mul_X _ _
  · rw [laplacian_apply] at hΔ ⊢
    simpa [Function.iterate_succ_apply', hΔ] using
      sum_iterate_pderiv_polynomialAction g (by decide : Even 2) p

private def harmonicAction {d n : ℕ} (g : PointGroup d) : Module.End ℂ (Harmonics d,n) :=
  (polynomialAction g).toLinearMap.restrict fun _ hp => polynomialAction_mem_harmonics g hp

private theorem harmonicAction_apply {d n : ℕ} (g : PointGroup d) (p : Harmonics d,n) :
    (harmonicAction g p).val = polynomialAction g p.val := (rfl)

/-- The action of the hypercubic point stabilizer on the spin-`n` harmonic tensors. -/
def harmonicRepresentation (d n : ℕ) :
    Representation ℂ (PointGroup d) (Harmonics d,n) where
  toFun g := harmonicAction g
  map_one' := by
    refine LinearMap.ext fun p => Subtype.ext ?_
    simpa only [harmonicAction_apply, one_apply_eq_self, AlgHom.id_apply] using
      AlgHom.congr_fun (polynomialAction_one d) p.val
  map_mul' g h := by
    refine LinearMap.ext fun p => Subtype.ext ?_
    simpa only [mul_apply_eq_comp, harmonicAction_apply, AlgHom.comp_apply] using
      AlgHom.congr_fun (polynomialAction_mul g h) p.val

private theorem harmonicRepresentation_val {d n : ℕ} (g : PointGroup d) (p : Harmonics d,n) :
    (harmonicRepresentation d n g p).val = polynomialAction g p.val := (rfl)

/-- The action of a signed permutation is the substitution
`X i ↦ signOf (ε (π i)) • X (π i)`. -/
theorem harmonicRepresentation_apply {d n : ℕ} {g : PointGroup d}
    {π : Equiv.Perm (Fin d)} {ε : Fin d → Bool}
    (hg : Multiplicative.toAdd g.val = signedPerm π ε) (p : Harmonics d,n) :
    (harmonicRepresentation d n g p).val =
      aeval (fun i => C ((signOf (ε (π i)) : ℤ) : ℂ) * X (π i)) p.val := by
  rw [harmonicRepresentation_val, polynomialAction_eq_aeval hg]

private def fourthDerivatives (d : ℕ) :
    Module.End ℂ (MvPolynomial (Fin d) ℂ) :=
  ∑ i, ((pderiv i).toLinearMap) ^ 4

private theorem fourthDerivatives_apply {d : ℕ} (p : MvPolynomial (Fin d) ℂ) :
    fourthDerivatives d p = ∑ i, (pderiv i)^[4] p := by
  simp [fourthDerivatives, pow_apply_eq_iterate]

private theorem fourthDerivatives_mem_harmonics {d n : ℕ} {p : MvPolynomial (Fin d) ℂ}
    (hp : p ∈ Harmonics d,n) : fourthDerivatives d p ∈ Harmonics d,(n - 4) := by
  obtain ⟨hdeg, hΔ⟩ := mem_harmonicSubmodule_iff.mp hp
  have comm (q : MvPolynomial (Fin d) ℂ) (i : Fin d) :
      laplacian (pderiv i q) = pderiv i (laplacian q) := by
    simp only [laplacian_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pderiv_comm j i q, pderiv_comm j i (pderiv j q)]
  rw [fourthDerivatives_apply]
  refine mem_harmonicSubmodule_iff.mpr ⟨IsHomogeneous.sum _ _ _ (fun i _ => ?_), ?_⟩
  · simpa [Function.iterate_succ_apply', Nat.sub_sub] using
      (((hdeg.pderiv (i := i)).pderiv (i := i)).pderiv (i := i)).pderiv (i := i)
  · simp [Function.iterate_succ_apply', map_sum, comm, hΔ]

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
      harmonicRepresentation_val, fourthDerivatives_apply] using
      sum_iterate_pderiv_polynomialAction g (by decide : Even 4) p.val

@[simp]
theorem fourthDerivativeIntertwiner_apply {d n : ℕ} (p : Harmonics d,n) :
    (fourthDerivativeIntertwiner d n p).val = ∑ i, (pderiv i)^[4] p.val :=
  (fourthDerivativeRestriction_apply p).trans (fourthDerivatives_apply p.val)

/-- In dimension at least two the fourth-derivative intertwiner is nonzero for every spin
`n ≥ 4`. Its value on the harmonic power `(X₀ + I X₁)^n` is nonzero at the first coordinate
vector. -/
theorem fourthDerivativeIntertwiner_ne_zero {d n : ℕ} (hd : 2 ≤ d) (hn : 4 ≤ n) :
    fourthDerivativeIntertwiner d n ≠ 0 := by
  classical
  let e : Fin 2 → Fin d := Fin.castLE hd
  let i := e 0
  let j := e 1
  have hij : i ≠ j := fun h => by simpa using (Fin.castLE_injective hd h)
  let L : MvPolynomial (Fin d) ℂ := X i + C Complex.I * X j
  have hL : L ^ n ∈ Harmonics d,n := by
    obtain ⟨hdeg, hΔ⟩ := mem_harmonicSubmodule_iff.mp
      (X_add_C_mul_X_pow_mem_harmonicSubmodule Complex.I_sq n)
    have hrename : L ^ n = rename e ((X 0 + C Complex.I * X 1) ^ n) := by
      simp [L, i, j]
    rw [hrename, mem_harmonicSubmodule_iff]
    exact ⟨hdeg.rename_isHomogeneous, by rw [laplacian_rename (Fin.castLE_injective hd),
      hΔ, map_zero]⟩
  let p : Harmonics d,n := ⟨L ^ n, hL⟩
  have hpart (k : Fin d) : pderiv k L =
      (if k = i then 1 else 0) + C Complex.I * (if k = j then 1 else 0) := by
    simp [L, pderiv_X, Pi.single_apply, eq_comm]
  have hLval : eval (Pi.single i (1 : ℂ)) L = 1 := by
    simp [L, Ne.symm hij]
  intro hz
  have hzero := congrArg (fun f => eval (Pi.single i 1) (f p).val) hz
  simp only [fourthDerivativeIntertwiner_apply, Representation.IntertwiningMap.coe_zero,
    Pi.zero_apply, ZeroMemClass.coe_zero, map_zero, map_sum] at hzero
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
  simp only [p, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    at hzero
  have hpos : 0 < (n.descFactorial 4 : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr hn
  have hre := congrArg Complex.re hzero
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith

/-- For at least two lattice axes and spin `n ≥ 4`, spin `n` has an irreducible
hypercubic subrepresentation that also embeds in spin `n - 4`. -/
theorem exists_shared_irreducible {d n : ℕ} (hd : 2 ≤ d) (hn : 4 ≤ n) :
    ∃ U : Subrepresentation (harmonicRepresentation d n),
      IsAtom U ∧
        ∃ f : U.toRepresentation.IntertwiningMap (harmonicRepresentation d (n - 4)),
          Function.Injective f := by
  let f := fourthDerivativeIntertwiner d n
  let : Finite (PointGroup d) :=
    Finite.of_equiv _ (pointStabilizerEquivSignedPerm (d := d))
  obtain ⟨W, hW⟩ := exists_isCompl f.ker
  have hW0 : W ≠ ⊥ := by
    rintro rfl
    have htop : f.ker = ⊤ := by simpa using hW.sup_eq_top
    apply fourthDerivativeIntertwiner_ne_zero hd hn
    refine DFunLike.ext _ _ fun x => ?_
    have hx : x ∈ f.ker := htop ▸ Subrepresentation.mem_top
    simpa only [Representation.IntertwiningMap.mem_ker, Representation.IntertwiningMap.coe_zero,
      Pi.zero_apply] using hx
  obtain ⟨U, hUW, hU⟩ := Representation.exists_isAtom_le hW0
  refine ⟨U, hU, f.comp U.subtype, ?_⟩
  have hdis : Disjoint W.toSubmodule (LinearMap.ker f.toLinearMap) :=
    (Subrepresentation.isCompl_toSubmodule.mpr hW).disjoint.symm
  have hinj := (LinearMap.disjoint_ker_iff_injOn (f := f.toLinearMap)).mp hdis
  intro x y hxy
  apply Subtype.ext
  apply hinj (hUW x.property) (hUW y.property)
  simpa only [Representation.IntertwiningMap.comp_apply, Subrepresentation.coe_subtype,
    Representation.IntertwiningMap.toLinearMap_apply] using hxy

end

end EpsilonEridani.QFT.Lattice.Hypercubic
