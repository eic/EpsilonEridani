/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import TauCeti.RingTheory.MvPolynomial.Harmonic
import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic

/-!
# Powers of the polynomial Laplacian

TauCeti's `MvPolynomial.laplacian` is the Laplacian `Δ = ∑ᵢ ∂²/∂Xᵢ²` on polynomials in finitely
many variables, and `MvPolynomial.normSq` is `r² = ∑ᵢ Xᵢ²`. This file records how the powers
`Δ ^ k` act on the homogeneous polynomials `P_d` of degree `d`, the algebraic input for
integrating polynomials over the unit sphere.

* `Δ ^ k` lowers the degree by `2 k`, and kills `P_d` once `d < 2 k`.
* For `q ∈ P_(e + 2 j)`, the commutator of `Δ ^ (j + 1)` with multiplication by `r²` is

  `Δ ^ (j + 1) (r² q) = r² Δ ^ (j + 1) q + (j + 1) (2 n + 4 e + 4 j) Δ ^ j q`,

  where `n` is the number of variables. For `q ∈ P_(2 j)` the first term vanishes, so
  `Δ ^ (j + 1) (r² q) = 2 (j + 1) (n + 2 j) Δ ^ j q`.
* The partial derivatives commute with `Δ`, so they preserve harmonicity. Since
  `Δ (p q) = 2 ∑ᵢ ∂ᵢp ∂ᵢq` for harmonic `p` and `q`, induction shows that `Δ ^ k (p q) = 0` when
  `p` is harmonic and homogeneous of degree `l < k` and `q` is harmonic.

The file also records two consequences of TauCeti's Fischer decomposition
`P_(e+2) = H_(e+2) ⊕ r² P_e`: its elementwise form, and the dimension count `dim H_l = 2 l + 1`
of the harmonic homogeneous polynomials of degree `l` in three variables.

For the degree-order coordinate derivative formula, we use TauCeti's
`MvPolynomial.eval_iterate_pderiv_eq_factorial_mul`, `MvPolynomial.hasseDeriv_coeff`, and
`MvPolynomial.IsHomogeneous.coeff_single_eq_eval`.

## Main statements

* `MvPolynomial.laplacian_pderiv`: `Δ (∂ᵢ p) = ∂ᵢ (Δ p)`.
* `MvPolynomial.IsHomogeneous.iterate_pderiv_eq_C`: for `p` homogeneous of degree `n`,
  `∂ᵢⁿ p = n! p(eᵢ)`. This evaluates coordinate-derivative operators on harmonic polynomials.
* `MvPolynomial.IsHomogeneous.laplacian_pow`,
  `MvPolynomial.IsHomogeneous.laplacian_pow_eq_zero_of_lt`: the degree of `Δ ^ k p`.
* `MvPolynomial.IsHomogeneous.laplacian_pow_succ_normSq_mul`: the commutator of `Δ ^ (j + 1)` with
  `r²`.
* `MvPolynomial.IsHomogeneous.laplacian_pow_mul_eq_zero`: `Δ ^ k (p q) = 0` for harmonic `p`,
  `q` with `p` homogeneous of degree less than `k`.
* `MvPolynomial.IsHomogeneous.exists_eq_add_normSq_mul`: the Fischer decomposition
  `P_(e+2) = H_(e+2) + r² P_e` of TauCeti's `MvPolynomial.harmonicSubmodule_sup_map_mulLeft_normSq`,
  stated for a single polynomial.
* `MvPolynomial.finrank_harmonicSubmodule_of_card_eq_three`: in three variables the harmonic
  homogeneous polynomials of degree `l` form a space of dimension `2 l + 1`.
* `MvPolynomial.card_nsmul_X_mul_X_sub_ite_normSq_mem_harmonicSubmodule`: in `n` variables the
  traceless quadratics `n Xᵢ Xⱼ - δᵢⱼ r²` are harmonic, from `Δ (Xᵢ Xⱼ) = 2 δᵢⱼ`
  (`MvPolynomial.laplacian_X_mul_X`); `MvPolynomial.eval_card_nsmul_X_mul_X_sub_ite_normSq`
  evaluates them, and `MvPolynomial.eval_ringHom_card_nsmul_X_mul_X_sub_ite_normSq` evaluates them
  at the image of a point under a ring hom.

* `EpsilonEridani.laplacian_normSq_pow`: `Δ r^(2k) = 2 k (n + 2 (k - 1)) r^(2(k - 1))`.
* `EpsilonEridani.X_add_C_mul_X_pow_mem_harmonicSubmodule_of_ne`: powers of an isotropic
  linear form in two distinct variables are harmonic.

## References

* S. Axler, P. Bourdon and W. Ramey, *Harmonic Function Theory*, 2nd ed., Springer GTM 137
  (2001), Chapter 5.
-/

public section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R] [Fintype σ]

/-- The partial derivatives commute with the Laplacian. -/
theorem laplacian_pderiv (i : σ) (p : MvPolynomial σ R) :
    laplacian (pderiv i p) = pderiv i (laplacian p) := by
  simp only [laplacian_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [pderiv_comm j i, pderiv_comm j i]

/-- A power `Δ ^ k` of the Laplacian lowers the degree of a homogeneous polynomial by `2 k`. -/
protected theorem IsHomogeneous.laplacian_pow {p : MvPolynomial σ R} {d : ℕ}
    (hp : p.IsHomogeneous d) (k : ℕ) : ((laplacian ^ k) p).IsHomogeneous (d - 2 * k) := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    simpa [Nat.sub_sub, mul_add] using ih.laplacian

/-- `Δ ^ k` kills the homogeneous polynomials of degree `d < 2 k`. -/
theorem IsHomogeneous.laplacian_pow_eq_zero_of_lt {p : MvPolynomial σ R} {d k : ℕ}
    (hp : p.IsHomogeneous d) (hdk : d < 2 * k) : (laplacian ^ k) p = 0 := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_succ', mul_apply_eq_comp]
  exact (hp.laplacian_pow k).laplacian_eq_zero_of_le_one (by omega)

/-- **The commutator of `Δ ^ (j + 1)` with `r²`**: for `q` homogeneous of degree `e + 2 j` in `n`
variables, `Δ ^ (j + 1) (r² q) = r² Δ ^ (j + 1) q + (j + 1) (2 n + 4 e + 4 j) Δ ^ j q`. -/
theorem IsHomogeneous.laplacian_pow_succ_normSq_mul {q : MvPolynomial σ R} {e j : ℕ}
    (hq : q.IsHomogeneous (e + 2 * j)) :
    (laplacian ^ (j + 1)) (normSq σ R * q) =
      normSq σ R * (laplacian ^ (j + 1)) q +
        ((j + 1) * (2 * Fintype.card σ + 4 * e + 4 * j)) • (laplacian ^ j) q := by
  induction j generalizing e with
  | zero => simpa using laplacian_normSq_mul hq
  | succ j ih =>
    have hdeg : ((laplacian ^ (j + 1)) q).IsHomogeneous e := by
      simpa using hq.laplacian_pow (j + 1)
    have h := ih ((by ring : e + 2 * (j + 1) = e + 2 + 2 * j) ▸ hq)
    have hc : 2 * Fintype.card σ + 4 * e + (j + 1) * (2 * Fintype.card σ + 4 * (e + 2) + 4 * j) =
        (j + 1 + 1) * (2 * Fintype.card σ + 4 * e + 4 * (j + 1)) := by
      ring
    simp only [pow_succ' laplacian (j + 1), pow_succ' laplacian j, mul_apply_eq_comp] at h hdeg ⊢
    rw [h, map_add, map_nsmul, laplacian_normSq_mul hdeg, add_assoc, ← add_nsmul, hc]

/-- For `q` homogeneous of degree `2 j` in `n` variables,
`Δ ^ (j + 1) (r² q) = 2 (j + 1) (n + 2 j) Δ ^ j q`. -/
theorem IsHomogeneous.laplacian_pow_succ_normSq_mul_eq_nsmul {q : MvPolynomial σ R} {j : ℕ}
    (hq : q.IsHomogeneous (2 * j)) :
    (laplacian ^ (j + 1)) (normSq σ R * q) =
      (2 * (j + 1) * (Fintype.card σ + 2 * j)) • (laplacian ^ j) q := by
  rw [(by simpa using hq : q.IsHomogeneous (0 + 2 * j)).laplacian_pow_succ_normSq_mul,
    hq.laplacian_pow_eq_zero_of_lt (by omega), mul_zero, zero_add]
  congr 1
  ring

/-- `Δ ^ k (p q) = 0` when `p` and `q` are harmonic and `p` is homogeneous of degree `l < k`. -/
theorem IsHomogeneous.laplacian_pow_mul_eq_zero {p q : MvPolynomial σ R} {l k : ℕ}
    (hp : p.IsHomogeneous l) (hpΔ : laplacian p = 0) (hqΔ : laplacian q = 0) (hlk : l < k) :
    (laplacian ^ k) (p * q) = 0 := by
  induction k generalizing p q l with
  | zero => omega
  | succ k ih =>
    suffices h : ∀ i, (laplacian ^ k) (pderiv i p * pderiv i q) = 0 by
      rw [pow_succ, mul_apply_eq_comp]
      simp [laplacian_mul, hpΔ, hqΔ, two_mul, h]
    intro i
    rcases l with _ | l
    · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
      rw [hp, pderiv_C, zero_mul, map_zero]
    · exact ih (by simpa using hp.pderiv) (by rw [laplacian_pderiv, hpΔ, map_zero])
        (by rw [laplacian_pderiv, hqΔ, map_zero]) (by omega)

/-- **The Fischer decomposition**, elementwise: over a field of characteristic zero, every
homogeneous polynomial of degree `e + 2` is `h + r² q` with `h` harmonic and homogeneous of degree
`e + 2` and `q` homogeneous of degree `e`. -/
theorem IsHomogeneous.exists_eq_add_normSq_mul {K : Type*} [Field K] [CharZero K]
    {p : MvPolynomial σ K} {e : ℕ} (hp : p.IsHomogeneous (e + 2)) :
    ∃ h q, h ∈ harmonicSubmodule σ K (e + 2) ∧ q.IsHomogeneous e ∧ p = h + normSq σ K * q := by
  have hp' := (mem_homogeneousSubmodule (e + 2) p).2 hp
  rw [← harmonicSubmodule_sup_map_mulLeft_normSq, Submodule.mem_sup] at hp'
  obtain ⟨h, hh, _, ⟨q, hq, rfl⟩, rfl⟩ := hp'
  exact ⟨h, q, hh, (mem_homogeneousSubmodule e q).1 hq, rfl⟩

/-- **The dimension of the harmonic polynomials in three variables**: over a field of
characteristic zero, the harmonic homogeneous polynomials of degree `l` in three variables form a
space of dimension `2 l + 1`. This specialises TauCeti's `finrank_harmonicSubmodule_add_two` and
`finrank_harmonicSubmodule_of_le_one` to three variables. -/
theorem finrank_harmonicSubmodule_of_card_eq_three {K : Type*} [Field K] [CharZero K]
    (h3 : Fintype.card σ = 3) (l : ℕ) :
    Module.finrank K (harmonicSubmodule σ K l) = 2 * l + 1 := by
  match l with
  | 0 => rw [finrank_harmonicSubmodule_of_le_one zero_le_one, Nat.multichoose_zero_right]
  | 1 => rw [finrank_harmonicSubmodule_of_le_one le_rfl, h3, Nat.multichoose_one_right]
  | e + 2 =>
    have h₁ : Nat.multichoose 3 (e + 2) = Nat.multichoose 2 (e + 2) + Nat.multichoose 3 (e + 1) :=
      Nat.multichoose_succ_succ 2 (e + 1)
    have h₂ : Nat.multichoose 3 (e + 1) = Nat.multichoose 2 (e + 1) + Nat.multichoose 3 e :=
      Nat.multichoose_succ_succ 2 e
    rw [Nat.multichoose_two] at h₁ h₂
    rw [finrank_harmonicSubmodule_add_two, h3]
    omega

/-- The Laplacian of a product of two variables: `Δ (Xᵢ Xⱼ) = 2 δᵢⱼ`. -/
@[simp]
theorem laplacian_X_mul_X [DecidableEq σ] (i j : σ) :
    laplacian (X i * X j : MvPolynomial σ R) = if i = j then 2 else 0 := by
  split_ifs with h <;> simp [laplacian_mul, Pi.single_apply, h]

/-- The traceless quadratic `n Xᵢ Xⱼ - δᵢⱼ r²` in `n` variables is a harmonic homogeneous
polynomial of degree two. -/
theorem card_nsmul_X_mul_X_sub_ite_normSq_mem_harmonicSubmodule {R : Type*} [CommRing R]
    [DecidableEq σ] (i j : σ) :
    Fintype.card σ • (X i * X j) - (if i = j then normSq σ R else 0) ∈
      harmonicSubmodule σ R 2 := by
  refine mem_harmonicSubmodule_iff.2 ⟨?_, ?_⟩
  · rw [← mem_homogeneousSubmodule]
    refine Submodule.sub_mem _ (Submodule.smul_of_tower_mem _ _
      ((mem_homogeneousSubmodule 2 _).2 ((isHomogeneous_X R i).mul (isHomogeneous_X R j)))) ?_
    split_ifs
    · exact (mem_homogeneousSubmodule 2 _).2 (isHomogeneous_normSq σ R)
    · exact Submodule.zero_mem _
  · rw [map_sub, map_nsmul, laplacian_X_mul_X]
    split_ifs <;> simp [laplacian_normSq, nsmul_eq_mul, mul_comm]

/-- The traceless quadratic `n Xᵢ Xⱼ - δᵢⱼ r²` in `n` variables evaluates at `f` to
`n fᵢ fⱼ - δᵢⱼ ∑ₖ fₖ²`. -/
theorem eval_card_nsmul_X_mul_X_sub_ite_normSq {R : Type*} [CommRing R] [DecidableEq σ]
    (f : σ → R) (i j : σ) :
    eval f (Fintype.card σ • (X i * X j) - (if i = j then normSq σ R else 0)) =
      Fintype.card σ * f i * f j - if i = j then ∑ k, f k ^ 2 else 0 := by
  split_ifs <;> simp [eval_normSq, nsmul_eq_mul, mul_assoc]

/-- At the image `f ∘ a` of a point `a : σ → S` under a ring hom `f : S →+* R`, the traceless
quadratic `n Xᵢ Xⱼ - δᵢⱼ r²` in `n = |σ|` variables evaluates to `f (n aᵢ aⱼ - δᵢⱼ a ⬝ a)`. -/
theorem eval_ringHom_card_nsmul_X_mul_X_sub_ite_normSq {S R : Type*} [CommRing S] [CommRing R]
    [DecidableEq σ] (f : S →+* R) (a : σ → S) (i j : σ) :
    eval (fun k ↦ f (a k))
      (Fintype.card σ • (X i * X j) - (if i = j then normSq σ R else 0)) =
      f (Fintype.card σ * a i * a j - if i = j then a ⬝ᵥ a else 0) := by
  rw [eval_card_nsmul_X_mul_X_sub_ite_normSq]
  split_ifs <;> simp [dotProduct, sq]

/-- The degree-order coordinate derivative of a homogeneous polynomial is the constant
given by the degree factorial times its value at the corresponding coordinate unit vector. -/
theorem IsHomogeneous.iterate_pderiv_eq_C {σ R : Type*} [CommSemiring R]
    [DecidableEq σ] {n : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous n) (i : σ) :
    ((pderiv i)^[n] p) = C ((n.factorial : R) * eval (Pi.single i 1) p) := by
  have hdeg (k : ℕ) : ((pderiv i)^[k] p).IsHomogeneous (n - k) := by
    induction k with
    | zero => simpa only [Function.iterate_zero_apply, Nat.sub_zero] using hp
    | succ k ih =>
      simpa only [Function.iterate_succ_apply', Nat.sub_succ, Nat.sub_zero]
        using ih.pderiv (i := i)
  have hconst : ((pderiv i)^[n] p).IsHomogeneous 0 := by
    simpa only [Nat.sub_self] using hdeg n
  refine hconst.eq_C_constantCoeff.trans (congrArg C ?_)
  rw [← eval_zero, eval_iterate_pderiv_eq_factorial_mul, eval_zero, constantCoeff_eq,
    hasseDeriv_coeff]
  simp only [zero_apply, zero_add, Nat.choose_self, Finsupp.prod_fun_one, Nat.cast_one, one_mul,
    hp.coeff_single_eq_eval]

end MvPolynomial

namespace EpsilonEridani

open MvPolynomial

variable {σ R : Type*} [Fintype σ] [CommSemiring R]

/-- The Laplacian of `r^(2k)` in `n` variables is
`2 k (n + 2 (k - 1)) r^(2(k - 1))`. This specializes TauCeti's
`MvPolynomial.laplacian_normSq_pow_mul` to the constant harmonic polynomial `1`. -/
@[simp] theorem laplacian_normSq_pow (k : ℕ) :
    laplacian (normSq σ R ^ k) =
      (2 * k * (Fintype.card σ + 2 * (k - 1))) • normSq σ R ^ (k - 1) := by
  cases k with
  | zero => simpa using laplacian_C (σ := σ) (1 : R)
  | succ k =>
    simpa using laplacian_normSq_pow_mul (isHomogeneous_one (σ := σ) (R := R))
      (by simpa using laplacian_C (1 : R)) k

/-- If `a ^ 2 = -1`, every power of the linear form `X i + C a * X j` in distinct variables is
harmonic and homogeneous of the corresponding degree. -/
theorem X_add_C_mul_X_pow_mem_harmonicSubmodule_of_ne {σ R : Type*} [Fintype σ] [CommRing R]
    {a : R} (ha : a ^ 2 = -1) {i j : σ} (hij : i ≠ j) (n : ℕ) :
    (X i + C a * X j) ^ n ∈ harmonicSubmodule σ R n := by
  let e : Fin 2 → σ := ![i, j]
  have he : Function.Injective e := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [e, Ne.symm hij]
  obtain ⟨hdeg, hΔ⟩ := mem_harmonicSubmodule_iff.mp
    (X_add_C_mul_X_pow_mem_harmonicSubmodule ha n)
  have hrename : (X i + C a * X j) ^ n = rename e ((X 0 + C a * X 1) ^ n) := by
    simp [e]
  rw [hrename, mem_harmonicSubmodule_iff]
  exact ⟨hdeg.rename_isHomogeneous, by rw [laplacian_rename he, hΔ, map_zero]⟩

end EpsilonEridani
