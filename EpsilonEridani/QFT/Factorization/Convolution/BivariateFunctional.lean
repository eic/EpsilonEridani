/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Double
public import EpsilonEridani.QFT.Factorization.Convolution.Functional

/-!
# Coefficient functions of two momentum fractions as functionals

When a hard scattering connects two collinear directions, as in semi-inclusive deep-inelastic
scattering, its coefficient function depends on two momentum fractions: `y`, conjugate to the
parton density of the target, and `w`, conjugate to the fragmentation function of the observed
hadron. The Born term is `e² δ(1 - y) δ(1 - w)`, and higher orders contain products of delta
functions, plus distributions and functions in the two variables. `BivariateCoefficientFunctional`
is the type of functionals on test functions `φ (y, w)`, which holds all of these. It is the
two-variable counterpart of `CoefficientFunctional`.

## Main definitions

* `BivariateCoefficientFunctional`: functionals `(ℝ → ℝ → ℝ) → ℝ`.
* `BivariateCoefficientFunctional.prod A B`: the product `A (y) B (w)` of two coefficient
  functionals of one variable. With `A` and `B` among `deltaAtOne c`, `plusFunctional K` and
  `CoefficientFunctional.ofRegular K` it gives the terms `δ(1 - y) δ(1 - w)`,
  `δ(1 - y) [K (w)]₊`, `[K (y)]₊ [L (w)]₊` and their mixtures with functions.
* `BivariateCoefficientFunctional.ofRegular K`: integration against a function `K (y, w)`.
* `BivariateCoefficientFunctional.transpose C`: the functional with the two variables exchanged.
* `BivariateCoefficientFunctional.doubleConvolve C f D x z`: the double convolution
  `(f ⊗ C ⊗ D) (x, z)` with a density in each variable.

## Main results

* `BivariateCoefficientFunctional.prod_apply_mul`: a product functional factorises on product test
  functions, in particular its double moments are products of moments.
* `BivariateCoefficientFunctional.doubleConvolve_prod`: the double convolution of a product
  functional is the product of the two single convolutions.
* `BivariateCoefficientFunctional.doubleConvolve_prod_deltaAtOne`: the Born term multiplies the two
  densities at the same momentum fractions.
  `BivariateCoefficientFunctional.doubleConvolve_prod_deltaAtOne_ofRegular` and
  `BivariateCoefficientFunctional.doubleConvolve_prod_ofRegular_deltaAtOne` are the mixed terms,
  `BivariateCoefficientFunctional.doubleConvolve_prod_ofRegular_ofRegular` the product of two
  functions.
* `BivariateCoefficientFunctional.doubleConvolve_ofRegular_eq_doubleMellinConv`: for a function,
  the double convolution is the double Mellin convolution `Convolution.doubleMellinConv`.
* `BivariateCoefficientFunctional.doubleConvolve_transpose`: exchanging the two densities
  transposes the coefficient functional. No integrability hypothesis enters, unlike in
  `Convolution.doubleMellinConv_swap`; Fubini's theorem is needed only to identify the transpose
  of `ofRegular K` with `ofRegular` of the transposed function
  (`BivariateCoefficientFunctional.transpose_ofRegular_apply`).

## References

* G. Altarelli, R. K. Ellis, G. Martinelli and S.-Y. Pi, *Processes involving fragmentation
  functions beyond the leading order in QCD*, Nucl. Phys. B 160 (1979) 301.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 12.
-/

public section

noncomputable section

open MeasureTheory Set

namespace EpsilonEridani
namespace QFT
namespace Factorization

open EpsilonEridani.QFT.Factorization.Convolution

/-- A coefficient function of two momentum fractions `(y, w)`, as a functional on test functions
`φ : ℝ → ℝ → ℝ`. As for `CoefficientFunctional`, linearity is not part of the type. -/
abbrev BivariateCoefficientFunctional : Type := (ℝ → ℝ → ℝ) → ℝ

namespace BivariateCoefficientFunctional

/-! ## Products, regular kernels and transposition -/

/-- The product `A (y) B (w)` of two coefficient functionals in independent momentum fractions,
sending `φ` to `A (y ↦ B (w ↦ φ (y, w)))`. -/
def prod (A B : CoefficientFunctional) : BivariateCoefficientFunctional :=
  fun φ => A fun y => B (φ y)

/-- Defining equation of `prod`. -/
@[simp]
theorem prod_apply (A B : CoefficientFunctional) (φ : ℝ → ℝ → ℝ) :
    prod A B φ = A fun y => B (φ y) :=
  (rfl)

/-- The product is additive in its left factor, for arbitrary functionals. -/
@[simp]
theorem add_prod (A A' B : CoefficientFunctional) : prod (A + A') B = prod A B + prod A' B :=
  (rfl)

/-- The product is homogeneous in its left factor, for arbitrary functionals. -/
@[simp]
theorem smul_prod (a : ℝ) (A B : CoefficientFunctional) : prod (a • A) B = a • prod A B :=
  (rfl)

/-- The product with the zero functional on the left vanishes. -/
@[simp]
theorem zero_prod (B : CoefficientFunctional) : prod 0 B = 0 :=
  (rfl)

/-- The product commutes with negation of its left factor. -/
@[simp]
theorem neg_prod (A B : CoefficientFunctional) : prod (-A) B = -prod A B :=
  (rfl)

/-- The product is subtractive in its left factor, for arbitrary functionals. -/
@[simp]
theorem sub_prod (A A' B : CoefficientFunctional) : prod (A - A') B = prod A B - prod A' B :=
  (rfl)

/-- The product with the zero functional on the right vanishes, if the left factor vanishes on the
zero test function. -/
theorem prod_zero {A : CoefficientFunctional} (hA : A 0 = 0) : prod A 0 = 0 := by
  funext φ
  simpa only [prod_apply, Pi.zero_apply, Pi.zero_def] using hA

/-- The product is homogeneous in its right factor, if the left factor is homogeneous. -/
theorem prod_smul {A : CoefficientFunctional} {c : ℝ} (hA : ∀ φ, A (c • φ) = c * A φ)
    (B : CoefficientFunctional) : prod A (c • B) = c • prod A B := by
  funext φ
  simpa only [prod_apply, Pi.smul_apply, Pi.smul_def, smul_eq_mul] using hA fun y => B (φ y)

/-- The functional given by integration against a function `K (y, w)` on the unit square. -/
def ofRegular (K : ℝ → ℝ → ℝ) : BivariateCoefficientFunctional :=
  fun φ => ∫ y in Icc (0 : ℝ) 1, ∫ w in Icc (0 : ℝ) 1, K y w * φ y w

/-- Defining equation of `ofRegular`. -/
@[simp]
theorem ofRegular_apply (K φ : ℝ → ℝ → ℝ) :
    ofRegular K φ = ∫ y in Icc (0 : ℝ) 1, ∫ w in Icc (0 : ℝ) 1, K y w * φ y w :=
  (rfl)

/-- The functional of a function is homogeneous on arbitrary test functions. -/
theorem ofRegular_apply_smul (K : ℝ → ℝ → ℝ) (c : ℝ) (φ : ℝ → ℝ → ℝ) :
    ofRegular K (c • φ) = c * ofRegular K φ := by
  simp only [ofRegular_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm (K _ _) c,
    integral_const_mul]

/-- The zero function gives the zero functional. -/
@[simp]
theorem ofRegular_zero : ofRegular 0 = 0 := by
  ext φ
  simp

/-- `ofRegular` is homogeneous in the function, with no integrability hypothesis. -/
@[simp]
theorem ofRegular_smul (c : ℝ) (K : ℝ → ℝ → ℝ) : ofRegular (c • K) = c • ofRegular K := by
  ext φ
  simp only [ofRegular_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- `ofRegular` is additive in the function, on a test function `φ` against which both functions
are integrable on the unit square. -/
theorem ofRegular_add_apply {K L φ : ℝ → ℝ → ℝ}
    (hK : IntegrableOn (fun a : ℝ × ℝ => K a.1 a.2 * φ a.1 a.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hL : IntegrableOn (fun a : ℝ × ℝ => L a.1 a.2 * φ a.1 a.2) (Icc 0 1 ×ˢ Icc 0 1)) :
    ofRegular (K + L) φ = ofRegular K φ + ofRegular L φ := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hK hL
  simpa only [ofRegular_apply, Pi.add_apply, add_mul] using integral_integral_add hK hL

/-- The functional of a function `K` is additive on test functions `φ`, `ψ` against which `K` is
integrable on the unit square. -/
theorem ofRegular_apply_add {K φ ψ : ℝ → ℝ → ℝ}
    (hφ : IntegrableOn (fun a : ℝ × ℝ => K a.1 a.2 * φ a.1 a.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hψ : IntegrableOn (fun a : ℝ × ℝ => K a.1 a.2 * ψ a.1 a.2) (Icc 0 1 ×ˢ Icc 0 1)) :
    ofRegular K (φ + ψ) = ofRegular K φ + ofRegular K ψ := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hφ hψ
  simpa only [ofRegular_apply, Pi.add_apply, mul_add] using integral_integral_add hφ hψ

/-- The product of the functionals of `K` and `L` is the functional of `K (y) L (w)`, with no
integrability hypothesis. Not `@[simp]`: `doubleConvolve_prod_ofRegular_ofRegular` evaluates the
double convolution of the product form. -/
theorem prod_ofRegular_ofRegular (K L : ℝ → ℝ) :
    prod (.ofRegular K) (.ofRegular L) = ofRegular fun y w => K y * L w := by
  funext φ
  simp only [prod_apply, CoefficientFunctional.ofRegular_apply, ofRegular_apply, mul_assoc,
    integral_const_mul]

/-- The coefficient functional with its two momentum fractions exchanged. -/
def transpose (C : BivariateCoefficientFunctional) : BivariateCoefficientFunctional :=
  fun φ => C (Function.swap φ)

/-- Defining equation of `transpose`. -/
@[simp]
theorem transpose_apply (C : BivariateCoefficientFunctional) (φ : ℝ → ℝ → ℝ) :
    transpose C φ = C (Function.swap φ) :=
  (rfl)

/-- Transposition is an involution. -/
@[simp]
theorem transpose_transpose (C : BivariateCoefficientFunctional) : transpose (transpose C) = C :=
  (rfl)

/-- Transposition is additive. -/
@[simp]
theorem transpose_add (C C' : BivariateCoefficientFunctional) :
    transpose (C + C') = transpose C + transpose C' :=
  (rfl)

/-- Transposition commutes with scaling. -/
@[simp]
theorem transpose_smul (a : ℝ) (C : BivariateCoefficientFunctional) :
    transpose (a • C) = a • transpose C :=
  (rfl)

/-- Transposing the zero functional gives the zero functional. -/
@[simp]
theorem transpose_zero : transpose 0 = 0 :=
  (rfl)

/-- Transposition commutes with negation. -/
@[simp]
theorem transpose_neg (C : BivariateCoefficientFunctional) : transpose (-C) = -transpose C :=
  (rfl)

/-- Transposition is subtractive. -/
@[simp]
theorem transpose_sub (C C' : BivariateCoefficientFunctional) :
    transpose (C - C') = transpose C - transpose C' :=
  (rfl)

/-- **Factorisation on product test functions.** For homogeneous `A` and `B`, the product
functional sends `φ (y) ψ (w)` to `A φ * B ψ`. With `φ y = y ^ m` and `ψ w = w ^ n` this says that
the double moments of `A (y) B (w)` are products of moments. -/
theorem prod_apply_mul {A B : CoefficientFunctional} (hA : ∀ (c : ℝ) φ, A (c • φ) = c * A φ)
    (hB : ∀ (c : ℝ) φ, B (c • φ) = c * B φ) (φ ψ : ℝ → ℝ) :
    prod A B (fun y w => φ y * ψ w) = A φ * B ψ := by
  have hA' : A (fun y => B ψ * φ y) = B ψ * A φ := by
    simpa only [Pi.smul_def, smul_eq_mul] using hA (B ψ) φ
  have hB' (y : ℝ) : B (fun w => φ y * ψ w) = φ y * B ψ := by
    simpa only [Pi.smul_def, smul_eq_mul] using hB (φ y) ψ
  simp only [prod_apply, hB', mul_comm _ (B ψ), hA']

/-- Transposing `c δ(1 - y) B (w)` gives `B (y) c δ(1 - w)`, for homogeneous `B`. -/
theorem transpose_prod_deltaAtOne_left {B : CoefficientFunctional}
    (hB : ∀ (c : ℝ) φ, B (c • φ) = c * B φ) (c : ℝ) :
    transpose (prod (.deltaAtOne c) B) = prod B (.deltaAtOne c) := by
  funext φ
  simp only [transpose_apply, prod_apply, CoefficientFunctional.deltaAtOne_apply]
  simpa only [Pi.smul_def, smul_eq_mul] using (hB c fun w => φ w 1).symm

/-- Transposing `A (y) c δ(1 - w)` gives `c δ(1 - y) A (w)`, for homogeneous `A`. -/
theorem transpose_prod_deltaAtOne_right {A : CoefficientFunctional}
    (hA : ∀ (c : ℝ) φ, A (c • φ) = c * A φ) (c : ℝ) :
    transpose (prod A (.deltaAtOne c)) = prod (.deltaAtOne c) A := by
  rw [← transpose_prod_deltaAtOne_left hA, transpose_transpose]

/-- On a test function `φ` with `K (w, y) φ (y, w)` integrable on the unit square, the transpose
of integration against `K` is integration against the transposed function. -/
theorem transpose_ofRegular_apply {K φ : ℝ → ℝ → ℝ}
    (h : IntegrableOn (fun p : ℝ × ℝ => K p.2 p.1 * φ p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1)) :
    transpose (ofRegular K) φ = ofRegular (Function.swap K) φ := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  simp only [transpose_apply, ofRegular_apply, Function.swap]
  exact (integral_integral_swap h).symm

/-! ## The double convolution -/

/-- The double convolution `(f ⊗ C ⊗ D) (x, z)` of a coefficient functional `C (y, w)` with a
density `f` in the first variable and a density `D` in the second: `C` applied to
`(y, w) ↦ f (x / y) / y * (D (z / w) / w)` on `y ≥ x`, `w ≥ z`, extended by zero. -/
def doubleConvolve (C : BivariateCoefficientFunctional) (f D : ℝ → ℝ) (x z : ℝ) : ℝ :=
  C fun y w => mellinTestFunction f x y * mellinTestFunction D z w

/-- Defining equation of `doubleConvolve`. -/
theorem doubleConvolve_def (C : BivariateCoefficientFunctional) (f D : ℝ → ℝ) (x z : ℝ) :
    doubleConvolve C f D x z =
      C fun y w => mellinTestFunction f x y * mellinTestFunction D z w :=
  (rfl)

/-- The double convolution is additive in the coefficient functional. -/
@[simp]
theorem doubleConvolve_add (C C' : BivariateCoefficientFunctional) (f D : ℝ → ℝ) (x z : ℝ) :
    doubleConvolve (C + C') f D x z = doubleConvolve C f D x z + doubleConvolve C' f D x z :=
  (rfl)

/-- The double convolution is homogeneous in the coefficient functional. -/
@[simp]
theorem doubleConvolve_smul (a : ℝ) (C : BivariateCoefficientFunctional) (f D : ℝ → ℝ)
    (x z : ℝ) : doubleConvolve (a • C) f D x z = a * doubleConvolve C f D x z :=
  (rfl)

/-- The double convolution with the zero functional vanishes. -/
@[simp]
theorem doubleConvolve_zero (f D : ℝ → ℝ) (x z : ℝ) : doubleConvolve 0 f D x z = 0 :=
  (rfl)

/-- The double convolution commutes with negation of the coefficient functional. -/
@[simp]
theorem doubleConvolve_neg (C : BivariateCoefficientFunctional) (f D : ℝ → ℝ) (x z : ℝ) :
    doubleConvolve (-C) f D x z = -doubleConvolve C f D x z :=
  (rfl)

/-- The double convolution is subtractive in the coefficient functional. -/
@[simp]
theorem doubleConvolve_sub (C C' : BivariateCoefficientFunctional) (f D : ℝ → ℝ) (x z : ℝ) :
    doubleConvolve (C - C') f D x z = doubleConvolve C f D x z - doubleConvolve C' f D x z :=
  (rfl)

/-- The double convolution is additive in the coefficient functional, for finite sums. -/
@[simp]
theorem doubleConvolve_sum {ι : Type*} (s : Finset ι) (C : ι → BivariateCoefficientFunctional)
    (f D : ℝ → ℝ) (x z : ℝ) :
    doubleConvolve (∑ t ∈ s, C t) f D x z = ∑ t ∈ s, doubleConvolve (C t) f D x z := by
  simp only [doubleConvolve_def, Finset.sum_apply]

/-- The double convolution is homogeneous in the first density when the functional is
homogeneous. -/
theorem doubleConvolve_const_mul_left {C : BivariateCoefficientFunctional} {c : ℝ}
    (hC : ∀ φ, C (c • φ) = c * C φ) (f D : ℝ → ℝ) (x z : ℝ) :
    doubleConvolve C (fun y => c * f y) D x z = c * doubleConvolve C f D x z := by
  simp only [doubleConvolve_def, mellinTestFunction_const_mul, ← hC, Pi.smul_def, smul_eq_mul,
    mul_assoc]

/-- The double convolution is homogeneous in the second density when the functional is
homogeneous. -/
theorem doubleConvolve_const_mul_right {C : BivariateCoefficientFunctional} {c : ℝ}
    (hC : ∀ φ, C (c • φ) = c * C φ) (f D : ℝ → ℝ) (x z : ℝ) :
    doubleConvolve C f (fun w => c * D w) x z = c * doubleConvolve C f D x z := by
  simp only [doubleConvolve_def, mellinTestFunction_const_mul, ← hC, Pi.smul_def, smul_eq_mul,
    mul_left_comm c]

/-- At positive momentum fractions the double convolution involves the two densities only through
their values on `(0, 1]`. -/
theorem doubleConvolve_congr_of_eqOn (C : BivariateCoefficientFunctional) {f f' D D' : ℝ → ℝ}
    (hf : EqOn f f' (Ioc 0 1)) (hD : EqOn D D' (Ioc 0 1)) {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    doubleConvolve C f D x z = doubleConvolve C f' D' x z := by
  rw [doubleConvolve_def, doubleConvolve_def, mellinTestFunction_congr_of_eqOn hf hx,
    mellinTestFunction_congr_of_eqOn hD hz]

/-- **Exchanging the densities transposes the coefficient functional.** -/
@[simp]
theorem doubleConvolve_transpose (C : BivariateCoefficientFunctional) (f D : ℝ → ℝ) (x z : ℝ) :
    doubleConvolve (transpose C) D f z x = doubleConvolve C f D x z := by
  simp only [doubleConvolve_def, transpose_apply, mul_comm]

/-- **The double convolution of a product functional** `A (y) B (w)`, with `A` and `B`
homogeneous, is the product of the two single convolutions. -/
theorem doubleConvolve_prod {A B : CoefficientFunctional}
    (hA : ∀ (c : ℝ) φ, A (c • φ) = c * A φ) (hB : ∀ (c : ℝ) φ, B (c • φ) = c * B φ)
    (f D : ℝ → ℝ) (x z : ℝ) :
    doubleConvolve (prod A B) f D x z = A.convolve f x * B.convolve D z := by
  rw [doubleConvolve_def, prod_apply_mul hA hB, CoefficientFunctional.convolve_def,
    CoefficientFunctional.convolve_def]

/-- **The Born term.** The coefficient functional `c δ(1 - y) d δ(1 - w)` multiplies the two
densities at the same momentum fractions. -/
@[simp]
theorem doubleConvolve_prod_deltaAtOne (c d : ℝ) (f D : ℝ → ℝ) {x z : ℝ} (hx : x ≤ 1)
    (hz : z ≤ 1) :
    doubleConvolve (prod (.deltaAtOne c) (.deltaAtOne d)) f D x z = c * f x * (d * D z) := by
  rw [doubleConvolve_prod (CoefficientFunctional.deltaAtOne_apply_smul c)
    (CoefficientFunctional.deltaAtOne_apply_smul d),
    CoefficientFunctional.convolve_deltaAtOne _ _ hx,
    CoefficientFunctional.convolve_deltaAtOne _ _ hz]

/-- The coefficient functional `c δ(1 - y) K (w)` multiplies the first density and acts on the
second by the Mellin convolution with `K`. -/
@[simp]
theorem doubleConvolve_prod_deltaAtOne_ofRegular (c : ℝ) (K f D : ℝ → ℝ) {x z : ℝ} (hx : x ≤ 1)
    (hz : 0 < z) :
    doubleConvolve (prod (.deltaAtOne c) (.ofRegular K)) f D x z =
      c * f x * mellinConv K D z := by
  rw [doubleConvolve_prod (CoefficientFunctional.deltaAtOne_apply_smul c)
    (CoefficientFunctional.ofRegular_apply_smul K),
    CoefficientFunctional.convolve_deltaAtOne _ _ hx,
    CoefficientFunctional.convolve_ofRegular_eq_mellinConv _ _ hz]

/-- The coefficient functional `K (y) c δ(1 - w)` acts on the first density by the Mellin
convolution with `K` and multiplies the second. -/
@[simp]
theorem doubleConvolve_prod_ofRegular_deltaAtOne (K : ℝ → ℝ) (c : ℝ) (f D : ℝ → ℝ) {x z : ℝ}
    (hx : 0 < x) (hz : z ≤ 1) :
    doubleConvolve (prod (.ofRegular K) (.deltaAtOne c)) f D x z =
      mellinConv K f x * (c * D z) := by
  rw [doubleConvolve_prod (CoefficientFunctional.ofRegular_apply_smul K)
    (CoefficientFunctional.deltaAtOne_apply_smul c),
    CoefficientFunctional.convolve_deltaAtOne _ _ hz,
    CoefficientFunctional.convolve_ofRegular_eq_mellinConv _ _ hx]

/-- The coefficient functional `K (y) L (w)` acts on each density by a Mellin convolution. -/
@[simp]
theorem doubleConvolve_prod_ofRegular_ofRegular (K L f D : ℝ → ℝ) {x z : ℝ} (hx : 0 < x)
    (hz : 0 < z) :
    doubleConvolve (prod (.ofRegular K) (.ofRegular L)) f D x z =
      mellinConv K f x * mellinConv L D z := by
  rw [doubleConvolve_prod (CoefficientFunctional.ofRegular_apply_smul K)
    (CoefficientFunctional.ofRegular_apply_smul L),
    CoefficientFunctional.convolve_ofRegular_eq_mellinConv _ _ hx,
    CoefficientFunctional.convolve_ofRegular_eq_mellinConv _ _ hz]

/-- **The regular case.** At positive momentum fractions, the double convolution with integration
against a function `K` is the double Mellin convolution of `K`. -/
@[simp]
theorem doubleConvolve_ofRegular_eq_doubleMellinConv (K : ℝ → ℝ → ℝ) (f D : ℝ → ℝ) {x z : ℝ}
    (hx : 0 < x) (hz : 0 < z) :
    doubleConvolve (ofRegular K) f D x z = doubleMellinConv K f D x z := by
  simp only [doubleMellinConv_def, ← CoefficientFunctional.convolve_ofRegular_eq_mellinConv _ _ hx,
    ← CoefficientFunctional.convolve_ofRegular_eq_mellinConv _ _ hz,
    CoefficientFunctional.convolve_def, CoefficientFunctional.ofRegular_apply,
    doubleConvolve_def, ofRegular_apply, ← integral_mul_const]
  simp only [mul_assoc, mul_comm (mellinTestFunction D z _)]

end BivariateCoefficientFunctional

end Factorization
end QFT
end EpsilonEridani
