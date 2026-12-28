/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.DIS.SIDIS.Functional
public import EpsilonEridani.QFT.Factorization.Theorems.Framework.PowerSuppressed
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular

/-!
# Double collinear factorisation to all perturbative orders

In collinear factorisation of semi-inclusive deep-inelastic scattering, the coefficient of each
order in the renormalised coupling is a double convolution
```
∑_{k + l + m = n} ∑_{i, j} (f_{l, i} ⊗ C_{k, i j} ⊗ D_{m, j}) (x, z)
```
of the density `f` of the struck parton `i`, the fragmentation function `D` of the fragmenting
parton `j` into the observed hadron, and a coefficient functional `C` of the two momentum
fractions. `doubleOrderConvolution` is this sum, and `DoubleFactorizesToAllOrders` states that it
gives an independently specified perturbative observable, at each order and at fixed momentum
fractions in `(0,1)`, up to a remainder suppressed by a power of a hadronic scale over the hard
scale. It is the counterpart for two collinear directions of `orderConvolution` and
`FactorizesToAllOrders`. As there, the densities, the fragmentation functions and the coefficient
functionals are inputs of the statement, their dependence on `Q` is through any prescribed choice
of factorisation and renormalisation scales, and no convergence of the perturbative series is
asserted.

## Main definitions

* `doubleOrderConvolution C f D n x z Q`: the order-`n` coefficient of the factorised expression.
* `DoubleFactorizesToAllOrders F C f D Λ p`: double collinear factorisation of the observable `F`.

## Main results

* `doubleOrderConvolution_deltaAtOne`: with only the Born term `δ_{ij} w_i δ(1 - y) δ(1 - w)`, the
  order-`n` coefficient is `∑_{l + m = n} ∑ᵢ w_i f_{l, i} (x) D_{m, i} (z)`.
* `doubleOrderConvolution_transpose`, `doubleFactorizesToAllOrders_transpose_iff`: the roles of
  the density and the fragmentation function can be exchanged if the coefficient functionals are
  transposed.
* `doubleOrderConvolution_toFunctional_eq_sum_doubleConvStructureFunction`: for the coefficient
  functions of `DIS.SIDIS.CoefficientFunction`, the order-`n` coefficient is the Cauchy sum of
  `DIS.SIDIS.doubleConvStructureFunction`.
* `doubleOrderConvolution_zero_order_eq_sidisStructureFunction`: the order-zero coefficient is
  `Scattering.DIS.SIDIS.sidisStructureFunction` when the coefficient function is a collinear hard
  kernel in the parton variable and `δ(1 - w)` in the fragmentation variable.
* `DoubleFactorizesToAllOrders.det_eq_zero`: with the Born term at order zero, the large-`Q` limit
  of the order-zero observable, as a function of `x` and `z`, has rank at most the number of
  flavours, whatever the densities and fragmentation functions.
* `not_exists_doubleFactorizesToAllOrders_add`: consequently the observable `x + z` does not
  factorise with the Born term of a single flavour for any choice of density and fragmentation
  function. For a single convolution the corresponding existential statement always holds
  (`exists_density_factorizesToAllOrders`).

## References

* G. Altarelli, R. K. Ellis, G. Martinelli and S.-Y. Pi, *Processes involving fragmentation
  functions beyond the leading order in QCD*, Nucl. Phys. B 160 (1979) 301.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 12.
-/

public section

noncomputable section

open Finset.HasAntidiagonal Filter Topology Set

namespace EpsilonEridani.QFT.Factorization

open BivariateCoefficientFunctional

variable {Flavor : Type*} [Fintype Flavor]

/-! ## The order-by-order double convolution -/

/-- The order-`n` coefficient of the double collinear factorised expression. `C k i j Q` is the
order-`k` coefficient functional for an incoming parton `i` and a fragmenting parton `j`,
`f l i x Q` the order-`l` density of flavour `i` and `D m j z Q` the order-`m` fragmentation
function of flavour `j` into the observed hadron, each evaluated at the chosen scales. -/
def doubleOrderConvolution (C : ℕ → Flavor → Flavor → ℝ → BivariateCoefficientFunctional)
    (f D : ℕ → Flavor → ℝ → ℝ → ℝ) (n : ℕ) (x z Q : ℝ) : ℝ :=
  ∑ kr ∈ antidiagonal n, ∑ lm ∈ antidiagonal kr.2, ∑ i, ∑ j,
    doubleConvolve (C kr.1 i j Q) (fun y => f lm.1 i y Q) (fun w => D lm.2 j w Q) x z

/-- The Cauchy sum defining `doubleOrderConvolution`. -/
theorem doubleOrderConvolution_def
    (C : ℕ → Flavor → Flavor → ℝ → BivariateCoefficientFunctional)
    (f D : ℕ → Flavor → ℝ → ℝ → ℝ) (n : ℕ) (x z Q : ℝ) :
    doubleOrderConvolution C f D n x z Q =
      ∑ kr ∈ antidiagonal n, ∑ lm ∈ antidiagonal kr.2, ∑ i, ∑ j,
        doubleConvolve (C kr.1 i j Q) (fun y => f lm.1 i y Q) (fun w => D lm.2 j w Q) x z :=
  (rfl)

section Linear

variable (C C' : ℕ → Flavor → Flavor → ℝ → BivariateCoefficientFunctional)
  (f D : ℕ → Flavor → ℝ → ℝ → ℝ) (n : ℕ) (x z Q : ℝ)

/-- At order zero only the order-zero coefficient functionals, densities and fragmentation
functions enter. -/
@[simp]
theorem doubleOrderConvolution_zero_order :
    doubleOrderConvolution C f D 0 x z Q =
      ∑ i, ∑ j, doubleConvolve (C 0 i j Q) (fun y => f 0 i y Q) (fun w => D 0 j w Q) x z := by
  simp [doubleOrderConvolution_def]

/-- A vanishing coefficient series has vanishing double convolutions at every order. -/
@[simp]
theorem doubleOrderConvolution_zero_left : doubleOrderConvolution 0 f D n x z Q = 0 := by
  simp [doubleOrderConvolution_def]

/-- The order-`n` double convolution is additive in the coefficient series. -/
@[simp]
theorem doubleOrderConvolution_add_left :
    doubleOrderConvolution (C + C') f D n x z Q =
      doubleOrderConvolution C f D n x z Q + doubleOrderConvolution C' f D n x z Q := by
  simp [doubleOrderConvolution_def, Finset.sum_add_distrib]

/-- Scaling the coefficient series scales the double convolution at every order. -/
@[simp]
theorem doubleOrderConvolution_smul_left (a : ℝ) :
    doubleOrderConvolution (a • C) f D n x z Q = a * doubleOrderConvolution C f D n x z Q := by
  simp [doubleOrderConvolution_def, Finset.mul_sum]

/-- Negating the coefficient series negates the double convolution at every order. -/
@[simp]
theorem doubleOrderConvolution_neg_left :
    doubleOrderConvolution (-C) f D n x z Q = -doubleOrderConvolution C f D n x z Q := by
  simp [doubleOrderConvolution_def]

/-- The order-`n` double convolution is subtractive in the coefficient series. -/
@[simp]
theorem doubleOrderConvolution_sub_left :
    doubleOrderConvolution (C - C') f D n x z Q =
      doubleOrderConvolution C f D n x z Q - doubleOrderConvolution C' f D n x z Q := by
  simp [doubleOrderConvolution_def, Finset.sum_sub_distrib]

/-- **Exchanging the two collinear directions.** The order-`n` double convolution with the
fragmentation function in the first variable and the density in the second is the original one if
the coefficient functionals are transposed in flavour and in momentum fraction. -/
theorem doubleOrderConvolution_transpose :
    doubleOrderConvolution (fun k i j Q => transpose (C k j i Q)) D f n z x Q =
      doubleOrderConvolution C f D n x z Q := by
  simp only [doubleOrderConvolution_def, doubleConvolve_transpose]
  refine Finset.sum_congr rfl fun kr _ => ?_
  rw [← Finset.Nat.sum_antidiagonal_swap]
  exact Finset.sum_congr rfl fun lm _ => Finset.sum_comm

end Linear

/-- At positive momentum fractions, the order-`n` double convolution involves the densities and
fragmentation functions of order at most `n` only through their values on `(0, 1]`. -/
theorem doubleOrderConvolution_congr_of_eqOn
    (C : ℕ → Flavor → Flavor → ℝ → BivariateCoefficientFunctional)
    {f f' D D' : ℕ → Flavor → ℝ → ℝ → ℝ} {n : ℕ} {Q : ℝ}
    (hf : ∀ l ≤ n, ∀ i, EqOn (fun y => f l i y Q) (fun y => f' l i y Q) (Ioc 0 1))
    (hD : ∀ m ≤ n, ∀ j, EqOn (fun w => D m j w Q) (fun w => D' m j w Q) (Ioc 0 1))
    {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    doubleOrderConvolution C f D n x z Q = doubleOrderConvolution C f' D' n x z Q := by
  rw [doubleOrderConvolution_def, doubleOrderConvolution_def]
  refine Finset.sum_congr rfl fun kr hkr => Finset.sum_congr rfl fun lm hlm =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hr := antidiagonal.snd_le hkr
  exact doubleConvolve_congr_of_eqOn _ (hf _ ((antidiagonal.fst_le hlm).trans hr) i)
    (hD _ ((antidiagonal.snd_le hlm).trans hr) j) hx hz

/-- **The Born term.** If only the order-zero coefficient functionals
`δ_{ij} w_i δ(1 - y) δ(1 - w)` are present, the order-`n` double convolution is
`∑_{l + m = n} ∑ᵢ w_i f_{l, i} (x) D_{m, i} (z)`. In semi-inclusive deep-inelastic scattering the
weights are the squared charges. -/
theorem doubleOrderConvolution_deltaAtOne [DecidableEq Flavor] (w : Flavor → ℝ)
    (f D : ℕ → Flavor → ℝ → ℝ → ℝ) (n : ℕ) {x z : ℝ} (Q : ℝ) (hx : x ≤ 1) (hz : z ≤ 1) :
    doubleOrderConvolution
        (fun k i j _ => if k = 0 ∧ i = j then prod (.deltaAtOne (w i)) (.deltaAtOne 1) else 0)
        f D n x z Q =
      ∑ lm ∈ antidiagonal n, ∑ i, w i * f lm.1 i x Q * D lm.2 i z Q := by
  rw [doubleOrderConvolution_def, Finset.sum_eq_single_of_mem (0, n) (by simp)]
  · refine Finset.sum_congr rfl fun lm _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by simp [hj.symm]]
    simp [doubleConvolve_prod_deltaAtOne _ _ _ _ hx hz]
  · intro kr hkr hne
    have hk : kr.1 ≠ 0 := fun h => hne (Prod.ext h (by simpa [h] using hkr))
    simp [hk]

/-! ## Comparison with the semi-inclusive structure functions -/

/-- For the coefficient functions of `DIS.SIDIS.CoefficientFunction`, the order-`n` double
convolution on `(0,1]²` is the Cauchy sum of the structure functions
`DIS.SIDIS.doubleConvStructureFunction`. All families are evaluated at the scale `s Q`, for an
arbitrary scale map `s`. -/
theorem doubleOrderConvolution_toFunctional_eq_sum_doubleConvStructureFunction
    {Flavor Hadron : Type} [Fintype Flavor]
    (K : ℕ → Flavor → Flavor → ℝ → DIS.SIDIS.CoefficientFunction)
    (f : ℕ → Particles.Parton.PDF.Pdf Flavor) (D : ℕ → Particles.Fragmentation.Frag Hadron Flavor)
    (h : Hadron) (s : ℝ → ℝ) (n : ℕ) {x z : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (hz : z ∈ Ioc (0 : ℝ) 1)
    (Q : ℝ) :
    doubleOrderConvolution (fun k i j q => (K k i j (s q)).toFunctional)
        (fun l i y q => f l i y (s q)) (fun m j w q => D m h j w (s q)) n x z Q =
      ∑ kr ∈ antidiagonal n, ∑ lm ∈ antidiagonal kr.2,
        DIS.SIDIS.doubleConvStructureFunction (K kr.1) (f lm.1) (D lm.2) h x z (s Q) := by
  simp only [doubleOrderConvolution_def, DIS.SIDIS.doubleConvStructureFunction_def,
    DIS.SIDIS.CoefficientFunction.doubleConvolve_toFunctional _ _ _ hx hz]

open DIS.SIDIS in
/-- **The order-zero coefficient is the semi-inclusive structure function.** Let the order-zero
coefficient function be `δ_{ij} b_i (y) δ(1 - w)`, with `b_i` the coefficient function of a
collinear hard kernel `H`. Then on `(0,1]²` the order-zero double convolution is
`Scattering.DIS.SIDIS.sidisStructureFunction H`, all families being evaluated at the scale
`s Q`. -/
theorem doubleOrderConvolution_zero_order_eq_sidisStructureFunction
    {Flavor Hadron : Type} [Fintype Flavor]
    {K : ℕ → Flavor → Flavor → ℝ → DIS.SIDIS.CoefficientFunction} {H : DIS.HardKernel Flavor}
    {b : Flavor → ℝ → ℝ} {s : ℝ → ℝ} {Q : ℝ}
    (hH : ∀ i, Convolution.IsCollinearKernel (fun x' y => H i x' y (s Q)) (b i))
    (hK : ∀ i j, i ≠ j → K 0 i j (s Q) = 0)
    (hKb : ∀ i, K 0 i i (s Q) = DIS.SIDIS.CoefficientFunction.ofRegularDelta (b i))
    (f : ℕ → Particles.Parton.PDF.Pdf Flavor) (D : ℕ → Particles.Fragmentation.Frag Hadron Flavor)
    (h : Hadron) {x z : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (hz : z ∈ Ioc (0 : ℝ) 1) :
    doubleOrderConvolution (fun k i j q => (K k i j (s q)).toFunctional)
        (fun l i y q => f l i y (s q)) (fun m j w q => D m h j w (s q)) 0 x z Q =
      Scattering.DIS.SIDIS.sidisStructureFunction H (f 0) (D 0) h x z (s Q) := by
  rw [doubleOrderConvolution_toFunctional_eq_sum_doubleConvStructureFunction K f D h s 0 hx hz Q]
  simpa using
    doubleConvStructureFunction_eq_sidisStructureFunction_of_diagonal_ofRegularDelta_of_mem
      H b hH (K 0) hK hKb (f 0) (D 0) h hx hz

/-! ## The factorisation statement -/

/-- Double collinear factorisation for every perturbative order and all fixed momentum fractions
in `(0,1)`. Here `F n x z Q` is the order-`n` coefficient in the renormalised coupling of the
perturbative observable at momentum fractions `x` and `z` and hard scale `Q`. The remainder is
suppressed at the hadronic scale `Λ` with power `p`, pointwise in the order and the momentum
fractions. The coefficient functionals, densities and fragmentation functions are specified
inputs. -/
def DoubleFactorizesToAllOrders (F : ℕ → ℝ → ℝ → ℝ → ℝ)
    (C : ℕ → Flavor → Flavor → ℝ → BivariateCoefficientFunctional)
    (f D : ℕ → Flavor → ℝ → ℝ → ℝ) (Λ p : ℝ) : Prop :=
  ∀ n : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Ioo (0 : ℝ) 1,
    PowerSuppressed (fun Q => F n x z Q - doubleOrderConvolution C f D n x z Q) Λ p

variable {F G : ℕ → ℝ → ℝ → ℝ → ℝ}
  {C C' : ℕ → Flavor → Flavor → ℝ → BivariateCoefficientFunctional}
  {f D : ℕ → Flavor → ℝ → ℝ → ℝ} {Λ Λ' p q : ℝ}

/-- Characterisation by the power-suppressed difference at each order and all momentum
fractions in `(0,1)`. -/
theorem doubleFactorizesToAllOrders_iff :
    DoubleFactorizesToAllOrders F C f D Λ p ↔
      ∀ n : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Ioo (0 : ℝ) 1,
        PowerSuppressed (fun Q => F n x z Q - doubleOrderConvolution C f D n x z Q) Λ p :=
  Iff.rfl

/-- Exchanging the density and the fragmentation function, the two momentum fractions of the
observable, and the two variables and flavours of the coefficient functionals preserves the
factorisation statement. -/
theorem doubleFactorizesToAllOrders_transpose_iff :
    DoubleFactorizesToAllOrders (fun n z x Q => F n x z Q)
        (fun k i j Q => transpose (C k j i Q)) D f Λ p ↔
      DoubleFactorizesToAllOrders F C f D Λ p := by
  simp only [doubleFactorizesToAllOrders_iff, doubleOrderConvolution_transpose]
  exact forall_congr' fun n => ⟨fun h x hx z hz => h z hz x hx, fun h z hz x hx => h x hx z hz⟩

/-- For a positive hadronic scale, the factorisation statement does not depend on its value. -/
theorem doubleFactorizesToAllOrders_scale_iff (hΛ : 0 < Λ) (hΛ' : 0 < Λ') :
    DoubleFactorizesToAllOrders F C f D Λ p ↔ DoubleFactorizesToAllOrders F C f D Λ' p := by
  simp only [doubleFactorizesToAllOrders_iff, powerSuppressed_scale_iff hΛ hΛ']

namespace DoubleFactorizesToAllOrders

/-- Exact agreement with the order-by-order formula implies factorisation with any remainder
power. -/
theorem of_eq (h : ∀ n : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Ioo (0 : ℝ) 1, ∀ Q,
      F n x z Q = doubleOrderConvolution C f D n x z Q) :
    DoubleFactorizesToAllOrders F C f D Λ p := by
  refine doubleFactorizesToAllOrders_iff.mpr fun n x hx z hz => ?_
  simpa only [h n x hx z hz, sub_self, Pi.zero_def] using
    (powerSuppressed_zero (E := ℝ) (Λ := Λ) (p := p))

/-- For a positive hadronic scale, factorisation at a given accuracy implies factorisation at
every lower power. -/
theorem mono_power (h : DoubleFactorizesToAllOrders F C f D Λ p) (hΛ : 0 < Λ) (hq : q ≤ p) :
    DoubleFactorizesToAllOrders F C f D Λ q :=
  doubleFactorizesToAllOrders_iff.mpr fun n x hx z hz =>
    (doubleFactorizesToAllOrders_iff.mp h n x hx z hz).mono_power hΛ hq

/-- The zero observable factorises with the zero coefficient series. -/
@[simp]
theorem zero : DoubleFactorizesToAllOrders 0 0 f D Λ p :=
  of_eq fun _ _ _ _ _ _ => by simp

/-- Adding two observables factorised with the same densities and fragmentation functions adds
their coefficient series. -/
theorem add (hF : DoubleFactorizesToAllOrders F C f D Λ p)
    (hG : DoubleFactorizesToAllOrders G C' f D Λ p) :
    DoubleFactorizesToAllOrders (F + G) (C + C') f D Λ p := by
  refine doubleFactorizesToAllOrders_iff.mpr fun n x hx z hz => ?_
  simpa only [Pi.add_apply, doubleOrderConvolution_add_left, add_sub_add_comm] using
    (doubleFactorizesToAllOrders_iff.mp hF n x hx z hz).fun_add
      (doubleFactorizesToAllOrders_iff.mp hG n x hx z hz)

/-- Scaling a factorised observable scales its coefficient series. -/
theorem smul (h : DoubleFactorizesToAllOrders F C f D Λ p) (a : ℝ) :
    DoubleFactorizesToAllOrders (a • F) (a • C) f D Λ p := by
  refine doubleFactorizesToAllOrders_iff.mpr fun n x hx z hz => ?_
  simpa only [Pi.smul_apply, doubleOrderConvolution_smul_left, smul_eq_mul, mul_sub] using
    (doubleFactorizesToAllOrders_iff.mp h n x hx z hz).fun_const_smul a

/-- Negating a factorised observable negates its coefficient series. -/
theorem neg (h : DoubleFactorizesToAllOrders F C f D Λ p) :
    DoubleFactorizesToAllOrders (-F) (-C) f D Λ p := by
  simpa only [neg_one_smul] using h.smul (-1)

/-- Subtracting two observables factorised with the same densities and fragmentation functions
subtracts their coefficient series. -/
theorem sub (hF : DoubleFactorizesToAllOrders F C f D Λ p)
    (hG : DoubleFactorizesToAllOrders G C' f D Λ p) :
    DoubleFactorizesToAllOrders (F - G) (C - C') f D Λ p := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

/-- Adding to the observable a correction suppressed by the same power preserves the
factorisation statement. -/
theorem of_sub (h : DoubleFactorizesToAllOrders F C f D Λ p)
    (hGF : ∀ n : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ z ∈ Ioo (0 : ℝ) 1,
      PowerSuppressed (fun Q => G n x z Q - F n x z Q) Λ p) :
    DoubleFactorizesToAllOrders G C f D Λ p := by
  refine doubleFactorizesToAllOrders_iff.mpr fun n x hx z hz => ?_
  simpa only [sub_add_sub_cancel] using
    (hGF n x hx z hz).fun_add (doubleFactorizesToAllOrders_iff.mp h n x hx z hz)

/-- At positive hadronic scale and remainder power, the difference at every fixed order and
momentum fractions in `(0,1)` tends to zero as the hard scale grows. -/
theorem tendsto_sub_zero (h : DoubleFactorizesToAllOrders F C f D Λ p) (hΛ : 0 < Λ) (hp : 0 < p)
    (n : ℕ) {x z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun Q => F n x z Q - doubleOrderConvolution C f D n x z Q) atTop (𝓝 0) :=
  (doubleFactorizesToAllOrders_iff.mp h n x hx z hz).tendsto_zero hΛ hp

/-! ## What the Born term can describe -/

/-- **The order-zero observable has rank at most the number of flavours.** Suppose the order-zero
coefficient functionals are `δ_{ij} w_i δ(1 - y) δ(1 - w)`, and the order-zero observable has the
large-`Q` limits `M a b` at the momentum fractions `(x a, z b)`. If there are more momentum
fractions than flavours then `det M = 0`, whatever the densities and fragmentation functions. -/
theorem det_eq_zero [DecidableEq Flavor] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : DoubleFactorizesToAllOrders F C f D Λ p) (hΛ : 0 < Λ) (hp : 0 < p) {w : Flavor → ℝ}
    (hC : ∀ i j Q, C 0 i j Q = if i = j then prod (.deltaAtOne (w i)) (.deltaAtOne 1) else 0)
    (hι : Fintype.card Flavor < Fintype.card ι) {x z : ι → ℝ} (hx : ∀ a, x a ∈ Ioo (0 : ℝ) 1)
    (hz : ∀ b, z b ∈ Ioo (0 : ℝ) 1) {M : Matrix ι ι ℝ}
    (hM : ∀ a b, Tendsto (fun Q => F 0 (x a) (z b) Q) atTop (𝓝 (M a b))) : M.det = 0 := by
  -- The order-zero double convolution is a matrix product through the flavours.
  let X (Q : ℝ) : Matrix ι Flavor ℝ := .of fun a i => w i * f 0 i (x a) Q
  let Z (Q : ℝ) : Matrix Flavor ι ℝ := .of fun i b => D 0 i (z b) Q
  have hS (Q : ℝ) (a b : ι) :
      doubleOrderConvolution C f D 0 (x a) (z b) Q = (X Q * Z Q) a b := by
    rw [doubleOrderConvolution_zero_order, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => by simp [hC, hj.symm]]
    simp [hC, X, Z, doubleConvolve_prod_deltaAtOne _ _ _ _ (hx a).2.le (hz b).2.le]
  -- It has the same limit as the observable, and its determinant vanishes for every `Q`.
  have hlim : Tendsto (fun Q => X Q * Z Q) atTop (𝓝 M) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    simpa [hS] using (hM a b).sub (h.tendsto_sub_zero hΛ hp 0 (hx a) (hz b))
  have hdet := (continuous_id.matrix_det.tendsto M).comp hlim
  simp only [Function.comp_def, id_eq, Matrix.det_mul_eq_zero_of_card_lt _ _ hι] at hdet
  exact (tendsto_nhds_unique tendsto_const_nhds hdet).symm

end DoubleFactorizesToAllOrders

/-- **An observable the Born term of one flavour cannot describe.** For no density and
fragmentation function does the observable `x + z` factorise with the coefficient functional
`δ(1 - y) δ(1 - w)` of a single flavour. The densities may depend arbitrarily on the order, the
momentum fraction and the hard scale. Contrast `exists_density_factorizesToAllOrders`: with a
single momentum fraction every observable factorises for some density. -/
theorem not_exists_doubleFactorizesToAllOrders_add (hΛ : 0 < Λ) (hp : 0 < p) :
    ¬ ∃ f D : ℕ → Unit → ℝ → ℝ → ℝ,
      DoubleFactorizesToAllOrders (fun _ x z _ => x + z)
        (fun k _ _ _ => if k = 0 then prod (.deltaAtOne 1) (.deltaAtOne 1) else 0) f D Λ p := by
  rintro ⟨f, D, h⟩
  have hmem : ∀ a : Fin 2, (![1 / 4, 1 / 2] : Fin 2 → ℝ) a ∈ Ioo (0 : ℝ) 1 := by
    simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo]
    norm_num
  have hdet := h.det_eq_zero hΛ hp (w := 1) (by simp) (by simp) hmem hmem
    (M := .of fun a b => ![1 / 4, 1 / 2] a + ![1 / 4, 1 / 2] b) fun _ _ => tendsto_const_nhds
  norm_num [Matrix.det_fin_two] at hdet

end EpsilonEridani.QFT.Factorization
