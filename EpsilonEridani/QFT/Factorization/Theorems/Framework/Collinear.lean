/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.Functional
public import EpsilonEridani.QFT.Factorization.DIS.LO
public import EpsilonEridani.QFT.Factorization.Theorems.Framework.PowerSuppressed

/-!
# Collinear factorisation to all perturbative orders

At each order in the renormalised coupling, the collinear formula involves the finite Cauchy
sum of coefficient functionals convolved with parton densities, summed over flavours.
`orderConvolution` gives this sum and `FactorizesToAllOrders` compares it with the corresponding
coefficient of an independently given perturbative observable at fixed momentum fraction
`0 < x < 1`. The remainder is suppressed by a
power of the hard scale, with a logarithmic exponent allowed to vary with the perturbative
order and momentum fraction. No sum over all perturbative orders is needed.

The hard scale argument `Q` is independent of the momentum fraction. Factorisation and
renormalisation scales can be fixed independently in the input families before taking this
large-`Q` limit. More generally the families can be evaluated along a prescribed choice of
scales as functions of `Q`, for instance `μF² = Q²` when comparing with the single-scale LO
formula. Densities here are ordinary functions, as in hadronic collinear factorisation.
Parton-in-parton distributions instead require `CoefficientFunctional.conv`.

The connection with regular collinear hard kernels uses `DIS.loStructureFunction` and
`Convolution.IsCollinearKernel.convolveAt_eq_convolve_ofRegular`. The Born term gives the
parton-model flavour sum directly. With unconstrained densities, the Born term can even
reproduce an arbitrary observable, so the factorisation predicate takes the densities as
explicit arguments.

## References

* J. C. Collins, D. E. Soper and G. Sterman, *Factorization of hard processes in QCD*,
  Adv. Ser. Direct High Energy Phys. 5 (1989) 1, §§1–4.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 8.
-/

public section

noncomputable section

open scoped BigOperators
open Finset.HasAntidiagonal Filter Topology Set Asymptotics

namespace EpsilonEridani.QFT.Factorization

open CoefficientFunctional EpsilonEridani.QFT.Factorization.Convolution

variable {Flavor : Type*} [Fintype Flavor]

/-- The order-`n` coefficient of the collinear factorised expression. `C k i Q` is the
order-`k` coefficient functional and `f l i x Q` is the order-`l` density of flavour `i`
evaluated at the chosen factorisation scale. -/
def orderConvolution (C : ℕ → Flavor → ℝ → CoefficientFunctional)
    (f : ℕ → Flavor → ℝ → ℝ → ℝ) (n : ℕ) (x Q : ℝ) : ℝ :=
  ∑ kl ∈ antidiagonal n, ∑ i, convolve (C kl.1 i Q) (fun z => f kl.2 i z Q) x

/-- The Cauchy sum defining `orderConvolution`. -/
theorem orderConvolution_def (C : ℕ → Flavor → ℝ → CoefficientFunctional)
    (f : ℕ → Flavor → ℝ → ℝ → ℝ) (n : ℕ) (x Q : ℝ) :
    orderConvolution C f n x Q =
      ∑ kl ∈ antidiagonal n, ∑ i, convolve (C kl.1 i Q) (fun z => f kl.2 i z Q) x :=
  (rfl)

/-- At order zero the Cauchy sum reduces to the flavour sum of the order-zero coefficient
convolved with the order-zero density. -/
@[simp]
theorem orderConvolution_zero_order (C : ℕ → Flavor → ℝ → CoefficientFunctional)
    (f : ℕ → Flavor → ℝ → ℝ → ℝ) (x Q : ℝ) :
    orderConvolution C f 0 x Q = ∑ i, convolve (C 0 i Q) (fun z => f 0 i z Q) x := by
  simp [orderConvolution_def]

/-- A vanishing coefficient series has vanishing convolutions at every order. -/
@[simp]
theorem orderConvolution_zero_left (f : ℕ → Flavor → ℝ → ℝ → ℝ) (n : ℕ) (x Q : ℝ) :
    orderConvolution 0 f n x Q = 0 := by
  simp [orderConvolution_def]

/-- The order convolution is additive in the coefficient series. -/
@[simp]
theorem orderConvolution_add_left (C D : ℕ → Flavor → ℝ → CoefficientFunctional)
    (f : ℕ → Flavor → ℝ → ℝ → ℝ) (n : ℕ) (x Q : ℝ) :
    orderConvolution (C + D) f n x Q =
      orderConvolution C f n x Q + orderConvolution D f n x Q := by
  simp [orderConvolution_def, Finset.sum_add_distrib]

/-- Scaling the coefficient series scales the convolution at every order. -/
@[simp]
theorem orderConvolution_smul_left (a : ℝ) (C : ℕ → Flavor → ℝ → CoefficientFunctional)
    (f : ℕ → Flavor → ℝ → ℝ → ℝ) (n : ℕ) (x Q : ℝ) :
    orderConvolution (a • C) f n x Q = a * orderConvolution C f n x Q := by
  simp [orderConvolution_def, Finset.mul_sum]

/-- Negating the coefficient series negates the convolution at every order. -/
@[simp]
theorem orderConvolution_neg_left (C : ℕ → Flavor → ℝ → CoefficientFunctional)
    (f : ℕ → Flavor → ℝ → ℝ → ℝ) (n : ℕ) (x Q : ℝ) :
    orderConvolution (-C) f n x Q = -orderConvolution C f n x Q := by
  simp [orderConvolution_def]

/-- The order convolution is subtractive in the coefficient series. -/
@[simp]
theorem orderConvolution_sub_left (C D : ℕ → Flavor → ℝ → CoefficientFunctional)
    (f : ℕ → Flavor → ℝ → ℝ → ℝ) (n : ℕ) (x Q : ℝ) :
    orderConvolution (C - D) f n x Q =
      orderConvolution C f n x Q - orderConvolution D f n x Q := by
  simp [orderConvolution_def, Finset.sum_sub_distrib]

/-- The convolution with a coefficient functional `C` distributes over the order-`n` collinear
sum of coefficient functionals `D` with densities `f`, when `C` is additive on an additive
submonoid `S` of test functions containing the test functions of the individual terms (see
`CoefficientFunctional.convolve_finsetSum_right`). It supplies the distributivity hypothesis of
`orderConvolution_orderConvolution`. -/
theorem convolve_orderConvolution {C : CoefficientFunctional} {S : AddSubmonoid (ℝ → ℝ)}
    (hC : ∀ φ ∈ S, ∀ ψ ∈ S, C (φ + ψ) = C φ + C ψ) (D : ℕ → Flavor → ℝ → CoefficientFunctional)
    (f : ℕ → Flavor → ℝ → ℝ → ℝ) (n : ℕ) (Q x : ℝ)
    (hf : ∀ kl ∈ antidiagonal n, ∀ i,
      Convolution.mellinTestFunction (convolve (D kl.1 i Q) fun y => f kl.2 i y Q) x ∈ S) :
    convolve C (fun z => orderConvolution D f n z Q) x =
      ∑ kl ∈ antidiagonal n, ∑ i, convolve C (convolve (D kl.1 i Q) fun y => f kl.2 i y Q) x := by
  simp only [orderConvolution_def]
  rw [convolve_finsetSum_right hC _ _ _ fun kl hkl => ?_]
  · exact Finset.sum_congr rfl fun kl hkl =>
      convolve_finsetSum_right hC _ _ x fun i _ => hf kl hkl i
  · rw [Convolution.mellinTestFunction_sum]
    exact sum_mem fun i _ => hf kl hkl i

/-- The order-`n` sum splits into the order-zero coefficient functionals, which meet the
order-`n` densities, and the terms with densities of order `l < n`. -/
theorem orderConvolution_eq_sum_add_sum_range (C : ℕ → Flavor → ℝ → CoefficientFunctional)
    (f : ℕ → Flavor → ℝ → ℝ → ℝ) (n : ℕ) (x Q : ℝ) :
    orderConvolution C f n x Q =
      ∑ i, convolve (C 0 i Q) (fun z => f n i z Q) x +
        ∑ l ∈ Finset.range n, ∑ i, convolve (C (n - l) i Q) (fun z => f l i z Q) x := by
  rw [orderConvolution_def, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun l k => ∑ i, convolve (C k i Q) (fun z => f l i z Q) x),
    Finset.sum_range_succ, Nat.sub_self, add_comm]

/-- At `0 < x`, the order-`n` sum involves the densities of order at most `n` only through their
values on `(0, 1]`. -/
theorem orderConvolution_congr_of_eqOn (C : ℕ → Flavor → ℝ → CoefficientFunctional)
    {f g : ℕ → Flavor → ℝ → ℝ → ℝ} {n : ℕ} {Q : ℝ}
    (h : ∀ l ≤ n, ∀ i, EqOn (fun z => f l i z Q) (fun z => g l i z Q) (Ioc 0 1)) {x : ℝ}
    (hx : 0 < x) : orderConvolution C f n x Q = orderConvolution C g n x Q := by
  rw [orderConvolution_def, orderConvolution_def]
  exact Finset.sum_congr rfl fun _ hkl => Finset.sum_congr rfl fun i _ =>
    convolve_congr_of_eqOn _ (h _ (antidiagonal.snd_le hkl) i) hx

/-- If only the Born coefficient functionals `w i δ(1 - z)` are present, the order-`n`
convolution is the weighted sum of the order-`n` densities for `x ≤ 1`. In DIS the weights
are squared partonic charges. -/
@[simp]
theorem orderConvolution_deltaAtOne (w : Flavor → ℝ)
    (f : ℕ → Flavor → ℝ → ℝ → ℝ) (n : ℕ) (x Q : ℝ) (hx : x ≤ 1) :
    orderConvolution (fun k i _ => if k = 0 then deltaAtOne (w i) else 0) f n x Q =
      ∑ i, w i * f n i x Q := by
  rw [orderConvolution_def, Finset.sum_eq_single_of_mem (0, n) (by simp)]
  · simp [hx]
  · intro kl hkl hne
    have hk : kl.1 ≠ 0 := by
      intro h
      have hs := mem_antidiagonal.mp hkl
      exact hne (Prod.ext h (by omega))
    simp [hk]

/-- For regular coefficient functionals coming from collinear hard kernels, the order-`n`
formula is the Cauchy sum of the existing LO convolution operator applied to each order pair.
Here the density and coefficient families are both evaluated at the scale `s Q`, where
`s` is an arbitrary scale map. The identity holds for `0 < x`. -/
theorem orderConvolution_ofRegular_eq_sum_loStructureFunction {Flavor : Type} [Fintype Flavor]
    (K : ℕ → Flavor → ℝ → ℝ → ℝ)
    (f : ℕ → EpsilonEridani.Particles.Parton.PDF.Pdf Flavor) (s : ℝ → ℝ) (n : ℕ)
    {x : ℝ} (hx : 0 < x) (Q : ℝ) :
    orderConvolution (fun k i q => ofRegular (fun z => K k i z (s q)))
      (fun l i z q => f l i z (s q)) n x Q =
      ∑ kl ∈ antidiagonal n,
        DIS.loStructureFunction (fun i y z q2 => collinearKernel (fun t => K kl.1 i t q2) y z)
          (f kl.2) x (s Q) := by
  rw [orderConvolution_def]
  refine Finset.sum_congr rfl fun kl _ => ?_
  rw [DIS.loStructureFunction]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DIS.loChannel]
  exact (IsCollinearKernel.convolveAt_eq_convolve_ofRegular
    (isCollinearKernel_collinearKernel (fun t => K kl.1 i t (s Q))) _ hx).symm

/-- An exact LO factorisation on regular collinear kernels has zero remainder at order zero
of the perturbative convolution at scale `s Q`, for `0 < x`. -/
theorem DIS.IsLOFactorized.eq_orderConvolution_zero_order {Flavor : Type} [Fintype Flavor]
    {F : ℝ → ℝ → ℝ} {K : ℕ → Flavor → ℝ → ℝ → ℝ}
    {f : ℕ → EpsilonEridani.Particles.Parton.PDF.Pdf Flavor}
    (h : DIS.IsLOFactorized F (fun i y z q2 => collinearKernel (fun t => K 0 i t q2) y z)
      (f 0)) (s : ℝ → ℝ) {x : ℝ} (hx : 0 < x) (Q : ℝ) :
    F x (s Q) = orderConvolution (fun k i q => ofRegular (fun z => K k i z (s q)))
      (fun l i z q => f l i z (s q)) 0 x Q := by
  rw [orderConvolution_ofRegular_eq_sum_loStructureFunction K f s 0 hx Q]
  simpa using h x (s Q)

/-- Collinear factorisation for every perturbative order and every fixed physical momentum
fraction in `(0,1)`. Here `F n x Q` is the order-`n` coefficient in the renormalised coupling
of the perturbative observable at fraction `x` and hard scale `Q`. The remainder is suppressed
at hadronic scale `Λ` with power `p`. The density and coefficient families are specified inputs.
The bound is pointwise in the momentum fraction and order. -/
def FactorizesToAllOrders (F : ℕ → ℝ → ℝ → ℝ)
    (C : ℕ → Flavor → ℝ → CoefficientFunctional) (f : ℕ → Flavor → ℝ → ℝ → ℝ)
    (Λ p : ℝ) : Prop :=
  ∀ n : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1,
    PowerSuppressed (fun Q => F n x Q - orderConvolution C f n x Q) Λ p

variable {F G : ℕ → ℝ → ℝ → ℝ} {C : ℕ → Flavor → ℝ → CoefficientFunctional}
  {f : ℕ → Flavor → ℝ → ℝ → ℝ} {Λ Λ' p q : ℝ}

/-- Characterisation by the power-suppressed difference at each order and physical fraction. -/
theorem factorizesToAllOrders_iff :
    FactorizesToAllOrders F C f Λ p ↔
      ∀ n : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1,
        PowerSuppressed (fun Q => F n x Q - orderConvolution C f n x Q) Λ p :=
  Iff.rfl

/-- Exact agreement with the order-by-order formula implies factorisation with any remainder
power. -/
theorem FactorizesToAllOrders.of_eq
    (h : ∀ n : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ Q, F n x Q = orderConvolution C f n x Q) :
    FactorizesToAllOrders F C f Λ p := by
  refine factorizesToAllOrders_iff.mpr fun n x hx => ?_
  simpa only [h n x hx, sub_self, Pi.zero_def] using
    (powerSuppressed_zero (E := ℝ) (Λ := Λ) (p := p))

/-- For a positive hadronic scale, factorisation at a given accuracy implies factorisation
at every lower power. -/
theorem FactorizesToAllOrders.mono_power (h : FactorizesToAllOrders F C f Λ p)
    (hΛ : 0 < Λ) (hq : q ≤ p) : FactorizesToAllOrders F C f Λ q :=
  factorizesToAllOrders_iff.mpr fun n x hx =>
    (factorizesToAllOrders_iff.mp h n x hx).mono_power hΛ hq

/-- The factorisation statement is invariant under changing the positive hadronic scale
in the remainder bound. -/
theorem factorizesToAllOrders_scale_iff (hΛ : 0 < Λ) (hΛ' : 0 < Λ') :
    FactorizesToAllOrders F C f Λ p ↔ FactorizesToAllOrders F C f Λ' p := by
  simp only [factorizesToAllOrders_iff, powerSuppressed_scale_iff hΛ hΛ']

/-- The zero observable factorises with the zero coefficient series for any densities,
hadronic scale and remainder power. -/
@[simp]
theorem FactorizesToAllOrders.zero : FactorizesToAllOrders 0 0 f Λ p :=
  FactorizesToAllOrders.of_eq fun _ _ _ _ => by simp

/-- Adding two factorised observables with the same densities, hadronic scale and remainder
power gives a factorised observable with the sum of their coefficient series. -/
theorem FactorizesToAllOrders.add {C' : ℕ → Flavor → ℝ → CoefficientFunctional}
    (hF : FactorizesToAllOrders F C f Λ p) (hG : FactorizesToAllOrders G C' f Λ p) :
    FactorizesToAllOrders (F + G) (C + C') f Λ p := by
  refine factorizesToAllOrders_iff.mpr fun n x hx => ?_
  simpa only [Pi.add_apply, orderConvolution_add_left, add_sub_add_comm] using
    (factorizesToAllOrders_iff.mp hF n x hx).fun_add (factorizesToAllOrders_iff.mp hG n x hx)

/-- Scaling a factorised observable and its coefficient series by the same real scalar
preserves factorisation with the same densities, scale and remainder power. -/
theorem FactorizesToAllOrders.smul (h : FactorizesToAllOrders F C f Λ p) (a : ℝ) :
    FactorizesToAllOrders (a • F) (a • C) f Λ p := by
  refine factorizesToAllOrders_iff.mpr fun n x hx => ?_
  simpa only [Pi.smul_apply, orderConvolution_smul_left, smul_eq_mul, mul_sub] using
    (factorizesToAllOrders_iff.mp h n x hx).fun_const_smul a

/-- Negating a factorised observable and its coefficient series preserves factorisation. -/
theorem FactorizesToAllOrders.neg (h : FactorizesToAllOrders F C f Λ p) :
    FactorizesToAllOrders (-F) (-C) f Λ p := by
  refine factorizesToAllOrders_iff.mpr fun n x hx => ?_
  simpa only [Pi.neg_apply, orderConvolution_neg_left, neg_sub_neg, neg_sub] using
    (factorizesToAllOrders_iff.mp h n x hx).fun_neg

/-- Subtracting two factorised observables with the same densities, scale and remainder power
gives a factorised observable with the difference of their coefficient series. -/
theorem FactorizesToAllOrders.sub {C' : ℕ → Flavor → ℝ → CoefficientFunctional}
    (hF : FactorizesToAllOrders F C f Λ p) (hG : FactorizesToAllOrders G C' f Λ p) :
    FactorizesToAllOrders (F - G) (C - C') f Λ p := by
  refine factorizesToAllOrders_iff.mpr fun n x hx => ?_
  simpa only [Pi.sub_apply, orderConvolution_sub_left, sub_sub_sub_comm] using
    (factorizesToAllOrders_iff.mp hF n x hx).fun_sub (factorizesToAllOrders_iff.mp hG n x hx)

/-- Adding a correction suppressed by the same power preserves the factorisation statement.
This allows successive remainder estimates to be combined while keeping the coefficient and
density families fixed. -/
theorem FactorizesToAllOrders.of_sub (h : FactorizesToAllOrders F C f Λ p)
    (hGF : ∀ n : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, PowerSuppressed (fun Q => G n x Q - F n x Q) Λ p) :
    FactorizesToAllOrders G C f Λ p := by
  refine factorizesToAllOrders_iff.mpr fun n x hx => ?_
  simpa only [sub_add_sub_cancel] using
    (hGF n x hx).fun_add (factorizesToAllOrders_iff.mp h n x hx)

/-- At positive hadronic scale and remainder power, the difference at every fixed order and
momentum fraction in `(0,1)` tends to zero as the hard scale grows. -/
theorem FactorizesToAllOrders.tendsto_sub_zero (h : FactorizesToAllOrders F C f Λ p)
    (hΛ : 0 < Λ) (hp : 0 < p) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun Q => F n x Q - orderConvolution C f n x Q) atTop (𝓝 0) :=
  (factorizesToAllOrders_iff.mp h n x hx).tendsto_zero hΛ hp

/-- A constant nonzero observable cannot factorise with the zero coefficient series at
positive hadronic scale and remainder power, regardless of the supplied density. -/
theorem not_factorizesToAllOrders_const_zero (a : ℝ) (ha : a ≠ 0) (hΛ : 0 < Λ) (hp : 0 < p) :
    ¬ FactorizesToAllOrders (fun _ _ _ => a) 0 f Λ p := by
  intro h
  have ht := h.tendsto_sub_zero hΛ hp 0 (x := 1 / 2) (by norm_num)
  simp only [orderConvolution_zero_left, sub_zero] at ht
  exact ha (tendsto_nhds_unique tendsto_const_nhds ht)

/-- The purely existential density version of factorisation is satisfied by every observable
if densities are freely chosen as functions of order, fraction and scale. The witness is
`f n () x Q = F n x Q` with just a unit Born coefficient in the single flavour. This explains
why the physical predicate must specify the densities beforehand. -/
theorem exists_density_factorizesToAllOrders (F : ℕ → ℝ → ℝ → ℝ) (Λ p : ℝ) :
    ∃ f : ℕ → Unit → ℝ → ℝ → ℝ,
      FactorizesToAllOrders F (fun k _ _ => if k = 0 then deltaAtOne 1 else 0) f Λ p := by
  refine ⟨fun n _ x Q => F n x Q, FactorizesToAllOrders.of_eq fun n x hx Q => ?_⟩
  rw [orderConvolution_deltaAtOne (fun _ => 1) _ _ _ _ hx.2.le]
  simp

end EpsilonEridani.QFT.Factorization
