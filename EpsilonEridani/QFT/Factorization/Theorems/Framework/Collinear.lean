/-
Copyright (c) 2026 Epsilon Eridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import EpsilonEridani.QFT.Factorization.Convolution.CommutesWithIntegral
public import EpsilonEridani.QFT.Factorization.DIS.LO
public import EpsilonEridani.QFT.Factorization.Theorems.Framework.Uniform

/-!
# Collinear factorisation to all perturbative orders

At each order in the renormalised coupling, the collinear formula involves the finite Cauchy
sum of coefficient functionals convolved with parton densities, summed over flavours.
`orderConvolution` gives this sum and `FactorizesToAllOrders` compares it with the corresponding
coefficient of an independently given perturbative observable at fixed momentum fraction
`0 < x < 1`. The remainder is suppressed by a
power of the hard scale, with a logarithmic exponent allowed to vary with the perturbative
order and momentum fraction. No sum over all perturbative orders is needed. The predicate is the
case of one momentum fraction of `ApproximatesToAllOrders`, whose monotonicity in the power,
independence of the scale, composition and large-`Q` limit apply to it directly.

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

When the densities are integrals over a family, `orderConvolution_integral_right` exchanges the
collinear sum with that integral, provided that each coefficient functional commutes with it
(`CoefficientFunctional.CommutesWithIntegral`).

The same formula for a family of targets, with constants uniform in the target, is
`FactorizesUniformly`. It is the case of one momentum fraction of `ApproximatesUniformly`, whose
reindexing and change of weight apply to it directly. The linear operations act on the coefficient
series, through `FactorizesUniformly.add`, `FactorizesUniformly.smul`, `FactorizesUniformly.neg` and
`FactorizesUniformly.sub`. By `FactorizesUniformly.integral` the integral over such a family
factorises with the integrated densities, when the weight has logarithmic moments, the observables
are integrable over the targets for large `Q`, and the coefficient functionals commute with the
integral of the densities.

Densities that obey, on a convex set of log scales, a homogeneous evolution equation whose kernels
start at order one in the coupling do not depend on the scale there at order zero
(`eq_of_hasDerivWithinAt_orderConvolution_zero_order`). With scale-independent order-zero
coefficient functionals, the order-zero factorised expression is then bounded for large hard scales
(`orderConvolution_zero_order_isBigO_one_of_hasDerivWithinAt`).

## References

* J. C. Collins, D. E. Soper and G. Sterman, *Factorization of hard processes in QCD*,
  Adv. Ser. Direct High Energy Phys. 5 (1989) 1, §§1–4.
* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), ch. 8.
-/

public section

noncomputable section

open scoped BigOperators
open Finset.HasAntidiagonal Filter MeasureTheory Topology Set Asymptotics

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

section Integral

variable {κ : Type*} [MeasurableSpace κ] {ν : Measure κ}
  {C : ℕ → Flavor → ℝ → CoefficientFunctional} {f : κ → ℕ → Flavor → ℝ → ℝ → ℝ} {n : ℕ} {x Q : ℝ}

/-- The order-`n` collinear sums with a family of densities `f a` are integrable in `a`, when each
coefficient functional in the sum commutes with the integral of the test functions of the
densities it meets. -/
theorem integrable_orderConvolution
    (h : ∀ kl ∈ antidiagonal n, ∀ i, CommutesWithIntegral (C kl.1 i Q) ν
      fun a => mellinTestFunction (fun y => f a kl.2 i y Q) x) :
    Integrable (fun a => orderConvolution C (f a) n x Q) ν := by
  simp only [orderConvolution_def]
  exact integrable_finsetSum _ fun kl hkl =>
    integrable_finsetSum _ fun i _ => (h kl hkl i).integrable_convolve

/-- The order-`n` collinear sum with an integral of densities is the integral of the collinear sums,
when each coefficient functional in the sum commutes with the integral of the test functions of the
densities it meets. -/
theorem orderConvolution_integral_right
    (h : ∀ kl ∈ antidiagonal n, ∀ i, CommutesWithIntegral (C kl.1 i Q) ν
      fun a => mellinTestFunction (fun y => f a kl.2 i y Q) x) :
    orderConvolution C (fun l i x Q => ∫ a, f a l i x Q ∂ν) n x Q =
      ∫ a, orderConvolution C (f a) n x Q ∂ν := by
  simp only [orderConvolution_def]
  rw [integral_finsetSum _ fun kl hkl =>
    integrable_finsetSum _ fun i _ => (h kl hkl i).integrable_convolve]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [integral_finsetSum _ fun i _ => (h kl hkl i).integrable_convolve]
  exact Finset.sum_congr rfl fun i _ => (h kl hkl i).convolve_integral_right

end Integral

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
abbrev FactorizesToAllOrders (F : ℕ → ℝ → ℝ → ℝ)
    (C : ℕ → Flavor → ℝ → CoefficientFunctional) (f : ℕ → Flavor → ℝ → ℝ → ℝ)
    (Λ p : ℝ) : Prop :=
  ApproximatesToAllOrders (Ioo 0 1) F (orderConvolution C f) Λ p

variable {F G : ℕ → ℝ → ℝ → ℝ} {C : ℕ → Flavor → ℝ → CoefficientFunctional}
  {f : ℕ → Flavor → ℝ → ℝ → ℝ} {Λ p : ℝ}

/-- Characterisation by the power-suppressed difference at each order and physical fraction. -/
theorem factorizesToAllOrders_iff :
    FactorizesToAllOrders F C f Λ p ↔
      ∀ n : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1,
        PowerSuppressed (fun Q => F n x Q - orderConvolution C f n x Q) Λ p :=
  approximatesToAllOrders_iff

/-- The zero observable factorises with the zero coefficient series for any densities,
hadronic scale and remainder power. -/
@[simp]
theorem FactorizesToAllOrders.zero : FactorizesToAllOrders 0 0 f Λ p :=
  ApproximatesToAllOrders.of_eq fun _ _ _ _ => by simp

/-- Adding two factorised observables with the same densities, hadronic scale and remainder
power gives a factorised observable with the sum of their coefficient series. -/
theorem FactorizesToAllOrders.add {C' : ℕ → Flavor → ℝ → CoefficientFunctional}
    (hF : FactorizesToAllOrders F C f Λ p) (hG : FactorizesToAllOrders G C' f Λ p) :
    FactorizesToAllOrders (F + G) (C + C') f Λ p :=
  (ApproximatesToAllOrders.add hF hG).congr (fun _ _ _ _ => rfl) fun _ _ _ _ => by simp

/-- Scaling a factorised observable and its coefficient series by the same real scalar
preserves factorisation with the same densities, scale and remainder power. -/
theorem FactorizesToAllOrders.smul (h : FactorizesToAllOrders F C f Λ p) (a : ℝ) :
    FactorizesToAllOrders (a • F) (a • C) f Λ p :=
  (ApproximatesToAllOrders.smul h a).congr (fun _ _ _ _ => rfl) fun _ _ _ _ => by simp

/-- Negating a factorised observable and its coefficient series preserves factorisation. -/
theorem FactorizesToAllOrders.neg (h : FactorizesToAllOrders F C f Λ p) :
    FactorizesToAllOrders (-F) (-C) f Λ p :=
  (ApproximatesToAllOrders.neg h).congr (fun _ _ _ _ => rfl) fun _ _ _ _ => by simp

/-- Subtracting two factorised observables with the same densities, scale and remainder power
gives a factorised observable with the difference of their coefficient series. -/
theorem FactorizesToAllOrders.sub {C' : ℕ → Flavor → ℝ → CoefficientFunctional}
    (hF : FactorizesToAllOrders F C f Λ p) (hG : FactorizesToAllOrders G C' f Λ p) :
    FactorizesToAllOrders (F - G) (C - C') f Λ p :=
  (ApproximatesToAllOrders.sub hF hG).congr (fun _ _ _ _ => rfl) fun _ _ _ _ => by simp

/-- A constant nonzero observable cannot factorise with the zero coefficient series at
positive hadronic scale and remainder power, regardless of the supplied density. -/
theorem not_factorizesToAllOrders_const_zero (a : ℝ) (ha : a ≠ 0) (hΛ : 0 < Λ) (hp : 0 < p) :
    ¬ FactorizesToAllOrders (fun _ _ _ => a) 0 f Λ p := by
  intro h
  have ht := h.tendsto_sub_zero hΛ hp 0 (a := 1 / 2) (by norm_num)
  simp only [orderConvolution_zero_left, sub_zero] at ht
  exact ha (tendsto_nhds_unique tendsto_const_nhds ht)

/-- **Order-zero densities do not evolve.** Let the order-zero density of flavour `i` at the
momentum fraction `ξ` obey, for the logarithm `t` of the hard scale in a convex set `T`, a
homogeneous evolution equation whose kernels `P` start at order one in the coupling. Then it takes
the same value at any two scales with logarithms in `T`. The set `T` allows for a coupling that runs
only above some scale. The terms that a running coupling adds to the equation are also of order one
and higher, so they do not change the order-zero equation. An inhomogeneous term of order zero, as
in the evolution equation of the quark density in a photon, is excluded. -/
theorem eq_of_hasDerivWithinAt_orderConvolution_zero_order
    {P : ℕ → Flavor → ℝ → CoefficientFunctional} (hP : P 0 = 0) {T : Set ℝ} (hT : Convex ℝ T)
    {i : Flavor} {ξ : ℝ} (hf : ∀ t ∈ T, HasDerivWithinAt (fun s => f 0 i ξ (Real.exp s))
      (orderConvolution P f 0 ξ (Real.exp t)) T t) {t t' : ℝ} (ht : t ∈ T) (ht' : t' ∈ T) :
    f 0 i ξ (Real.exp t) = f 0 i ξ (Real.exp t') := by
  have hd : ∀ s ∈ T, HasDerivWithinAt (fun s => f 0 i ξ (Real.exp s)) 0 T s := fun s hs => by
    simpa [hP] using hf s hs
  have h := hT.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd (by simp) ht' ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h

/-- The order-zero factorised expression at `x > 0` is bounded for large hard scales when, for
scales above `exp t₀`, the order-zero coefficient functionals do not depend on the scale and the
order-zero densities obey on `(0, 1]` a homogeneous evolution equation whose kernels `P i` start at
order one in the coupling. -/
theorem orderConvolution_zero_order_isBigO_one_of_hasDerivWithinAt {x t₀ : ℝ} (hx : 0 < x)
    (hC : ∀ i, ∀ Q > Real.exp t₀, ∀ Q' > Real.exp t₀, C 0 i Q = C 0 i Q')
    {P : Flavor → ℕ → Flavor → ℝ → CoefficientFunctional} (hP : ∀ i, P i 0 = 0)
    (hf : ∀ i, ∀ ξ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioi t₀,
      HasDerivWithinAt (fun s => f 0 i ξ (Real.exp s))
        (orderConvolution (P i) f 0 ξ (Real.exp t)) (Ioi t₀) t) :
    orderConvolution C f 0 x =O[atTop] fun _ => (1 : ℝ) := by
  -- Above `exp t₀` the convolution equals its value at the scale `exp (t₀ + 1)`.
  refine (isBigO_const_const (orderConvolution C f 0 x (Real.exp (t₀ + 1))) one_ne_zero
    atTop).congr' ?_ .rfl
  filter_upwards [(Real.tendsto_log_atTop.eventually_gt_atTop t₀).and (eventually_gt_atTop 0)]
    with Q ⟨ht, hQ⟩
  have ht₁ : t₀ < t₀ + 1 := lt_add_one t₀
  rw [← Real.exp_log hQ, orderConvolution_zero_order, orderConvolution_zero_order]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hC i _ (Real.exp_lt_exp.2 ht₁) _ (Real.exp_lt_exp.2 ht)]
  exact convolve_congr_of_eqOn _ (fun ξ hξ =>
    eq_of_hasDerivWithinAt_orderConvolution_zero_order (hP i) (convex_Ioi t₀) (hf i ξ hξ) ht₁ ht) hx

/-- The purely existential density version of factorisation is satisfied by every observable
if densities are freely chosen as functions of order, fraction and scale. The witness is
`f n () x Q = F n x Q` with just a unit Born coefficient in the single flavour. This explains
why the physical predicate must specify the densities beforehand. -/
theorem exists_density_factorizesToAllOrders (F : ℕ → ℝ → ℝ → ℝ) (Λ p : ℝ) :
    ∃ f : ℕ → Unit → ℝ → ℝ → ℝ,
      FactorizesToAllOrders F (fun k _ _ => if k = 0 then deltaAtOne 1 else 0) f Λ p := by
  refine ⟨fun n _ x Q => F n x Q, ApproximatesToAllOrders.of_eq fun n x hx Q => ?_⟩
  rw [orderConvolution_deltaAtOne (fun _ => 1) _ _ _ _ hx.2.le]
  simp

/-! ## Uniform factorisation of a family of targets -/

section Uniform

variable {κ : Type*}

/-- A family of targets, indexed by `a : κ`, *factorises uniformly*: at each order `n` and momentum
fraction `x ∈ (0, 1)`, the observable `F a n x Q` is the collinear sum of the common coefficient
functionals `C` with the densities `f a` of the target, up to a remainder bounded by
`c (μ a / Q) ^ p (1 + |log (Q / μ a)|) ^ m * w a` for `Q ≥ Q₀`, with `c`, `Q₀` and `m` the same for
all targets. Here `μ a` is the scale of the target and `w a` its weight. -/
abbrev FactorizesUniformly (F : κ → ℕ → ℝ → ℝ → ℝ) (C : ℕ → Flavor → ℝ → CoefficientFunctional)
    (f : κ → ℕ → Flavor → ℝ → ℝ → ℝ) (μ w : κ → ℝ) (p : ℝ) : Prop :=
  ApproximatesUniformly (Ioo 0 1) F (fun a => orderConvolution C (f a)) μ w p

variable {F G : κ → ℕ → ℝ → ℝ → ℝ} {C C' : ℕ → Flavor → ℝ → CoefficientFunctional}
  {f : κ → ℕ → Flavor → ℝ → ℝ → ℝ} {μ w : κ → ℝ} {p Λ : ℝ}

/-- Defining property of `FactorizesUniformly`. -/
theorem factorizesUniformly_iff :
    FactorizesUniformly F C f μ w p ↔
      ∀ n : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, ∃ (c Q₀ : ℝ) (m : ℕ), ∀ Q ≥ Q₀, ∀ a,
        |F a n x Q - orderConvolution C (f a) n x Q| ≤
          c * (μ a / Q) ^ p * (1 + |Real.log (Q / μ a)|) ^ m * w a :=
  approximatesUniformly_iff

omit [Fintype Flavor] in
/-- Commutation of each coefficient functional with the integral of the densities for all large `Q`
holds for all large `Q` at once for the finitely many functionals and densities at order `n`. -/
private theorem eventually_commutesWithIntegral [Finite Flavor] [MeasurableSpace κ] {ν : Measure κ}
    {x : ℝ} (hC : ∀ k l i, ∀ᶠ Q in atTop, CommutesWithIntegral (C k i Q) ν
      fun a => mellinTestFunction (fun y => f a l i y Q) x) (n : ℕ) :
    ∀ᶠ Q in atTop, ∀ kl ∈ antidiagonal n, ∀ i, CommutesWithIntegral (C kl.1 i Q) ν
      fun a => mellinTestFunction (fun y => f a kl.2 i y Q) x :=
  (Filter.eventually_all_finset _).mpr fun kl _ => Filter.eventually_all.mpr fun i => hC kl.1 kl.2 i

/-- When the coefficient functionals commute with the integral of the densities for all large `Q`,
the collinear sums at order `n` are integrable over the targets for all large `Q`. -/
theorem eventually_integrable_orderConvolution
    [MeasurableSpace κ] {ν : Measure κ} {x : ℝ}
    (hC : ∀ k l i, ∀ᶠ Q in atTop, CommutesWithIntegral (C k i Q) ν
      fun a => mellinTestFunction (fun y => f a l i y Q) x) (n : ℕ) :
    ∀ᶠ Q in atTop, Integrable (fun a => orderConvolution C (f a) n x Q) ν :=
  (eventually_commutesWithIntegral hC n).mono fun _ => integrable_orderConvolution

/-- When the coefficient functionals commute with the integral of the densities for all large `Q`,
the collinear sum at order `n` with the integrated densities is the integral of the collinear sums
for all large `Q`. -/
theorem eventually_orderConvolution_integral_right
    [MeasurableSpace κ] {ν : Measure κ} {x : ℝ}
    (hC : ∀ k l i, ∀ᶠ Q in atTop, CommutesWithIntegral (C k i Q) ν
      fun a => mellinTestFunction (fun y => f a l i y Q) x) (n : ℕ) :
    ∀ᶠ Q in atTop, orderConvolution C (fun l i x Q => ∫ a, f a l i x Q ∂ν) n x Q =
      ∫ a, orderConvolution C (f a) n x Q ∂ν :=
  (eventually_commutesWithIntegral hC n).mono fun _ => orderConvolution_integral_right

namespace FactorizesUniformly

/-- Each member of a uniformly factorising family factorises to all orders, at its own scale. -/
theorem factorizesToAllOrders (h : FactorizesUniformly F C f μ w p) (a : κ) :
    FactorizesToAllOrders (F a) C (f a) (μ a) p :=
  h.approximatesToAllOrders a

/-- The zero observables factorise uniformly with the zero coefficient series. -/
@[simp]
theorem zero : FactorizesUniformly 0 0 f μ w p :=
  .of_eq fun _ _ _ _ _ => by simp

/-- Adding two uniformly factorising families with the same densities, scales and weight gives a
uniformly factorising family with the sum of their coefficient series. -/
theorem add (hF : FactorizesUniformly F C f μ w p) (hG : FactorizesUniformly G C' f μ w p) :
    FactorizesUniformly (F + G) (C + C') f μ w p :=
  (ApproximatesUniformly.add hF hG).congr (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ => by simp

/-- Scaling a uniformly factorising family and its coefficient series by the same real scalar
preserves uniform factorisation. -/
theorem smul (h : FactorizesUniformly F C f μ w p) (r : ℝ) :
    FactorizesUniformly (r • F) (r • C) f μ w p :=
  (ApproximatesUniformly.smul h r).congr (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ => by simp

/-- Negating a uniformly factorising family and its coefficient series preserves uniform
factorisation. -/
theorem neg (h : FactorizesUniformly F C f μ w p) : FactorizesUniformly (-F) (-C) f μ w p :=
  (ApproximatesUniformly.neg h).congr (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ => by simp

/-- Subtracting two uniformly factorising families with the same densities, scales and weight gives
a uniformly factorising family with the difference of their coefficient series. -/
theorem sub (hF : FactorizesUniformly F C f μ w p) (hG : FactorizesUniformly G C' f μ w p) :
    FactorizesUniformly (F - G) (C - C') f μ w p :=
  (ApproximatesUniformly.sub hF hG).congr (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ => by simp

/-- **Factorisation of an integral over targets.** Let a family of targets factorise uniformly with
coefficient functionals `C`, densities `f a` and nonnegative scales `μ a`. If the moments
`∫ (μ a / Λ) ^ p (1 + |log (μ a / Λ)|) ^ m w a dν(a)` of the weight converge, if the observables are
integrable over the targets for all large `Q`, and if the coefficient functionals commute with the
integral of the densities for all large `Q`, then the integrated observable factorises with the same
coefficient functionals and the integrated densities, with a remainder suppressed by the same power
of `Λ / Q`. -/
theorem integral [MeasurableSpace κ] {ν : Measure κ} (h : FactorizesUniformly F C f μ w p)
    (hμ : ∀ a, 0 ≤ μ a) (hΛ : 0 < Λ)
    (hmom : ∀ m : ℕ, Integrable
      (fun a => (μ a / Λ) ^ p * (1 + |Real.log (μ a / Λ)|) ^ m * w a) ν)
    (hF : ∀ n, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ᶠ Q in atTop, Integrable (fun a => F a n x Q) ν)
    (hC : ∀ k l i, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ᶠ Q in atTop, CommutesWithIntegral (C k i Q) ν
      fun a => mellinTestFunction (fun y => f a l i y Q) x) :
    FactorizesToAllOrders (fun n x Q => ∫ a, F a n x Q ∂ν) C
      (fun l i x Q => ∫ a, f a l i x Q ∂ν) Λ p :=
  (ApproximatesUniformly.integral h hμ hΛ hmom hF fun n x hx =>
    eventually_integrable_orderConvolution (fun k l i => hC k l i x hx) n).congr'
    (fun _ _ _ => .rfl) fun n x hx =>
      eventually_orderConvolution_integral_right (fun k l i => hC k l i x hx) n

end FactorizesUniformly

end Uniform

end EpsilonEridani.QFT.Factorization
