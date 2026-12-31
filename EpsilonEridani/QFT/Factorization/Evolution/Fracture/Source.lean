/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.Factorization.Evolution.Fracture.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.RealEmission
import EpsilonEridani.Mathematics.TailIntegral

/-!
# The source of target-region hadrons in the evolution of fracture functions

A fracture function `M_h^i(x, ζ, Q²)` counts hadrons `h` of momentum fraction `ζ` that accompany a
parton `i` of momentum fraction `x`. As the scale rises such a hadron can also come from the
evolution itself: a parton `j` of the target splits as `j → i + k`, and the emitted parton `k`, of
momentum fraction `w`, fragments into `h`. This is the source term of Trentadue and Veneziano.

The rate per unit of log scale, and per `α_s / 2π`, for finding `i` at `x` and the emitted `k` at
`w` is

`G_ik(x, w) = ∑_j R_{j → ik}(x / (x + w)) f_j(x + w) / (x + w)`,

where the parent carries `x + w` and `i` keeps the fraction `x / (x + w)` of it
(`splittingPairDensity`). The hadron carries the fraction `ζ / w` of the momentum of `k`, so the
source is the collinear convolution of `G_ik(x, ·)` with the fragmentation function of `k`,
evaluated at `ζ`:

`S_h^i(x, ζ) = ∑_k ∫_ζ^{1-x} (dw / w) G_ik(x, w) D_h^k(ζ / w)`.

The convolution extends over `ζ ≤ w ≤ 1`. The limit `1 - x` comes from the support of the densities,
`f_j(y) = 0` for `y > 1`.

In the variable `z = x / (x + w)` the emitted parton carries `w = x (1 - z) / z`, and this is the
form in the literature, with `x ≤ z ≤ x / (x + ζ)`
(`fractureSource_eq_sum_setIntegral_loSplittingFunction`).

Hadrons carry all of the momentum of the parton that fragments, so the momentum the source puts into
hadrons is that of the emitted partons (`sum_integral_mul_fractureSource`). The latter is fixed by
the evolution kernels alone (`splittingMomentum_eq_sub`):

`∑_k ∫₀^{1-x} w G_ik(x, w) dw = (1 - x) ∑_j (P_ij ⊗ f_j)(x) - ∑_j (P_ij ⊗ (1 - y) f_j)(x)`.

## Main definitions

* `splittingPairDensity c f i k x w`: the density `G_ik(x, w)` of the pair of partons.
* `splittingMomentum c f i x`: the momentum of the partons emitted together with `i` at `x`.
* `fractureSource c f D`: the source term `S_h^i(x, ζ, Q²)`.
* `IsLOFractureEvolutionLogScaleEquation c αs T f D M`: `M` solves the leading-order evolution
  equation with this source, all integrals of which converge.

## Main results

* `splittingMomentum_eq_sub`: the momentum of the emitted partons from the evolution kernels.
* `splittingPairDensity_nonneg`, `splittingMomentum_nonneg`, `splittingMomentum_pos`,
  `splittingMomentum_pos_of_nonneg`, `fractureSource_nonneg`: the signs of these quantities.
* `fractureSource_eq_sum_setIntegral`, `fractureSource_eq_sum_setIntegral_loSplittingFunction`: the
  source as an integral over the momentum of the emitted parton, and over the splitting variable.
* `integral_mul_fractureSource`, `sum_integral_mul_fractureSource`: the momentum of one hadron
  species in the source, and that of all, which is the momentum of the emitted partons.

## References

* L. Trentadue and G. Veneziano, *Fracture functions: an improved description of inclusive
  hard processes in QCD*, Phys. Lett. B323 (1994) 201.
* D. Graudenz, *One-particle inclusive processes in deeply inelastic lepton-nucleon scattering*,
  Nucl. Phys. B432 (1994) 351.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory Set QCD Particles.Parton Particles.Parton.Species Particles.Fragmentation
open EpsilonEridani.QFT.Factorization.Convolution

variable (c : ColorFactors) {Flavor : Type} [DecidableEq Flavor]

/-! ### The pair of partons -/

variable [Fintype Flavor]

/-- The density `G_ik(x, w) = ∑_j R_{j → ik}(x / (x + w)) f_j(x + w) / (x + w)` of pairs of a parton
`i` of momentum fraction `x` and an emitted parton `k` of momentum fraction `w`, per unit of log
scale and per `α_s / 2π`, for parton densities `f`. -/
noncomputable def splittingPairDensity (f : Species Flavor → ℝ → ℝ) (i k : Species Flavor)
    (x w : ℝ) : ℝ :=
  (∑ j, loSplittingFunction c i j k (x / (x + w)) * f j (x + w)) / (x + w)

/-- Unfolding lemma for `splittingPairDensity`. -/
theorem splittingPairDensity_apply (f : Species Flavor → ℝ → ℝ) (i k : Species Flavor)
    (x w : ℝ) : splittingPairDensity c f i k x w =
      (∑ j, loSplittingFunction c i j k (x / (x + w)) * f j (x + w)) / (x + w) :=
  (rfl)

/-- When the densities vanish above `1`, the parent parton carries at most the momentum of the
target, so `G_ik(x, w) = 0` for `w > 1 - x`. -/
theorem splittingPairDensity_eq_zero_of_one_sub_lt {f : Species Flavor → ℝ → ℝ}
    (hf : ∀ j y, 1 < y → f j y = 0) (i k : Species Flavor) {x w : ℝ} (hxw : 1 - x < w) :
    splittingPairDensity c f i k x w = 0 := by
  simp [splittingPairDensity_apply, hf _ (x + w) (by linarith)]

/-- The momentum `∑_k ∫₀^{1-x} w G_ik(x, w) dw` of the partons emitted together with a parton `i` of
momentum fraction `x`, per unit of log scale and per `α_s / 2π`. -/
noncomputable def splittingMomentum (f : Species Flavor → ℝ → ℝ) (i : Species Flavor)
    (x : ℝ) : ℝ :=
  ∑ k, ∫ w in 0..1 - x, w * splittingPairDensity c f i k x w

/-- Unfolding lemma for `splittingMomentum`. -/
theorem splittingMomentum_apply (f : Species Flavor → ℝ → ℝ) (i : Species Flavor) (x : ℝ) :
    splittingMomentum c f i x = ∑ k, ∫ w in 0..1 - x, w * splittingPairDensity c f i k x w :=
  (rfl)

/-- The momentum of the emitted parton in the splitting variable `z = x / (x + w)`, with the
Jacobian of the substitution. -/
private theorem mul_splittingPairDensity_comp (f : Species Flavor → ℝ → ℝ) (i k : Species Flavor)
    {x z : ℝ} (hx : 0 < x) (hz : x ≤ z) :
    (x / z ^ 2) • ((x / z - x) * splittingPairDensity c f i k x (x / z - x)) =
      ∑ j, loSplittingFunction c i j k z *
        mellinTestFunction (fun y => (y - x) * f j y) x z := by
  have hz0 : z ≠ 0 := (hx.trans_le hz).ne'
  have hx0 := hx.ne'
  simp only [smul_eq_mul, splittingPairDensity_apply, add_sub_cancel, div_div_cancel₀ hx0,
    mellinTestFunction_of_le _ hz, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp

/-- The momentum integrand `w G_ik(x, w)` is integrable on `[0, 1 - x]` at `0 < x`, when the
test function of each density at `x` is integrable: the factor `w` cancels the soft singularity of
the splitting functions. -/
theorem integrableOn_mul_splittingPairDensity {f : Species Flavor → ℝ → ℝ}
    (i k : Species Flavor) {x : ℝ} (hx : 0 < x)
    (hf : ∀ j, IntervalIntegrable (mellinTestFunction (f j) x) volume 0 1) :
    IntegrableOn (fun w => w * splittingPairDensity c f i k x w) (Icc 0 (1 - x)) := by
  rw [integrableOn_Icc_iff_comp_div_sub _ hx le_rfl, add_zero, div_self hx.ne',
    integrableOn_congr_fun (fun z (hz : z ∈ Icc x 1) =>
      mul_splittingPairDensity_comp c f i k hx hz.1) measurableSet_Icc]
  refine IntegrableOn.mono_set (t := Icc 0 1) ?_ (Icc_subset_Icc_left hx.le)
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  simpa only [← Finset.sum_fn] using IntervalIntegrable.sum Finset.univ fun j _ =>
    intervalIntegrable_loSplittingFunction_mul_mellinTestFunction_sub_mul c i j k hx (hf j)

/-- **The momentum of the emitted partons is fixed by the evolution kernels**: at `0 < x ≤ 1`, when
for `x < 1` the integral of `[1 / (1 - z)]₊` in the convolution with each density converges,
`∑_k ∫₀^{1-x} w G_ik(x, w) dw = (1 - x) ∑_j (P_ij ⊗ f_j)(x) - ∑_j (P_ij ⊗ (1 - y) f_j)(x)`. The left
side contains the unregularised splitting functions and the right side the regularised kernels. -/
theorem splittingMomentum_eq_sub {f : Species Flavor → ℝ → ℝ}
    (i : Species Flavor) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1)
    (hf : ∀ j, x < 1 → IntervalIntegrable
      (fun z => (1 - z)⁻¹ * (mellinTestFunction (f j) x z - f j x)) volume 0 1) :
    splittingMomentum c f i x =
      (1 - x) * dglapGenerator (loKernelMatrix c) f i x -
        dglapGenerator (loKernelMatrix c) (fun j y => (1 - y) * f j y) i x := by
  have hint (j k : Species Flavor) :=
    intervalIntegrable_loSplittingFunction_mul_mellinTestFunction_sub_mul c i j k hx.1
      (intervalIntegrable_mellinTestFunction_of_plusOneMinus_integrand hx.2 (hf j))
  have h1 (k : Species Flavor) : ∫ w in 0..1 - x, w * splittingPairDensity c f i k x w =
      ∑ j, ∫ z in (0 : ℝ)..1, loSplittingFunction c i j k z *
        mellinTestFunction (fun y => (y - x) * f j y) x z := by
    rw [intervalIntegral.integral_of_le (sub_nonneg.2 hx.2), ← integral_Icc_eq_integral_Ioc,
      setIntegral_Icc_eq_setIntegral_comp_div_sub _ hx.1 le_rfl, add_zero, div_self hx.1.ne',
      setIntegral_congr_fun measurableSet_Icc
        (fun z hz => mul_splittingPairDensity_comp c f i k hx.1 hz.1),
      setIntegral_Icc_eq_intervalIntegral_of_eq_zero hx.1.le zero_le_one fun z hz => by
        simp [mellinTestFunction_of_lt _ hz.2],
      intervalIntegral.integral_finsetSum fun j _ => hint j k]
  rw [splittingMomentum_apply, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm,
    dglapGenerator_apply, dglapGenerator_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_sub_mul_convolve_loKernelMatrix_sub c i j hx (hf j),
    ← intervalIntegral.integral_finsetSum fun k _ => hint j k]
  simp only [← Finset.sum_mul, sum_loSplittingFunction]

variable {f : Species Flavor → ℝ → ℝ} {i : Species Flavor} {x : ℝ}

/-- `G_ik(x, w) ≥ 0` if the products of the unregularised kernels `P_ij` and the densities `f_j` are
non-negative at the momentum `x + w ≥ 0` of the parent. -/
theorem splittingPairDensity_nonneg (k : Species Flavor) {w : ℝ} (hxw : 0 ≤ x + w)
    (h : ∀ j, 0 ≤ loUnregularizedKernelMatrix c i j (x / (x + w)) * f j (x + w)) :
    0 ≤ splittingPairDensity c f i k x w := by
  rw [splittingPairDensity_apply]
  exact div_nonneg (Finset.sum_nonneg fun j _ => loSplittingFunction_mul_nonneg c k (h j)) hxw

private theorem integral_mul_splittingPairDensity_nonneg (k : Species Flavor)
    (hx : x ∈ Icc (0 : ℝ) 1) (h : ∀ j, ∀ w ∈ Ioo 0 (1 - x),
      0 ≤ loUnregularizedKernelMatrix c i j (x / (x + w)) * f j (x + w)) :
    0 ≤ ∫ w in 0..1 - x, w * splittingPairDensity c f i k x w := by
  rw [intervalIntegral.integral_of_le (sub_nonneg.2 hx.2), integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo fun w hw => mul_nonneg hw.1.le
    (splittingPairDensity_nonneg c k (add_nonneg hx.1 hw.1.le) fun j => h j w hw)

/-- The momentum of the emitted partons is non-negative if the products `P_ij f_j` are. -/
theorem splittingMomentum_nonneg (hx : x ∈ Icc (0 : ℝ) 1) (h : ∀ j, ∀ w ∈ Ioo 0 (1 - x),
      0 ≤ loUnregularizedKernelMatrix c i j (x / (x + w)) * f j (x + w)) :
    0 ≤ splittingMomentum c f i x := by
  rw [splittingMomentum_apply]
  exact Finset.sum_nonneg fun k _ => integral_mul_splittingPairDensity_nonneg c k hx h

/-- The partons emitted together with `i` carry positive momentum if the products `P_ij f_j` of the
unregularised kernels and the densities are non-negative above `x`, that with `j = i` is positive
there, and the test function of each density at `x` is integrable. -/
theorem splittingMomentum_pos (hx : x ∈ Ioo (0 : ℝ) 1)
    (hf : ∀ j, IntervalIntegrable (mellinTestFunction (f j) x) volume 0 1)
    (h : ∀ j, ∀ w ∈ Ioo 0 (1 - x),
      0 ≤ loUnregularizedKernelMatrix c i j (x / (x + w)) * f j (x + w))
    (hi : ∀ w ∈ Ioo 0 (1 - x), 0 < loUnregularizedKernelMatrix c i i (x / (x + w)) * f i (x + w)) :
    0 < splittingMomentum c f i x := by
  have hx1 : 0 < 1 - x := sub_pos.2 hx.2
  rw [splittingMomentum_apply]
  refine Finset.sum_pos' (fun k _ => integral_mul_splittingPairDensity_nonneg c k
    (Ioo_subset_Icc_self hx) h) ⟨.gluon, Finset.mem_univ _, ?_⟩
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hx1.le).2
      (integrableOn_mul_splittingPairDensity c _ _ hx.1 hf)) (fun w hw => ?_) hx1
  have hsplit : IsCollinearSplitting i i .gluon := isCollinearSplitting_iff.2 (by simp)
  rw [splittingPairDensity_apply]
  refine mul_pos hw.1 (div_pos (Finset.sum_pos' (fun j _ => loSplittingFunction_mul_nonneg c _
    (h j w hw)) ⟨i, Finset.mem_univ _, ?_⟩) (add_pos hx.1 hw.1))
  rw [loSplittingFunction_of_isCollinearSplitting c hsplit]
  exact hi w hw

/-- Let the colour factors be non-negative, the densities non-negative above `x`, and the test
function of each density at `x` integrable. If the kernel `P_ii` is positive, for instance by
`loUnregularizedKernelMatrix_self_pos_of_ne_gluon` or `loUnregularizedKernelMatrix_gluon_gluon_pos`,
and the density of `i` is positive above `x`, then the partons emitted together with `i` carry
positive momentum. -/
theorem splittingMomentum_pos_of_nonneg (hF : 0 ≤ c.cF) (hA : 0 ≤ c.cA) (hTF : 0 ≤ c.tF)
    (hx : x ∈ Ioo (0 : ℝ) 1)
    (hf : ∀ j, IntervalIntegrable (mellinTestFunction (f j) x) volume 0 1)
    (hf0 : ∀ j, ∀ y ∈ Ioo x 1, 0 ≤ f j y)
    (hP : ∀ z ∈ Ioo (0 : ℝ) 1, 0 < loUnregularizedKernelMatrix c i i z)
    (hfi : ∀ y ∈ Ioo x 1, 0 < f i y) : 0 < splittingMomentum c f i x := by
  have hz {w : ℝ} (hw : w ∈ Ioo 0 (1 - x)) : x / (x + w) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hx.1 (add_pos hx.1 hw.1), (div_lt_one (add_pos hx.1 hw.1)).2 (by linarith [hw.1])⟩
  have hy {w : ℝ} (hw : w ∈ Ioo 0 (1 - x)) : x + w ∈ Ioo x 1 :=
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  exact splittingMomentum_pos c hx hf
    (fun j _ hw => mul_nonneg (loUnregularizedKernelMatrix_nonneg c hF hA hTF i j (hz hw))
      (hf0 j _ (hy hw))) fun _ hw => mul_pos (hP _ (hz hw)) (hfi _ (hy hw))

/-! ### The source term -/

variable {Hadron : Type}

/-- The source term of the evolution of fracture functions,
`S_h^i(x, ζ, Q²) = ∑_k (G_ik(x, ·) ⊗ D_h^k)(ζ)`: the density of hadrons `h` of momentum fraction `ζ`
from the partons emitted together with a parton `i` of momentum fraction `x`, per unit of log scale
and per `α_s / 2π`, for parton densities `f` and fragmentation functions `D`. -/
noncomputable def fractureSource (f : PDF.Pdf (Species Flavor)) (D : Frag Hadron (Species Flavor)) :
    Fracture Hadron (Species Flavor) :=
  fun h i x ζ Q2 => ∑ k, mellinConv (splittingPairDensity c (fun j y => f j y Q2) i k x)
    (fun z => D h k z Q2) ζ

/-- Unfolding lemma for `fractureSource`. -/
theorem fractureSource_apply (f : PDF.Pdf (Species Flavor)) (D : Frag Hadron (Species Flavor))
    (h : Hadron) (i : Species Flavor) (x ζ Q2 : ℝ) :
    fractureSource c f D h i x ζ Q2 =
      ∑ k, mellinConv (splittingPairDensity c (fun j y => f j y Q2) i k x)
        (fun z => D h k z Q2) ζ :=
  (rfl)

/-- The source respects the support of the fracture functions: it vanishes for `ζ > 1 - x`, when the
densities vanish above `1`. -/
theorem fractureSource_eq_zero_of_one_sub_lt {f : PDF.Pdf (Species Flavor)}
    (D : Frag Hadron (Species Flavor)) (h : Hadron) (i : Species Flavor) {x ζ Q2 : ℝ}
    (hf : ∀ j y, 1 < y → f j y Q2 = 0) (hxζ : 1 - x < ζ) :
    fractureSource c f D h i x ζ Q2 = 0 := by
  rw [fractureSource_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hζ : ζ ∈ Ioc (0 : ℝ) 1
  · rw [mellinConv_apply_of_mem _ _ hζ]
    refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
    rw [splittingPairDensity_eq_zero_of_one_sub_lt c hf i k (hxζ.trans_le hw.1), zero_mul,
      zero_div]
  · exact mellinConv_apply_eq_zero_of_notMem _ _ hζ

/-- **The source over the momentum of the emitted parton.** The emitted parton `k` carries
`ζ ≤ w ≤ 1 - x` and the hadron the fraction `ζ / w` of it:
`S_h^i(x, ζ) = ∑_k ∫_ζ^{1-x} (dw / w) G_ik(x, w) D_h^k(ζ / w)`, for `x, ζ > 0`, when the densities
vanish above `1`. For `x + ζ > 1` both sides are zero. -/
theorem fractureSource_eq_sum_setIntegral {f : PDF.Pdf (Species Flavor)}
    (D : Frag Hadron (Species Flavor)) (h : Hadron) (i : Species Flavor) {x ζ Q2 : ℝ}
    (hf : ∀ j y, 1 < y → f j y Q2 = 0) (hx : 0 < x) (hζ : 0 < ζ) :
    fractureSource c f D h i x ζ Q2 =
      ∑ k, ∫ w in Icc ζ (1 - x), splittingPairDensity c (fun j y => f j y Q2) i k x w *
        D h k (ζ / w) Q2 / w := by
  rcases lt_or_ge 1 (x + ζ) with hxζ | hxζ
  · rw [fractureSource_eq_zero_of_one_sub_lt c D h i hf (by linarith),
      Icc_eq_empty (by linarith)]
    simp
  rw [fractureSource_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mellinConv_apply_of_mem _ _ ⟨hζ, by linarith⟩]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
    (Icc_subset_Icc_right (by linarith)) fun w hw => ?_
  rw [splittingPairDensity_eq_zero_of_one_sub_lt c hf i k (by
    by_contra! h
    exact hw.2 ⟨hw.1.1, h⟩), zero_mul, zero_div]

/-- **The source over the splitting variable**, the form of Trentadue and Veneziano. The parton `i`
keeps the fraction `z` of the momentum `x / z` of its parent, the emitted parton carries
`x (1 - z) / z`, and `z` runs from `x` to `x / (x + ζ)`. This holds for `x, ζ > 0`, when
the densities vanish above `1`. -/
theorem fractureSource_eq_sum_setIntegral_loSplittingFunction {f : PDF.Pdf (Species Flavor)}
    (D : Frag Hadron (Species Flavor)) (h : Hadron) (i : Species Flavor) {x ζ Q2 : ℝ}
    (hf : ∀ j y, 1 < y → f j y Q2 = 0) (hx : 0 < x) (hζ : 0 < ζ) :
    fractureSource c f D h i x ζ Q2 =
      ∑ k, ∫ z in Icc x (x / (x + ζ)), (∑ j, loSplittingFunction c i j k z * f j (x / z) Q2) / z *
        (D h k (ζ / (x * (1 - z) / z)) Q2 / (x * (1 - z) / z)) := by
  rw [fractureSource_eq_sum_setIntegral c D h i hf hx hζ]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [setIntegral_Icc_eq_setIntegral_comp_div_sub _ hx hζ.le]
  refine setIntegral_congr_fun measurableSet_Icc fun z hz => ?_
  have hz0 : z ≠ 0 := (hx.trans_le hz.1).ne'
  have hw : x / z - x = x * (1 - z) / z := by field_simp
  simp only [smul_eq_mul, splittingPairDensity_apply, add_sub_cancel, div_div_cancel₀ hx.ne',
    ← hw]
  field_simp

/-- The source is non-negative if the products `P_ij f_j` are, for emitted partons of momentum
`0 < w ≤ 1`, and the fragmentation functions of `h` are non-negative on `(0, 1]`. -/
theorem fractureSource_nonneg {f : PDF.Pdf (Species Flavor)} {D : Frag Hadron (Species Flavor)}
    {h : Hadron} {i : Species Flavor} {x Q2 : ℝ} (hx : 0 ≤ x)
    (hf : ∀ j, ∀ w ∈ Ioc (0 : ℝ) 1,
      0 ≤ loUnregularizedKernelMatrix c i j (x / (x + w)) * f j (x + w) Q2)
    (hD : ∀ k, ∀ z ∈ Ioc (0 : ℝ) 1, 0 ≤ D h k z Q2) (ζ : ℝ) :
    0 ≤ fractureSource c f D h i x ζ Q2 := by
  rw [fractureSource_apply]
  exact Finset.sum_nonneg fun k _ => mellinConv_apply_nonneg (fun w hw =>
    splittingPairDensity_nonneg c k (add_nonneg hx hw.1.le) fun j => hf j w hw) (hD k) ζ

private theorem mellinDisConvergent_splittingPairDensity {f : Species Flavor → ℝ → ℝ}
    (hf1 : ∀ j y, 1 < y → f j y = 0)
    (i k : Species Flavor) {x : ℝ} (hx : 0 < x)
    (hf : ∀ j, IntervalIntegrable (mellinTestFunction (f j) x) volume 0 1) :
    MellinDisConvergent (splittingPairDensity c f i k x) ((1 : ℕ) + 1) := by
  rw [mellinDisConvergent_natCast_add_one_iff]
  refine ((integrableOn_mul_splittingPairDensity c i k hx hf).of_forall_sdiff_eq_zero
    measurableSet_Ioc fun w hw => ?_).congr_fun (fun w _ => by rw [pow_one]) measurableSet_Ioc
  rw [splittingPairDensity_eq_zero_of_one_sub_lt c hf1 i k (by
    by_contra! h
    exact hw.2 ⟨hw.1.1.le, h⟩), mul_zero]

/-- The momentum integrand of one summand of the source, from the emitted parton `k`. -/
private theorem integrableOn_mul_mellinConv_splittingPairDensity {f : Species Flavor → ℝ → ℝ}
    {D : Frag Hadron (Species Flavor)} {h : Hadron} (i : Species Flavor) {k : Species Flavor}
    {x Q2 : ℝ} (hx : 0 < x) (hf1 : ∀ j y, 1 < y → f j y = 0)
    (hf : ∀ j, IntervalIntegrable (mellinTestFunction (f j) x) volume 0 1)
    (hD : IntegrableOn (fun z => z * D h k z Q2) (Icc 0 1)) :
    IntegrableOn (fun ζ => ζ * mellinConv (splittingPairDensity c f i k x)
      (fun z => D h k z Q2) ζ) (Ioc 0 1) := by
  simpa only [pow_one] using mellinDisConvergent_natCast_add_one_iff.1
    ((mellinDisConvergent_splittingPairDensity c hf1 i k hx hf).mellinConv
      (mellinDisConvergent_natCast_add_one_iff.2
        (by simpa only [pow_one] using hD.mono_set Ioc_subset_Icc_self)))

/-- The momentum integrand `ζ S_h^i(x, ζ)` of the source is integrable on `(0, 1]` at `0 < x`,
when the densities vanish above `1`, the test function of each density at `x` is integrable, and
`z D_h^k(z)` is integrable on `[0, 1]` for every parton `k`. -/
theorem integrableOn_mul_fractureSource {f : PDF.Pdf (Species Flavor)}
    {D : Frag Hadron (Species Flavor)} (h : Hadron) (i : Species Flavor) {x Q2 : ℝ}
    (hx : 0 < x) (hf1 : ∀ j y, 1 < y → f j y Q2 = 0)
    (hf : ∀ j, IntervalIntegrable (mellinTestFunction (fun y => f j y Q2) x) volume 0 1)
    (hD : ∀ k, IntegrableOn (fun z => z * D h k z Q2) (Icc 0 1)) :
    IntegrableOn (fun ζ => ζ * fractureSource c f D h i x ζ Q2) (Ioc 0 1) := by
  simp only [fractureSource_apply, Finset.mul_sum]
  exact integrable_finsetSum _ fun k _ =>
    integrableOn_mul_mellinConv_splittingPairDensity c i hx hf1 hf (hD k)

/-- **The momentum of one hadron species in the source** is that of the emitted partons `k` times
the momentum fraction `∫₀¹ z D_h^k(z) dz` they pass to `h`:
`∫₀^{1-x} ζ S_h^i(x, ζ) dζ = ∑_k (∫₀^{1-x} w G_ik(x, w) dw) (∫₀¹ z D_h^k(z) dz)`. Here `0 < x ≤ 1`,
the densities vanish above `1`, the test function of each density at `x` is integrable, and
`z D_h^k(z)` is integrable on `[0, 1]` for every parton `k`. -/
theorem integral_mul_fractureSource {f : PDF.Pdf (Species Flavor)}
    {D : Frag Hadron (Species Flavor)} (h : Hadron) (i : Species Flavor) {x Q2 : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) (hf1 : ∀ j y, 1 < y → f j y Q2 = 0)
    (hf : ∀ j, IntervalIntegrable (mellinTestFunction (fun y => f j y Q2) x) volume 0 1)
    (hD : ∀ k, IntegrableOn (fun z => z * D h k z Q2) (Icc 0 1)) :
    ∫ ζ in 0..1 - x, ζ * fractureSource c f D h i x ζ Q2 =
      ∑ k, (∫ w in 0..1 - x, w * splittingPairDensity c (fun j y => f j y Q2) i k x w) *
        zMoment D 1 h k Q2 := by
  have hsupp {g : ℝ → ℝ} (hg : ∀ ζ ∈ Ioc (1 - x) 1, g ζ = 0) :
      ∫ ζ in 0..1 - x, g ζ = ∫ ζ in Ioc 0 1, g ζ := by
    rw [intervalIntegral_eq_of_forall_mem_Ioc_eq_zero (sub_nonneg.2 hx.2)
      (by linarith [hx.1]) hg, intervalIntegral.integral_of_le zero_le_one]
  rw [hsupp fun ζ hζ => by rw [fractureSource_eq_zero_of_one_sub_lt c D h i hf1 hζ.1, mul_zero]]
  simp only [fractureSource_apply, Finset.mul_sum]
  rw [integral_finsetSum _ fun k _ =>
    integrableOn_mul_mellinConv_splittingPairDensity c i hx.1 hf1 hf (hD k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := moment_mellinConv _ _ 1 (mellinDisConvergent_splittingPairDensity c hf1 i k hx.1 hf)
    (mellinDisConvergent_natCast_add_one_iff.2
      (by simpa only [pow_one] using (hD k).mono_set Ioc_subset_Icc_self))
  simp only [pow_one] at h1
  rw [h1, hsupp fun w hw => by
    rw [splittingPairDensity_eq_zero_of_one_sub_lt c hf1 i k hw.1, mul_zero]]
  simp only [zMoment, integral_Icc_eq_integral_Ioc, pow_one]

/-- **The momentum of the source is that of the emitted partons**, under the hypotheses of
`integral_mul_fractureSource` for every hadron, when the fragmentation functions satisfy their
momentum sum rule at the scale: `∑_h ∫₀^{1-x} ζ S_h^i(x, ζ) dζ = ∑_k ∫₀^{1-x} w G_ik(x, w) dw`. -/
theorem sum_integral_mul_fractureSource [Fintype Hadron] {f : PDF.Pdf (Species Flavor)}
    {D : Frag Hadron (Species Flavor)} (i : Species Flavor) {x Q2 : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) (hf1 : ∀ j y, 1 < y → f j y Q2 = 0)
    (hf : ∀ j, IntervalIntegrable (mellinTestFunction (fun y => f j y Q2) x) volume 0 1)
    (hD : ∀ h k, IntegrableOn (fun z => z * D h k z Q2) (Icc 0 1))
    (hD1 : ∀ k, ∑ h, zMoment D 1 h k Q2 = 1) :
    ∑ h, ∫ ζ in 0..1 - x, ζ * fractureSource c f D h i x ζ Q2 =
      splittingMomentum c (fun j y => f j y Q2) i x := by
  rw [Finset.sum_congr rfl fun h _ => integral_mul_fractureSource c h i hx hf1 hf (hD h),
    Finset.sum_comm, splittingMomentum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum, hD1 k, mul_one]

/-! ### The leading-order evolution equation -/

/-- The fracture functions `M` solve the **leading-order evolution equation**, with the source from
the parton densities `f` and the fragmentation functions `D`, at the log scales in `T`. The
densities vanish above `1`, and at every interior point of the unit triangle the integrals on the
right-hand side converge, so that none of them is zero by default. For the regular parts of the
kernels, which are bounded by a multiple of `1 / z`, this follows from `intervalIntegrable_plus`. -/
structure IsLOFractureEvolutionLogScaleEquation (αs : RunningCoupling) (T : Set ℝ)
    (f : PDF.Pdf (Species Flavor)) (D : Frag Hadron (Species Flavor))
    (M : Fracture Hadron (Species Flavor)) : Prop extends
    IsFractureEvolutionLogScaleEquation (loKernelMatrix c) αs T (fractureSource c f D) M where
  /-- No parent parton carries more than the momentum of the target. -/
  pdf_support : ∀ τ ∈ T, ∀ j y, 1 < y → f j y (Real.exp τ) = 0
  /-- The integral of `[1 / (1 - z)]₊` in the convolution with `M_h^j(·, ζ)` converges. -/
  intervalIntegrable_plus : ∀ h j x ζ, 0 < x → 0 < ζ → x + ζ < 1 → ∀ τ ∈ T,
    IntervalIntegrable (fun z => (1 - z)⁻¹ * (mellinTestFunction
      (fun y => M h j y ζ (Real.exp τ)) x z - M h j x ζ (Real.exp τ))) volume 0 1
  /-- The integral over the momentum `w` of the emitted parton `k` in the source converges. -/
  integrableOn_source : ∀ h i k x ζ, 0 < x → 0 < ζ → x + ζ < 1 → ∀ τ ∈ T,
    IntegrableOn (fun w => splittingPairDensity c (fun j y => f j y (Real.exp τ)) i k x w *
      D h k (ζ / w) (Real.exp τ) / w) (Icc ζ 1)

variable {c} in
/-- A leading-order solution on `T` is one on every subset of `T`. -/
theorem IsLOFractureEvolutionLogScaleEquation.mono {αs : RunningCoupling} {T T' : Set ℝ}
    {f : PDF.Pdf (Species Flavor)} {D : Frag Hadron (Species Flavor)}
    {M : Fracture Hadron (Species Flavor)}
    (hM : IsLOFractureEvolutionLogScaleEquation c αs T f D M) (h : T' ⊆ T) :
    IsLOFractureEvolutionLogScaleEquation c αs T' f D M :=
  ⟨hM.toIsFractureEvolutionLogScaleEquation.mono h, fun τ hτ => hM.pdf_support τ (h hτ),
    fun a j x ζ hx hζ hxζ τ hτ => hM.intervalIntegrable_plus a j x ζ hx hζ hxζ τ (h hτ),
    fun a i k x ζ hx hζ hxζ τ hτ => hM.integrableOn_source a i k x ζ hx hζ hxζ τ (h hτ)⟩

end Evolution
end Factorization
end QFT
end EpsilonEridani
