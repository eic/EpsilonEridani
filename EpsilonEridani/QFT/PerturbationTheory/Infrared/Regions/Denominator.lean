/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.PerturbationTheory.Infrared.Regions.Scaling
import EpsilonEridani.Mathematics.Analysis.SpecialFunctions.Pow.AsymptoticsExtensions

/-!
# The eikonal approximation of a mixed denominator

When a momentum `k` attaches to a line of momentum `p`, the propagator of the line carries the
*mixed denominator* `(p + k)² = p² + 2 p · k + k²`. In light-cone components
`2 p · k = 2 p⁺ k⁻ + 2 k⁺ p⁻ + 2 p_T · k_T`, and for `p` collinear to the plus direction `n₊` the
*eikonal term* `2 p⁺ k⁻` is the one that survives the soft approximation: it replaces the
propagator of the line by the eikonal propagator `1 / (2 p⁺ k⁻)` of a Wilson line along `n₊`.
Whether that is legitimate is a question of power counting; the power counting of the mixed
denominator, which underlies the approximation, is done here: writing

  `(p + k)² - p² = 2 p⁺ k⁻ + R`,  `R = 2 k⁺ p⁻ + 2 p_T · k_T + k²`,

each term of `R` is bounded by a power of `lam` fixed by the scalings of `p` and `k`, so that
`R = O(Q ^ 2 lam ^ m)` with `m` the *eikonal remainder exponent*. For `p` of the collinear scaling
`(0, 2, 1)` and `k` of scaling `(a, b, c)` this is `m = min (a + 2) (c + 1) (2 c) (a + b)`, and the
eikonal term, of order `lam ^ b`, dominates when `b < m`. This is the case for a soft `k`, where
the eikonal term even dominates `p²`, and for an ultrasoft `k`, where it is of the order of the
virtuality bound of `p`; on the Glauber set with `b ≥ 2` it fails, the transverse square `k_T · k_T`
being no smaller than the eikonal term. The last failure is why the Glauber region has to be
treated separately from the soft one.

The transverse cross term `p_T · k_T` is bounded through the Cauchy–Schwarz inequality on the
transverse subspace, so the statements are made for a symmetric form that is negative
semidefinite there, as the Minkowski product is.

## Main definitions

* `Scaling.eikonalRemainderExp t s`: the exponent `min (s⁺ + t⁻) (t_T + s_T) (virtExp s)` of the
  remainder `R` for `p` of scaling `t` and `k` of scaling `s`.

## Main results

* `HasScalingLE.isBigO_bilinForm_transverseProj`: `p_T · k_T = O(Q ^ 2 lam ^ (t_T + s_T))`.
* `HasScalingLE.isBigO_bilinForm_add_self_sub_bilinForm_self_sub_two_mul_plus_mul_minus`: **the
  mixed-denominator lemma**, `(p + k)² - p² - 2 p⁺ k⁻ = O(Q ^ 2 lam ^ eikonalRemainderExp t s)`.
* `bilinForm_add_self_sub_bilinForm_self_isEquivalent_two_mul_plus_mul_minus_of_isBigO` and its
  `HasScaling` form: when the eikonal term is of order `lam ^ (t⁺ + s⁻)` with `t⁺ + s⁻` below the
  remainder exponent, `(p + k)² - p² ~ 2 p⁺ k⁻`.
* `isLittleO_bilinForm_self_two_mul_plus_mul_minus_of_isBigO` and its `isBigO` and `HasScaling`
  forms: when `t⁺ + s⁻` is below (at most) `virtExp t`, `p² = o(2 p⁺ k⁻)` (`p² = O(2 p⁺ k⁻)`);
  with both comparisons strict, `bilinForm_add_self_isEquivalent_two_mul_plus_mul_minus_of_isBigO`
  and its `HasScaling` form give the mixed denominator itself, `(p + k)² ~ 2 p⁺ k⁻`.
* `HasScalingLE.not_isLittleO_transverseProj_self_two_mul_plus_mul_minus`: for `k` whose
  transverse square is at least of order `Q ^ 2 lam ^ (2 s_T)`, when `2 s_T ≤ t⁺ + s⁻` and
  `Q ≠ 0`, `k_T · k_T` is not `o(2 p⁺ k⁻)`.
* The three cases for a collinear `p`: for a soft `k`, `p² = o(2 p⁺ k⁻)` and
  `(p + k)² ~ 2 p⁺ k⁻`; for an ultrasoft `k`, `(p + k)² - p² ~ 2 p⁺ k⁻` and `p² = O(2 p⁺ k⁻)`;
  for `k` in the Glauber set with `b ≥ 2`, the remainder exponent is at most `b` and, if
  `k_T · k_T ≳ Q ^ 2 lam ^ 2` and `Q ≠ 0`, `k_T · k_T` is not `o(2 p⁺ k⁻)`.

## References

* J. C. Collins, *Foundations of Perturbative QCD*, Cambridge University Press (2011), §5.5 and
  §5.8.
* M. Beneke and V. A. Smirnov, *Asymptotic expansion of Feynman integrals near threshold*,
  Nucl. Phys. B522 (1998) 321.
-/

public section

open Filter Topology Asymptotics LinearMap.BilinForm

namespace EpsilonEridani
namespace QFT
namespace PerturbationTheory
namespace Infrared

namespace Scaling

/-- The *eikonal remainder exponent* of a momentum `p` of scaling `t` and a momentum `k` of
scaling `s`: `min (min (s⁺ + t⁻) (t_T + s_T)) (virtExp s)`. In
`(p + k)² - p² = 2 p⁺ k⁻ + R` the three terms of `R = 2 k⁺ p⁻ + 2 p_T · k_T + k²` are of orders
`lam ^ (s⁺ + t⁻)`, `lam ^ (t_T + s_T)` and `lam ^ virtExp s`, so `R` is bounded by this power. -/
def eikonalRemainderExp (t s : Scaling) : ℝ :=
  min (min (s.plus + t.minus) (t.transverse + s.transverse)) s.virtExp

theorem eikonalRemainderExp_def (t s : Scaling) :
    t.eikonalRemainderExp s =
      min (min (s.plus + t.minus) (t.transverse + s.transverse)) s.virtExp :=
  (rfl)

/-- The eikonal remainder exponent is at most that of the term `2 k⁺ p⁻`. -/
theorem eikonalRemainderExp_le_plus_add_minus (t s : Scaling) :
    t.eikonalRemainderExp s ≤ s.plus + t.minus :=
  (min_le_left _ _).trans (min_le_left _ _)

/-- The eikonal remainder exponent is at most that of the transverse term `2 p_T · k_T`. -/
theorem eikonalRemainderExp_le_transverse_add_transverse (t s : Scaling) :
    t.eikonalRemainderExp s ≤ t.transverse + s.transverse :=
  (min_le_left _ _).trans (min_le_right _ _)

/-- The eikonal remainder exponent is at most the virtuality exponent of `k`. -/
theorem eikonalRemainderExp_le_virtExp (t s : Scaling) : t.eikonalRemainderExp s ≤ s.virtExp :=
  min_le_right _ _

/-- An exponent lies strictly below the eikonal remainder exponent exactly when it lies strictly
below the exponent of each of the three terms of the remainder. -/
theorem lt_eikonalRemainderExp_iff {t s : Scaling} {e : ℝ} :
    e < t.eikonalRemainderExp s ↔
      e < s.plus + t.minus ∧ e < t.transverse + s.transverse ∧ e < s.virtExp := by
  rw [eikonalRemainderExp_def, lt_min_iff, lt_min_iff, and_assoc]

/-- An exponent is at most the eikonal remainder exponent exactly when it is at most the exponent
of each of the three terms of the remainder. -/
theorem le_eikonalRemainderExp_iff {t s : Scaling} {e : ℝ} :
    e ≤ t.eikonalRemainderExp s ↔
      e ≤ s.plus + t.minus ∧ e ≤ t.transverse + s.transverse ∧ e ≤ s.virtExp := by
  rw [eikonalRemainderExp_def, le_min_iff, le_min_iff, and_assoc]

/-- Once the exponent `t⁺ + s⁻` of the eikonal term reaches the exponent `t_T + s_T` of the
transverse term `2 p_T · k_T`, it is not below the eikonal remainder exponent: the power counting
does not let the eikonal term dominate. -/
theorem not_plus_add_minus_lt_eikonalRemainderExp {t s : Scaling}
    (h : t.transverse + s.transverse ≤ t.plus + s.minus) :
    ¬ t.plus + s.minus < t.eikonalRemainderExp s :=
  not_lt.2 ((eikonalRemainderExp_le_transverse_add_transverse t s).trans h)

/-- For `p` collinear to the plus direction and `k` of scaling `(a, b, c)` the eikonal remainder
exponent is `min (a + 2) (1 + c) (min (a + b) (2 c))`. -/
theorem eikonalRemainderExp_collinearPlus (s : Scaling) :
    collinearPlus.eikonalRemainderExp s =
      min (min (s.plus + 2) (1 + s.transverse)) (min (s.plus + s.minus) (2 * s.transverse)) := by
  rw [eikonalRemainderExp_def, collinearPlus_minus, collinearPlus_transverse, virtExp_def]

/-- For `p` collinear and `k` soft the eikonal remainder exponent is `2`, above the exponent `1`
of the eikonal term. -/
@[simp]
theorem eikonalRemainderExp_collinearPlus_soft : collinearPlus.eikonalRemainderExp soft = 2 := by
  norm_num [eikonalRemainderExp_collinearPlus]

/-- For `p` collinear and `k` ultrasoft the eikonal remainder exponent is `3`, above the exponent
`2` of the eikonal term. -/
@[simp]
theorem eikonalRemainderExp_collinearPlus_ultrasoft :
    collinearPlus.eikonalRemainderExp ultrasoft = 3 := by
  norm_num [eikonalRemainderExp_collinearPlus]

/-- For `p` collinear and `k` in the Glauber set the eikonal remainder exponent is at most `2`,
the order of `2 p_T · k_T`. -/
theorem eikonalRemainderExp_collinearPlus_le_two_of_mem_glauber {s : Scaling} (hs : s ∈ glauber) :
    collinearPlus.eikonalRemainderExp s ≤ 2 := by
  have h := eikonalRemainderExp_le_transverse_add_transverse collinearPlus s
  rw [collinearPlus_transverse, (mem_glauber.1 hs).1] at h
  linarith

/-- For `p` collinear and `k` in the Glauber set with `b ≥ 2`, the exponent `0 + b` of the eikonal
term is not below the eikonal remainder exponent: the power counting does not let the eikonal
term dominate. -/
theorem not_collinearPlus_plus_add_minus_lt_eikonalRemainderExp_of_mem_glauber {s : Scaling}
    (hs : s ∈ glauber) (hb : 2 ≤ s.minus) :
    ¬ collinearPlus.plus + s.minus < collinearPlus.eikonalRemainderExp s :=
  not_plus_add_minus_lt_eikonalRemainderExp <| by
    rw [collinearPlus_transverse, collinearPlus_plus, (mem_glauber.1 hs).1]
    linarith

end Scaling

open Scaling

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
  {L : LightConeBasis B} {s t : Scaling} {Q : ℝ} {p k : ℝ → V}

section IsRefl

variable (hB : B.IsRefl)
include hB

/-- For a momentum `p` bounded by `t`, if the eikonal term is at least of order
`2 p⁺ k⁻ ≳ Q ^ 2 lam ^ (t⁺ + s⁻)` and `t⁺ + s⁻ < virtExp t`, then the virtuality of `p` is
negligible against the eikonal term, since `p² = O(Q ^ 2 lam ^ virtExp t)`. No bound on `k` is
needed beyond the lower bound on the eikonal term. -/
theorem isLittleO_bilinForm_self_two_mul_plus_mul_minus_of_isBigO (hp : HasScalingLE L t Q p)
    (heik : (fun lam => Q ^ 2 * lam ^ (t.plus + s.minus)) =O[𝓝[>] 0]
      fun lam => 2 * L.plus (p lam) * L.minus (k lam))
    (h : t.plus + s.minus < t.virtExp) :
    (fun lam => B (p lam) (p lam)) =o[𝓝[>] 0]
      fun lam => 2 * L.plus (p lam) * L.minus (k lam) :=
  (hp.isBigO_bilinForm_self hB).trans_isLittleO <|
    (IsLittleO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_lt _ h).trans_isBigO heik

/-- For a momentum `p` bounded by `t`, if the eikonal term is at least of order
`2 p⁺ k⁻ ≳ Q ^ 2 lam ^ (t⁺ + s⁻)` and `t⁺ + s⁻ ≤ virtExp t`, then the virtuality of `p` is at
most of the order of the eikonal term, since `p² = O(Q ^ 2 lam ^ virtExp t)`. No bound on `k` is
needed beyond the lower bound on the eikonal term. -/
theorem isBigO_bilinForm_self_two_mul_plus_mul_minus_of_isBigO (hp : HasScalingLE L t Q p)
    (heik : (fun lam => Q ^ 2 * lam ^ (t.plus + s.minus)) =O[𝓝[>] 0]
      fun lam => 2 * L.plus (p lam) * L.minus (k lam))
    (h : t.plus + s.minus ≤ t.virtExp) :
    (fun lam => B (p lam) (p lam)) =O[𝓝[>] 0]
      fun lam => 2 * L.plus (p lam) * L.minus (k lam) :=
  (hp.isBigO_bilinForm_self hB).trans <|
    (IsBigO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_le _ h).trans heik

/-- For momenta `p` of scaling `t` and `k` of scaling `s`, when `t⁺ + s⁻ < virtExp t` the
virtuality of `p` is negligible against the eikonal term: `p² = O(Q ^ 2 lam ^ virtExp t)` while
`2 p⁺ k⁻ ≍ Q ^ 2 lam ^ (t⁺ + s⁻)`. -/
theorem HasScaling.isLittleO_bilinForm_self_two_mul_plus_mul_minus
    (hp : HasScaling L t Q p) (hk : HasScaling L s Q k) (h : t.plus + s.minus < t.virtExp) :
    (fun lam => B (p lam) (p lam)) =o[𝓝[>] 0]
      fun lam => 2 * L.plus (p lam) * L.minus (k lam) :=
  isLittleO_bilinForm_self_two_mul_plus_mul_minus_of_isBigO hB hp.hasScalingLE
    (hp.isTheta_two_mul_plus_mul_minus hk).symm.isBigO h

/-- For momenta `p` of scaling `t` and `k` of scaling `s`, when `t⁺ + s⁻ ≤ virtExp t` the
virtuality of `p` is at most of the order of the eikonal term: `p² = O(Q ^ 2 lam ^ virtExp t)`
while `2 p⁺ k⁻ ≍ Q ^ 2 lam ^ (t⁺ + s⁻)`. -/
theorem HasScaling.isBigO_bilinForm_self_two_mul_plus_mul_minus
    (hp : HasScaling L t Q p) (hk : HasScaling L s Q k) (h : t.plus + s.minus ≤ t.virtExp) :
    (fun lam => B (p lam) (p lam)) =O[𝓝[>] 0]
      fun lam => 2 * L.plus (p lam) * L.minus (k lam) :=
  isBigO_bilinForm_self_two_mul_plus_mul_minus_of_isBigO hB hp.hasScalingLE
    (hp.isTheta_two_mul_plus_mul_minus hk).symm.isBigO h

/-- For `p` collinear to the plus direction and `k` soft, the virtuality of `p` is negligible
against the eikonal term: `p² = O(Q ^ 2 lam ^ 2)` while `2 p⁺ k⁻ ≍ Q ^ 2 lam`. -/
theorem HasScaling.isLittleO_bilinForm_self_two_mul_plus_mul_minus_of_soft
    (hp : HasScaling L collinearPlus Q p) (hk : HasScaling L soft Q k) :
    (fun lam => B (p lam) (p lam)) =o[𝓝[>] 0]
      fun lam => 2 * L.plus (p lam) * L.minus (k lam) :=
  hp.isLittleO_bilinForm_self_two_mul_plus_mul_minus hB hk (by norm_num)

/-- For `p` collinear to the plus direction and `k` ultrasoft, the virtuality of `p` is at most of
the order of the eikonal term: `p² = O(Q ^ 2 lam ^ 2)` and `2 p⁺ k⁻ ≍ Q ^ 2 lam ^ 2`. In contrast
with the soft case, where `p² = o(2 p⁺ k⁻)`, an off-shell `p` with `p² ≍ Q ^ 2 lam ^ 2` gives two
terms of the same order in `(p + k)² = p² + 2 p⁺ k⁻ + o(Q ^ 2 lam ^ 2)`. -/
theorem HasScaling.isBigO_bilinForm_self_two_mul_plus_mul_minus_of_ultrasoft
    (hp : HasScaling L collinearPlus Q p) (hk : HasScaling L ultrasoft Q k) :
    (fun lam => B (p lam) (p lam)) =O[𝓝[>] 0]
      fun lam => 2 * L.plus (p lam) * L.minus (k lam) :=
  hp.isBigO_bilinForm_self_two_mul_plus_mul_minus hB hk (by norm_num)

end IsRefl

section IsSymm

variable (hB : B.IsSymm) (htr : ∀ w ∈ L.transverse, B w w ≤ 0)
include hB htr

/-- The transverse parts of momenta bounded by the scalings `t` and `s` have scalar product
`p_T · k_T = O(Q ^ 2 lam ^ (t_T + s_T))`, by the Cauchy–Schwarz inequality
`(p_T · k_T)² ≤ (p_T · p_T) (k_T · k_T)` on the negative semidefinite transverse subspace. -/
theorem HasScalingLE.isBigO_bilinForm_transverseProj (hp : HasScalingLE L t Q p)
    (hk : HasScalingLE L s Q k) :
    (fun lam => B (L.transverseProj (p lam)) (L.transverseProj (k lam))) =O[𝓝[>] 0]
      fun lam => Q ^ 2 * lam ^ (t.transverse + s.transverse) := by
  refine IsBigO.of_pow two_ne_zero ?_
  simp only [Pi.pow_def]
  have hcs : (fun lam => B (L.transverseProj (p lam)) (L.transverseProj (k lam)) ^ 2) =O[𝓝[>] 0]
      fun lam => B (L.transverseProj (p lam)) (L.transverseProj (p lam)) *
        B (L.transverseProj (k lam)) (L.transverseProj (k lam)) :=
    isBigO_of_le _ fun lam => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (L.sq_bilinForm_le_mul_of_mem_transverse hB htr
        (L.isProj_transverseProj.map_mem _) (L.isProj_transverseProj.map_mem _)).trans
        (Real.le_norm_self _)
  refine (hcs.trans (hp.transverse.mul hk.transverse)).congr' .rfl ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  have hpow : lam ^ (2 * t.transverse) * lam ^ (2 * s.transverse) =
      (lam ^ (t.transverse + s.transverse)) ^ 2 := by
    rw [← Real.rpow_add hlam, ← Real.rpow_mul_natCast hlam.le]
    ring_nf
  rw [mul_pow, ← hpow]
  ring

/-- **The mixed-denominator lemma.** For a momentum `p` bounded by the scaling `t` and a
momentum `k` bounded by the scaling `s`, the mixed denominator minus the virtuality of `p`,
`(p + k)² - p²`, is the eikonal term up to a remainder bounded by the eikonal remainder exponent:
`(p + k)² - p² - 2 p⁺ k⁻ = O(Q ^ 2 lam ^ eikonalRemainderExp t s)`. -/
theorem HasScalingLE.isBigO_bilinForm_add_self_sub_bilinForm_self_sub_two_mul_plus_mul_minus
    (hp : HasScalingLE L t Q p) (hk : HasScalingLE L s Q k) :
    (fun lam => B (p lam + k lam) (p lam + k lam) - B (p lam) (p lam) -
        2 * L.plus (p lam) * L.minus (k lam)) =O[𝓝[>] 0]
      fun lam => Q ^ 2 * lam ^ t.eikonalRemainderExp s := by
  -- `R = 2 k⁺ p⁻ + 2 p_T · k_T + k²`, the non-eikonal terms of the identity
  -- `LightConeBasis.bilinForm_add_self_sub_bilinForm_self_eq`.
  have hR : (fun lam => B (p lam + k lam) (p lam + k lam) - B (p lam) (p lam) -
      2 * L.plus (p lam) * L.minus (k lam)) = fun lam =>
        2 * L.plus (k lam) * L.minus (p lam) +
          2 * B (L.transverseProj (p lam)) (L.transverseProj (k lam)) + B (k lam) (k lam) := by
    funext lam
    rw [L.bilinForm_add_self_sub_bilinForm_self_eq hB (p lam) (k lam)]
    ring
  rw [hR]
  exact (((hk.isBigO_two_mul_plus_mul_minus hp).trans
      (IsBigO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_le _
        (t.eikonalRemainderExp_le_plus_add_minus s))).add
    (((hp.isBigO_bilinForm_transverseProj hB htr hk).const_mul_left 2).trans
      (IsBigO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_le _
        (t.eikonalRemainderExp_le_transverse_add_transverse s)))).add
    ((hk.isBigO_bilinForm_self hB.isRefl).trans
      (IsBigO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_le _
        (t.eikonalRemainderExp_le_virtExp s)))

/-- **Eikonal dominance.** For a momentum `p` bounded by `t` and a momentum `k` bounded by `s`,
if the eikonal term is at least of order `2 p⁺ k⁻ ≳ Q ^ 2 lam ^ (t⁺ + s⁻)` and that exponent is
below the eikonal remainder exponent, then the mixed denominator minus the virtuality of `p` is
asymptotic to the eikonal term: `(p + k)² - p² ~ 2 p⁺ k⁻`. -/
theorem bilinForm_add_self_sub_bilinForm_self_isEquivalent_two_mul_plus_mul_minus_of_isBigO
    (hp : HasScalingLE L t Q p) (hk : HasScalingLE L s Q k)
    (heik : (fun lam => Q ^ 2 * lam ^ (t.plus + s.minus)) =O[𝓝[>] 0]
      fun lam => 2 * L.plus (p lam) * L.minus (k lam))
    (hts : t.plus + s.minus < t.eikonalRemainderExp s) :
    (fun lam => B (p lam + k lam) (p lam + k lam) - B (p lam) (p lam)) ~[𝓝[>] 0]
      fun lam => 2 * L.plus (p lam) * L.minus (k lam) := by
  have hR := (hp.isBigO_bilinForm_add_self_sub_bilinForm_self_sub_two_mul_plus_mul_minus hB htr
    hk).trans_isLittleO <|
      (IsLittleO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_lt _ hts).trans_isBigO heik
  exact (IsEquivalent.refl.add_isLittleO hR).congr_left
    (.of_forall fun lam => by simp only [Pi.add_apply]; ring)

/-- **Eikonal dominance** for momenta `p` of scaling `t` and `k` of scaling `s`: when
`t⁺ + s⁻` is below the eikonal remainder exponent, `(p + k)² - p² ~ 2 p⁺ k⁻`. -/
theorem HasScaling.bilinForm_add_self_sub_bilinForm_self_isEquivalent_two_mul_plus_mul_minus
    (hp : HasScaling L t Q p) (hk : HasScaling L s Q k)
    (hts : t.plus + s.minus < t.eikonalRemainderExp s) :
    (fun lam => B (p lam + k lam) (p lam + k lam) - B (p lam) (p lam)) ~[𝓝[>] 0]
      fun lam => 2 * L.plus (p lam) * L.minus (k lam) :=
  bilinForm_add_self_sub_bilinForm_self_isEquivalent_two_mul_plus_mul_minus_of_isBigO hB htr
    hp.hasScalingLE hk.hasScalingLE (hp.isTheta_two_mul_plus_mul_minus hk).symm.isBigO hts

/-! ### The soft and ultrasoft cases -/

/-- For `p` collinear to the plus direction and `k` soft, the mixed denominator minus the
virtuality of `p` is asymptotic to the eikonal term, `(p + k)² - p² ~ 2 p⁺ k⁻`. -/
theorem HasScaling.bilinForm_add_self_sub_bilinForm_self_isEquivalent_two_mul_plus_mul_minus_of_soft
    (hp : HasScaling L collinearPlus Q p) (hk : HasScaling L soft Q k) :
    (fun lam => B (p lam + k lam) (p lam + k lam) - B (p lam) (p lam)) ~[𝓝[>] 0]
      fun lam => 2 * L.plus (p lam) * L.minus (k lam) :=
  hp.bilinForm_add_self_sub_bilinForm_self_isEquivalent_two_mul_plus_mul_minus hB htr hk
    (by norm_num)

namespace HasScaling

/-- For `p` collinear to the plus direction and `k` ultrasoft, the mixed denominator minus the
virtuality of `p` is asymptotic to the eikonal term, `(p + k)² - p² ~ 2 p⁺ k⁻`. The mixed
denominator `(p + k)²` itself need not be: `p²` can be of the same order as `2 p⁺ k⁻`
(`HasScaling.isBigO_bilinForm_self_two_mul_plus_mul_minus_of_ultrasoft`). -/
theorem bilinForm_add_self_sub_bilinForm_self_isEquivalent_two_mul_plus_mul_minus_of_ultrasoft
    (hp : HasScaling L collinearPlus Q p) (hk : HasScaling L ultrasoft Q k) :
    (fun lam => B (p lam + k lam) (p lam + k lam) - B (p lam) (p lam)) ~[𝓝[>] 0]
      fun lam => 2 * L.plus (p lam) * L.minus (k lam) :=
  hp.bilinForm_add_self_sub_bilinForm_self_isEquivalent_two_mul_plus_mul_minus hB htr hk
    (by norm_num)

end HasScaling

/-- **Eikonal dominance of the mixed denominator.** For a momentum `p` bounded by `t` and a
momentum `k` bounded by `s`, if the eikonal term is at least of order
`2 p⁺ k⁻ ≳ Q ^ 2 lam ^ (t⁺ + s⁻)` and `t⁺ + s⁻` is below both the eikonal remainder exponent and
the virtuality exponent of `p`, then `(p + k)² ~ 2 p⁺ k⁻` along the family. -/
theorem bilinForm_add_self_isEquivalent_two_mul_plus_mul_minus_of_isBigO
    (hp : HasScalingLE L t Q p) (hk : HasScalingLE L s Q k)
    (heik : (fun lam => Q ^ 2 * lam ^ (t.plus + s.minus)) =O[𝓝[>] 0]
      fun lam => 2 * L.plus (p lam) * L.minus (k lam))
    (hts : t.plus + s.minus < t.eikonalRemainderExp s) (hv : t.plus + s.minus < t.virtExp) :
    (fun lam => B (p lam + k lam) (p lam + k lam)) ~[𝓝[>] 0]
      fun lam => 2 * L.plus (p lam) * L.minus (k lam) :=
  ((bilinForm_add_self_sub_bilinForm_self_isEquivalent_two_mul_plus_mul_minus_of_isBigO hB htr hp hk
    heik hts).add_isLittleO
    (isLittleO_bilinForm_self_two_mul_plus_mul_minus_of_isBigO hB.isRefl hp heik hv)).congr_left
    (.of_forall fun lam => by simp only [Pi.add_apply, sub_add_cancel])

/-- **Eikonal dominance of the mixed denominator** for momenta `p` of scaling `t` and `k` of
scaling `s`: when `t⁺ + s⁻` is below both the eikonal remainder exponent and the virtuality
exponent of `p`, `(p + k)² ~ 2 p⁺ k⁻` along the family. -/
theorem HasScaling.bilinForm_add_self_isEquivalent_two_mul_plus_mul_minus
    (hp : HasScaling L t Q p) (hk : HasScaling L s Q k)
    (hts : t.plus + s.minus < t.eikonalRemainderExp s) (hv : t.plus + s.minus < t.virtExp) :
    (fun lam => B (p lam + k lam) (p lam + k lam)) ~[𝓝[>] 0]
      fun lam => 2 * L.plus (p lam) * L.minus (k lam) :=
  bilinForm_add_self_isEquivalent_two_mul_plus_mul_minus_of_isBigO hB htr hp.hasScalingLE
    hk.hasScalingLE (hp.isTheta_two_mul_plus_mul_minus hk).symm.isBigO hts hv

/-- For `p` collinear to the plus direction and `k` soft, the mixed denominator itself is
asymptotic to the eikonal term, `(p + k)² ~ 2 p⁺ k⁻`. -/
theorem HasScaling.bilinForm_add_self_isEquivalent_two_mul_plus_mul_minus_of_soft
    (hp : HasScaling L collinearPlus Q p) (hk : HasScaling L soft Q k) :
    (fun lam => B (p lam + k lam) (p lam + k lam)) ~[𝓝[>] 0]
      fun lam => 2 * L.plus (p lam) * L.minus (k lam) :=
  hp.bilinForm_add_self_isEquivalent_two_mul_plus_mul_minus hB htr hk (by norm_num) (by norm_num)

end IsSymm


/-- For a momentum `p` bounded by `t` and a momentum `k` bounded by `s` whose transverse square
is at least of order `k_T · k_T ≳ Q ^ 2 lam ^ (2 s_T)`, with `2 s_T ≤ t⁺ + s⁻`, the transverse
square `k_T · k_T`, one of the terms of the remainder `R` of the mixed-denominator lemma, is not
negligible against the eikonal term `2 p⁺ k⁻` (provided `Q ≠ 0`): the eikonal term is
`O(Q ^ 2 lam ^ (t⁺ + s⁻))`. -/
theorem HasScalingLE.not_isLittleO_transverseProj_self_two_mul_plus_mul_minus
    (hp : HasScalingLE L t Q p) (hk : HasScalingLE L s Q k)
    (hT : (fun lam => Q ^ 2 * lam ^ (2 * s.transverse)) =O[𝓝[>] 0]
      fun lam => B (L.transverseProj (k lam)) (L.transverseProj (k lam)))
    (h : 2 * s.transverse ≤ t.plus + s.minus) (hQ : Q ≠ 0) :
    ¬ (fun lam => B (L.transverseProj (k lam)) (L.transverseProj (k lam))) =o[𝓝[>] 0]
      fun lam => 2 * L.plus (p lam) * L.minus (k lam) := by
  have hbig : (fun lam => 2 * L.plus (p lam) * L.minus (k lam)) =O[𝓝[>] 0]
      fun lam => B (L.transverseProj (k lam)) (L.transverseProj (k lam)) :=
    (hp.isBigO_two_mul_plus_mul_minus hk).trans <|
      (IsBigO.const_mul_rpow_const_mul_rpow_nhdsGT_zero_of_le _ h).trans hT
  have hne : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      B (L.transverseProj (k lam)) (L.transverseProj (k lam)) ≠ 0 := by
    filter_upwards [hT.eq_zero_imp, self_mem_nhdsWithin] with lam h0
      (hlam : 0 < lam) hz
    exact mul_ne_zero (pow_ne_zero 2 hQ) (Real.rpow_pos_of_pos hlam _).ne' (h0 hz)
  exact fun ho => ho.not_isBigO hne.frequently hbig

/-- For `p` bounded by the collinear scaling and `k` bounded by a Glauber scaling `(a, b, 1)` with
`b ≥ 2` and with `k_T · k_T ≳ Q ^ 2 lam ^ 2`, the transverse square `k_T · k_T`, one of the terms
of the remainder `R` of the mixed-denominator lemma, is not negligible against the eikonal term
`2 p⁺ k⁻` (provided `Q ≠ 0`): the eikonal term is `O(Q ^ 2 lam ^ b)`. -/
theorem HasScalingLE.not_isLittleO_transverseProj_self_two_mul_plus_mul_minus_of_mem_glauber
    (hp : HasScalingLE L collinearPlus Q p) (hk : HasScalingLE L s Q k) (hs : s ∈ glauber)
    (hT : (fun lam => Q ^ 2 * lam ^ (2 * s.transverse)) =O[𝓝[>] 0]
      fun lam => B (L.transverseProj (k lam)) (L.transverseProj (k lam)))
    (hb : 2 ≤ s.minus) (hQ : Q ≠ 0) :
    ¬ (fun lam => B (L.transverseProj (k lam)) (L.transverseProj (k lam))) =o[𝓝[>] 0]
      fun lam => 2 * L.plus (p lam) * L.minus (k lam) :=
  hp.not_isLittleO_transverseProj_self_two_mul_plus_mul_minus hk hT
    (by rw [(mem_glauber.1 hs).1, collinearPlus_plus]; linarith) hQ

end Infrared
end PerturbationTheory
end QFT
end EpsilonEridani
