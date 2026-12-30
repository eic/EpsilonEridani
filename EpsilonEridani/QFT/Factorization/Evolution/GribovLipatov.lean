/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.Analysis.Complex.RightHalfPlane
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.AnomalousDimension
public import EpsilonEridani.QFT.Factorization.Evolution.Reciprocity

/-!
# The one-loop non-singlet Regge trajectory and the Gribov-Lipatov relation

`EpsilonEridani.QFT.Factorization.Evolution.Reciprocity` derives reciprocity and the quantitative
Gribov-Lipatov bound for an abstract `ReggeTrajectory`, whose one analytic hypothesis is that the
spacelike anomalous dimension is Lipschitz in the spin with constant `lip < 1`. This file
constructs such a trajectory from QCD: the twist-two non-singlet quark trajectory at one loop,
whose spacelike anomalous dimension is the Mellin moment of the leading-order kernel `P_qq`.

## Normalisation

The anomalous dimension `gammaQQ` is normalised as the moments of the kernel,
`d f_N / d ln μ² = (α_s / 2π) γ_qq(N) f_N`. A `ReggeTrajectory` records instead the scaling
dimension `Δ(J) = J + 2 + γ(J)` of the twist-two operator of spin `J`, whose matrix elements scale
as `μ^(-γ(J))`. The two are related by

  `γ(J) = -(α_s / π) γ_qq(J)`,

which is `nonSingletSpacelikeAnomalousDim`. It vanishes at `J = 1`, where the operator is the
conserved quark-number current, and equals `(α_s / π) (4/3) C_F` at `J = 2`. This is the
normalisation in which the relation `γ_T(N) = γ_S(N - γ_T(N))` of `ReggeTrajectory.reciprocity` is
the reciprocity of Dokshitzer, Marchesini and Salam: both follow from
`γ_S(N) = f(N + γ_S(N)/2)` and `γ_T(N) = f(N - γ_T(N)/2)` with one function `f` for both
directions (Basso and Korchemsky).

## The Lipschitz hypothesis at weak coupling

The moment `γ_qq` is meromorphic with poles at the non-positive integers, so it is not Lipschitz on
all of `ℂ`. On every closed half-plane `a ≤ Re J` with `a > 0`, it is Lipschitz with constant
`K_a = |C_F| (2/a + 1/a² + 1/(a+1)²)` (`norm_gammaQQ_sub_le`). The trajectory
`nonSingletTrajectory c αs ha hweak` is `γ` precomposed with the nearest-point retraction
`EpsilonEridani.reRetraction a` onto that half-plane: its spacelike anomalous dimension is the
one-loop one on the half-plane (`nonSingletTrajectory_spacelikeAnomalousDim_of_le_re`) and is
Lipschitz on all of `ℂ` with constant `lip = (|α_s| / π) K_a`. The hypothesis `lip < 1` of
`ReggeTrajectory` is therefore an explicit weak-coupling condition. Shrinking `a` widens the
half-plane, so that it can contain a Mellin inversion contour `Re N = c` with `0 < c < 1` or a
margin to the left of the contour, at the price of a larger constant. For the half-plane
`1 ≤ Re J`, which contains every physical spin, `K_1 = (13/4) |C_F|`
(`coe_nonSingletTrajectory_lip_one`), and the condition reads `|α_s| · 13 |C_F| < 4π`; for
`C_F = 4/3` it reads `|α_s| < 3π/13 ≈ 0.72`.

The timelike anomalous dimension `γ_T(N)` reads the spacelike one at the shifted spin
`N - γ_T(N)`, which can leave the half-plane even when `N` does not: on the boundary `Re N = a`
at large `Im N`, `Re γ_qq(N) < 0` for `C_F > 0`, so for `α_s > 0` the spacelike `γ(N)`, and with
it `γ_T(N)` at first order, has positive real part. So `γ_T(N)` is the timelike anomalous
dimension that reciprocity assigns to the one-loop spacelike one, the solution of `γ = γ(N - γ)`
for the unretracted `γ`, only where `a ≤ Re (N - γ_T(N))` (`nonSingletTrajectory_reciprocity`);
elsewhere it is the timelike anomalous dimension of the retracted trajectory. Its term of first
order in `α_s` is the one-loop timelike anomalous dimension; its higher-order terms are those that
reciprocity alone generates from the one-loop spacelike input.

## Main definitions

* `nonSingletSpacelikeAnomalousDim c αs`: the one-loop non-singlet anomalous dimension
  `-(α_s / π) γ_qq` in the normalisation of a Regge trajectory.
* `nonSingletTrajectory c αs ha hweak`: the one-loop non-singlet twist-two Regge trajectory
  retracted onto the half-plane `a ≤ Re J`, for a coupling obeying the weak-coupling bound
  `hweak`.

## Main statements

* `norm_nonSingletSpacelikeAnomalousDim_sub_le`, `lipschitzOnWith_nonSingletSpacelikeAnomalousDim`:
  the Lipschitz bound on `a ≤ Re J`.
* `coe_nonSingletTrajectory_lip`, `coe_nonSingletTrajectory_lip_one`: the Lipschitz constant of
  the trajectory, and its value `(|α_s| / π) (13/4) |C_F|` at `a = 1`.
* `nonSingletTrajectory_spacelikeAnomalousDim_of_le_re`: the trajectory is the one-loop
  anomalous dimension on `a ≤ Re J`.
* `nonSingletTrajectory_reciprocity`: reciprocity instantiated at the one-loop trajectory,
  `γ_T(N) = γ(N - γ_T(N))` whenever `N - γ_T(N)` lies in the half-plane, so that `γ_T(N)` is the
  timelike anomalous dimension that reciprocity assigns to the one-loop spacelike one there.
* `nonSingletTrajectory_timelikeAnomalousDim_one`: when `a ≤ 1`, the timelike anomalous
  dimension also vanishes at `N = 1`.
* `norm_nonSingletTrajectory_timelike_sub_spacelike_le`: **Gribov-Lipatov at first order.** For
  `a ≤ Re N`, the trajectory's timelike anomalous dimension and the one-loop spacelike one differ
  by at most `(α_s / π)² K_a ‖γ_qq(N)‖ / (1 - lip)`, which is `O(α_s²)` as `α_s → 0` at
  fixed `N`. Where also `a ≤ Re (N - γ_T(N))`, so that `γ_T(N)` is the
  timelike anomalous dimension that reciprocity assigns to the one-loop spacelike one, this says
  the two agree at first order in the coupling.

That the timelike and spacelike anomalous dimensions need not coincide is witnessed by an affine
trajectory,
`ReggeTrajectory.affineTrajectory_half_timelikeAnomalousDim_one_ne_spacelikeAnomalousDim_one`.

## References

* V. N. Gribov and L. N. Lipatov, *e+e- pair annihilation and deep inelastic e p scattering in
  perturbation theory*, Sov. J. Nucl. Phys. 15 (1972) 675.
* Yu. L. Dokshitzer, G. Marchesini and G. P. Salam, *Revisiting parton evolution and the large-x
  limit*, Phys. Lett. B 634 (2006) 504, arXiv:hep-ph/0511302.
* B. Basso and G. P. Korchemsky, *Anomalous dimensions of high-spin operators beyond the leading
  order*, Nucl. Phys. B 775 (2007) 1, arXiv:hep-th/0612247.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open Complex QCD
open scoped Real NNReal

variable (c : ColorFactors)

/-! ### The one-loop non-singlet anomalous dimension -/

/-- The one-loop non-singlet spacelike anomalous dimension of the twist-two quark operators, in
the normalisation of a Regge trajectory: the shift `γ(J) = Δ(J) - J - 2` of the scaling dimension
of the operator of spin `J`, `γ(J) = -(α_s / π) γ_qq(J)`. -/
def nonSingletSpacelikeAnomalousDim (αs : ℝ) (J : ℂ) : ℂ :=
  -(αs / π) * gammaQQ c J

theorem nonSingletSpacelikeAnomalousDim_apply (αs : ℝ) (J : ℂ) :
    nonSingletSpacelikeAnomalousDim c αs J = -(αs / π) * gammaQQ c J :=
  (rfl)

/-- The conserved quark-number current has no anomalous dimension. -/
@[simp]
theorem nonSingletSpacelikeAnomalousDim_one (αs : ℝ) :
    nonSingletSpacelikeAnomalousDim c αs 1 = 0 := by
  simp [nonSingletSpacelikeAnomalousDim_apply]

/-- At spin two, `γ(2) = (α_s / π) (4/3) C_F`. -/
@[simp]
theorem nonSingletSpacelikeAnomalousDim_two (αs : ℝ) :
    nonSingletSpacelikeAnomalousDim c αs 2 = αs / π * (4 / 3 * c.cF) := by
  simp only [nonSingletSpacelikeAnomalousDim_apply, gammaQQ_two]
  ring

/-- The norm of the coupling prefactor `-(α_s / π)`. -/
private theorem norm_neg_ofReal_div_pi (αs : ℝ) : ‖-((αs : ℂ) / π)‖ = |αs| / π := by
  simp [abs_of_pos Real.pi_pos]

/-- The norm of the one-loop anomalous dimension is `|α_s| / π` times that of `γ_qq`. -/
theorem norm_nonSingletSpacelikeAnomalousDim (αs : ℝ) (J : ℂ) :
    ‖nonSingletSpacelikeAnomalousDim c αs J‖ = |αs| / π * ‖gammaQQ c J‖ := by
  rw [nonSingletSpacelikeAnomalousDim_apply, norm_mul, norm_neg_ofReal_div_pi]

/-- On the closed half-plane `a ≤ Re J`, `a > 0`, the one-loop anomalous dimension is Lipschitz
in the spin with constant `(|α_s| / π) |C_F| (2/a + 1/a² + 1/(a+1)²)`. -/
theorem norm_nonSingletSpacelikeAnomalousDim_sub_le (αs : ℝ) {a : ℝ} (ha : 0 < a) {J M : ℂ}
    (hJ : a ≤ J.re) (hM : a ≤ M.re) :
    ‖nonSingletSpacelikeAnomalousDim c αs J - nonSingletSpacelikeAnomalousDim c αs M‖ ≤
      |αs| / π * (|c.cF| * (2 / a + 1 / a ^ 2 + 1 / (a + 1) ^ 2)) * ‖J - M‖ := by
  rw [nonSingletSpacelikeAnomalousDim_apply, nonSingletSpacelikeAnomalousDim_apply, ← mul_sub,
    norm_mul, norm_neg_ofReal_div_pi, mul_assoc]
  gcongr
  exact norm_gammaQQ_sub_le c ha hJ hM

/-- The one-loop anomalous dimension is `(|α_s| / π) |C_F| (2/a + 1/a² + 1/(a+1)²)`-Lipschitz on
the closed half-plane `a ≤ Re J`, for `a > 0`. -/
theorem lipschitzOnWith_nonSingletSpacelikeAnomalousDim (αs : ℝ) {a : ℝ} (ha : 0 < a) :
    LipschitzOnWith
      (Real.toNNReal (|αs| / π * (|c.cF| * (2 / a + 1 / a ^ 2 + 1 / (a + 1) ^ 2))))
      (nonSingletSpacelikeAnomalousDim c αs) {J | a ≤ J.re} :=
  LipschitzOnWith.of_dist_le' fun J hJ M hM => by
    simpa [dist_eq_norm] using norm_nonSingletSpacelikeAnomalousDim_sub_le c αs ha hJ hM

/-! ### The one-loop non-singlet Regge trajectory -/

/-- The one-loop non-singlet twist-two Regge trajectory retracted onto the half-plane
`a ≤ Re J`, `a > 0`, at a coupling `αs` obeying the weak-coupling bound `hweak`.

Its spacelike anomalous dimension is `nonSingletSpacelikeAnomalousDim` on the half-plane
`a ≤ Re J` and is continued off it through the nearest-point retraction `reRetraction a`, which
keeps it Lipschitz on `ℂ` with the same constant `(|α_s| / π) |C_F| (2/a + 1/a² + 1/(a+1)²)`;
`hweak` is exactly the statement that this constant is below one. -/
def nonSingletTrajectory (αs : ℝ) {a : ℝ} (ha : 0 < a)
    (hweak : |αs| / π * (|c.cF| * (2 / a + 1 / a ^ 2 + 1 / (a + 1) ^ 2)) < 1) :
    ReggeTrajectory where
  twist := 2
  spacelikeAnomalousDim := nonSingletSpacelikeAnomalousDim c αs ∘ reRetraction a
  lip := Real.toNNReal (|αs| / π * (|c.cF| * (2 / a + 1 / a ^ 2 + 1 / (a + 1) ^ 2)))
  lipschitz := (lipschitzOnWith_nonSingletSpacelikeAnomalousDim c αs ha).comp_reRetraction
  lip_lt_one := by rwa [Real.toNNReal_lt_one]

variable {c} {αs a : ℝ} (ha : 0 < a)
  (hweak : |αs| / π * (|c.cF| * (2 / a + 1 / a ^ 2 + 1 / (a + 1) ^ 2)) < 1)

@[simp]
theorem nonSingletTrajectory_twist : (nonSingletTrajectory c αs ha hweak).twist = 2 :=
  (rfl)

/-- The Lipschitz constant of the trajectory is `(|α_s| / π) |C_F| (2/a + 1/a² + 1/(a+1)²)`. -/
@[simp]
theorem coe_nonSingletTrajectory_lip :
    ((nonSingletTrajectory c αs ha hweak).lip : ℝ) =
      |αs| / π * (|c.cF| * (2 / a + 1 / a ^ 2 + 1 / (a + 1) ^ 2)) :=
  Real.coe_toNNReal _ (by positivity)

/-- For the half-plane `1 ≤ Re J` the Lipschitz constant of the trajectory is
`(|α_s| / π) (13/4) |C_F|`, so that `hweak` is the weak-coupling condition
`|α_s| · 13 |C_F| < 4π`. -/
theorem coe_nonSingletTrajectory_lip_one
    (hweak : |αs| / π * (|c.cF| * (2 / 1 + 1 / 1 ^ 2 + 1 / (1 + 1) ^ 2)) < 1) :
    ((nonSingletTrajectory c αs one_pos hweak).lip : ℝ) = |αs| / π * (13 / 4 * |c.cF|) := by
  rw [coe_nonSingletTrajectory_lip]
  ring

/-- The trajectory's spacelike anomalous dimension is the one-loop anomalous dimension evaluated
at the retraction of the spin onto the half-plane `a ≤ Re J`. -/
theorem nonSingletTrajectory_spacelikeAnomalousDim :
    (nonSingletTrajectory c αs ha hweak).spacelikeAnomalousDim =
      nonSingletSpacelikeAnomalousDim c αs ∘ reRetraction a :=
  (rfl)

@[simp]
theorem nonSingletTrajectory_spacelikeAnomalousDim_apply (J : ℂ) :
    (nonSingletTrajectory c αs ha hweak).spacelikeAnomalousDim J =
      nonSingletSpacelikeAnomalousDim c αs (reRetraction a J) :=
  (rfl)

/-- On the half-plane `a ≤ Re J` the trajectory's spacelike anomalous dimension is the one-loop
non-singlet anomalous dimension. -/
theorem nonSingletTrajectory_spacelikeAnomalousDim_of_le_re {J : ℂ} (hJ : a ≤ J.re) :
    (nonSingletTrajectory c αs ha hweak).spacelikeAnomalousDim J =
      nonSingletSpacelikeAnomalousDim c αs J := by
  rw [nonSingletTrajectory_spacelikeAnomalousDim_apply, reRetraction_of_le_re hJ]

/-- **Reciprocity for the one-loop non-singlet trajectory.** The timelike anomalous dimension at
spin `N` is the one-loop spacelike anomalous dimension at the shifted spin `N - γ_T(N)`, whenever
that shifted spin lies in the half-plane `a ≤ Re J`. -/
theorem nonSingletTrajectory_reciprocity {N : ℂ}
    (hN : a ≤ (N - (nonSingletTrajectory c αs ha hweak).timelikeAnomalousDim N).re) :
    (nonSingletTrajectory c αs ha hweak).timelikeAnomalousDim N =
      nonSingletSpacelikeAnomalousDim c αs
        (N - (nonSingletTrajectory c αs ha hweak).timelikeAnomalousDim N) := by
  rw [← nonSingletTrajectory_spacelikeAnomalousDim_of_le_re ha hweak hN]
  exact (nonSingletTrajectory c αs ha hweak).reciprocity N

/-- When the half-plane `a ≤ Re J` contains `J = 1`, the timelike anomalous dimension of the
one-loop non-singlet trajectory vanishes at `N = 1`, as the spacelike one does: quark-number
conservation holds in both directions. -/
theorem nonSingletTrajectory_timelikeAnomalousDim_one (ha₁ : a ≤ 1) :
    (nonSingletTrajectory c αs ha hweak).timelikeAnomalousDim 1 = 0 :=
  (nonSingletTrajectory c αs ha hweak).timelikeAnomalousDim_eq_zero_iff.2
    (by rw [nonSingletTrajectory_spacelikeAnomalousDim_of_le_re ha hweak (by simpa using ha₁),
      nonSingletSpacelikeAnomalousDim_one])

/-- **The Gribov-Lipatov relation at first order.** On the half-plane `a ≤ Re N`, the timelike
anomalous dimension of the one-loop non-singlet trajectory differs from the one-loop spacelike one
by at most `(α_s / π)² K ‖γ_qq(N)‖ / (1 - lip)`, where `K = |C_F| (2/a + 1/a² + 1/(a+1)²)` and
`lip = (|α_s| / π) K`; at `a = 1`, `K = (13/4) |C_F|`.

Where also `a ≤ Re (N - γ_T(N))`, the trajectory's `γ_T(N)` is the timelike anomalous dimension
that reciprocity assigns to the one-loop spacelike one (`nonSingletTrajectory_reciprocity`), and
the bound says that the timelike and spacelike anomalous dimensions agree at first order in the
coupling and differ at most at second order.
Elsewhere `γ_T(N)` reads the retracted trajectory off the half-plane, and the bound is about that
retracted trajectory. -/
theorem norm_nonSingletTrajectory_timelike_sub_spacelike_le {N : ℂ} (hN : a ≤ N.re) :
    ‖(nonSingletTrajectory c αs ha hweak).timelikeAnomalousDim N -
        nonSingletSpacelikeAnomalousDim c αs N‖ ≤
      αs ^ 2 / π ^ 2 * (|c.cF| * (2 / a + 1 / a ^ 2 + 1 / (a + 1) ^ 2)) * ‖gammaQQ c N‖ /
        (1 - |αs| / π * (|c.cF| * (2 / a + 1 / a ^ 2 + 1 / (a + 1) ^ 2))) := by
  have h := (nonSingletTrajectory c αs ha hweak).norm_timelike_sub_spacelike_le_div N
  rw [nonSingletTrajectory_spacelikeAnomalousDim_of_le_re ha hweak hN,
    norm_nonSingletSpacelikeAnomalousDim, coe_nonSingletTrajectory_lip] at h
  refine h.trans_eq ?_
  rw [← sq_abs αs]
  ring

end Evolution
end Factorization
end QFT
end EpsilonEridani
