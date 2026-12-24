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
all of `ℂ`. On the closed half-plane `1 ≤ Re J`, which contains every physical spin and the
Mellin inversion contour, it is Lipschitz with constant `(13/4) |C_F|` (`norm_gammaQQ_sub_le` at
`a = 1`). The trajectory `nonSingletTrajectory` is `γ` precomposed with the nearest-point
retraction `EpsilonEridani.reRetraction 1` onto that half-plane: its spacelike anomalous dimension
is the one-loop one on the half-plane (`nonSingletTrajectory_spacelikeAnomalousDim_of_one_le_re`)
and is Lipschitz on all of `ℂ` with constant `lip = (|α_s| / π) (13/4) |C_F|`. The hypothesis
`lip < 1` of `ReggeTrajectory` is therefore the explicit weak-coupling condition
`|α_s| · 13 |C_F| < 4π`; for `C_F = 4/3` it reads `|α_s| < 3π/13 ≈ 0.72`.

The timelike anomalous dimension `γ_T(N)` reads the spacelike one at the shifted spin
`N - γ_T(N)`, which can leave the half-plane even when `N` does not: on the contour `Re N = 1` at
large `Im N`, `Re γ_qq(N) < 0` for `C_F > 0`, so for `α_s > 0` the spacelike `γ(N)`, and with it
`γ_T(N)` at first order, has positive real part. So `γ_T(N)` is the timelike anomalous dimension
that reciprocity assigns to the one-loop spacelike one, the solution of `γ = γ(N - γ)` for the
unretracted `γ`, only where `1 ≤ Re (N - γ_T(N))` (`nonSingletTrajectory_reciprocity`); elsewhere
it is the timelike anomalous dimension of the retracted trajectory. Its term of first order in
`α_s` is the one-loop timelike anomalous dimension; its higher-order terms are those that
reciprocity alone generates from the one-loop spacelike input.

## Main definitions

* `nonSingletSpacelikeAnomalousDim c αs`: the one-loop non-singlet anomalous dimension
  `-(α_s / π) γ_qq` in the normalisation of a Regge trajectory.
* `nonSingletTrajectory c αs hweak`: the one-loop non-singlet twist-two Regge trajectory, for a
  coupling obeying the weak-coupling bound `hweak`.

## Main statements

* `norm_nonSingletSpacelikeAnomalousDim_sub_le`, `lipschitzOnWith_nonSingletSpacelikeAnomalousDim`:
  the Lipschitz bound on `1 ≤ Re J`.
* `nonSingletTrajectory_spacelikeAnomalousDim_of_one_le_re`: the trajectory is the one-loop
  anomalous dimension on `1 ≤ Re J`.
* `nonSingletTrajectory_reciprocity`: reciprocity instantiated at the one-loop trajectory,
  `γ_T(N) = γ(N - γ_T(N))` whenever `N - γ_T(N)` lies in the half-plane, so that `γ_T(N)` is the
  timelike anomalous dimension that reciprocity assigns to the one-loop spacelike one there.
* `nonSingletTrajectory_timelikeAnomalousDim_one`: the timelike anomalous dimension also vanishes
  at `N = 1`.
* `norm_nonSingletTrajectory_timelike_sub_spacelike_le`: **Gribov-Lipatov at first order.** For
  `1 ≤ Re N`, the trajectory's timelike anomalous dimension and the one-loop spacelike one differ
  by at most a constant times `α_s²`. Where also `1 ≤ Re (N - γ_T(N))`, so that `γ_T(N)` is the
  timelike anomalous dimension that reciprocity assigns to the one-loop spacelike one, this says
  the two agree at first order in the coupling.

That the agreement does not persist beyond first order, already for an affine trajectory, is
`ReggeTrajectory.exists_timelikeAnomalousDim_ne_spacelikeAnomalousDim`.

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

/-- On the closed half-plane `1 ≤ Re J` the one-loop anomalous dimension is Lipschitz in the
spin with constant `(|α_s| / π) (13/4) |C_F|`. -/
theorem norm_nonSingletSpacelikeAnomalousDim_sub_le (αs : ℝ) {J M : ℂ} (hJ : 1 ≤ J.re)
    (hM : 1 ≤ M.re) :
    ‖nonSingletSpacelikeAnomalousDim c αs J - nonSingletSpacelikeAnomalousDim c αs M‖ ≤
      |αs| / π * (13 / 4 * |c.cF|) * ‖J - M‖ := by
  have h := norm_gammaQQ_sub_le c one_pos hJ hM
  rw [nonSingletSpacelikeAnomalousDim_apply, nonSingletSpacelikeAnomalousDim_apply, ← mul_sub,
    norm_mul, norm_neg_ofReal_div_pi]
  calc |αs| / π * ‖gammaQQ c J - gammaQQ c M‖
      ≤ |αs| / π * (|c.cF| * (2 / 1 + 1 / 1 ^ 2 + 1 / (1 + 1) ^ 2) * ‖J - M‖) := by gcongr
    _ = |αs| / π * (13 / 4 * |c.cF|) * ‖J - M‖ := by ring

/-- The one-loop anomalous dimension is `(|α_s| / π) (13/4) |C_F|`-Lipschitz on `1 ≤ Re J`. -/
theorem lipschitzOnWith_nonSingletSpacelikeAnomalousDim (αs : ℝ) :
    LipschitzOnWith (Real.toNNReal (|αs| / π * (13 / 4 * |c.cF|)))
      (nonSingletSpacelikeAnomalousDim c αs) {J | 1 ≤ J.re} := by
  refine LipschitzOnWith.of_dist_le_mul fun J hJ M hM => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  exact norm_nonSingletSpacelikeAnomalousDim_sub_le c αs hJ hM

/-! ### The one-loop non-singlet Regge trajectory -/

/-- The one-loop non-singlet twist-two Regge trajectory, at a coupling `αs` obeying the
weak-coupling bound `hweak`.

Its spacelike anomalous dimension is `nonSingletSpacelikeAnomalousDim` on the half-plane
`1 ≤ Re J` and is continued off it through the nearest-point retraction `reRetraction 1`, which
keeps it Lipschitz on `ℂ` with the same constant; `hweak` is exactly the statement that this
constant is below one. -/
def nonSingletTrajectory (αs : ℝ) (hweak : |αs| / π * (13 / 4 * |c.cF|) < 1) :
    ReggeTrajectory where
  twist := 2
  spacelikeAnomalousDim := nonSingletSpacelikeAnomalousDim c αs ∘ reRetraction 1
  lip := Real.toNNReal (|αs| / π * (13 / 4 * |c.cF|))
  lipschitz := (lipschitzOnWith_nonSingletSpacelikeAnomalousDim c αs).comp_reRetraction
  lip_lt_one := by rwa [Real.toNNReal_lt_one]

variable {c} {αs : ℝ} (hweak : |αs| / π * (13 / 4 * |c.cF|) < 1)

@[simp]
theorem nonSingletTrajectory_twist : (nonSingletTrajectory c αs hweak).twist = 2 :=
  (rfl)

/-- The Lipschitz constant of the trajectory is `(|α_s| / π) (13/4) |C_F|`. -/
@[simp]
theorem coe_nonSingletTrajectory_lip :
    ((nonSingletTrajectory c αs hweak).lip : ℝ) = |αs| / π * (13 / 4 * |c.cF|) :=
  Real.coe_toNNReal _ (by positivity)

/-- The trajectory's spacelike anomalous dimension is the one-loop anomalous dimension evaluated
at the retraction of the spin onto the half-plane `1 ≤ Re J`. -/
theorem nonSingletTrajectory_spacelikeAnomalousDim :
    (nonSingletTrajectory c αs hweak).spacelikeAnomalousDim =
      nonSingletSpacelikeAnomalousDim c αs ∘ reRetraction 1 :=
  (rfl)

@[simp]
theorem nonSingletTrajectory_spacelikeAnomalousDim_apply (J : ℂ) :
    (nonSingletTrajectory c αs hweak).spacelikeAnomalousDim J =
      nonSingletSpacelikeAnomalousDim c αs (reRetraction 1 J) :=
  (rfl)

/-- On the half-plane `1 ≤ Re J` the trajectory's spacelike anomalous dimension is the one-loop
non-singlet anomalous dimension. -/
theorem nonSingletTrajectory_spacelikeAnomalousDim_of_one_le_re {J : ℂ} (hJ : 1 ≤ J.re) :
    (nonSingletTrajectory c αs hweak).spacelikeAnomalousDim J =
      nonSingletSpacelikeAnomalousDim c αs J := by
  rw [nonSingletTrajectory_spacelikeAnomalousDim_apply, reRetraction_of_le_re hJ]

/-- **Reciprocity for the one-loop non-singlet trajectory.** The timelike anomalous dimension at
spin `N` is the one-loop spacelike anomalous dimension at the shifted spin `N - γ_T(N)`, whenever
that shifted spin lies in the half-plane `1 ≤ Re J`. -/
theorem nonSingletTrajectory_reciprocity {N : ℂ}
    (hN : 1 ≤ (N - (nonSingletTrajectory c αs hweak).timelikeAnomalousDim N).re) :
    (nonSingletTrajectory c αs hweak).timelikeAnomalousDim N =
      nonSingletSpacelikeAnomalousDim c αs
        (N - (nonSingletTrajectory c αs hweak).timelikeAnomalousDim N) := by
  rw [← nonSingletTrajectory_spacelikeAnomalousDim_of_one_le_re hweak hN]
  exact (nonSingletTrajectory c αs hweak).reciprocity N

/-- The timelike anomalous dimension of the one-loop non-singlet trajectory vanishes at `N = 1`,
as the spacelike one does: quark-number conservation holds in both directions. -/
@[simp]
theorem nonSingletTrajectory_timelikeAnomalousDim_one :
    (nonSingletTrajectory c αs hweak).timelikeAnomalousDim 1 = 0 :=
  (nonSingletTrajectory c αs hweak).timelikeAnomalousDim_eq_zero_of_spacelikeAnomalousDim_eq_zero
    (by rw [nonSingletTrajectory_spacelikeAnomalousDim_of_one_le_re hweak (by simp),
      nonSingletSpacelikeAnomalousDim_one])

/-- **The Gribov-Lipatov relation at first order.** On the half-plane `1 ≤ Re N`, the timelike
anomalous dimension of the one-loop non-singlet trajectory differs from the one-loop spacelike one
by at most `(α_s / π)² (13/4) |C_F| ‖γ_qq(N)‖ / (1 - lip)`.

Where also `1 ≤ Re (N - γ_T(N))`, the trajectory's `γ_T(N)` is the timelike anomalous dimension
that reciprocity assigns to the one-loop spacelike one (`nonSingletTrajectory_reciprocity`), and
the bound says that the timelike and spacelike anomalous dimensions agree at first order in the
coupling and differ at most at second order.
Elsewhere `γ_T(N)` reads the retracted trajectory off the half-plane, and the bound is about that
retracted trajectory. -/
theorem norm_nonSingletTrajectory_timelike_sub_spacelike_le {N : ℂ} (hN : 1 ≤ N.re) :
    ‖(nonSingletTrajectory c αs hweak).timelikeAnomalousDim N -
        nonSingletSpacelikeAnomalousDim c αs N‖ ≤
      αs ^ 2 / π ^ 2 * (13 / 4 * |c.cF|) * ‖gammaQQ c N‖ /
        (1 - |αs| / π * (13 / 4 * |c.cF|)) := by
  set T := nonSingletTrajectory c αs hweak
  have hS : T.spacelikeAnomalousDim N = nonSingletSpacelikeAnomalousDim c αs N :=
    nonSingletTrajectory_spacelikeAnomalousDim_of_one_le_re hweak hN
  have h₁ := T.norm_timelike_sub_spacelike_le N
  have h₂ := T.norm_timelikeAnomalousDim_le N
  rw [hS, coe_nonSingletTrajectory_lip] at h₁
  rw [hS, norm_nonSingletSpacelikeAnomalousDim, coe_nonSingletTrajectory_lip] at h₂
  set ℓ := |αs| / π * (13 / 4 * |c.cF|)
  have hℓ : 0 < 1 - ℓ := by linarith
  rw [le_div_iff₀ hℓ]
  have hsq : αs ^ 2 / π ^ 2 * (13 / 4 * |c.cF|) = ℓ * (|αs| / π) := by
    simp only [ℓ]
    rw [← sq_abs αs]
    ring
  rw [hsq]
  calc ‖T.timelikeAnomalousDim N - nonSingletSpacelikeAnomalousDim c αs N‖ * (1 - ℓ)
      ≤ ℓ * ‖T.timelikeAnomalousDim N‖ * (1 - ℓ) := by gcongr
    _ = ℓ * ((1 - ℓ) * ‖T.timelikeAnomalousDim N‖) := by ring
    _ ≤ ℓ * (|αs| / π) * ‖gammaQQ c N‖ := by
      rw [mul_assoc ℓ]
      gcongr

end Evolution
end Factorization
end QFT
end EpsilonEridani
