/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Mathematics.HarmonicSum.Basic
public import EpsilonEridani.Mathematics.MeasureTheory.Integral.IntervalIntegral.Basic
public import EpsilonEridani.QFT.Factorization.Evolution.Kernel.FlavorBlind
public import EpsilonEridani.QFT.QCD.Basic
import TauCeti.NumberTheory.Harmonic.Basic

/-!
# The leading-order splitting kernels

The four leading-order (Dokshitzer–Gribov–Lipatov–Altarelli–Parisi) splitting kernels of QCD,
written in the normal form `r(z) + p [1 / (1 - z)]₊ + d δ(1 - z)` of
`EpsilonEridani.QFT.Factorization.Evolution.KernelForm`. They are normalised to the coupling
`α_s / (2π)`, and `P_ab` is the kernel for finding parton `a` inside parton `b`:

* `P_qq(z) = C_F [2 [1/(1-z)]₊ - (1 + z) + (3/2) δ(1-z)]`;
* `P_gq(z) = C_F (1 + (1-z)²) / z`;
* `P_qg(z) = T_F (z² + (1-z)²)` per flavour, and `2 n_f` times this in the singlet sector;
* `P_gg(z) = 2 C_A [z [1/(1-z)]₊ + (1-z)/z + z (1-z)] + ((11/6) C_A - (2/3) n_f T_F) δ(1-z)`.

The colour factors `C_F`, `C_A`, `T_F` and the number of active flavours `n_f` are the fields of
`EpsilonEridani.QFT.QCD.ColorFactors`, never numerals, so the kernels can be evaluated at any
gauge group, or at points such as `C_F = C_A = 2 n_f T_F` that are not QCD.

The familiar forms `C_F [(1 + z²)/(1 - z)]₊` of `P_qq` and `2 C_A z [1/(1-z)]₊ + …` of `P_gg`
are theorems about the pairing with test functions (`pairing_pqq`, `pairing_pgg`), not definitions.
The Mellin moments are computed in closed form: at every real index in the half-line of
convergence for the three kernels whose moments are rational functions of `N`, and at natural
indices `N ≥ 1` for `P_qq` and `N ≥ 2` for `P_gg`, whose moments involve the harmonic numbers.
At `N = 1` and `N = 2` they give the conservation identities: quark number, `M[P_qq](1) = 0`,
and momentum, `M[P_qq](2) + M[P_gq](2) = 0` and `M[P_gg](2) + M[2 n_f P_qg](2) = 0`. These are
derived from the kernels and not imposed on them: the `n_f`-dependent delta coefficient of `P_gg`,
which is half the one-loop beta-function coefficient `β₀` (`pgg_deltaCoeff_eq_beta0_div_two`), is
what makes the second momentum identity hold.

## Main definitions

* `pqq`, `pgq`, `pqg`, `pgg`: the four leading-order kernels, for given colour factors.
* `pqgSinglet`: the singlet-normalised quark-in-gluon kernel `2 n_f P_qg`.
* `loKernelFormMatrix c`: the leading-order kernels in normal form as a matrix on the parton
  species, with the per-flavour kernels `P_qq`, `P_qg`, `P_gq` and `P_gg` in its four flavour-blind
  channels.
* `loKernelMatrix c`: the same matrix acting on test functions, entry by entry through
  `KernelForm.pairing`.

## Main results

* `pqq_plusCoeff_mul_inv_add_regular`, `integral_pqq_regular`: off `z = 1` the singular and
  regular parts of `P_qq` add up to `C_F (1 + z²)/(1 - z)`, and its delta coefficient is minus the
  integral of its regular part.
* `ae_nonneg_pqq`, `integrableOn_pqq_mul_one_sub`: the unregularised `C_F (1 + z²)/(1 - z)` is
  non-negative for `C_F ≥ 0`, and it is integrable on `(0, 1]` after multiplication by `1 - z`.
* `pairing_pqq`: `P_qq` is the plus distribution `C_F [(1 + z²)/(1 - z)]₊`.
* `forall_pairing_eq_pqq_iff`: up to the almost-everywhere class of its regular
  part, `P_qq` is the only kernel in normal form with a locally integrable regular part that acts
  as `C_F [(1 + z²)/(1 - z)]₊` on test functions.
* `pairing_pgg`: `P_gg` is `2 C_A [z [1/(1-z)]₊ + (1-z)/z + z (1-z)]` plus its delta term.
* `intervalIntegrable_pqq_regular_mul`, `intervalIntegrable_pgq_regular_mul`,
  `intervalIntegrable_pqg_regular_mul`, `intervalIntegrable_pqgSinglet_regular_mul`,
  `intervalIntegrable_pgg_regular_mul`: the test functions against which the regular parts of
  `P_qq`, `P_gq`, `P_qg`, `2 n_f P_qg` and `P_gg` are integrable;
  `intervalIntegrable_flavorBlindMatrix_loKernel_regular_mul` for the matrix on the species.
  `flavorBlindMatrix_loKernel_plusCoeff_eq_zero_of_ne`: only its diagonal entries have a plus part.
* `loKernelMatrix_apply_sub`: the leading-order kernels are subtractive on test functions `φ` and
  `ψ` for which `φ z / z` and `ψ z / z` are integrable on `[0, 1]`, which controls the small-`z`
  singularities of the regular parts, and, in the entries with a plus part, the integrals of the
  plus distribution converge. `loKernelMatrix_apply_mellinTestFunction_sub` is its form for the test
  functions of two densities, where the convergence of the plus integrals implies the integrability
  of `φ z / z` and `ψ z / z`.
* `commutesWithIntegral_loKernelMatrix`: the convolution with a leading-order kernel commutes with
  the integral of a family of densities where its integrals converge jointly.
* `locallyIntegrable_pqq_regular`, `locallyIntegrableOn_pgq_regular`,
  `locallyIntegrableOn_pgg_regular`: the regular parts of `P_qq`, `P_gq` and `P_gg` are locally
  integrable, on the whole line for `P_qq` and on `(0, ∞)` for the other two.
* `mellinDisConvergent_pqq_regular`, `mellinDisConvergent_pgq_regular`,
  `mellinDisConvergent_pqg_regular`, `mellinDisConvergent_pgg_regular`: the Mellin transforms of
  the regular parts converge on the half-plane `0 < Re N` for `P_qq` and `P_qg` and `1 < Re N` for
  `P_gq` and `P_gg`.
* `mellinDis_pqq_regular`, `mellinDis_pgq_regular`, `mellinDis_pqg_regular`,
  `mellinDis_pgg_regular`: the complex Mellin transforms of the regular parts in closed form.
* `moment_pgq`, `moment_pqg`, `moment_pqgSinglet`: the moments in closed form at every real
  index `N` for which the integral converges, as rational functions of `N`.
* `integral_pqq_regular_mul_rpow`, `integral_pgg_regular_mul_rpow`: the moments of the regular
  parts of `P_qq` and `P_gg` at every real index for which the integral converges, as sums of
  reciprocals.
* `integral_pqq_regular_mul_pow`, `integral_pgg_regular_mul_pow`: their natural-index cases.
* `moment_pqq`, `moment_pgg`: the moments in closed form at natural indices `N ≥ 1` for `P_qq`
  and `N ≥ 2` for `P_gg`, in terms of the harmonic numbers `S₁(N) = H_N`.
* `pgg_deltaCoeff_eq_beta0_div_two`: the delta coefficient of `P_gg` is `β₀ / 2`.
* `moment_pqq_one`: quark-number conservation.
* `moment_pqq_add_one_sub_moment_pqq`, `moment_pqq_add_one_le`, `moment_pqq_add_one_lt`,
  `moment_pqq_antitone`, `moment_pqq_strictAnti`: for `C_F > 0` the natural moments of `P_qq`
  decrease strictly with the index.
* `moment_pqq_neg`, `moment_pqq_eq_zero_iff`: for `C_F > 0` every natural moment beyond quark
  number is negative, and for `C_F ≠ 0` quark number is the only natural moment that vanishes.
* `moment_pqq_two_add_moment_pgq_two_eq_zero`,
  `moment_pgg_two_add_moment_pqgSinglet_two_eq_zero`: momentum conservation in the quark and the
  gluon column.

## References

* V. N. Gribov and L. N. Lipatov, *Deep inelastic e p scattering in perturbation theory*,
  Sov. J. Nucl. Phys. 15 (1972) 438.
* G. Altarelli and G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126 (1977)
  298.
* Yu. L. Dokshitzer, *Calculation of the structure functions for deep inelastic scattering and
  e⁺e⁻ annihilation by perturbation theory in quantum chromodynamics*, Sov. Phys. JETP 46 (1977)
  641.
* R. K. Ellis, W. J. Stirling and B. R. Webber, *QCD and Collider Physics*, Cambridge University
  Press (1996), §4.3.
* F. J. Yndurain, *The Theory of Quark and Gluon Interactions*, 4th ed., Springer (2006), ch. 4.
-/

public section

namespace EpsilonEridani
namespace QFT
namespace Factorization
namespace Evolution

open MeasureTheory QCD Set TopologicalSpace
open scoped Distributions

variable (c : ColorFactors)

/-! ### The four kernels -/

/-- The leading-order quark-to-quark kernel
`P_qq(z) = C_F [2 [1/(1-z)]₊ - (1 + z) + (3/2) δ(1-z)]`. -/
noncomputable def pqq : KernelForm :=
  ⟨fun z => -c.cF * (1 + z), 2 * c.cF, 3 / 2 * c.cF⟩

/-- The leading-order gluon-in-quark kernel `P_gq(z) = C_F (1 + (1-z)²) / z`. It has no plus or
delta part. Its `1 / z` singularity makes the integral defining the moments converge only for
`N > 1`; at smaller `N` the moment takes the junk value of the Bochner integral. -/
noncomputable def pgq : KernelForm :=
  ⟨fun z => c.cF * (1 + (1 - z) ^ 2) / z, 0, 0⟩

/-- The leading-order quark-in-gluon kernel per flavour, `P_qg(z) = T_F (z² + (1-z)²)`. -/
noncomputable def pqg : KernelForm :=
  ⟨fun z => c.tF * (z ^ 2 + (1 - z) ^ 2), 0, 0⟩

/-- The singlet-normalised quark-in-gluon kernel `2 n_f P_qg`: a gluon splits into each of the
`n_f` active quark flavours and their antiquarks. -/
noncomputable def pqgSinglet : KernelForm :=
  (2 * c.nF) • pqg c

/-- The leading-order gluon-to-gluon kernel
`P_gg(z) = 2 C_A [z [1/(1-z)]₊ + (1-z)/z + z (1-z)] + ((11/6) C_A - (2/3) n_f T_F) δ(1-z)`,
in normal form through `z [1/(1-z)]₊ = [1/(1-z)]₊ - 1` (`pairing_pgg`). The `(1-z)/z` term of its
regular part makes the integral defining the moments converge only for `N > 1`, as for `P_gq`;
at smaller `N` the moment takes the junk value of the Bochner integral. -/
noncomputable def pgg : KernelForm :=
  ⟨fun z => 2 * c.cA * (-1 + (1 - z) / z + z * (1 - z)), 2 * c.cA,
    11 / 6 * c.cA - 2 / 3 * c.nF * c.tF⟩

/-- The leading-order splitting kernels in the basis `(Σ, g)`. The upper right entry includes
the quark and antiquark multiplicity `2 n_f`. -/
noncomputable def loSingletKernelMatrix : Matrix (Fin 2) (Fin 2) KernelForm :=
  !![pqq c, pqgSinglet c; pgq c, pgg c]

/-- The entries of the singlet kernel matrix in daughter-by-parent order. -/
@[simp]
theorem loSingletKernelMatrix_def :
    loSingletKernelMatrix c = !![pqq c, pqgSinglet c; pgq c, pgg c] :=
  (rfl)

@[simp]
theorem pqq_regular : (pqq c).regular = fun z => -c.cF * (1 + z) :=
  (rfl)

/-- The coefficient of `[1/(1-z)]₊` in `P_qq` is `2 C_F`: the soft singularity of gluon
emission off a quark is weighted by the colour charge of the quark. -/
@[simp]
theorem pqq_plusCoeff : (pqq c).plusCoeff = 2 * c.cF :=
  (rfl)

@[simp]
theorem pqq_deltaCoeff : (pqq c).deltaCoeff = 3 / 2 * c.cF :=
  (rfl)

@[simp]
theorem pgq_regular : (pgq c).regular = fun z => c.cF * (1 + (1 - z) ^ 2) / z :=
  (rfl)

@[simp]
theorem pgq_plusCoeff : (pgq c).plusCoeff = 0 :=
  (rfl)

@[simp]
theorem pgq_deltaCoeff : (pgq c).deltaCoeff = 0 :=
  (rfl)

@[simp]
theorem pqg_regular : (pqg c).regular = fun z => c.tF * (z ^ 2 + (1 - z) ^ 2) :=
  (rfl)

/-- The regular part of the quark-in-gluon kernel is continuous, including at the endpoints. -/
theorem continuous_pqg_regular : Continuous (pqg c).regular := by
  rw [pqg_regular]
  fun_prop

@[simp]
theorem pqg_plusCoeff : (pqg c).plusCoeff = 0 :=
  (rfl)

@[simp]
theorem pqg_deltaCoeff : (pqg c).deltaCoeff = 0 :=
  (rfl)

/-- The singlet-normalised quark-in-gluon kernel is `2 n_f` times the per-flavour one. Conflating
the two breaks the gluon-column momentum identity by exactly this factor. -/
theorem pqgSinglet_def : pqgSinglet c = (2 * c.nF) • pqg c :=
  (rfl)

/-- The regular part of the singlet-normalised `P_qg` is `2 n_f T_F (z² + (1-z)²)`. -/
@[simp]
theorem pqgSinglet_regular :
    (pqgSinglet c).regular = fun z => 2 * c.nF * c.tF * (z ^ 2 + (1 - z) ^ 2) := by
  funext z
  simp only [pqgSinglet_def, KernelForm.smul_regular, pqg_regular]
  ring

/-- The singlet-normalised `P_qg` has no plus part: quark-pair emission has no soft `z → 1`
singularity. -/
@[simp]
theorem pqgSinglet_plusCoeff : (pqgSinglet c).plusCoeff = 0 := by
  simp [pqgSinglet_def]

/-- The singlet-normalised `P_qg` has no delta part. -/
@[simp]
theorem pqgSinglet_deltaCoeff : (pqgSinglet c).deltaCoeff = 0 := by
  simp [pqgSinglet_def]

@[simp]
theorem pgg_regular :
    (pgg c).regular = fun z => 2 * c.cA * (-1 + (1 - z) / z + z * (1 - z)) :=
  (rfl)

/-- The coefficient of `[1/(1-z)]₊` in `P_gg` is `2 C_A`: the soft singularity of gluon
emission off a gluon is weighted by the colour charge of the gluon. -/
@[simp]
theorem pgg_plusCoeff : (pgg c).plusCoeff = 2 * c.cA :=
  (rfl)

@[simp]
theorem pgg_deltaCoeff : (pgg c).deltaCoeff = 11 / 6 * c.cA - 2 / 3 * c.nF * c.tF :=
  (rfl)

/-- The coefficient of `δ(1-z)` in `P_gg` is half the one-loop beta-function coefficient,
`β₀ / 2 = (11/6) C_A - (2/3) n_f T_F`. This is what makes the gluon-column momentum identity
`moment_pgg_two_add_moment_pqgSinglet_two_eq_zero` hold: the virtual term of `P_gg` carries the same
gluon self-energy that drives the running of `α_s`. -/
theorem pgg_deltaCoeff_eq_beta0_div_two : (pgg c).deltaCoeff = beta0 c / 2 := by
  rw [pgg_deltaCoeff, beta0]
  ring

/-! ### The unregularised forms -/

/-- The regular part `-C_F (1 + z)` of `P_qq` is continuous, hence bounded on `[0, 1]`, so it is
integrable against every function integrable on `[0, 1]`. -/
theorem intervalIntegrable_pqq_regular_mul {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume 0 1) :
    IntervalIntegrable (fun z => (pqq c).regular z * φ z) volume 0 1 := by
  simpa only [pqq_regular] using hφ.continuousOn_mul (g := fun z => -c.cF * (1 + z)) (by fun_prop)

/-- The regular part `C_F (1 + (1 - z)²) / z` of `P_gq` is integrable against every `φ` for which
`φ z / z` is integrable on `[0, 1]`. -/
theorem intervalIntegrable_pgq_regular_mul {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun z => φ z / z) volume 0 1) :
    IntervalIntegrable (fun z => (pgq c).regular z * φ z) volume 0 1 :=
  (hφ.continuousOn_mul (g := fun z => c.cF * (1 + (1 - z) ^ 2)) (by fun_prop)).congr
    fun z _ => by simp only [pgq_regular]; ring

/-- The regular part `T_F (z² + (1 - z)²)` of `P_qg` is continuous, hence bounded on `[0, 1]`, so
it is integrable against every function integrable on `[0, 1]`. -/
theorem intervalIntegrable_pqg_regular_mul {φ : ℝ → ℝ} (hφ : IntervalIntegrable φ volume 0 1) :
    IntervalIntegrable (fun z => (pqg c).regular z * φ z) volume 0 1 :=
  hφ.continuousOn_mul (continuous_pqg_regular c).continuousOn

/-- The regular part `2 n_f T_F (z² + (1 - z)²)` of `2 n_f P_qg` is, like that of `P_qg`,
integrable against every function integrable on `[0, 1]`. -/
theorem intervalIntegrable_pqgSinglet_regular_mul {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable φ volume 0 1) :
    IntervalIntegrable (fun z => (pqgSinglet c).regular z * φ z) volume 0 1 := by
  simpa only [pqgSinglet_def, KernelForm.smul_regular, mul_assoc] using
    (intervalIntegrable_pqg_regular_mul c hφ).const_mul (2 * c.nF)

/-- The regular part `2 C_A (-1 + (1 - z) / z + z (1 - z))` of `P_gg` is integrable against every
`φ` for which `φ z / z` is integrable on `[0, 1]`. -/
theorem intervalIntegrable_pgg_regular_mul {φ : ℝ → ℝ}
    (hφz : IntervalIntegrable (fun z => φ z / z) volume 0 1) :
    IntervalIntegrable (fun z => (pgg c).regular z * φ z) volume 0 1 :=
  have hφ : IntervalIntegrable φ volume 0 1 := hφz.of_div_id
  ((hφ.continuousOn_mul (g := fun z => 2 * c.cA * (-1 + z * (1 - z))) (by fun_prop)).add
    (hφz.continuousOn_mul (g := fun z => 2 * c.cA * (1 - z)) (by fun_prop))).congr
    fun z _ => by simp only [pgg_regular]; ring

/-- The regular part of every entry of the leading-order kernel matrix on the parton species is
integrable against every `φ` for which `φ z / z` is integrable on `[0, 1]`. -/
theorem intervalIntegrable_flavorBlindMatrix_loKernel_regular_mul {Flavor : Type}
    [DecidableEq Flavor] (s t : Particles.Parton.Species Flavor) {φ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun z => φ z / z) volume 0 1) :
    IntervalIntegrable (fun z => Particles.Parton.Species.flavorBlindMatrix (pqq c).regular
      (pqg c).regular (pgq c).regular (pgg c).regular s t z * φ z) volume 0 1 :=
  Particles.Parton.Species.flavorBlindMatrix_induction
    (p := fun r : ℝ → ℝ => IntervalIntegrable (fun z => r z * φ z) volume 0 1) (by simp)
    (intervalIntegrable_pqq_regular_mul c hφ.of_div_id)
    (intervalIntegrable_pqg_regular_mul c hφ.of_div_id) (intervalIntegrable_pgq_regular_mul c hφ)
    (intervalIntegrable_pgg_regular_mul c hφ) s t

/-- An off-diagonal entry of the leading-order kernel matrix on the species has no plus part. -/
theorem flavorBlindMatrix_loKernel_plusCoeff_eq_zero_of_ne {Flavor : Type} [DecidableEq Flavor]
    {s t : Particles.Parton.Species Flavor} (h : s ≠ t) :
    Particles.Parton.Species.flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff
      (pgq c).plusCoeff (pgg c).plusCoeff s t = 0 := by
  cases s <;> cases t <;> simp_all [pqg_plusCoeff, pgq_plusCoeff]

/-- The regular part `-C_F (1 + z)` of `P_qq` is continuous, hence locally integrable on the
whole real line. -/
theorem locallyIntegrable_pqq_regular : LocallyIntegrable (pqq c).regular := by
  rw [pqq_regular]
  exact (by fun_prop : Continuous fun z : ℝ => -c.cF * (1 + z)).locallyIntegrable

/-- The regular part `C_F (1 + (1 - z)²) / z` of `P_gq` is continuous away from `z = 0`, hence
locally integrable on `(0, ∞)`. -/
theorem locallyIntegrableOn_pgq_regular : LocallyIntegrableOn (pgq c).regular (Set.Ioi 0) := by
  have h : ∀ z ∈ Set.Ioi (0 : ℝ), z ≠ 0 := fun z hz => ne_of_gt hz
  rw [pgq_regular]
  exact (by fun_prop (disch := assumption) : ContinuousOn
    (fun z : ℝ => c.cF * (1 + (1 - z) ^ 2) / z) (Set.Ioi 0)).locallyIntegrableOn measurableSet_Ioi

/-- The regular part `2 C_A (-1 + (1 - z) / z + z (1 - z))` of `P_gg` is continuous away from
`z = 0`, hence locally integrable on `(0, ∞)`. -/
theorem locallyIntegrableOn_pgg_regular : LocallyIntegrableOn (pgg c).regular (Set.Ioi 0) := by
  have h : ∀ z ∈ Set.Ioi (0 : ℝ), z ≠ 0 := fun z hz => ne_of_gt hz
  rw [pgg_regular]
  exact (by fun_prop (disch := assumption) : ContinuousOn
    (fun z : ℝ => 2 * c.cA * (-1 + (1 - z) / z + z * (1 - z))) (Set.Ioi 0)).locallyIntegrableOn
    measurableSet_Ioi

/-! ### The kernel matrix on the parton species -/

section Species

open Matrix Particles.Parton Particles.Parton.Species
open EpsilonEridani.QFT.Factorization.Convolution

variable {Flavor : Type} [DecidableEq Flavor]

/-- The leading-order splitting kernels in normal form, as a matrix on the parton species: `P_qq`
between a quark (or antiquark) and itself, the per-flavour `P_qg` from the gluon to each quark and
antiquark, `P_gq` from each quark and antiquark to the gluon, `P_gg` from the gluon to itself, and
zero between different quark species. The entry in row `s` and column `t` is the kernel for finding
`s` inside `t`. -/
noncomputable def loKernelFormMatrix : Matrix (Species Flavor) (Species Flavor) KernelForm :=
  flavorBlindMatrix (pqq c) (pqg c) (pgq c) (pgg c)

/-- Unfolding lemma for `loKernelFormMatrix`, whose body is not exposed. -/
theorem loKernelFormMatrix_def :
    loKernelFormMatrix (Flavor := Flavor) c = flavorBlindMatrix (pqq c) (pqg c) (pgq c) (pgg c) :=
  (rfl)

/-- The leading-order splitting-kernel matrix on the parton species, acting on test functions: its
entries are those of `loKernelFormMatrix`, each acting by `KernelForm.pairing`. -/
noncomputable def loKernelMatrix :
    Matrix (Species Flavor) (Species Flavor) CoefficientFunctional :=
  (loKernelFormMatrix c).map KernelForm.pairing

/-- Pairing the entries of the leading-order kernels in normal form gives the matrix
`loKernelMatrix` of the leading-order evolution equation. -/
@[simp]
theorem map_pairing_loKernelFormMatrix :
    (loKernelFormMatrix (Flavor := Flavor) c).map KernelForm.pairing = loKernelMatrix c :=
  (rfl)

/-- Pairing the entries of the transposed leading-order kernels in normal form gives the transpose
of `loKernelMatrix`, the matrix of the leading-order timelike evolution equation. -/
@[simp]
theorem map_pairing_transpose_loKernelFormMatrix :
    (loKernelFormMatrix (Flavor := Flavor) c)ᵀ.map KernelForm.pairing = (loKernelMatrix c)ᵀ := by
  rw [Matrix.transpose_map, map_pairing_loKernelFormMatrix]

/-- The leading-order kernel matrix in channel form: the flavour-blind matrix of the kernels `P_qq`,
`P_qg`, `P_gq`, `P_gg`, each acting on test functions by `KernelForm.pairing`. -/
theorem loKernelMatrix_eq_flavorBlindMatrix :
    loKernelMatrix (Flavor := Flavor) c =
      flavorBlindMatrix (pqq c).pairing (pqg c).pairing (pgq c).pairing (pgg c).pairing := by
  rw [← map_pairing_loKernelFormMatrix, loKernelFormMatrix_def,
    map_flavorBlindMatrix _ _ _ _ KernelForm.pairing_zero]

/-- Every entry of the leading-order kernel matrix depends only on the values of the test function
on `(0, 1]`. -/
theorem dependsOn_loKernelMatrix (s t : Species Flavor) :
    DependsOn (loKernelMatrix c s t) (Ioc 0 1) := by
  rw [loKernelMatrix_eq_flavorBlindMatrix]
  exact dependsOn_flavorBlindMatrix_pairing _ _ _ _ s t

/-- Every entry of the leading-order kernel matrix is homogeneous on arbitrary test functions. -/
@[simp]
theorem loKernelMatrix_apply_smul (s t : Species Flavor) (a : ℝ) (φ : ℝ → ℝ) :
    loKernelMatrix c s t (a • φ) = a * loKernelMatrix c s t φ := by
  rw [loKernelMatrix_eq_flavorBlindMatrix]
  exact flavorBlindMatrix_pairing_apply_smul _ _ _ _ s t a φ

/-- An entry of the leading-order kernel matrix is subtractive on test functions `φ` for which
`φ z / z` is integrable on `[0, 1]`, provided that the entry has no plus part, as for `P_qg` and
`P_gq`, or the integrands of both test functions against `[1 / (1 - z)]₊` converge. -/
theorem loKernelMatrix_apply_sub (s t : Species Flavor) {φ ψ : ℝ → ℝ}
    (hφ : IntervalIntegrable (fun z => φ z / z) volume 0 1)
    (hψ : IntervalIntegrable (fun z => ψ z / z) volume 0 1)
    (hplus : flavorBlindMatrix (pqq c).plusCoeff (pqg c).plusCoeff (pgq c).plusCoeff
        (pgg c).plusCoeff s t = 0 ∨
      IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1 ∧
        IntervalIntegrable (fun z => (1 - z)⁻¹ * (ψ z - ψ 1)) volume 0 1) :
    loKernelMatrix c s t (φ - ψ) = loKernelMatrix c s t φ - loKernelMatrix c s t ψ := by
  rw [loKernelMatrix_eq_flavorBlindMatrix]
  exact flavorBlindMatrix_pairing_apply_sub s t
    (intervalIntegrable_flavorBlindMatrix_loKernel_regular_mul c s t hφ)
    (intervalIntegrable_flavorBlindMatrix_loKernel_regular_mul c s t hψ) hplus

/-- Every entry of the leading-order kernel matrix is subtractive on the test functions at
`0 < x ≤ 1` of two densities for which the integral of the plus distribution `[1 / (1 - z)]₊` in
the convolution converges; the remaining integrals then converge as well. -/
theorem loKernelMatrix_apply_mellinTestFunction_sub (s t : Species Flavor) {f g : ℝ → ℝ} {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1)
    (hf : IntervalIntegrable
      (fun z => (1 - z)⁻¹ * (Convolution.mellinTestFunction f x z - f x)) volume 0 1)
    (hg : IntervalIntegrable
      (fun z => (1 - z)⁻¹ * (Convolution.mellinTestFunction g x z - g x)) volume 0 1) :
    loKernelMatrix c s t
        (Convolution.mellinTestFunction f x - Convolution.mellinTestFunction g x) =
      loKernelMatrix c s t (Convolution.mellinTestFunction f x) -
        loKernelMatrix c s t (Convolution.mellinTestFunction g x) := by
  rw [← Convolution.mellinTestFunction_one f hx.2] at hf
  rw [← Convolution.mellinTestFunction_one g hx.2] at hg
  exact loKernelMatrix_apply_sub c s t
    (Convolution.intervalIntegrable_mellinTestFunction_div hx.1
      (intervalIntegrable_of_plusOneMinus_integrand hf))
    (Convolution.intervalIntegrable_mellinTestFunction_div hx.1
      (intervalIntegrable_of_plusOneMinus_integrand hg)) (Or.inr ⟨hf, hg⟩)

/-- The leading-order kernels in the row `i` commute with the integral over `a` of the test
functions at `0 < x ≤ 1` of a family `gₐ` of density vectors, when `gₐ x` is integrable in `a` and,
for `x < 1`, the test functions of the other components and the integrand of `[1 / (1 - z)]₊` for
the component `i` are integrable in `(a, z)`. -/
theorem commutesWithIntegral_loKernelMatrix {κ : Type*} [MeasurableSpace κ] {ν : Measure κ}
    [SFinite ν] {g : κ → Species Flavor → ℝ → ℝ} {i : Species Flavor} {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) (h1 : ∀ j, Integrable (fun a => g a j x) ν)
    (hg : ∀ j ≠ i, x < 1 → Integrable (fun p : κ × ℝ => mellinTestFunction (g p.1 j) x p.2)
      (ν.prod (volume.restrict (Ioc 0 1))))
    (hplus : x < 1 → Integrable (fun p : κ × ℝ => (1 - p.2)⁻¹ *
      (mellinTestFunction (g p.1 i) x p.2 - g p.1 i x)) (ν.prod (volume.restrict (Ioc 0 1))))
    (j : Species Flavor) : CoefficientFunctional.CommutesWithIntegral (loKernelMatrix c i j) ν
      fun a => mellinTestFunction (g a j) x := by
  have hne : ∀ z ∈ Icc x 1, z ≠ 0 := fun z hz => (hx.1.trans_le hz.1).ne'
  have hj (hx1 : x < 1) : Integrable (fun p : κ × ℝ => mellinTestFunction (g p.1 j) x p.2)
      (ν.prod (volume.restrict (Ioc 0 1))) := by
    rcases eq_or_ne j i with rfl | h
    · exact integrable_of_integrable_plusOneMinus_integrand
        (φ := fun a => mellinTestFunction (g a j) x)
        (by simpa only [mellinTestFunction_one _ hx.2] using h1 j)
        (by simpa only [mellinTestFunction_one _ hx.2] using hplus hx1)
    · exact hg j h hx1
  have hc : ContinuousOn (flavorBlindMatrix (pqq c).regular (pqg c).regular (pgq c).regular
      (pgg c).regular i j) (Icc x 1) := by
    refine flavorBlindMatrix_induction (p := fun r : ℝ → ℝ => ContinuousOn r (Icc x 1))
      continuousOn_const ?_ (continuous_pqg_regular c).continuousOn ?_ ?_ i j <;>
      simp only [pqq_regular, pgq_regular, pgg_regular] <;> fun_prop (disch := assumption)
  rw [loKernelMatrix_eq_flavorBlindMatrix]
  exact commutesWithIntegral_flavorBlindMatrix_pairing i j hx.2 (h1 j)
    (fun hx1 => integrable_mul_mellinTestFunction_of_continuousOn (g := (g · j)) hx.2 hc (hj hx1))
    fun hx1 => (eq_or_ne i j).elim (fun h => .inr (h ▸ hplus hx1))
      fun h => .inl (flavorBlindMatrix_loKernel_plusCoeff_eq_zero_of_ne c h)

end Species

/-! ### Mellin transforms of the regular parts -/

private theorem pqq_regular_eq_rpow :
    (pqq c).regular =
      fun z => ∑ i : Fin 2, ![-c.cF, -c.cF] i * z ^ (![0, 1] : Fin 2 → ℝ) i := by
  funext z
  simp [pqq_regular, Fin.sum_univ_succ]
  ring

private theorem pgq_regular_ae_eq_rpow :
    (pgq c).regular =ᵐ[volume.restrict (Set.Ioc 0 1)]
      fun z => ∑ i : Fin 3, ![2 * c.cF, -2 * c.cF, c.cF] i *
        z ^ (![-1, 0, 1] : Fin 3 → ℝ) i := by
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun z hz => ?_)
  have hz0 : z ≠ 0 := hz.1.ne'
  simp [pgq_regular, Fin.sum_univ_succ, Real.rpow_neg_one]
  field_simp
  ring

private theorem pqg_regular_eq_rpow :
    (pqg c).regular =
      fun z => ∑ i : Fin 3, ![c.tF, -2 * c.tF, 2 * c.tF] i *
        z ^ (![0, 1, 2] : Fin 3 → ℝ) i := by
  funext z
  simp [pqg_regular, Fin.sum_univ_succ]
  ring

private theorem pgg_regular_ae_eq_rpow :
    (pgg c).regular =ᵐ[volume.restrict (Set.Ioc 0 1)]
      fun z => ∑ i : Fin 4, ![2 * c.cA, -4 * c.cA, 2 * c.cA, -2 * c.cA] i *
        z ^ (![-1, 0, 1, 2] : Fin 4 → ℝ) i := by
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun z hz => ?_)
  have hz0 : z ≠ 0 := hz.1.ne'
  simp [pgg_regular, Fin.sum_univ_succ, Real.rpow_neg_one]
  field_simp
  ring

section Mellin

open _root_.EpsilonEridani.QFT.Factorization.Convolution

private theorem mellinDisConvergent_and_mellinDis_pqq_regular {N : ℂ} (hN : 0 < N.re) :
    MellinDisConvergent (pqq c).regular N ∧
      mellinDis (pqq c).regular N = -c.cF * (1 / N + 1 / (N + 1)) := by
  rw [pqq_regular_eq_rpow]
  have hpow (i : Fin 2) (_ : i ∈ Finset.univ) : 0 < N.re + (![0, 1] : Fin 2 → ℝ) i := by
    fin_cases i <;> simp <;> linarith
  refine ⟨mellinDisConvergent_finsetSum_const_mul_rpow _ _ _ hpow, ?_⟩
  rw [mellinDis_finsetSum_const_mul_rpow _ _ _ hpow]
  simp [Fin.sum_univ_succ]
  ring

private theorem mellinDisConvergent_and_mellinDis_pgq_regular {N : ℂ} (hN : 1 < N.re) :
    MellinDisConvergent (pgq c).regular N ∧
      mellinDis (pgq c).regular N = c.cF * (2 / (N - 1) - 2 / N + 1 / (N + 1)) := by
  rw [mellinDisConvergent_congr_ae (pgq_regular_ae_eq_rpow c),
    mellinDis_congr_ae (pgq_regular_ae_eq_rpow c) N]
  have hpow (i : Fin 3) (_ : i ∈ Finset.univ) : 0 < N.re + (![-1, 0, 1] : Fin 3 → ℝ) i := by
    fin_cases i <;> simp <;> linarith
  refine ⟨mellinDisConvergent_finsetSum_const_mul_rpow _ _ _ hpow, ?_⟩
  rw [mellinDis_finsetSum_const_mul_rpow _ _ _ hpow]
  simp [Fin.sum_univ_succ]
  ring

private theorem mellinDisConvergent_and_mellinDis_pqg_regular {N : ℂ} (hN : 0 < N.re) :
    MellinDisConvergent (pqg c).regular N ∧
      mellinDis (pqg c).regular N = c.tF * (1 / N - 2 / (N + 1) + 2 / (N + 2)) := by
  rw [pqg_regular_eq_rpow]
  have hpow (i : Fin 3) (_ : i ∈ Finset.univ) : 0 < N.re + (![0, 1, 2] : Fin 3 → ℝ) i := by
    fin_cases i <;> simp <;> linarith
  refine ⟨mellinDisConvergent_finsetSum_const_mul_rpow _ _ _ hpow, ?_⟩
  rw [mellinDis_finsetSum_const_mul_rpow _ _ _ hpow]
  simp [Fin.sum_univ_succ]
  ring

private theorem mellinDisConvergent_and_mellinDis_pgg_regular {N : ℂ} (hN : 1 < N.re) :
    MellinDisConvergent (pgg c).regular N ∧
      mellinDis (pgg c).regular N =
        2 * c.cA * (1 / (N - 1) - 2 / N + 1 / (N + 1) - 1 / (N + 2)) := by
  rw [mellinDisConvergent_congr_ae (pgg_regular_ae_eq_rpow c),
    mellinDis_congr_ae (pgg_regular_ae_eq_rpow c) N]
  have hpow (i : Fin 4) (_ : i ∈ Finset.univ) :
      0 < N.re + (![-1, 0, 1, 2] : Fin 4 → ℝ) i := by
    fin_cases i <;> simp <;> linarith
  refine ⟨mellinDisConvergent_finsetSum_const_mul_rpow _ _ _ hpow, ?_⟩
  rw [mellinDis_finsetSum_const_mul_rpow _ _ _ hpow]
  simp [Fin.sum_univ_succ]
  ring

/-- The Mellin transform of the regular part `-C_F (1 + z)` of `P_qq` converges on the half-plane
`0 < Re N`. -/
theorem mellinDisConvergent_pqq_regular {N : ℂ} (hN : 0 < N.re) :
    MellinDisConvergent (pqq c).regular N :=
  (mellinDisConvergent_and_mellinDis_pqq_regular c hN).1

/-- The Mellin transform of the regular part of `P_qq` on `0 < Re N`. -/
theorem mellinDis_pqq_regular {N : ℂ} (hN : 0 < N.re) :
    mellinDis (pqq c).regular N = -c.cF * (1 / N + 1 / (N + 1)) :=
  (mellinDisConvergent_and_mellinDis_pqq_regular c hN).2

/-- The Mellin transform of the regular part of `P_gq` converges on `1 < Re N`. -/
theorem mellinDisConvergent_pgq_regular {N : ℂ} (hN : 1 < N.re) :
    MellinDisConvergent (pgq c).regular N :=
  (mellinDisConvergent_and_mellinDis_pgq_regular c hN).1

/-- The Mellin transform of the regular part of `P_gq` on `1 < Re N`. -/
theorem mellinDis_pgq_regular {N : ℂ} (hN : 1 < N.re) :
    mellinDis (pgq c).regular N = c.cF * (2 / (N - 1) - 2 / N + 1 / (N + 1)) :=
  (mellinDisConvergent_and_mellinDis_pgq_regular c hN).2

/-- The Mellin transform of the regular part of the per-flavour kernel `P_qg` converges on
`0 < Re N`. -/
theorem mellinDisConvergent_pqg_regular {N : ℂ} (hN : 0 < N.re) :
    MellinDisConvergent (pqg c).regular N :=
  (mellinDisConvergent_and_mellinDis_pqg_regular c hN).1

/-- The regular part of the singlet-normalised `P_qg` has a convergent Mellin transform on
`0 < Re N`. -/
theorem mellinDisConvergent_pqgSinglet_regular {N : ℂ} (hN : 0 < N.re) :
    MellinDisConvergent (pqgSinglet c).regular N := by
  rw [pqgSinglet_def, KernelForm.smul_regular]
  exact (mellinDisConvergent_pqg_regular c hN).const_mul _

/-- The Mellin transform of the per-flavour `P_qg` regular part on `0 < Re N`. -/
theorem mellinDis_pqg_regular {N : ℂ} (hN : 0 < N.re) :
    mellinDis (pqg c).regular N = c.tF * (1 / N - 2 / (N + 1) + 2 / (N + 2)) :=
  (mellinDisConvergent_and_mellinDis_pqg_regular c hN).2

/-- The Mellin transform of the regular part of `P_gg` converges on `1 < Re N`. -/
theorem mellinDisConvergent_pgg_regular {N : ℂ} (hN : 1 < N.re) :
    MellinDisConvergent (pgg c).regular N :=
  (mellinDisConvergent_and_mellinDis_pgg_regular c hN).1

/-- Every regular entry of the singlet splitting matrix has a convergent Mellin transform
on `1 < Re N`. -/
theorem mellinDisConvergent_loSingletKernelMatrix_regular {N : ℂ} (hN : 1 < N.re) (i j : Fin 2) :
    MellinDisConvergent (loSingletKernelMatrix c i j).regular N := by
  have hN0 := zero_lt_one.trans hN
  fin_cases i <;> fin_cases j <;>
    simp only [loSingletKernelMatrix_def, Matrix.of_apply]
  · exact mellinDisConvergent_pqq_regular c hN0
  · exact mellinDisConvergent_pqgSinglet_regular c hN0
  · exact mellinDisConvergent_pgq_regular c hN
  · exact mellinDisConvergent_pgg_regular c hN

/-- The Mellin transform of the regular part of `P_gg` on `1 < Re N`. -/
theorem mellinDis_pgg_regular {N : ℂ} (hN : 1 < N.re) :
    mellinDis (pgg c).regular N =
      2 * c.cA * (1 / (N - 1) - 2 / N + 1 / (N + 1) - 1 / (N + 2)) :=
  (mellinDisConvergent_and_mellinDis_pgg_regular c hN).2

end Mellin

/-- The unregularised kernel `C_F (1 + z²)/(1 - z)` of `P_qq` splits, off `z = 1`, into the singular
term `2 C_F / (1 - z)` and the regular part `-C_F (1 + z)`. -/
theorem pqq_plusCoeff_mul_inv_add_regular {z : ℝ} (hz : z ≠ 1) :
    (pqq c).plusCoeff * (1 - z)⁻¹ + (pqq c).regular z = c.cF * ((1 + z ^ 2) / (1 - z)) := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.2 hz.symm
  simp only [pqq_plusCoeff, pqq_regular]
  field_simp
  ring

/-- For `C_F ≥ 0`, the unregularised kernel `C_F (1 + z²) / (1 - z)`, whose plus functional is
`P_qq` (`pairing_pqq`), is non-negative almost everywhere on `(0, 1]`. -/
theorem ae_nonneg_pqq (hc : 0 ≤ c.cF) :
    ∀ᵐ z ∂volume.restrict (Set.Ioc (0 : ℝ) 1), 0 ≤ c.cF * ((1 + z ^ 2) / (1 - z)) :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ hz =>
    mul_nonneg hc (div_nonneg (by positivity) (sub_nonneg.2 hz.2))

/-- The unregularised kernel `C_F (1 + z²) / (1 - z)` times `1 - z` is integrable on `(0, 1]`, the
hypothesis under which its plus functional acts on Lipschitz test functions. -/
theorem integrableOn_pqq_mul_one_sub :
    IntegrableOn (fun z => c.cF * ((1 + z ^ 2) / (1 - z)) * (1 - z)) (Set.Ioc 0 1) := by
  have h : IntegrableOn (fun z : ℝ => c.cF * (1 + z ^ 2)) (Set.Ioc 0 1) :=
    (by fun_prop : Continuous fun z : ℝ => c.cF * (1 + z ^ 2)).integrableOn_Ioc
  refine h.congr_fun_ae ?_
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with z hz
  rw [mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.2 (Ne.symm hz))]

/-- The delta coefficient `(3/2) C_F` of `P_qq` is minus the integral of its regular part
`-C_F (1 + z)`, which is what makes `P_qq` a pure plus distribution (`pairing_pqq`). -/
theorem integral_pqq_regular : ∫ z in (0 : ℝ)..1, (pqq c).regular z = -(pqq c).deltaCoeff := by
  have h : ∫ z in (0 : ℝ)..1, (1 + z) = 3 / 2 := by
    rw [intervalIntegral.integral_add (intervalIntegrable_const (c := (1 : ℝ)))
      intervalIntegral.intervalIntegrable_id]
    norm_num
  simp only [pqq_deltaCoeff, pqq_regular, intervalIntegral.integral_const_mul, h]
  ring

/-- **`P_qq` is `C_F [(1 + z²)/(1 - z)]₊`.** The normal form of `P_qq` pairs with a test
function `φ` as the plus functional of `C_F (1 + z²)/(1 - z)`, for every `φ` whose pairing with
`[1/(1-z)]₊` converges; such a `φ` is integrable on `[0, 1]` by
`EpsilonEridani.intervalIntegrable_of_plusOneMinus_integrand`. -/
theorem pairing_pqq {φ : ℝ → ℝ}
    (hφ₁ : IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1) :
    (pqq c).pairing φ = c.cF * plusFunctional (fun z => (1 + z ^ 2) / (1 - z)) φ := by
  have hφ := intervalIntegrable_of_plusOneMinus_integrand hφ₁
  have hrφ := intervalIntegrable_pqq_regular_mul c hφ
  have hr : IntervalIntegrable (pqq c).regular volume 0 1 :=
    (by fun_prop : Continuous fun z : ℝ => -c.cF * (1 + z)).intervalIntegrable 0 1
  have hK : (fun z => (pqq c).plusCoeff * (1 - z)⁻¹ + (pqq c).regular z) =ᵐ[volume.restrict
      (Set.Ioc 0 1)] fun z => c.cF * ((1 + z ^ 2) / (1 - z)) := by
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (1 : ℝ))] with z hz
    exact pqq_plusCoeff_mul_inv_add_regular c hz
  rw [(pqq c).pairing_eq_plusFunctional_add hφ₁ hrφ hr, plusFunctional_congr_ae_left φ hK,
    plusFunctional_const_mul_left, smul_eq_mul, integral_pqq_regular, add_neg_cancel, zero_mul,
    add_zero]

/-- **The normal form of `C_F [(1 + z²)/(1 - z)]₊` is `P_qq`.** A kernel in normal form whose
regular part is locally integrable on `(0, 1]` acts on the test functions on `(0, ∞)` as
`C_F [(1 + z²)/(1 - z)]₊` if and only if its regular part is `-C_F (1 + z)` almost everywhere on
`(0, 1]`, its coefficient of `[1/(1-z)]₊` is `2 C_F` and its coefficient of `δ(1 - z)` is
`(3/2) C_F`. The coefficients `2 C_F` and `(3/2) C_F` of `P_qq` are therefore determined by the
unregularised expression together with the plus prescription. -/
theorem forall_pairing_eq_pqq_iff {Q : KernelForm}
    (hQ : LocallyIntegrableOn Q.regular (Set.Ioc 0 1)) :
    (∀ φ : 𝓓((⟨Set.Ioi 0, isOpen_Ioi⟩ : Opens ℝ), ℝ),
        Q.pairing φ = c.cF * plusFunctional (fun z => (1 + z ^ 2) / (1 - z)) φ) ↔
      Q.regular =ᵐ[volume.restrict (Set.Ioc 0 1)] (fun z => -c.cF * (1 + z)) ∧
        Q.plusCoeff = 2 * c.cF ∧ Q.deltaCoeff = 3 / 2 * c.cF := by
  have hφ : ∀ φ : 𝓓((⟨Set.Ioi 0, isOpen_Ioi⟩ : Opens ℝ), ℝ),
      c.cF * plusFunctional (fun z => (1 + z ^ 2) / (1 - z)) φ = (pqq c).pairing φ := fun φ =>
    (pairing_pqq c (intervalIntegrable_plusOneMinus_integrand_of_contDiffOn
      φ.contDiff.contDiffOn (by simp))).symm
  simp only [hφ]
  rw [KernelForm.forall_pairing_eq_iff hQ ((locallyIntegrable_pqq_regular c).locallyIntegrableOn _),
    pqq_regular, pqq_plusCoeff, pqq_deltaCoeff]

/-- **`P_gg` in its familiar form.** The normal form of `P_gg` pairs with a test function `φ` as
`2 C_A [z [1/(1-z)]₊ + (1-z)/z + z (1-z)] + ((11/6) C_A - (2/3) n_f T_F) δ(1-z)`, for every `φ`
whose pairing with `[1/(1-z)]₊` converges and against which the singular term `(1-z)/z` of the
regular part converges. -/
theorem pairing_pgg {φ : ℝ → ℝ}
    (hφ₁ : IntervalIntegrable (fun z => (1 - z)⁻¹ * (φ z - φ 1)) volume 0 1)
    (hsing : IntervalIntegrable (fun z => (1 - z) / z * φ z) volume 0 1) :
    (pgg c).pairing φ =
      2 * c.cA * (plusOneMinus (fun z => z * φ z) +
          ∫ z in (0 : ℝ)..1, ((1 - z) / z + z * (1 - z)) * φ z) +
        (11 / 6 * c.cA - 2 / 3 * c.nF * c.tF) * φ 1 := by
  have hφ := intervalIntegrable_of_plusOneMinus_integrand hφ₁
  -- The polynomial term `z (1 - z) φ z` is integrable because `φ` is.
  have hreg : IntervalIntegrable (fun z => ((1 - z) / z + z * (1 - z)) * φ z) volume 0 1 :=
    (hsing.add (hφ.continuousOn_mul (g := fun z => z * (1 - z)) (by fun_prop))).congr
      fun z _ => by ring
  have hsplit : (fun z => 2 * c.cA * (-1 + (1 - z) / z + z * (1 - z)) * φ z) =
      fun z => 2 * c.cA * (-φ z + ((1 - z) / z + z * (1 - z)) * φ z) := by
    funext z
    ring
  simp only [plusOneMinus_id_mul hφ₁, KernelForm.pairing_def, pgg_regular, pgg_plusCoeff,
    pgg_deltaCoeff, hsplit,
    intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add (f := fun z => -φ z) hφ.neg hreg, intervalIntegral.integral_neg]
  ring

/-! ### Moments in closed form -/

/-- The moments of the regular part `-C_F (1 + z)` of `P_qq` at every real `N > 0`:
`∫₀¹ -C_F (1 + z) z ^ (N - 1) dz = -C_F / N - C_F / (N + 1)`. -/
theorem integral_pqq_regular_mul_rpow {N : ℝ} (hN : 0 < N) :
    ∫ z in (0 : ℝ)..1, (pqq c).regular z * z ^ (N - 1) = -c.cF / N - c.cF / (N + 1) := by
  have h := mellinDis_pqq_regular c (N := (N : ℂ)) (by simpa using hN)
  rw [KernelForm.mellinDis_regular_ofReal] at h
  have hr : (∫ z in (0 : ℝ)..1, (pqq c).regular z * z ^ (N - 1)) =
      -c.cF * (1 / N + 1 / (N + 1)) := by exact_mod_cast h
  rw [hr]
  ring

/-- The natural moments of the regular part `-C_F (1 + z)` of `P_qq`:
`∫₀¹ -C_F (1 + z) z ^ n dz = -C_F (1/(n + 1) + 1/(n + 2))`, the case `N = n + 1` of
`integral_pqq_regular_mul_rpow`. -/
theorem integral_pqq_regular_mul_pow (n : ℕ) :
    ∫ z in (0 : ℝ)..1, (pqq c).regular z * z ^ n =
      -c.cF * (((n : ℝ) + 1)⁻¹ + ((n : ℝ) + 2)⁻¹) := by
  have h := integral_pqq_regular_mul_rpow c (N := n + 1) (by positivity)
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  rw [h]
  ring

/-- The quark-to-quark moment `γ_qq(N) = C_F [3/2 - 2 S₁(N) + 1/(N (N+1))]`, for `N ≥ 1`. -/
theorem moment_pqq {N : ℕ} (hN : N ≠ 0) :
    (pqq c).moment N = c.cF * (3 / 2 - 2 * harmonic N + 1 / (N * (N + 1))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [Nat.succ_eq_add_one, Nat.cast_add_one, KernelForm.moment_natCast_add_one,
    KernelForm.pairing_pow, integral_pqq_regular_mul_pow]
  simp only [pqq_plusCoeff, pqq_deltaCoeff, harmonic_succ]
  push_cast
  field_simp
  ring

/-- The gluon-in-quark moment `γ_gq(N) = C_F (N² + N + 2) / ((N - 1) N (N + 1))`, at every real
`N > 1`. The closed form has a pole at `N = 1`, where the integral defining the moment does not
converge and `(pgq c).moment 1` is the junk value of the Bochner integral. -/
theorem moment_pgq {N : ℝ} (hN : 1 < N) :
    (pgq c).moment N = c.cF * (N ^ 2 + N + 2) / ((N - 1) * N * (N + 1)) := by
  have h := mellinDis_pgq_regular c (N := (N : ℂ)) (by simpa using hN)
  rw [KernelForm.mellinDis_regular_eq_moment (pgq_plusCoeff c) (pgq_deltaCoeff c)] at h
  have hr : (pgq c).moment N = c.cF * (2 / (N - 1) - 2 / N + 1 / (N + 1)) := by
    exact_mod_cast h
  have hm : N - 1 ≠ 0 := (sub_pos.2 hN).ne'
  have h0 : N ≠ 0 := by positivity
  have h1 : N + 1 ≠ 0 := by positivity
  rw [hr]
  field_simp
  ring

/-- The per-flavour quark-in-gluon moment `T_F (N² + N + 2) / (N (N + 1) (N + 2))`, at every
real `N > 0`. -/
theorem moment_pqg {N : ℝ} (hN : 0 < N) :
    (pqg c).moment N = c.tF * (N ^ 2 + N + 2) / (N * (N + 1) * (N + 2)) := by
  have h := mellinDis_pqg_regular c (N := (N : ℂ)) (by simpa using hN)
  rw [KernelForm.mellinDis_regular_eq_moment (pqg_plusCoeff c) (pqg_deltaCoeff c)] at h
  have hr : (pqg c).moment N = c.tF * (1 / N - 2 / (N + 1) + 2 / (N + 2)) := by
    exact_mod_cast h
  have h0 : N ≠ 0 := hN.ne'
  have h1 : N + 1 ≠ 0 := by positivity
  have h2 : N + 2 ≠ 0 := by positivity
  rw [hr]
  field_simp
  ring

/-- The singlet quark-in-gluon moment
`2 n_f γ_qg(N) = 2 n_f T_F (N² + N + 2) / (N (N + 1) (N + 2))`, at every real `N > 0`. -/
theorem moment_pqgSinglet {N : ℝ} (hN : 0 < N) :
    (pqgSinglet c).moment N = 2 * c.nF * c.tF * (N ^ 2 + N + 2) / (N * (N + 1) * (N + 2)) := by
  rw [pqgSinglet_def, KernelForm.moment_smul, moment_pqg c hN]
  ring

/-- The moments of the regular part `2 C_A (-1 + (1 - z) / z + z (1 - z))` of `P_gg` at every
real `N > 1`: `2 C_A (1/(N - 1) - 2/N + 1/(N + 1) - 1/(N + 2))`. At `N ≤ 1` the `1 / z`
singularity makes the integral diverge. -/
theorem integral_pgg_regular_mul_rpow {N : ℝ} (hN : 1 < N) :
    ∫ z in (0 : ℝ)..1, (pgg c).regular z * z ^ (N - 1) =
      2 * c.cA * (1 / (N - 1) - 2 / N + 1 / (N + 1) - 1 / (N + 2)) := by
  have h := mellinDis_pgg_regular c (N := (N : ℂ)) (by simpa using hN)
  rw [KernelForm.mellinDis_regular_ofReal] at h
  exact_mod_cast h

/-- The natural moments of the regular part `2 C_A (-1 + (1 - z) / z + z (1 - z))` of `P_gg`,
for `n ≥ 1`: `2 C_A (1/n - 2/(n + 1) + 1/(n + 2) - 1/(n + 3))`, the case `N = n + 1` of
`integral_pgg_regular_mul_rpow`. At `n = 0` the `1 / z` singularity makes the integral
diverge. -/
theorem integral_pgg_regular_mul_pow {n : ℕ} (hn : n ≠ 0) :
    ∫ z in (0 : ℝ)..1, (pgg c).regular z * z ^ n =
      2 * c.cA * ((n : ℝ)⁻¹ - 2 * ((n : ℝ) + 1)⁻¹ + ((n : ℝ) + 2)⁻¹ - ((n : ℝ) + 3)⁻¹) := by
  have h := integral_pgg_regular_mul_rpow c (N := n + 1)
    (by simpa using Nat.pos_of_ne_zero hn)
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  rw [h]
  ring

/-- The gluon-to-gluon moment
`γ_gg(N) = 2 C_A [-S₁(N) + 1/(N-1) - 1/N + 1/(N+1) - 1/(N+2)] + (11/6) C_A - (2/3) n_f T_F`,
for `N ≥ 2`. -/
theorem moment_pgg {N : ℕ} (hN : 2 ≤ N) :
    (pgg c).moment N =
      2 * c.cA * (-harmonic N + 1 / (N - 1) - 1 / N + 1 / (N + 1) - 1 / (N + 2)) +
        11 / 6 * c.cA - 2 / 3 * c.nF * c.tF := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [show ((2 + n : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    KernelForm.moment_natCast_add_one, KernelForm.pairing_pow,
    integral_pgg_regular_mul_pow c n.succ_ne_zero, show 2 + n = n + 1 + 1 by omega]
  simp only [pgg_plusCoeff, pgg_deltaCoeff, harmonic_succ (n + 1)]
  push_cast
  field_simp
  ring

/-! ### Conservation -/

/-- **Quark-number conservation.** The quark-number moment of the non-singlet kernel vanishes,
`M[P_qq](1) = 0`, so evolution preserves the number of quarks minus antiquarks of each
flavour. -/
@[simp]
theorem moment_pqq_one : (pqq c).moment 1 = 0 := by
  rw [show (pqq c).moment 1 = (pqq c).moment ((1 : ℕ) : ℝ) by norm_num, moment_pqq c one_ne_zero,
    harmonic_one]
  norm_num

/-- The momentum moment of the quark-to-quark kernel, `M[P_qq](2) = -(4/3) C_F`. -/
@[simp]
theorem moment_pqq_two : (pqq c).moment 2 = -(4 / 3 * c.cF) := by
  rw [show (pqq c).moment 2 = (pqq c).moment ((2 : ℕ) : ℝ) by norm_num, moment_pqq c two_ne_zero,
    harmonic_two]
  push_cast
  ring

/-- The momentum moment of the gluon-in-quark kernel, `M[P_gq](2) = (4/3) C_F`. -/
@[simp]
theorem moment_pgq_two : (pgq c).moment 2 = 4 / 3 * c.cF := by
  rw [moment_pgq c one_lt_two]
  ring

/-- The momentum moment of the singlet quark-in-gluon kernel, `M[2 n_f P_qg](2) = (2/3) n_f T_F`.
-/
@[simp]
theorem moment_pqgSinglet_two : (pqgSinglet c).moment 2 = 2 / 3 * c.nF * c.tF := by
  rw [moment_pqgSinglet c two_pos]
  ring

/-- The momentum moment of the gluon-to-gluon kernel, `M[P_gg](2) = -(2/3) n_f T_F`: the
`C_A` terms cancel between the regular, plus and delta parts. -/
@[simp]
theorem moment_pgg_two : (pgg c).moment 2 = -(2 / 3 * c.nF * c.tF) := by
  rw [show (pgg c).moment 2 = (pgg c).moment ((2 : ℕ) : ℝ) by norm_num, moment_pgg c le_rfl,
    harmonic_two]
  push_cast
  ring

/-- **Momentum conservation in the quark column.** `M[P_qq](2) + M[P_gq](2) = 0`: the momentum
a quark loses to radiated gluons is the momentum they carry. -/
theorem moment_pqq_two_add_moment_pgq_two_eq_zero : (pqq c).moment 2 + (pgq c).moment 2 = 0 := by
  rw [moment_pqq_two, moment_pgq_two]
  ring

/-- **Momentum conservation in the gluon column.** `M[P_gg](2) + M[2 n_f P_qg](2) = 0`: the
momentum a gluon loses to quark-antiquark pairs is the momentum they carry. -/
theorem moment_pgg_two_add_moment_pqgSinglet_two_eq_zero :
    (pgg c).moment 2 + (pqgSinglet c).moment 2 = 0 := by
  rw [moment_pgg_two, moment_pqgSinglet_two]
  ring

/-! ### Ordering of the quark-to-quark moments

At natural indices the quark-to-quark moments decrease strictly: for `C_F > 0`,
`γ_qq(N + 1) < γ_qq(N)` for every `N ≥ 1`, since the step
`-2 C_F (1 / (N + 1) + 1 / (N (N + 1) (N + 2)))` is negative. With `γ_qq(1) = 0` this makes
quark number the only conserved natural moment, and every later moment negative. -/

/-- The step of the quark-to-quark moment between consecutive natural indices `N ≥ 1`:
`γ_qq(N + 1) - γ_qq(N) = -2 C_F (1 / (N + 1) + 1 / (N (N + 1) (N + 2)))`. -/
theorem moment_pqq_add_one_sub_moment_pqq {N : ℕ} (hN : N ≠ 0) :
    (pqq c).moment ((N : ℝ) + 1) - (pqq c).moment N =
      -(2 * c.cF * (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) * (N + 1) * (N + 2)))) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [← Nat.cast_add_one, moment_pqq c hN, moment_pqq c N.succ_ne_zero, harmonic_succ]
  push_cast
  field_simp
  ring

/-- For `C_F ≥ 0`, the quark-to-quark moment does not increase between consecutive natural
indices `N ≥ 1`: `γ_qq(N + 1) ≤ γ_qq(N)`. -/
theorem moment_pqq_add_one_le (hc : 0 ≤ c.cF) {N : ℕ} (hN : N ≠ 0) :
    (pqq c).moment ((N : ℝ) + 1) ≤ (pqq c).moment N := by
  have h := moment_pqq_add_one_sub_moment_pqq c hN
  have hp : 0 ≤ 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) * (N + 1) * (N + 2)) := by positivity
  linarith [mul_nonneg hc hp]

/-- For `C_F > 0`, the quark-to-quark moment decreases strictly between consecutive natural
indices `N ≥ 1`: `γ_qq(N + 1) < γ_qq(N)`. -/
theorem moment_pqq_add_one_lt (hc : 0 < c.cF) {N : ℕ} (hN : N ≠ 0) :
    (pqq c).moment ((N : ℝ) + 1) < (pqq c).moment N := by
  have h := moment_pqq_add_one_sub_moment_pqq c hN
  have hp : 0 < 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) * (N + 1) * (N + 2)) := by
    have : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
    positivity
  linarith [mul_pos hc hp]

/-- For `C_F > 0`, the quark-to-quark moments `γ_qq(n + 1)` are strictly antitone in `n`. -/
theorem moment_pqq_strictAnti (hc : 0 < c.cF) :
    StrictAnti fun n : ℕ => (pqq c).moment ((n : ℝ) + 1) :=
  strictAnti_nat_of_succ_lt fun n => by
    simpa only [Nat.cast_add_one] using moment_pqq_add_one_lt c hc n.succ_ne_zero

/-- For `C_F ≥ 0`, the quark-to-quark moments `γ_qq(n + 1)` are antitone in `n`. -/
theorem moment_pqq_antitone (hc : 0 ≤ c.cF) :
    Antitone fun n : ℕ => (pqq c).moment ((n : ℝ) + 1) :=
  antitone_nat_of_succ_le fun n => by
    simpa only [Nat.cast_add_one] using moment_pqq_add_one_le c hc n.succ_ne_zero

/-- For `N ≥ 2` the bracket of the closed form `moment_pqq`, the quark-to-quark moment per unit
of `C_F`, is negative: `3/2 - 2 S₁(N) + 1/(N (N+1)) < 0`. -/
private theorem three_div_two_sub_two_mul_harmonic_add_neg {N : ℕ} (hN : 2 ≤ N) :
    3 / 2 - 2 * (harmonic N : ℝ) + 1 / ((N : ℝ) * (N + 1)) < 0 := by
  have hH : (3 / 2 : ℝ) ≤ harmonic N := by
    have h : ((harmonic 2 : ℚ) : ℝ) ≤ harmonic N := Rat.cast_le.2 (TauCeti.harmonic_monotone hN)
    rw [harmonic_two] at h
    push_cast at h
    exact h
  have hN' : (1 : ℝ) ≤ (N : ℝ) * (N + 1) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have : 1 / ((N : ℝ) * (N + 1)) ≤ 1 := (div_le_one (by linarith)).2 hN'
  linarith

/-- For `C_F > 0`, every quark-to-quark moment at a natural index `N ≥ 2` is negative. -/
theorem moment_pqq_neg (hc : 0 < c.cF) {N : ℕ} (hN : 2 ≤ N) : (pqq c).moment N < 0 := by
  rw [moment_pqq c (by omega)]
  exact mul_neg_of_pos_of_neg hc (three_div_two_sub_two_mul_harmonic_add_neg hN)

/-- For `C_F ≠ 0`, quark number is the only conserved natural moment of `P_qq`: at a natural
index `N ≥ 1`, `γ_qq(N) = 0` if and only if `N = 1`. -/
theorem moment_pqq_eq_zero_iff (hc : c.cF ≠ 0) {N : ℕ} (hN : N ≠ 0) :
    (pqq c).moment N = 0 ↔ N = 1 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  by_contra h1
  rw [moment_pqq c hN] at h
  exact (three_div_two_sub_two_mul_harmonic_add_neg (by omega)).ne
    ((mul_eq_zero.1 h).resolve_left hc)

end Evolution
end Factorization
end QFT
end EpsilonEridani
