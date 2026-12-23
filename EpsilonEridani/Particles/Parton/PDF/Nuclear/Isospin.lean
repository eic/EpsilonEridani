/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.PDF.Nuclear.Basic
public import EpsilonEridani.Particles.Parton.PDF.Isospin
import EpsilonEridani.Mathematics.LinearAlgebra.AffineSpace.MidpointExtensions

/-!
# The isospin decomposition of nuclear parton densities

The per-nucleon parton densities of a nucleus with `Z` protons and `N` neutrons decompose into the
densities of a bound proton and of a bound neutron, weighted by the number of each:
`f_i^A = (Z f_i^{p/A} + N f_i^{n/A}) / A`. The right-hand side is the *nucleon average*
`PDF.nucleonAverage`, the point of the segment from the bound-neutron to the bound-proton densities
at the proton fraction `Z / A`; a free proton (`A = Z = 1`) is its own bound proton and a free
neutron its own bound neutron. For an isoscalar nucleus it is the midpoint `(p + n) / 2`, the
*isoscalar average* `PDF.isoscalarAverage` (`nucleonAverage_eq_isoscalarAverage`).

The decomposition is underdetermined: the bound-proton and bound-neutron densities are two unknown
functions constrained by one equation. `NuclearPdf.IsospinDecomposition.shift` moves along the
`N`-to-`-Z` direction without changing the nuclear density, and every decomposition of a given
nucleus is obtained from any other by exactly one such shift
(`IsospinDecomposition.exists_shift_eq`, `IsospinDecomposition.shift_injective`).

The assumption that removes the ambiguity for a nucleus that is not isoscalar is that the bound
nucleons are related by the same isospin rotation as the free ones: the bound-neutron density of
each parton is the bound-proton density of its isospin partner. It is the named hypothesis
`IsospinDecomposition.BoundIsospinSymmetry τ`, with `τ` the isospin relabelling of the parton
index: `Equiv.swap u d` for a density indexed by quark flavour (so that the bound neutron is the
`PDF.isospinConj u d` of the bound proton), and `Species.map (Equiv.swap u d)` for a density
indexed by parton species (`PDF.speciesSwapFlavor u d`). For an involution `τ` and a nucleus that
is not isoscalar it singles out exactly one decomposition
(`IsospinDecomposition.isospinSymmetric`, `IsospinDecomposition.eq_of_boundIsospinSymmetry`).
For an isoscalar nucleus a shift by any `g` with `g ∘ τ = -g` preserves it
(`IsospinDecomposition.boundIsospinSymmetry_shift_of_isIsoscalar`). Under it:

* the isospin-even combination `f_i^A + f_{τ i}^A` is the bound proton's, whatever `Z` and `N`;
* the isospin-odd combination is the bound proton's, diluted by the proton excess:
  `f_i^A - f_{τ i}^A = ((Z - N) / A) (f_i^{p/A} - f_{τ i}^{p/A})`;
* hence for an isoscalar nucleus the up and down densities coincide and the isovector combination
  vanishes, and conversely they coincide only if the nucleus is isoscalar or the bound proton
  itself is isospin-symmetric at that point.

For lead-208, `(Z - N) / A = -11 / 52`: under bound isospin symmetry for an involution `τ`, its
isovector combination `f_i^A - f_{τ i}^A` is the bound proton's scaled by `-11 / 52`.

## Main definitions

* `EpsilonEridani.Particles.Parton.PDF.nucleonAverage nuc p n`: the densities
  `(Z p + N n) / A` of a nucleus whose bound protons and neutrons have densities `p` and `n`;
  defined in any real vector space, it also averages structure functions.
* `EpsilonEridani.Particles.Parton.PDF.isoscalarAverage p n`: the densities `(p + n) / 2` of a free
  isoscalar nucleon pair, the nucleon average of every isoscalar nucleus.
* `NuclearPdf.IsospinDecomposition f`: bound-proton and bound-neutron densities whose nucleon
  average is the per-nucleon density `f`.
* `NuclearPdf.IsospinDecomposition.shift`: the decomposition moved by `(N g, -Z g)`.
* `NuclearPdf.IsospinDecomposition.BoundIsospinSymmetry τ`: the bound-neutron densities are the
  bound-proton densities relabelled by the isospin rotation `τ`.
* `NuclearPdf.IsospinDecomposition.isospinSymmetric`: for a nucleus that is not isoscalar, the
  decomposition satisfying bound isospin symmetry, `f_i^{p/A} = (Z f_i^A - N f_{τ i}^A) / (Z - N)`.
* `NuclearPdf.ofBoundProton`, `NuclearPdf.IsospinDecomposition.ofBoundProton`: the nuclear densities
  determined by bound-proton densities under bound isospin symmetry, with their decomposition.

## Main statements

* `quarkAddAntiquark_isoscalarAverage`, `quarkSubAntiquark_isoscalarAverage`: the flavour
  combinations `q + qbar` and `q - qbar` of an isoscalar average are the isoscalar averages of the
  combinations.
* `quarkAddAntiquark_isoscalarAverage_speciesSwapFlavor_left`, `..._right`, `..._of_ne` and their
  `quarkSubAntiquark` analogues: for the isoscalar average of densities `p` and of their isospin
  partner `speciesSwapFlavor u d p`, the `q + qbar` and `q - qbar` densities at `u` and at `d` are
  the means of the `u` and `d` values for `p`, and at every other flavour they are those of `p`.
* `IsospinDecomposition.exists_shift_eq`, `IsospinDecomposition.shift_injective`: the
  decompositions of a nuclear density are exactly the shifts of any one of them, each reached once.
* `IsospinDecomposition.boundIsospinSymmetry_shift_iff`: a shift by `g` preserves bound isospin
  symmetry exactly when `-Z g = N (g ∘ τ)`.
* `IsospinDecomposition.eq_of_boundIsospinSymmetry`,
  `IsospinDecomposition.existsUnique_boundIsospinSymmetry`: for a nucleus that is not isoscalar,
  exactly one decomposition satisfies bound isospin symmetry for an involution.
* `NuclearPdf.eq_ofBoundProton`: a nuclear density with a decomposition satisfying bound isospin
  symmetry is the one `ofBoundProton` builds from its bound proton.
* `IsospinDecomposition.boundProton_eq_perNucleon_of_neutronNumber_eq_zero`,
  `IsospinDecomposition.boundNeutron_eq_perNucleon_of_protonNumber_eq_zero`: without neutrons the
  bound-proton density is determined, and without protons the bound-neutron density is.
* `IsospinDecomposition.perNucleon_add_perNucleon_of_boundIsospinSymmetry`: the isospin-even
  combination of the nucleus is the bound proton's.
* `IsospinDecomposition.perNucleon_sub_perNucleon_of_boundIsospinSymmetry`: the isospin-odd
  combination is the bound proton's times `(Z - N) / A`.
* `IsospinDecomposition.perNucleon_apply_eq_of_isIsoscalar`: for an isoscalar nucleus under bound
  isospin symmetry, `f_{τ i}^A = f_i^A`, so `f_u^A = f_d^A`.
* `IsospinDecomposition.perNucleon_apply_eq_iff`: the converse, `f_{τ i}^A = f_i^A` exactly when the
  nucleus is isoscalar or the bound proton has `f_{τ i}^{p/A} = f_i^{p/A}`.
* `IsospinDecomposition.perNucleon_sub_perNucleon_lead208`: for lead-208 the isovector
  combination is `-11/52` times the bound proton's.

## References

* EIC Yellow Report, `arXiv:2103.05419`, Vol. II, §7.3.3.
* M. Arneodo, *Nuclear effects in structure functions*, Phys. Rept. **240** (1994) 301.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace Particles
namespace Parton
namespace PDF

open Nuclei Set

variable {Flavor : Type} {M : Type*} [AddCommGroup M] [Module ℝ M]

/-! ### The nucleon average -/

/-- The *nucleon average* `(Z p + N n) / A` of `p` and `n` over the nucleons of `nuc`: for
densities, the per-nucleon densities of a nucleus with `Z` protons and `N` neutrons whose bound
protons have densities `p` and whose bound neutrons have densities `n`. It is the point at the
proton fraction `Z / A` of the segment from `n` to `p`, in any real vector space, so it also
averages structure functions. -/
def nucleonAverage (nuc : Nucleus) (p n : M) : M :=
  AffineMap.lineMap n p ((nuc.protonNumber : ℝ) / nuc.massNumber)

lemma nucleonAverage_eq_lineMap (nuc : Nucleus) (p n : M) :
    nucleonAverage nuc p n =
      AffineMap.lineMap n p ((nuc.protonNumber : ℝ) / nuc.massNumber) :=
  (rfl)

/-- The nucleon average of functions is taken pointwise. -/
@[simp]
lemma pi_nucleonAverage_apply {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℝ (M i)] (nuc : Nucleus) (p n : ∀ i, M i) (i : ι) :
    nucleonAverage nuc p n i = nucleonAverage nuc (p i) (n i) :=
  AffineMap.pi_lineMap_apply n p _ i

/-- The nucleon average of two real numbers is `(Z a + N b) / A`. -/
@[simp]
lemma nucleonAverage_eq_div (nuc : Nucleus) (a b : ℝ) :
    nucleonAverage nuc a b = (nuc.protonNumber * a + nuc.neutronNumber * b) / nuc.massNumber := by
  have hA : (nuc.massNumber : ℝ) ≠ 0 := by simp
  rw [nucleonAverage_eq_lineMap, AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul,
    Nucleus.cast_neutronNumber]
  field_simp
  ring

/-- The nucleon average is `(Z p_i + N n_i) / A` at each parton, momentum fraction and scale. -/
lemma nucleonAverage_apply (nuc : Nucleus) (p n : Pdf Flavor) (i : Flavor) (x Q2 : ℝ) :
    nucleonAverage nuc p n i x Q2 =
      (nuc.protonNumber * p i x Q2 + nuc.neutronNumber * n i x Q2) / nuc.massNumber := by
  rw [pi_nucleonAverage_apply, pi_nucleonAverage_apply, pi_nucleonAverage_apply,
    nucleonAverage_eq_div]

/-- Cleared of the denominator, the nucleon average reads `A f_i = Z p_i + N n_i`. -/
lemma massNumber_mul_nucleonAverage (nuc : Nucleus) (p n : Pdf Flavor) (i : Flavor)
    (x Q2 : ℝ) :
    nuc.massNumber * nucleonAverage nuc p n i x Q2 =
      nuc.protonNumber * p i x Q2 + nuc.neutronNumber * n i x Q2 := by
  rw [nucleonAverage_apply, mul_div_cancel₀ _ (by simp)]

/-- If bound protons and bound neutrons have the same densities, so does the nucleus. -/
@[simp]
lemma nucleonAverage_self (nuc : Nucleus) (p : M) : nucleonAverage nuc p p = p :=
  AffineMap.lineMap_same_apply p _

/-- A nucleus without neutrons has the densities of its bound protons. -/
lemma nucleonAverage_of_neutronNumber_eq_zero {nuc : Nucleus} (h : nuc.neutronNumber = 0)
    (p n : M) : nucleonAverage nuc p n = p := by
  have hZ : nuc.protonNumber = nuc.massNumber := by
    simpa [h] using nuc.protonNumber_add_neutronNumber
  rw [nucleonAverage_eq_lineMap, hZ, div_self (by simp), AffineMap.lineMap_apply_one]

/-- A nucleus without protons has the densities of its bound neutrons. -/
lemma nucleonAverage_of_protonNumber_eq_zero {nuc : Nucleus} (h : nuc.protonNumber = 0)
    (p n : M) : nucleonAverage nuc p n = n := by
  rw [nucleonAverage_eq_lineMap, h, Nat.cast_zero, zero_div, AffineMap.lineMap_apply_zero]

/-- The free proton is its own bound proton. -/
@[simp]
lemma nucleonAverage_proton (p n : M) : nucleonAverage Nucleus.proton p n = p :=
  nucleonAverage_of_neutronNumber_eq_zero Nucleus.proton_neutronNumber p n

/-- The free neutron is its own bound neutron. -/
@[simp]
lemma nucleonAverage_neutron (p n : M) : nucleonAverage Nucleus.neutron p n = n :=
  nucleonAverage_of_protonNumber_eq_zero Nucleus.neutron_protonNumber p n

/-- Relabelling the partons commutes with taking the nucleon average. -/
@[simp]
lemma comap_nucleonAverage {κ : Type} (σ : κ → Flavor) (nuc : Nucleus) (p n : Pdf Flavor) :
    comap σ (nucleonAverage nuc p n) = nucleonAverage nuc (comap σ p) (comap σ n) := by
  funext k x Q2
  simp only [comap_apply, nucleonAverage_apply]

/-- The *isoscalar average* `(p + n) / 2` of `p` and `n`: for free-proton densities `p` and
free-neutron densities `n`, the per-nucleon densities of a free isoscalar nucleon pair. It is the
`midpoint` of the segment from `n` to `p`, in any real vector space, so it also averages structure
functions, and it is the nucleon average of every isoscalar nucleus
(`nucleonAverage_eq_isoscalarAverage`). -/
def isoscalarAverage (p n : M) : M :=
  midpoint ℝ n p

lemma isoscalarAverage_def (p n : M) : isoscalarAverage p n = midpoint ℝ n p :=
  (rfl)

/-- If free protons and free neutrons have the same densities, so does their isoscalar average. -/
@[simp]
lemma isoscalarAverage_self (p : M) : isoscalarAverage p p = p :=
  midpoint_self ℝ p

/-- The isoscalar average of functions is taken pointwise. -/
@[simp]
lemma pi_isoscalarAverage_apply {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℝ (M i)] (p n : ∀ i, M i) (i : ι) :
    isoscalarAverage p n i = isoscalarAverage (p i) (n i) :=
  pi_midpoint_apply n p i

/-- The isoscalar average of two real numbers is `(a + b) / 2`. -/
@[simp]
lemma isoscalarAverage_eq_div (a b : ℝ) : isoscalarAverage a b = (a + b) / 2 := by
  rw [isoscalarAverage_def, midpoint_eq_add_div_two, add_comm]

/-- The isoscalar average is `(p_i + n_i) / 2` at each parton, momentum fraction and scale. -/
lemma isoscalarAverage_apply (p n : Pdf Flavor) (i : Flavor) (x Q2 : ℝ) :
    isoscalarAverage p n i x Q2 = (p i x Q2 + n i x Q2) / 2 := by
  rw [pi_isoscalarAverage_apply, pi_isoscalarAverage_apply, pi_isoscalarAverage_apply,
    isoscalarAverage_eq_div]

/-- The nucleon average is the isoscalar average exactly when the nucleus is isoscalar or
`p = n`. -/
lemma nucleonAverage_eq_isoscalarAverage_iff {nuc : Nucleus} {p n : M} :
    nucleonAverage nuc p n = isoscalarAverage p n ↔ nuc.IsIsoscalar ∨ p = n := by
  rw [nucleonAverage_eq_lineMap, isoscalarAverage_def, ← lineMap_inv_two,
    AffineMap.lineMap_eq_lineMap_iff,
    ← nuc.isIsoscalar_iff_cast_protonNumber_div_cast_massNumber_eq_inv_two,
    eq_comm (a := n), or_comm]

/-- The nucleon average of an isoscalar nucleus is the isoscalar average. -/
lemma nucleonAverage_eq_isoscalarAverage {nuc : Nucleus} (h : nuc.IsIsoscalar) (p n : M) :
    nucleonAverage nuc p n = isoscalarAverage p n :=
  nucleonAverage_eq_isoscalarAverage_iff.2 (Or.inl h)

/-- Relabelling the partons commutes with taking the isoscalar average. -/
@[simp]
lemma comap_isoscalarAverage {κ : Type} (σ : κ → Flavor) (p n : Pdf Flavor) :
    comap σ (isoscalarAverage p n) = isoscalarAverage (comap σ p) (comap σ n) := by
  funext k x Q2
  simp only [comap_apply, isoscalarAverage_apply]

/-- If the free neutron is the isospin rotation `τ` of the free proton, for an involution `τ`,
the isoscalar average is invariant under `τ`. -/
lemma comap_isoscalarAverage_comap_self {τ : Flavor → Flavor} (hτ : Function.Involutive τ)
    (p : Pdf Flavor) :
    comap τ (isoscalarAverage p (comap τ p)) = isoscalarAverage p (comap τ p) := by
  funext i x Q2
  simp only [comap_apply, isoscalarAverage_apply, hτ i]
  ring

section isospinPartner

/-! ### The isoscalar average of a hadron and its isospin partner

On the flavour combinations `q + qbar` and `q - qbar` the isoscalar average is the isoscalar
average of the combinations. For densities `p` over parton species and two flavours `u`, `d`, the
average of `p` and of its isospin partner `PDF.speciesSwapFlavor u d p` therefore has, in each
combination, the mean of the `u` and `d` values of `p` at both `u` and `d`, and the value of `p`
at every other flavour. -/

/-- The quark plus antiquark density of an isoscalar average is the isoscalar average of the quark
plus antiquark densities. -/
theorem quarkAddAntiquark_isoscalarAverage (p n : Pdf (Species Flavor)) :
    quarkAddAntiquark (isoscalarAverage p n) =
      isoscalarAverage (quarkAddAntiquark p) (quarkAddAntiquark n) := by
  ext i x Q2
  simp only [quarkAddAntiquark_apply, isoscalarAverage_apply]
  ring

/-- The signed valence density of an isoscalar average is the isoscalar average of the signed
valence densities. -/
theorem quarkSubAntiquark_isoscalarAverage (p n : Pdf (Species Flavor)) :
    quarkSubAntiquark (isoscalarAverage p n) =
      isoscalarAverage (quarkSubAntiquark p) (quarkSubAntiquark n) := by
  ext i x Q2
  simp only [quarkSubAntiquark_apply, isoscalarAverage_apply]
  ring

variable [DecidableEq Flavor] (p : Pdf (Species Flavor)) (u d : Flavor) (x Q2 : ℝ)

/-- The quark plus antiquark density of the isoscalar average of `p` and its isospin partner at
the flavour `u` is the mean of the `u` and `d` values for `p`. -/
theorem quarkAddAntiquark_isoscalarAverage_speciesSwapFlavor_left :
    quarkAddAntiquark (isoscalarAverage p (speciesSwapFlavor u d p)) u x Q2 =
      (quarkAddAntiquark p u x Q2 + quarkAddAntiquark p d x Q2) / 2 := by
  rw [quarkAddAntiquark_isoscalarAverage, quarkAddAntiquark_speciesSwapFlavor,
    isoscalarAverage_apply, isospinConj_apply, Equiv.swap_apply_left]

/-- The quark plus antiquark density of the isoscalar average of `p` and its isospin partner at
the flavour `d` is the mean of the `u` and `d` values for `p`. -/
theorem quarkAddAntiquark_isoscalarAverage_speciesSwapFlavor_right :
    quarkAddAntiquark (isoscalarAverage p (speciesSwapFlavor u d p)) d x Q2 =
      (quarkAddAntiquark p u x Q2 + quarkAddAntiquark p d x Q2) / 2 := by
  rw [quarkAddAntiquark_isoscalarAverage, quarkAddAntiquark_speciesSwapFlavor,
    isoscalarAverage_apply, isospinConj_apply, Equiv.swap_apply_right, add_comm]

/-- At a flavour `i` other than `u` and `d`, the quark plus antiquark density of the isoscalar
average of `p` and its isospin partner is that of `p`. -/
theorem quarkAddAntiquark_isoscalarAverage_speciesSwapFlavor_of_ne {i : Flavor} (hu : i ≠ u)
    (hd : i ≠ d) :
    quarkAddAntiquark (isoscalarAverage p (speciesSwapFlavor u d p)) i x Q2 =
      quarkAddAntiquark p i x Q2 := by
  rw [quarkAddAntiquark_isoscalarAverage, quarkAddAntiquark_speciesSwapFlavor,
    isoscalarAverage_apply, isospinConj_apply, Equiv.swap_apply_of_ne_of_ne hu hd,
    add_self_div_two]

/-- The signed valence density of the isoscalar average of `p` and its isospin partner at the
flavour `u` is the mean of the `u` and `d` values for `p`. -/
theorem quarkSubAntiquark_isoscalarAverage_speciesSwapFlavor_left :
    quarkSubAntiquark (isoscalarAverage p (speciesSwapFlavor u d p)) u x Q2 =
      (quarkSubAntiquark p u x Q2 + quarkSubAntiquark p d x Q2) / 2 := by
  rw [quarkSubAntiquark_isoscalarAverage, quarkSubAntiquark_speciesSwapFlavor,
    isoscalarAverage_apply, isospinConj_apply, Equiv.swap_apply_left]

/-- The signed valence density of the isoscalar average of `p` and its isospin partner at the
flavour `d` is the mean of the `u` and `d` values for `p`. -/
theorem quarkSubAntiquark_isoscalarAverage_speciesSwapFlavor_right :
    quarkSubAntiquark (isoscalarAverage p (speciesSwapFlavor u d p)) d x Q2 =
      (quarkSubAntiquark p u x Q2 + quarkSubAntiquark p d x Q2) / 2 := by
  rw [quarkSubAntiquark_isoscalarAverage, quarkSubAntiquark_speciesSwapFlavor,
    isoscalarAverage_apply, isospinConj_apply, Equiv.swap_apply_right, add_comm]

/-- At a flavour `i` other than `u` and `d`, the signed valence density of the isoscalar average
of `p` and its isospin partner is that of `p`. -/
theorem quarkSubAntiquark_isoscalarAverage_speciesSwapFlavor_of_ne {i : Flavor} (hu : i ≠ u)
    (hd : i ≠ d) :
    quarkSubAntiquark (isoscalarAverage p (speciesSwapFlavor u d p)) i x Q2 =
      quarkSubAntiquark p i x Q2 := by
  rw [quarkSubAntiquark_isoscalarAverage, quarkSubAntiquark_speciesSwapFlavor,
    isoscalarAverage_apply, isospinConj_apply, Equiv.swap_apply_of_ne_of_ne hu hd,
    add_self_div_two]

end isospinPartner

namespace NuclearPdf

variable {nuc : Nucleus}

/-! ### The isospin decomposition -/

/-- An *isospin decomposition* of the per-nucleon densities `f` of a nucleus with `Z` protons and
`N` neutrons: densities `f^{p/A}` of a bound proton and `f^{n/A}` of a bound neutron, in the
per-nucleon momentum fraction, with `f_i^A = (Z f_i^{p/A} + N f_i^{n/A}) / A`. -/
@[ext]
structure IsospinDecomposition (f : NuclearPdf nuc Flavor) where
  /-- The densities `f^{p/A}` of a proton bound in the nucleus. -/
  boundProton : Pdf Flavor
  /-- The densities `f^{n/A}` of a neutron bound in the nucleus. -/
  boundNeutron : Pdf Flavor
  /-- The nuclear densities are the nucleon average of the bound-nucleon densities. -/
  perNucleon_eq : f.perNucleon = nucleonAverage nuc boundProton boundNeutron

namespace IsospinDecomposition

variable {f : NuclearPdf nuc Flavor} (d : f.IsospinDecomposition)

/-- The decomposition at a point: `f_i^A = (Z f_i^{p/A} + N f_i^{n/A}) / A`. -/
lemma perNucleon_apply (i : Flavor) (x Q2 : ℝ) :
    f.perNucleon i x Q2 = (nuc.protonNumber * d.boundProton i x Q2 +
      nuc.neutronNumber * d.boundNeutron i x Q2) / nuc.massNumber := by
  rw [d.perNucleon_eq, nucleonAverage_apply]

/-- The decomposition cleared of its denominator: `A f_i^A = Z f_i^{p/A} + N f_i^{n/A}`. -/
lemma massNumber_mul_perNucleon (i : Flavor) (x Q2 : ℝ) :
    nuc.massNumber * f.perNucleon i x Q2 =
      nuc.protonNumber * d.boundProton i x Q2 + nuc.neutronNumber * d.boundNeutron i x Q2 := by
  rw [d.perNucleon_eq, massNumber_mul_nucleonAverage]

variable (f) in
/-- Every nuclear density has the isospin decomposition in which the bound proton and the bound
neutron both carry the nuclear density itself. -/
def diag : f.IsospinDecomposition where
  boundProton := f.perNucleon
  boundNeutron := f.perNucleon
  perNucleon_eq := (nucleonAverage_self nuc f.perNucleon).symm

@[simp] lemma diag_boundProton : (diag f).boundProton = f.perNucleon := (rfl)
@[simp] lemma diag_boundNeutron : (diag f).boundNeutron = f.perNucleon := (rfl)

/-! ### Underdetermination -/

/-- The isospin decomposition shifted by `g`: the bound-proton densities gain `N g` and the
bound-neutron densities lose `Z g`, which leaves `Z f^{p/A} + N f^{n/A}` and hence the nuclear
density unchanged. -/
def shift (g : Pdf Flavor) : f.IsospinDecomposition where
  boundProton := d.boundProton + (nuc.neutronNumber : ℝ) • g
  boundNeutron := d.boundNeutron - (nuc.protonNumber : ℝ) • g
  perNucleon_eq := by
    rw [d.perNucleon_eq]
    funext i x Q2
    simp only [nucleonAverage_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

@[simp]
lemma shift_boundProton (g : Pdf Flavor) :
    (d.shift g).boundProton = d.boundProton + (nuc.neutronNumber : ℝ) • g :=
  (rfl)

@[simp]
lemma shift_boundNeutron (g : Pdf Flavor) :
    (d.shift g).boundNeutron = d.boundNeutron - (nuc.protonNumber : ℝ) • g :=
  (rfl)

@[simp]
lemma shift_zero : d.shift 0 = d := by
  ext <;> simp

@[simp]
lemma shift_shift (g g' : Pdf Flavor) : (d.shift g).shift g' = d.shift (g + g') := by
  ext <;> simp only [shift_boundProton, shift_boundNeutron, smul_add, add_assoc, sub_sub]

/-- Distinct shifts give distinct decompositions: a nucleus has at least one nucleon, so `Z` and
`N` do not both vanish. -/
theorem shift_injective : Function.Injective d.shift := by
  intro g g' h
  have hp := congrArg boundProton h
  have hn := congrArg boundNeutron h
  simp only [shift_boundProton, shift_boundNeutron, add_right_inj, sub_right_inj] at hp hn
  by_cases hZ : nuc.protonNumber = 0
  · have hN : (nuc.neutronNumber : ℝ) ≠ 0 :=
      nuc.cast_neutronNumber_ne_zero_of_protonNumber_eq_zero hZ
    exact smul_right_injective _ hN hp
  · exact smul_right_injective _ (Nat.cast_ne_zero.2 hZ) hn

@[simp]
theorem shift_inj {g g' : Pdf Flavor} : d.shift g = d.shift g' ↔ g = g' :=
  d.shift_injective.eq_iff

/-- **The decomposition is underdetermined, exactly along shifts.** Any two isospin decompositions
of the same nuclear density differ by a shift. -/
theorem exists_shift_eq (d' : f.IsospinDecomposition) : ∃ g, d.shift g = d' := by
  have hsum (i : Flavor) (x Q2 : ℝ) :
      (nuc.protonNumber : ℝ) * d.boundProton i x Q2 +
          nuc.neutronNumber * d.boundNeutron i x Q2 =
        nuc.protonNumber * d'.boundProton i x Q2 + nuc.neutronNumber * d'.boundNeutron i x Q2 := by
    rw [← d.massNumber_mul_perNucleon, ← d'.massNumber_mul_perNucleon]
  by_cases hZ : nuc.protonNumber = 0
  · -- Without protons, the bound-neutron densities agree and the shift moves the bound protons.
    have hN : (nuc.neutronNumber : ℝ) ≠ 0 :=
      nuc.cast_neutronNumber_ne_zero_of_protonNumber_eq_zero hZ
    refine ⟨(nuc.neutronNumber : ℝ)⁻¹ • (d'.boundProton - d.boundProton), ?_⟩
    ext i x Q2
    · simp only [shift_boundProton, smul_smul, mul_inv_cancel₀ hN, one_smul,
        add_sub_cancel]
    · have h := hsum i x Q2
      simp only [hZ, Nat.cast_zero, zero_mul, zero_add] at h
      simp [hZ, mul_left_cancel₀ hN h]
  · -- With protons, the shift is read off from the bound-neutron densities.
    have hZ' : (nuc.protonNumber : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hZ
    refine ⟨(nuc.protonNumber : ℝ)⁻¹ • (d.boundNeutron - d'.boundNeutron), ?_⟩
    ext i x Q2
    · have h := hsum i x Q2
      simp only [shift_boundProton, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      linear_combination h
    · simp only [shift_boundNeutron, smul_smul, mul_inv_cancel₀ hZ', one_smul, sub_sub_cancel]

/-- A nucleus without neutrons determines the densities of its bound protons: they are the
nuclear densities. -/
theorem boundProton_eq_perNucleon_of_neutronNumber_eq_zero (h : nuc.neutronNumber = 0) :
    d.boundProton = f.perNucleon := by
  rw [d.perNucleon_eq, nucleonAverage_of_neutronNumber_eq_zero h]

/-- A nucleus without protons determines the densities of its bound neutrons: they are the
nuclear densities. -/
theorem boundNeutron_eq_perNucleon_of_protonNumber_eq_zero (h : nuc.protonNumber = 0) :
    d.boundNeutron = f.perNucleon := by
  rw [d.perNucleon_eq, nucleonAverage_of_protonNumber_eq_zero h]

/-! ### Bound isospin symmetry -/

/-- **Bound isospin symmetry** for the isospin rotation `τ` of the parton index: the density of each
parton in the bound neutron is the density of its isospin partner in the bound proton,
`f_i^{n/A} = f_{τ i}^{p/A}`, as for the free nucleons. For a density indexed by quark flavour, `τ`
is `Equiv.swap u d`; for one indexed by parton species, `Species.map (Equiv.swap u d)`. -/
def BoundIsospinSymmetry (τ : Flavor → Flavor) : Prop :=
  d.boundNeutron = comap τ d.boundProton

lemma boundIsospinSymmetry_iff (τ : Flavor → Flavor) :
    d.BoundIsospinSymmetry τ ↔ d.boundNeutron = comap τ d.boundProton :=
  Iff.rfl

variable {d} {τ : Flavor → Flavor}

/-- Under bound isospin symmetry the nuclear densities are fixed by the bound proton's:
`f_i^A = (Z f_i^{p/A} + N f_{τ i}^{p/A}) / A`. -/
theorem perNucleon_apply_of_boundIsospinSymmetry (h : d.BoundIsospinSymmetry τ) (i : Flavor)
    (x Q2 : ℝ) :
    f.perNucleon i x Q2 = (nuc.protonNumber * d.boundProton i x Q2 +
      nuc.neutronNumber * d.boundProton (τ i) x Q2) / nuc.massNumber := by
  rw [d.perNucleon_apply, h, comap_apply]

/-- **The isospin-even combination is the bound proton's.** Under bound isospin symmetry for an
involution `τ`, `f_i^A + f_{τ i}^A = f_i^{p/A} + f_{τ i}^{p/A}`, independently of `Z` and `N`. -/
theorem perNucleon_add_perNucleon_of_boundIsospinSymmetry (h : d.BoundIsospinSymmetry τ)
    (hτ : Function.Involutive τ) (i : Flavor) (x Q2 : ℝ) :
    f.perNucleon i x Q2 + f.perNucleon (τ i) x Q2 =
      d.boundProton i x Q2 + d.boundProton (τ i) x Q2 := by
  have hA : (nuc.massNumber : ℝ) ≠ 0 := by simp
  rw [perNucleon_apply_of_boundIsospinSymmetry h, perNucleon_apply_of_boundIsospinSymmetry h,
    hτ i, Nucleus.cast_neutronNumber]
  field_simp
  ring

/-- **The isospin-odd combination is the bound proton's, diluted by the proton excess.** Under
bound isospin symmetry for an involution `τ`,
`f_i^A - f_{τ i}^A = ((Z - N) / A) (f_i^{p/A} - f_{τ i}^{p/A})`. -/
theorem perNucleon_sub_perNucleon_of_boundIsospinSymmetry (h : d.BoundIsospinSymmetry τ)
    (hτ : Function.Involutive τ) (i : Flavor) (x Q2 : ℝ) :
    f.perNucleon i x Q2 - f.perNucleon (τ i) x Q2 =
      ((nuc.protonNumber - nuc.neutronNumber) / nuc.massNumber : ℝ) *
        (d.boundProton i x Q2 - d.boundProton (τ i) x Q2) := by
  rw [perNucleon_apply_of_boundIsospinSymmetry h, perNucleon_apply_of_boundIsospinSymmetry h,
    hτ i]
  ring

/-- Under bound isospin symmetry for an involution `τ`, a parton and its isospin partner have the
same nuclear density exactly when the nucleus is isoscalar or the bound proton already gives them
the same density. -/
theorem perNucleon_apply_eq_iff (h : d.BoundIsospinSymmetry τ) (hτ : Function.Involutive τ)
    (i : Flavor) (x Q2 : ℝ) :
    f.perNucleon (τ i) x Q2 = f.perNucleon i x Q2 ↔
      nuc.IsIsoscalar ∨ d.boundProton (τ i) x Q2 = d.boundProton i x Q2 := by
  have hA : (nuc.massNumber : ℝ) ≠ 0 := by simp
  rw [eq_comm, ← sub_eq_zero, perNucleon_sub_perNucleon_of_boundIsospinSymmetry h hτ]
  simp only [mul_eq_zero, div_eq_zero_iff, hA, or_false, sub_eq_zero,
    ← nuc.isIsoscalar_iff_cast_protonNumber_eq_cast_neutronNumber]
  exact or_congr_right eq_comm

/-- **An isoscalar nucleus is isospin-symmetric.** Under bound isospin symmetry for an involution
`τ`, an isoscalar nucleus gives a parton and its isospin partner the same density; with `τ` the
exchange of up and down, `f_u^A = f_d^A`, and the isovector combination vanishes. -/
theorem perNucleon_apply_eq_of_isIsoscalar (h : d.BoundIsospinSymmetry τ)
    (hτ : Function.Involutive τ) (hnuc : nuc.IsIsoscalar) (i : Flavor) (x Q2 : ℝ) :
    f.perNucleon (τ i) x Q2 = f.perNucleon i x Q2 :=
  (perNucleon_apply_eq_iff h hτ i x Q2).2 (Or.inl hnuc)

/-- A shift by `g` preserves bound isospin symmetry exactly when `-Z g = N (g ∘ τ)`. -/
theorem boundIsospinSymmetry_shift_iff (h : d.BoundIsospinSymmetry τ) {g : Pdf Flavor} :
    (d.shift g).BoundIsospinSymmetry τ ↔
      -(nuc.protonNumber : ℝ) • g = (nuc.neutronNumber : ℝ) • comap τ g := by
  rw [boundIsospinSymmetry_iff] at h ⊢
  simp [h, sub_eq_add_neg, neg_smul]

/-- **Odd shifts preserve bound isospin symmetry for an isoscalar nucleus.** For an isoscalar
nucleus, a shift by any `g` that is odd under `τ`, `g ∘ τ = -g`, preserves bound isospin
symmetry. -/
theorem boundIsospinSymmetry_shift_of_isIsoscalar (h : d.BoundIsospinSymmetry τ)
    (hnuc : nuc.IsIsoscalar) {g : Pdf Flavor} (hg : comap τ g = -g) :
    (d.shift g).BoundIsospinSymmetry τ := by
  rw [boundIsospinSymmetry_shift_iff h, hg, smul_neg, neg_smul,
    (nuc.isIsoscalar_iff_cast_protonNumber_eq_cast_neutronNumber).1 hnuc]

/-- **Bound isospin symmetry removes the ambiguity away from isoscalar nuclei.** For an involution
`τ` and a nucleus that is not isoscalar, at most one isospin decomposition satisfies bound isospin
symmetry. For an isoscalar nucleus `boundIsospinSymmetry_shift_of_isIsoscalar` instead lets any
`τ`-odd shift preserve it. -/
theorem eq_of_boundIsospinSymmetry {d' : f.IsospinDecomposition} (hτ : Function.Involutive τ)
    (hnuc : ¬nuc.IsIsoscalar) (h : d.BoundIsospinSymmetry τ) (h' : d'.BoundIsospinSymmetry τ) :
    d = d' := by
  obtain ⟨g, rfl⟩ := d.exists_shift_eq d'
  -- Both symmetries together force `-Z g_i = N g_{τ i}` at every point.
  have hg (i : Flavor) (x Q2 : ℝ) :
      -(nuc.protonNumber : ℝ) * g i x Q2 = nuc.neutronNumber * g (τ i) x Q2 := by
    simpa [comap_apply, smul_eq_mul] using
      congrFun (congrFun (congrFun ((boundIsospinSymmetry_shift_iff h).1 h') i) x) Q2
  have hZN : ((nuc.protonNumber : ℝ) - nuc.neutronNumber) * (nuc.protonNumber + nuc.neutronNumber)
      ≠ 0 :=
    mul_ne_zero (nuc.cast_protonNumber_sub_cast_neutronNumber_ne_zero hnuc) (by simp)
  have hg0 : g = 0 := by
    funext i x Q2
    have h2 := hg (τ i) x Q2
    rw [hτ i] at h2
    refine (mul_eq_zero.1 ?_).resolve_left hZN
    linear_combination (-(nuc.protonNumber : ℝ)) * hg i x Q2 + nuc.neutronNumber * h2
  rw [hg0, shift_zero]

variable (f τ) in
/-- For a nucleus that is not isoscalar, the isospin decomposition satisfying bound isospin
symmetry when `τ` is an involution (`boundIsospinSymmetry_isospinSymmetric`): solving
`A f_i^A = Z f_i^{p/A} + N f_{τ i}^{p/A}` together with its image under `τ` gives the bound-proton
densities `f_i^{p/A} = (Z f_i^A - N f_{τ i}^A) / (Z - N)`, and the bound-neutron densities
`f_i^{n/A} = (Z f_{τ i}^A - N f_i^A) / (Z - N)`. -/
def isospinSymmetric (hnuc : ¬nuc.IsIsoscalar) : f.IsospinDecomposition where
  boundProton i x Q2 := (nuc.protonNumber * f.perNucleon i x Q2 -
    nuc.neutronNumber * f.perNucleon (τ i) x Q2) / (nuc.protonNumber - nuc.neutronNumber)
  boundNeutron i x Q2 := (nuc.protonNumber * f.perNucleon (τ i) x Q2 -
    nuc.neutronNumber * f.perNucleon i x Q2) / (nuc.protonNumber - nuc.neutronNumber)
  perNucleon_eq := by
    have hZN : (nuc.protonNumber : ℝ) - nuc.neutronNumber ≠ 0 :=
      nuc.cast_protonNumber_sub_cast_neutronNumber_ne_zero hnuc
    funext i x Q2
    rw [nucleonAverage_apply, eq_div_iff (by simp)]
    field_simp
    simp only [Nucleus.cast_neutronNumber]
    ring

@[simp]
lemma isospinSymmetric_boundProton_apply (hnuc : ¬nuc.IsIsoscalar) (i : Flavor) (x Q2 : ℝ) :
    (isospinSymmetric f τ hnuc).boundProton i x Q2 = (nuc.protonNumber * f.perNucleon i x Q2 -
      nuc.neutronNumber * f.perNucleon (τ i) x Q2) / (nuc.protonNumber - nuc.neutronNumber) :=
  (rfl)

@[simp]
lemma isospinSymmetric_boundNeutron_apply (hnuc : ¬nuc.IsIsoscalar) (i : Flavor) (x Q2 : ℝ) :
    (isospinSymmetric f τ hnuc).boundNeutron i x Q2 = (nuc.protonNumber * f.perNucleon (τ i) x Q2 -
      nuc.neutronNumber * f.perNucleon i x Q2) / (nuc.protonNumber - nuc.neutronNumber) :=
  (rfl)

/-- The decomposition `isospinSymmetric` satisfies bound isospin symmetry for an involution. -/
theorem boundIsospinSymmetry_isospinSymmetric (hτ : Function.Involutive τ)
    (hnuc : ¬nuc.IsIsoscalar) : (isospinSymmetric f τ hnuc).BoundIsospinSymmetry τ := by
  rw [boundIsospinSymmetry_iff]
  funext i x Q2
  rw [comap_apply, isospinSymmetric_boundNeutron_apply, isospinSymmetric_boundProton_apply, hτ i]

/-- **Bound isospin symmetry determines the decomposition away from isoscalar nuclei.** For an
involution `τ` and a nucleus that is not isoscalar, exactly one isospin decomposition satisfies
bound isospin symmetry. -/
theorem existsUnique_boundIsospinSymmetry (hτ : Function.Involutive τ)
    (hnuc : ¬nuc.IsIsoscalar) : ∃! d : f.IsospinDecomposition, d.BoundIsospinSymmetry τ :=
  ⟨isospinSymmetric f τ hnuc, boundIsospinSymmetry_isospinSymmetric hτ hnuc,
    fun _ h => eq_of_boundIsospinSymmetry hτ hnuc h (boundIsospinSymmetry_isospinSymmetric hτ hnuc)⟩

/-- **Lead-208.** With `Z = 82` and `N = 126`, under bound isospin symmetry for an involution `τ`
the isovector combination of lead-208 is `-11/52` times the bound proton's:
`f_i^A - f_{τ i}^A = -(11/52) (f_i^{p/A} - f_{τ i}^{p/A})`. -/
theorem perNucleon_sub_perNucleon_lead208 {f : NuclearPdf Nucleus.lead208 Flavor}
    {d : f.IsospinDecomposition} (h : d.BoundIsospinSymmetry τ) (hτ : Function.Involutive τ)
    (i : Flavor) (x Q2 : ℝ) :
    f.perNucleon i x Q2 - f.perNucleon (τ i) x Q2 =
      -(11 / 52) * (d.boundProton i x Q2 - d.boundProton (τ i) x Q2) := by
  rw [perNucleon_sub_perNucleon_of_boundIsospinSymmetry h hτ]
  norm_num

end IsospinDecomposition

/-! ### Nuclear densities from a bound proton -/

/-- The per-nucleon densities of `nuc` whose bound protons have densities `p`, vanishing outside
`(0, A]`, and whose bound neutrons have the densities `p ∘ τ` given by bound isospin symmetry:
`f_i^A = (Z p_i + N p_{τ i}) / A`. -/
def ofBoundProton (nuc : Nucleus) (τ : Flavor → Flavor) (p : Pdf Flavor)
    (hp : ∀ i x Q2, x ∉ Ioc (0 : ℝ) nuc.massNumber → p i x Q2 = 0) :
    NuclearPdf nuc Flavor where
  perNucleon := nucleonAverage nuc p (comap τ p)
  perNucleon_eq_zero_of_notMem i x Q2 hx := by
    rw [nucleonAverage_apply, comap_apply, hp i x Q2 hx, hp (τ i) x Q2 hx]
    simp

@[simp]
lemma ofBoundProton_perNucleon (τ : Flavor → Flavor) (p : Pdf Flavor)
    (hp : ∀ i x Q2, x ∉ Ioc (0 : ℝ) nuc.massNumber → p i x Q2 = 0) :
    (ofBoundProton nuc τ p hp).perNucleon = nucleonAverage nuc p (comap τ p) :=
  (rfl)

/-- The isospin decomposition of `ofBoundProton nuc τ p hp` into the bound-proton densities `p`
and the bound-neutron densities `p ∘ τ`. -/
def IsospinDecomposition.ofBoundProton (τ : Flavor → Flavor) (p : Pdf Flavor)
    (hp : ∀ i x Q2, x ∉ Ioc (0 : ℝ) nuc.massNumber → p i x Q2 = 0) :
    (NuclearPdf.ofBoundProton nuc τ p hp).IsospinDecomposition where
  boundProton := p
  boundNeutron := comap τ p
  perNucleon_eq := ofBoundProton_perNucleon τ p hp

@[simp]
lemma IsospinDecomposition.ofBoundProton_boundProton (τ : Flavor → Flavor) (p : Pdf Flavor)
    (hp : ∀ i x Q2, x ∉ Ioc (0 : ℝ) nuc.massNumber → p i x Q2 = 0) :
    (IsospinDecomposition.ofBoundProton τ p hp).boundProton = p :=
  (rfl)

@[simp]
lemma IsospinDecomposition.ofBoundProton_boundNeutron (τ : Flavor → Flavor) (p : Pdf Flavor)
    (hp : ∀ i x Q2, x ∉ Ioc (0 : ℝ) nuc.massNumber → p i x Q2 = 0) :
    (IsospinDecomposition.ofBoundProton τ p hp).boundNeutron = comap τ p :=
  (rfl)

/-- The decomposition of `ofBoundProton nuc τ p hp` satisfies bound isospin symmetry for `τ`. -/
theorem IsospinDecomposition.boundIsospinSymmetry_ofBoundProton (τ : Flavor → Flavor)
    (p : Pdf Flavor) (hp : ∀ i x Q2, x ∉ Ioc (0 : ℝ) nuc.massNumber → p i x Q2 = 0) :
    (IsospinDecomposition.ofBoundProton τ p hp).BoundIsospinSymmetry τ := by
  rw [boundIsospinSymmetry_iff, ofBoundProton_boundNeutron, ofBoundProton_boundProton]

/-- Under bound isospin symmetry the nuclear densities are the nucleon average of the bound-proton
densities and their relabelling by `τ`. -/
theorem IsospinDecomposition.perNucleon_eq_of_boundIsospinSymmetry {f : NuclearPdf nuc Flavor}
    {d : f.IsospinDecomposition} {τ : Flavor → Flavor} (h : d.BoundIsospinSymmetry τ) :
    f.perNucleon = nucleonAverage nuc d.boundProton (comap τ d.boundProton) := by
  rw [d.perNucleon_eq, h]

/-- **Bound isospin symmetry characterizes `ofBoundProton`.** A nuclear density with an isospin
decomposition satisfying bound isospin symmetry for `τ` is the one `ofBoundProton` builds from its
bound proton (whose densities vanish outside `(0, A]` by `hp`). -/
theorem eq_ofBoundProton {f : NuclearPdf nuc Flavor} {d : f.IsospinDecomposition}
    {τ : Flavor → Flavor} (h : d.BoundIsospinSymmetry τ)
    (hp : ∀ i x Q2, x ∉ Ioc (0 : ℝ) nuc.massNumber → d.boundProton i x Q2 = 0) :
    f = ofBoundProton nuc τ d.boundProton hp :=
  NuclearPdf.ext (IsospinDecomposition.perNucleon_eq_of_boundIsospinSymmetry h)

end NuclearPdf

end PDF
end Parton
end Particles
end EpsilonEridani
