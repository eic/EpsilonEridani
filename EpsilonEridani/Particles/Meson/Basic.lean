/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Basic.Real.Basic
public import EpsilonEridani.Particles.Parton.Flavor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Pseudoscalar mesons as data

A pseudoscalar meson is recorded as explicit data over a flavour type: its mass, its decay
constant, its electric charge in units of the positron charge, and the flavours of its valence
quark and valence antiquark. It is a structure rather than a typeclass on the flavour type, so that
two different mesons over the same flavour type, such as the positive pion and the positive kaon,
can be compared. The mass and the decay constant are positive; the chiral limit is reached as the
limit of a family of such data, never as an instance.

The decay constant is the one of the flavour-changing axial-current matrix element
`⟨0| qbar' γ^μ γ₅ q |M(P)⟩ = i f_M P^μ` between the vacuum and a meson whose valence quark has
flavour `q` and whose valence antiquark has flavour `q'`; in this convention the charged-pion
constant is close to `130 MeV` rather than `92 MeV`.

The valence content enters the valence sum rules of a meson's parton densities only through its
*net valence numbers*: the number of valence quarks minus the number of valence antiquarks of each
flavour, `PseudoscalarMeson.valenceNumber`. For a flavoured meson, one whose valence quark and
antiquark flavours differ, this is `+1` on the quark flavour, `-1` on the antiquark flavour and `0`
elsewhere, and it determines the valence pair (`valenceNumber_eq_iff`). For a meson whose valence
quark and antiquark have the same flavour it vanishes identically (`valenceNumber_eq_zero_iff`).
Weighted by the quark charges, the net valence numbers sum to the meson's charge whenever the
charge is the one carried by the valence pair (`IsChargeConsistent.sum_mul_valenceNumber`).

The data describe a meson with a single valence quark-antiquark pair. The neutral pion, the
superposition `(u ubar - d dbar) / √2`, has no single valence pair and is not an instance; its net
valence numbers vanish, by charge-conjugation invariance, while its individual quark and antiquark
densities do not.

Exchanging two flavours `i` and `j` in the valence content of a meson, with the charge shifted
accordingly, is `PseudoscalarMeson.swapFlavor`; it is an involution, commutes with charge
conjugation, preserves charge consistency and relabels the net valence numbers. Over the light
flavours, at the light-quark charges and the pair up, down, it is isospin conjugation, which
exchanges the two charged pions (`piPlus_swapFlavor_u_d_eq_piMinus`). At the pair down, strange
it sends `π⁺` to the positive kaon of the SU(3) limit, a meson with the valence content and charge
of `kPlus` but the mass and decay constant of the pion (`piPlus_swapFlavor_d_s_valenceNumber`,
`piPlus_swapFlavor_d_s_ne_kPlus`).

Flavour-symmetry breaking is carried as separate data, `FlavorBreaking`: the light-quark mass
difference and the difference between the strange and the average light-quark mass. The isospin
and SU(3) limits are the propositions that one or both vanish, so that a flavour relation can be
stated as a conditional on its limit rather than as an approximate equality. For breaking data
built from quark masses, the limits are exactly the degeneracy of the corresponding masses
(`FlavorBreaking.isIsospinLimit_ofMasses_iff`, `FlavorBreaking.isSU3Limit_ofMasses_iff`).

## Main definitions

* `PseudoscalarMeson`: mass, decay constant, charge and valence flavours of a pseudoscalar meson.
* `PseudoscalarMeson.chargeConj`: the charge-conjugate meson.
* `PseudoscalarMeson.swapFlavor`: the meson with two flavours exchanged in its valence content;
  at the light-quark charges and up, down, the isospin-conjugate meson.
* `PseudoscalarMeson.valenceNumber`: the net valence number of each flavour.
* `PseudoscalarMeson.IsChargeConsistent`: the charge is the valence quark charge minus the
  valence antiquark charge.
* `piPlus`, `piMinus`, `kPlus`, `kMinus`: the charged pions and kaons over `LightFlavor`.
* `FlavorBreaking`: the isospin-breaking parameter and the strange-light mass splitting, with
  the limits `FlavorBreaking.IsIsospinLimit` and `FlavorBreaking.IsSU3Limit`.

## Main results

* `PseudoscalarMeson.valenceNumber_apply_eq_one_iff`, `valenceNumber_apply_eq_neg_one_iff`:
  the net valence number is `+1` exactly on the valence quark flavour and `-1` exactly on the
  valence antiquark flavour of a flavoured meson.
* `PseudoscalarMeson.valenceNumber_eq_iff`: two mesons have the same net valence numbers exactly
  when they share their valence quark and valence antiquark, or when the valence quark and
  antiquark flavours coincide in both mesons.
* `PseudoscalarMeson.valenceQuark_eq_and_valenceAntiquark_eq_of_valenceNumber_eq`: the net
  valence numbers determine the valence quark and valence antiquark of a flavoured meson.
* `PseudoscalarMeson.sum_valenceNumber`: the net valence numbers sum to zero.
* `PseudoscalarMeson.IsChargeConsistent.sum_mul_valenceNumber`: the charge-weighted net valence
  numbers sum to the meson's charge.
* `kPlus_valenceNumber_ne_piPlus_valenceNumber`: the positive pion and the positive kaon have
  different net valence numbers.
* `piPlus_swapFlavor_d_s_valenceNumber`, `piPlus_swapFlavor_d_s_ne_kPlus`: exchanging down and
  strange in `π⁺` gives a meson with the net valence numbers of `K⁺` that is not `kPlus`.
* `FlavorBreaking.isSU3Limit_ofMasses_iff`: the SU(3) limit is the degeneracy of the three
  light-quark masses.

## References

* S. Navas et al. (Particle Data Group), *Review of Particle Physics*, Phys. Rev. D 110 (2024)
  030001: the masses, and the decay constants and their convention in the review *Leptonic decays
  of charged pseudoscalar mesons*.
* G. P. Lepage and S. J. Brodsky, *Exclusive processes in perturbative quantum chromodynamics*,
  Phys. Rev. D 22 (1980) 2157: the exclusive-process formalism; note that it uses the
  `f_π ≈ 92 MeV` normalisation, smaller than the one adopted here by `√2`.
-/

public section

namespace EpsilonEridani.Particles.Meson

/-- A pseudoscalar meson as explicit data over a flavour type: its mass, its decay constant
`f_M` in the convention `⟨0| qbar' γ^μ γ₅ q |M(P)⟩ = i f_M P^μ` for a meson whose valence quark has
flavour `q` and whose valence antiquark has flavour `q'`, its electric charge in units of the
positron charge, and the flavours of its valence quark and valence antiquark. -/
@[ext]
structure PseudoscalarMeson (Flavor : Type*) where
  /-- The meson mass. -/
  mass : ℝ
  /-- The decay constant, in the convention in which the charged-pion value is near `130 MeV`. -/
  decayConstant : ℝ
  /-- The electric charge in units of the positron charge. -/
  charge : ℝ
  /-- The flavour of the valence quark. -/
  valenceQuark : Flavor
  /-- The flavour of the valence antiquark. -/
  valenceAntiquark : Flavor
  /-- The mass is positive: the chiral limit is a limit of a family, not an instance. -/
  mass_pos : 0 < mass
  /-- The decay constant is positive. -/
  decayConstant_pos : 0 < decayConstant

namespace PseudoscalarMeson

variable {Flavor : Type*} (M : PseudoscalarMeson Flavor)

@[simp]
theorem mass_ne_zero : M.mass ≠ 0 := M.mass_pos.ne'

@[simp]
theorem decayConstant_ne_zero : M.decayConstant ≠ 0 := M.decayConstant_pos.ne'

/-! ### Charge conjugation -/

/-- The charge-conjugate meson: the same mass and decay constant, the opposite charge, and the
valence quark and antiquark flavours exchanged. -/
def chargeConj : PseudoscalarMeson Flavor where
  mass := M.mass
  decayConstant := M.decayConstant
  charge := -M.charge
  valenceQuark := M.valenceAntiquark
  valenceAntiquark := M.valenceQuark
  mass_pos := M.mass_pos
  decayConstant_pos := M.decayConstant_pos

@[simp]
theorem chargeConj_mass : M.chargeConj.mass = M.mass := (rfl)

@[simp]
theorem chargeConj_decayConstant : M.chargeConj.decayConstant = M.decayConstant := (rfl)

@[simp]
theorem chargeConj_charge : M.chargeConj.charge = -M.charge := (rfl)

@[simp]
theorem chargeConj_valenceQuark : M.chargeConj.valenceQuark = M.valenceAntiquark := (rfl)

@[simp]
theorem chargeConj_valenceAntiquark : M.chargeConj.valenceAntiquark = M.valenceQuark := (rfl)

@[simp]
theorem chargeConj_chargeConj : M.chargeConj.chargeConj = M := by
  ext <;> simp

theorem chargeConj_involutive :
    Function.Involutive (chargeConj : PseudoscalarMeson Flavor → PseudoscalarMeson Flavor) :=
  chargeConj_chargeConj

theorem chargeConj_injective :
    Function.Injective (chargeConj : PseudoscalarMeson Flavor → PseudoscalarMeson Flavor) :=
  chargeConj_involutive.injective

/-! ### Net valence numbers -/

section ValenceNumber

variable [DecidableEq Flavor]

/-- The net valence number of each flavour: the number of valence quarks of that flavour minus
the number of valence antiquarks of that flavour. -/
def valenceNumber : Flavor → ℤ :=
  Pi.single M.valenceQuark 1 - Pi.single M.valenceAntiquark 1

theorem valenceNumber_apply (a : Flavor) :
    M.valenceNumber a =
      (if a = M.valenceQuark then 1 else 0) - (if a = M.valenceAntiquark then 1 else 0) := by
  simp [valenceNumber, Pi.single_apply]

/-- The net valence numbers of a meson whose valence quark and antiquark have the same flavour
vanish, and only such a meson has vanishing net valence numbers. -/
@[simp]
theorem valenceNumber_eq_zero_iff :
    M.valenceNumber = 0 ↔ M.valenceQuark = M.valenceAntiquark := by
  refine ⟨fun h => ?_, fun h => by simp [valenceNumber, h]⟩
  by_contra hne
  have := congrFun h M.valenceQuark
  simp [valenceNumber_apply, hne] at this

/-- The net valence number is `+1` exactly on the valence quark flavour, and only when that
flavour differs from the valence antiquark flavour. -/
theorem valenceNumber_apply_eq_one_iff (a : Flavor) :
    M.valenceNumber a = 1 ↔ a = M.valenceQuark ∧ a ≠ M.valenceAntiquark := by
  rw [valenceNumber_apply]
  split_ifs <;> simp_all

/-- The net valence number is `-1` exactly on the valence antiquark flavour, and only when that
flavour differs from the valence quark flavour. -/
theorem valenceNumber_apply_eq_neg_one_iff (a : Flavor) :
    M.valenceNumber a = -1 ↔ a = M.valenceAntiquark ∧ a ≠ M.valenceQuark := by
  rw [valenceNumber_apply]
  split_ifs <;> simp_all

theorem valenceNumber_valenceQuark (h : M.valenceQuark ≠ M.valenceAntiquark) :
    M.valenceNumber M.valenceQuark = 1 :=
  (M.valenceNumber_apply_eq_one_iff _).2 ⟨rfl, h⟩

theorem valenceNumber_valenceAntiquark (h : M.valenceQuark ≠ M.valenceAntiquark) :
    M.valenceNumber M.valenceAntiquark = -1 :=
  (M.valenceNumber_apply_eq_neg_one_iff _).2 ⟨rfl, Ne.symm h⟩

/-- A flavour carried by neither the valence quark nor the valence antiquark has net valence
number zero. -/
theorem valenceNumber_apply_eq_zero_of_ne {a : Flavor} (hq : a ≠ M.valenceQuark)
    (ha : a ≠ M.valenceAntiquark) : M.valenceNumber a = 0 := by
  simp [valenceNumber_apply, hq, ha]

@[simp]
theorem chargeConj_valenceNumber : M.chargeConj.valenceNumber = -M.valenceNumber := by
  simp [valenceNumber]

/-- **Equality of net valence numbers.** Two mesons have the same net valence numbers exactly
when they share their valence quark and valence antiquark flavours, or when the valence quark and
antiquark flavours coincide in both mesons; in particular, the net valence numbers determine the
valence pair of a flavoured meson (`valenceQuark_eq_and_valenceAntiquark_eq_of_valenceNumber_eq`).
-/
theorem valenceNumber_eq_iff (M' : PseudoscalarMeson Flavor) :
    M.valenceNumber = M'.valenceNumber ↔
      (M.valenceQuark = M'.valenceQuark ∧ M.valenceAntiquark = M'.valenceAntiquark) ∨
        (M.valenceQuark = M.valenceAntiquark ∧ M'.valenceQuark = M'.valenceAntiquark) := by
  simp only [valenceNumber, sub_eq_add_neg, ← Pi.single_neg]
  rw [Pi.single_add_single_eq_single_add_single (u := (1 : ℤ)) (v := -1) one_ne_zero
    (neg_ne_zero.2 one_ne_zero)]
  simp

/-- The net valence numbers determine the valence pair of a flavoured meson: a flavoured meson
and any meson with the same net valence numbers share their valence quark and valence antiquark
flavours. -/
theorem valenceQuark_eq_and_valenceAntiquark_eq_of_valenceNumber_eq
    (M' : PseudoscalarMeson Flavor) (h : M.valenceNumber = M'.valenceNumber)
    (hM : M.valenceQuark ≠ M.valenceAntiquark) :
    M.valenceQuark = M'.valenceQuark ∧ M.valenceAntiquark = M'.valenceAntiquark := by
  rcases (M.valenceNumber_eq_iff M').1 h with h' | h'
  · exact h'
  · exact absurd h'.1 hM

variable [Fintype Flavor]

/-- The net valence numbers weighted by a flavour function `e` sum to the value of `e` on the
valence quark minus its value on the valence antiquark. -/
theorem sum_mul_valenceNumber {R : Type*} [Ring R] (e : Flavor → R) :
    ∑ a, e a * M.valenceNumber a = e M.valenceQuark - e M.valenceAntiquark := by
  simp [valenceNumber_apply, mul_sub, Finset.sum_sub_distrib]

/-- **The net valence numbers sum to zero**: a meson has as many valence quarks as valence
antiquarks. -/
@[simp]
theorem sum_valenceNumber : ∑ a, M.valenceNumber a = 0 := by
  simpa using M.sum_mul_valenceNumber (fun _ : Flavor => (1 : ℤ))

end ValenceNumber

/-! ### Charge consistency -/

/-- The charge of the meson is the charge carried by its valence pair: for quark charges `e` in
units of the positron charge, a valence quark of flavour `q` and a valence antiquark of flavour
`q'` carry `e q - e q'`. -/
def IsChargeConsistent (e : Flavor → ℝ) : Prop :=
  M.charge = e M.valenceQuark - e M.valenceAntiquark

theorem isChargeConsistent_iff (e : Flavor → ℝ) :
    M.IsChargeConsistent e ↔ M.charge = e M.valenceQuark - e M.valenceAntiquark := Iff.rfl

@[simp]
theorem isChargeConsistent_chargeConj_iff (e : Flavor → ℝ) :
    M.chargeConj.IsChargeConsistent e ↔ M.IsChargeConsistent e := by
  simp only [isChargeConsistent_iff, chargeConj_charge, chargeConj_valenceQuark,
    chargeConj_valenceAntiquark]
  constructor <;> intro h <;> linarith

/-- **Charge from the valence numbers.** For a charge-consistent meson, the net valence numbers
weighted by the quark charges sum to the meson's charge. -/
theorem IsChargeConsistent.sum_mul_valenceNumber [DecidableEq Flavor] [Fintype Flavor]
    {M : PseudoscalarMeson Flavor} {e : Flavor → ℝ} (h : M.IsChargeConsistent e) :
    ∑ a, e a * M.valenceNumber a = M.charge := by
  rw [M.sum_mul_valenceNumber, h]

/-! ### Exchanging two flavours -/

section SwapFlavor

variable [DecidableEq Flavor]

/-- The meson with the flavours `i` and `j` exchanged in its valence content: the same mass and
decay constant, the valence quark and antiquark flavours relabelled by `Equiv.swap i j`, and the
charge shifted by the change this relabelling makes to the charge `e q - e q'` of the valence pair.
Over the light flavours, at the light-quark charges and `i, j = u, d`, it is the isospin
conjugate (`piPlus_swapFlavor_u_d_eq_piMinus`).

Since the mass and decay constant are kept, the exchanged meson is mass-degenerate with `M` by
construction: it names a physical meson only when the exchange of `i` and `j` is a symmetry of the
spectrum, as up and down are for the charged pions. At the pair `d, s` it is the SU(3)-limit
partner of `M` with `M`'s mass and decay constant, so `piPlus.swapFlavor LightFlavor.charge d s` is
not `kPlus`, whose mass and decay constant differ. -/
def swapFlavor (e : Flavor → ℝ) (i j : Flavor) : PseudoscalarMeson Flavor where
  mass := M.mass
  decayConstant := M.decayConstant
  charge := M.charge + (e (Equiv.swap i j M.valenceQuark) - e M.valenceQuark)
    - (e (Equiv.swap i j M.valenceAntiquark) - e M.valenceAntiquark)
  valenceQuark := Equiv.swap i j M.valenceQuark
  valenceAntiquark := Equiv.swap i j M.valenceAntiquark
  mass_pos := M.mass_pos
  decayConstant_pos := M.decayConstant_pos

variable (e : Flavor → ℝ) (i j : Flavor)

@[simp]
theorem swapFlavor_mass : (M.swapFlavor e i j).mass = M.mass := (rfl)

@[simp]
theorem swapFlavor_decayConstant : (M.swapFlavor e i j).decayConstant = M.decayConstant := (rfl)

@[simp]
theorem swapFlavor_charge :
    (M.swapFlavor e i j).charge = M.charge + (e (Equiv.swap i j M.valenceQuark) - e M.valenceQuark)
      - (e (Equiv.swap i j M.valenceAntiquark) - e M.valenceAntiquark) := (rfl)

@[simp]
theorem swapFlavor_valenceQuark :
    (M.swapFlavor e i j).valenceQuark = Equiv.swap i j M.valenceQuark := (rfl)

@[simp]
theorem swapFlavor_valenceAntiquark :
    (M.swapFlavor e i j).valenceAntiquark = Equiv.swap i j M.valenceAntiquark := (rfl)

/-- Exchanging a flavour with itself is the identity. -/
@[simp]
theorem swapFlavor_self : M.swapFlavor e i i = M := by
  ext <;> simp

@[simp]
theorem swapFlavor_swapFlavor : (M.swapFlavor e i j).swapFlavor e i j = M := by
  ext <;> simp only [swapFlavor_mass, swapFlavor_decayConstant, swapFlavor_charge,
    swapFlavor_valenceQuark, swapFlavor_valenceAntiquark, Equiv.swap_apply_self]
  linarith

theorem swapFlavor_involutive :
    Function.Involutive (fun M : PseudoscalarMeson Flavor => M.swapFlavor e i j) :=
  fun M => M.swapFlavor_swapFlavor e i j

/-- The order of the two exchanged flavours does not matter. -/
theorem swapFlavor_comm : M.swapFlavor e i j = M.swapFlavor e j i := by
  ext <;> simp [Equiv.swap_comm]

/-- Exchanging two flavours commutes with charge conjugation. -/
theorem chargeConj_swapFlavor :
    (M.swapFlavor e i j).chargeConj = M.chargeConj.swapFlavor e i j := by
  ext <;> simp only [chargeConj_mass, chargeConj_decayConstant, chargeConj_charge,
    chargeConj_valenceQuark, chargeConj_valenceAntiquark, swapFlavor_mass,
    swapFlavor_decayConstant, swapFlavor_charge, swapFlavor_valenceQuark,
    swapFlavor_valenceAntiquark]
  linarith

/-- Exchanging two flavours preserves charge consistency with the charges `e`: the charge shift is
exactly the change in the charge of the valence pair. -/
@[simp]
theorem isChargeConsistent_swapFlavor_iff :
    (M.swapFlavor e i j).IsChargeConsistent e ↔ M.IsChargeConsistent e := by
  simp only [isChargeConsistent_iff, swapFlavor_charge, swapFlavor_valenceQuark,
    swapFlavor_valenceAntiquark]
  constructor <;> intro h <;> linarith

/-- Exchanging two flavours relabels the net valence numbers. -/
@[simp]
theorem swapFlavor_valenceNumber :
    (M.swapFlavor e i j).valenceNumber = M.valenceNumber ∘ Equiv.swap i j := by
  funext a
  simp only [valenceNumber_apply, swapFlavor_valenceQuark, swapFlavor_valenceAntiquark,
    Function.comp_apply, Equiv.swap_apply_eq_iff]

end SwapFlavor

end PseudoscalarMeson

/-! ### The charged pions and kaons -/

open EpsilonEridani.Particles.Parton (LightFlavor)
open EpsilonEridani.Particles.Parton.LightFlavor

/-- The positive pion `π⁺ = u dbar`, with the Particle Data Group mass and decay constant in MeV. -/
noncomputable def piPlus : PseudoscalarMeson LightFlavor where
  mass := 139.57039
  decayConstant := 130.2
  charge := 1
  valenceQuark := u
  valenceAntiquark := d
  mass_pos := by norm_num
  decayConstant_pos := by norm_num

/-- The positive kaon `K⁺ = u sbar`, with the Particle Data Group mass and decay constant in MeV. -/
noncomputable def kPlus : PseudoscalarMeson LightFlavor where
  mass := 493.677
  decayConstant := 155.7
  charge := 1
  valenceQuark := u
  valenceAntiquark := s
  mass_pos := by norm_num
  decayConstant_pos := by norm_num

/-- The negative pion `π⁻ = d ubar`, the charge conjugate of the positive pion. -/
noncomputable def piMinus : PseudoscalarMeson LightFlavor := piPlus.chargeConj

/-- The negative kaon `K⁻ = s ubar`, the charge conjugate of the positive kaon. -/
noncomputable def kMinus : PseudoscalarMeson LightFlavor := kPlus.chargeConj

@[simp] theorem piPlus_valenceQuark : piPlus.valenceQuark = u := (rfl)

@[simp] theorem piPlus_valenceAntiquark : piPlus.valenceAntiquark = d := (rfl)

@[simp] theorem piPlus_charge : piPlus.charge = 1 := (rfl)

@[simp] theorem piPlus_mass : piPlus.mass = 139.57039 := (rfl)

@[simp] theorem piPlus_decayConstant : piPlus.decayConstant = 130.2 := (rfl)

@[simp] theorem kPlus_valenceQuark : kPlus.valenceQuark = u := (rfl)

@[simp] theorem kPlus_valenceAntiquark : kPlus.valenceAntiquark = s := (rfl)

@[simp] theorem kPlus_charge : kPlus.charge = 1 := (rfl)

@[simp] theorem kPlus_mass : kPlus.mass = 493.677 := (rfl)

@[simp] theorem kPlus_decayConstant : kPlus.decayConstant = 155.7 := (rfl)

@[simp]
theorem piPlus_valenceNumber : piPlus.valenceNumber = Pi.single u 1 - Pi.single d 1 := (rfl)

@[simp]
theorem kPlus_valenceNumber : kPlus.valenceNumber = Pi.single u 1 - Pi.single s 1 := (rfl)

@[simp] theorem piMinus_eq_chargeConj_piPlus : piMinus = piPlus.chargeConj := (rfl)

@[simp] theorem kMinus_eq_chargeConj_kPlus : kMinus = kPlus.chargeConj := (rfl)

theorem isChargeConsistent_piPlus : piPlus.IsChargeConsistent LightFlavor.charge := by
  rw [PseudoscalarMeson.isChargeConsistent_iff]
  norm_num

theorem isChargeConsistent_kPlus : kPlus.IsChargeConsistent LightFlavor.charge := by
  rw [PseudoscalarMeson.isChargeConsistent_iff]
  norm_num

theorem isChargeConsistent_piMinus : piMinus.IsChargeConsistent LightFlavor.charge := by
  rw [piMinus_eq_chargeConj_piPlus, PseudoscalarMeson.isChargeConsistent_chargeConj_iff]
  exact isChargeConsistent_piPlus

theorem isChargeConsistent_kMinus : kMinus.IsChargeConsistent LightFlavor.charge := by
  rw [kMinus_eq_chargeConj_kPlus, PseudoscalarMeson.isChargeConsistent_chargeConj_iff]
  exact isChargeConsistent_kPlus

/-- The positive pion and the positive kaon have different net valence numbers. -/
theorem kPlus_valenceNumber_ne_piPlus_valenceNumber :
    kPlus.valenceNumber ≠ piPlus.valenceNumber := by
  rw [Ne, kPlus.valenceNumber_eq_iff piPlus]
  simp

/-! ### Isospin conjugation of the charged pions -/

/-- **Isospin conjugation exchanges the charged pions**: exchanging up and down at the light-quark
charges sends `π⁺ = u dbar` to `d ubar = π⁻`, the charge `+1` being shifted by `-1/3 - 2/3`
twice. -/
@[simp]
theorem piPlus_swapFlavor_u_d_eq_piMinus :
    piPlus.swapFlavor LightFlavor.charge u d = piMinus := by
  ext <;> norm_num [piMinus_eq_chargeConj_piPlus]

/-- Isospin conjugation of the positive pion is its charge conjugation. -/
theorem piPlus_swapFlavor_u_d_eq_chargeConj :
    piPlus.swapFlavor LightFlavor.charge u d = piPlus.chargeConj :=
  piPlus_swapFlavor_u_d_eq_piMinus.trans piMinus_eq_chargeConj_piPlus

/-! ### The down-strange partner of the positive pion

Exchanging down and strange at the light-quark charges sends `π⁺ = u dbar` to the meson
`u sbar` of charge `+1`, with the pion's mass and decay constant: the positive kaon of the SU(3)
limit, in which the kaon is degenerate with the pion. It has the valence content, the charge and
the net valence numbers of the physical `kPlus`, from which it differs only in its mass and decay
constant. -/

@[simp]
theorem piPlus_swapFlavor_d_s_valenceQuark :
    (piPlus.swapFlavor LightFlavor.charge d s).valenceQuark = u := by
  rw [PseudoscalarMeson.swapFlavor_valenceQuark, piPlus_valenceQuark,
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]

@[simp]
theorem piPlus_swapFlavor_d_s_valenceAntiquark :
    (piPlus.swapFlavor LightFlavor.charge d s).valenceAntiquark = s := by
  rw [PseudoscalarMeson.swapFlavor_valenceAntiquark, piPlus_valenceAntiquark,
    Equiv.swap_apply_left]

/-- The down-strange partner of `π⁺` has charge `+1`: down and strange carry the same charge
`-1/3`, so the exchange shifts nothing. -/
@[simp]
theorem piPlus_swapFlavor_d_s_charge :
    (piPlus.swapFlavor LightFlavor.charge d s).charge = 1 := by
  rw [PseudoscalarMeson.swapFlavor_charge, piPlus_charge, piPlus_valenceQuark,
    piPlus_valenceAntiquark, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
    Equiv.swap_apply_left, charge_s, charge_d]
  norm_num

/-- The down-strange partner of `π⁺` has the net valence numbers of the positive kaon. -/
theorem piPlus_swapFlavor_d_s_valenceNumber :
    (piPlus.swapFlavor LightFlavor.charge d s).valenceNumber = kPlus.valenceNumber := by
  rw [PseudoscalarMeson.valenceNumber_eq_iff, piPlus_swapFlavor_d_s_valenceQuark,
    piPlus_swapFlavor_d_s_valenceAntiquark, kPlus_valenceQuark, kPlus_valenceAntiquark]
  exact Or.inl ⟨rfl, rfl⟩

/-- The down-strange partner of `π⁺` is not the physical positive kaon: it carries the pion's
mass. -/
theorem piPlus_swapFlavor_d_s_ne_kPlus : piPlus.swapFlavor LightFlavor.charge d s ≠ kPlus := by
  intro h
  have := congrArg PseudoscalarMeson.mass h
  rw [PseudoscalarMeson.swapFlavor_mass, piPlus_mass, kPlus_mass] at this
  norm_num at this

/-! ### Flavour-symmetry breaking -/

/-- Flavour-symmetry breaking as data: the light-quark mass difference `m_d - m_u`, whose
vanishing is the isospin limit, and the difference `m_s - (m_u + m_d) / 2` between the strange
and the average light-quark mass, whose vanishing together with the first is the SU(3) limit.
Both are differences rather than ratios, so that each limit is the vanishing of a parameter. -/
@[ext]
structure FlavorBreaking where
  /-- The isospin-breaking parameter, the light-quark mass difference `m_d - m_u`. -/
  isospinBreaking : ℝ
  /-- The strange-light mass splitting, the difference `m_s - (m_u + m_d) / 2` between the
  strange and the average light-quark mass. -/
  strangeMassSplitting : ℝ

namespace FlavorBreaking

/-- The isospin limit: the light-quark mass difference vanishes. -/
def IsIsospinLimit (b : FlavorBreaking) : Prop := b.isospinBreaking = 0

/-- The SU(3) flavour limit: both the light-quark mass difference and the strange-light mass
splitting vanish. -/
def IsSU3Limit (b : FlavorBreaking) : Prop :=
  b.isospinBreaking = 0 ∧ b.strangeMassSplitting = 0

theorem isIsospinLimit_iff (b : FlavorBreaking) :
    b.IsIsospinLimit ↔ b.isospinBreaking = 0 := Iff.rfl

theorem isSU3Limit_iff (b : FlavorBreaking) :
    b.IsSU3Limit ↔ b.isospinBreaking = 0 ∧ b.strangeMassSplitting = 0 := Iff.rfl

/-- The SU(3) limit implies the isospin limit. -/
theorem IsSU3Limit.isIsospinLimit {b : FlavorBreaking} (h : b.IsSU3Limit) : b.IsIsospinLimit :=
  h.1

/-- The breaking parameters of the light-quark masses `m_u`, `m_d`, `m_s`. -/
noncomputable def ofMasses (mu md ms : ℝ) : FlavorBreaking where
  isospinBreaking := md - mu
  strangeMassSplitting := ms - (mu + md) / 2

@[simp]
theorem ofMasses_isospinBreaking (mu md ms : ℝ) :
    (ofMasses mu md ms).isospinBreaking = md - mu := (rfl)

@[simp]
theorem ofMasses_strangeMassSplitting (mu md ms : ℝ) :
    (ofMasses mu md ms).strangeMassSplitting = ms - (mu + md) / 2 := (rfl)

/-- The isospin limit of quark-mass breaking data is the degeneracy of the up and down masses. -/
@[simp]
theorem isIsospinLimit_ofMasses_iff (mu md ms : ℝ) :
    (ofMasses mu md ms).IsIsospinLimit ↔ mu = md := by
  rw [isIsospinLimit_iff, ofMasses_isospinBreaking, sub_eq_zero, eq_comm]

/-- The SU(3) limit of quark-mass breaking data is the degeneracy of all three light-quark
masses. -/
@[simp]
theorem isSU3Limit_ofMasses_iff (mu md ms : ℝ) :
    (ofMasses mu md ms).IsSU3Limit ↔ mu = md ∧ md = ms := by
  rw [isSU3Limit_iff, ofMasses_isospinBreaking, ofMasses_strangeMassSplitting]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith

/-- The isospin limit is strictly weaker than the SU(3) limit: degenerate up and down masses with
a heavier strange quark are in the first and not the second. -/
theorem exists_isIsospinLimit_not_isSU3Limit :
    ∃ b : FlavorBreaking, b.IsIsospinLimit ∧ ¬ b.IsSU3Limit :=
  ⟨ofMasses 0 0 1, by simp⟩

end FlavorBreaking

end EpsilonEridani.Particles.Meson
