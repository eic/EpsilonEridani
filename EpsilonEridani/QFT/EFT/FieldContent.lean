/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak.Representation
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.DeriveFintype

/-!
# Field content of Standard Model operators

A local operator built from Standard Model fields is a contraction of a monomial in the matter
fields, their conjugates, the field strengths and covariant derivatives. This module records the
monomial, that is, how often each building block occurs, and the two properties of an operator
that the monomial alone fixes: its mass dimension and its transformation under the centre of the
symmetry group.

Lepton and quark flavours are labelled by two unrelated types `L` and `Q`, so a flavour index of
one kind cannot be used as an index of the other kind. The gauge quantum numbers of the fermions
are read off from the multiplets of `GenerationAssignments.standardModel`, with hypercharges
normalised so that `Q = T³ + Y/2`.

Mass dimensions are counted in units of one half, so that they are natural numbers: the
`massWeight` of an operator is twice its mass dimension, and dimension six is mass weight twelve.

## Main definitions

* `LeptonMultiplet`, `QuarkMultiplet`: the lepton and quark multiplets of one generation.
* `SMField L Q`: the building blocks of Standard Model operators.
* `FieldContent L Q`: monomials in these building blocks.
* `FieldContent.massWeight`: twice the mass dimension of a monomial.
* `FieldContent.centralCharge`: the hypercharge, the colour triality, and the parities of the
  numbers of isospin, left-handed spinor and right-handed spinor indices of a monomial. A
  monomial has a gauge- and Lorentz-invariant contraction only if all of them vanish.

## Main results

* `FieldContent.finite_setOf_massWeight_le`: for finitely many flavours there are finitely many
  monomials of bounded mass dimension.
* `FieldContent.exists_eq_of_leptonCount_of_quarkCount`: a monomial of mass dimension at most six
  with two lepton and two quark fields consists of these four fields and nothing else.

## References

* B. Grzadkowski, M. Iskrzyński, M. Misiak and J. Rosiek, *Dimension-six terms in the Standard
  Model Lagrangian*, JHEP 10 (2010) 085, arXiv:1008.4884, §§2 and 3.
-/

public section

namespace EpsilonEridani.QFT.EFT

open Finsupp
open EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak

/-- The lepton multiplets of one generation. -/
inductive LeptonMultiplet where
  /-- The left-handed lepton doublet `l`. -/
  | doublet
  /-- The right-handed charged-lepton singlet `e`. -/
  | singlet
  deriving DecidableEq, Fintype

/-- The quark multiplets of one generation. -/
inductive QuarkMultiplet where
  /-- The left-handed quark doublet `q`. -/
  | doublet
  /-- The right-handed up-type singlet `u`. -/
  | upSinglet
  /-- The right-handed down-type singlet `d`. -/
  | downSinglet
  deriving DecidableEq, Fintype

/-- The gauge and chirality labels of a lepton multiplet in the Standard Model. The body is
exposed so that statements about the finitely many multiplets can be decided. -/
@[expose, simp]
def LeptonMultiplet.toMultiplet : LeptonMultiplet → Multiplet
  | .doublet => GenerationAssignments.standardModel.leptonDoublet
  | .singlet => GenerationAssignments.standardModel.electronSinglet

/-- The gauge and chirality labels of a quark multiplet in the Standard Model. The body is
exposed so that statements about the finitely many multiplets can be decided. -/
@[expose, simp]
def QuarkMultiplet.toMultiplet : QuarkMultiplet → Multiplet
  | .doublet => GenerationAssignments.standardModel.quarkDoublet
  | .upSinglet => GenerationAssignments.standardModel.upSinglet
  | .downSinglet => GenerationAssignments.standardModel.downSinglet

/-- The building blocks of local operators in the Standard Model, with lepton flavours in `L` and
quark flavours in `Q`. The flag `conj` distinguishes a matter field (`false`) from its conjugate
(`true`). A field strength stands for both of its chiral parts, that is, for the field strength
and its dual. -/
inductive SMField (L Q : Type*) where
  /-- A lepton field or its conjugate. -/
  | lepton (conj : Bool) (ψ : LeptonMultiplet) (flavour : L)
  /-- A quark field or its conjugate. -/
  | quark (conj : Bool) (ψ : QuarkMultiplet) (flavour : Q)
  /-- The Higgs doublet or its conjugate. -/
  | higgs (conj : Bool)
  /-- The hypercharge field strength. -/
  | hyperchargeStrength
  /-- The weak-isospin field strength. -/
  | isospinStrength
  /-- The gluon field strength. -/
  | gluonStrength
  /-- A covariant derivative. -/
  | covariantDerivative
  deriving DecidableEq, Fintype

/-- The charge group in which `FieldContent.centralCharge` takes values. The components are the
hypercharge `Y`, the colour triality, and the numbers modulo two of isospin-doublet indices,
left-handed spinor indices and right-handed spinor indices. -/
abbrev CentralCharge : Type := ℚ × ZMod 3 × ZMod 2 × ZMod 2 × ZMod 2

/-- The central charge of a fermion field (`false`) or of its conjugate (`true`) in the given
multiplet. A colour triplet has triality one, the isospin parity is that of twice the isospin, and
a left-handed (right-handed) Weyl fermion carries one left-handed
(right-handed) spinor index. Conjugation reverses the gauge charges and exchanges the two kinds of
spinor indices. The body is exposed so that charge conservation can be decided for the finitely
many multiplets. -/
@[expose]
def fermionCentralCharge : Bool → Multiplet → CentralCharge
  | false, m => (m.Y, if m.colorDim = 3 then 1 else 0, (m.twoIsospin : ZMod 2),
      m.twoLeftSpin, m.twoRightSpin)
  | true, m => (-m.Y, if m.colorDim = 3 then -1 else 0, (m.twoIsospin : ZMod 2),
      m.twoRightSpin, m.twoLeftSpin)

namespace SMField

variable {L Q : Type*}

/-- Twice the canonical mass dimension of a building block in four dimensions: `3/2` for a
fermion, `1` for the Higgs doublet and for a covariant derivative, `2` for a field strength. -/
def massWeight : SMField L Q → ℕ
  | .lepton .. | .quark .. => 3
  | .higgs _ | .covariantDerivative => 2
  | .hyperchargeStrength | .isospinStrength | .gluonStrength => 4

@[simp] theorem massWeight_lepton (b : Bool) (ψ : LeptonMultiplet) (p : L) :
    (lepton b ψ p : SMField L Q).massWeight = 3 := (rfl)

@[simp] theorem massWeight_quark (b : Bool) (ψ : QuarkMultiplet) (p : Q) :
    (quark b ψ p : SMField L Q).massWeight = 3 := (rfl)

@[simp] theorem massWeight_higgs (b : Bool) : (higgs b : SMField L Q).massWeight = 2 := (rfl)

@[simp] theorem massWeight_hyperchargeStrength :
    (hyperchargeStrength : SMField L Q).massWeight = 4 := (rfl)

@[simp] theorem massWeight_isospinStrength :
    (isospinStrength : SMField L Q).massWeight = 4 := (rfl)

@[simp] theorem massWeight_gluonStrength : (gluonStrength : SMField L Q).massWeight = 4 := (rfl)

@[simp] theorem massWeight_covariantDerivative :
    (covariantDerivative : SMField L Q).massWeight = 2 := (rfl)

/-- Every building block has positive mass dimension. -/
theorem massWeight_ne_zero (x : SMField L Q) : x.massWeight ≠ 0 := by
  cases x <;> simp

/-- The central charge of a building block. The Higgs doublet has hypercharge `1`. The gauge
fields carry adjoint indices, on which the centre of the gauge group acts trivially, and a field
strength has an even number of spinor indices of either kind. A covariant derivative carries one
spinor index of either kind. -/
def centralCharge : SMField L Q → CentralCharge
  | .lepton b ψ _ => fermionCentralCharge b ψ.toMultiplet
  | .quark b ψ _ => fermionCentralCharge b ψ.toMultiplet
  | .higgs b => (bif b then -1 else 1, 0, 1, 0, 0)
  | .hyperchargeStrength | .isospinStrength | .gluonStrength => 0
  | .covariantDerivative => (0, 0, 0, 1, 1)

@[simp] theorem centralCharge_lepton (b : Bool) (ψ : LeptonMultiplet) (p : L) :
    (lepton b ψ p : SMField L Q).centralCharge = fermionCentralCharge b ψ.toMultiplet := (rfl)

@[simp] theorem centralCharge_quark (b : Bool) (ψ : QuarkMultiplet) (p : Q) :
    (quark b ψ p : SMField L Q).centralCharge = fermionCentralCharge b ψ.toMultiplet := (rfl)

@[simp] theorem centralCharge_higgs (b : Bool) :
    (higgs b : SMField L Q).centralCharge = (bif b then -1 else 1, 0, 1, 0, 0) := (rfl)

@[simp] theorem centralCharge_hyperchargeStrength :
    (hyperchargeStrength : SMField L Q).centralCharge = 0 := (rfl)

@[simp] theorem centralCharge_isospinStrength :
    (isospinStrength : SMField L Q).centralCharge = 0 := (rfl)

@[simp] theorem centralCharge_gluonStrength :
    (gluonStrength : SMField L Q).centralCharge = 0 := (rfl)

@[simp] theorem centralCharge_covariantDerivative :
    (covariantDerivative : SMField L Q).centralCharge = (0, 0, 0, 1, 1) := (rfl)

/-- The indicator of the lepton fields and their conjugates. -/
def leptonCount : SMField L Q → ℕ
  | .lepton .. => 1
  | _ => 0

/-- The indicator of the quark fields and their conjugates. -/
def quarkCount : SMField L Q → ℕ
  | .quark .. => 1
  | _ => 0

@[simp] theorem leptonCount_lepton (b : Bool) (ψ : LeptonMultiplet) (p : L) :
    (lepton b ψ p : SMField L Q).leptonCount = 1 := (rfl)

@[simp] theorem leptonCount_quark (b : Bool) (ψ : QuarkMultiplet) (p : Q) :
    (quark b ψ p : SMField L Q).leptonCount = 0 := (rfl)

@[simp] theorem quarkCount_lepton (b : Bool) (ψ : LeptonMultiplet) (p : L) :
    (lepton b ψ p : SMField L Q).quarkCount = 0 := (rfl)

@[simp] theorem quarkCount_quark (b : Bool) (ψ : QuarkMultiplet) (p : Q) :
    (quark b ψ p : SMField L Q).quarkCount = 1 := (rfl)

@[simp] theorem leptonCount_higgs (b : Bool) :
    (higgs b : SMField L Q).leptonCount = 0 := (rfl)

@[simp] theorem leptonCount_hyperchargeStrength :
    (hyperchargeStrength : SMField L Q).leptonCount = 0 := (rfl)

@[simp] theorem leptonCount_isospinStrength :
    (isospinStrength : SMField L Q).leptonCount = 0 := (rfl)

@[simp] theorem leptonCount_gluonStrength :
    (gluonStrength : SMField L Q).leptonCount = 0 := (rfl)

@[simp] theorem leptonCount_covariantDerivative :
    (covariantDerivative : SMField L Q).leptonCount = 0 := (rfl)

@[simp] theorem quarkCount_higgs (b : Bool) :
    (higgs b : SMField L Q).quarkCount = 0 := (rfl)

@[simp] theorem quarkCount_hyperchargeStrength :
    (hyperchargeStrength : SMField L Q).quarkCount = 0 := (rfl)

@[simp] theorem quarkCount_isospinStrength :
    (isospinStrength : SMField L Q).quarkCount = 0 := (rfl)

@[simp] theorem quarkCount_gluonStrength :
    (gluonStrength : SMField L Q).quarkCount = 0 := (rfl)

@[simp] theorem quarkCount_covariantDerivative :
    (covariantDerivative : SMField L Q).quarkCount = 0 := (rfl)

/-- The leptons are the building blocks with nonzero `leptonCount`. -/
theorem leptonCount_ne_zero_iff {x : SMField L Q} :
    x.leptonCount ≠ 0 ↔ ∃ b ψ p, x = lepton b ψ p := by
  cases x <;> simp

/-- The quarks are the building blocks with nonzero `quarkCount`. -/
theorem quarkCount_ne_zero_iff {x : SMField L Q} :
    x.quarkCount ≠ 0 ↔ ∃ b ψ p, x = quark b ψ p := by
  cases x <;> simp

end SMField

/-- The field content of an operator: how often each building block occurs in it. Addition of
field contents corresponds to multiplication of operators. -/
abbrev FieldContent (L Q : Type*) : Type _ := SMField L Q →₀ ℕ

namespace FieldContent

variable {L Q : Type*}

/-- Twice the mass dimension of an operator with the given field content. -/
noncomputable def massWeight : FieldContent L Q →+ ℕ := weight SMField.massWeight

/-- The central charge of an operator with the given field content. An invariant contraction of
the field content exists only if it vanishes, because the hypercharge group and the centres of
the colour group, the isospin group and the two factors of the complexified Lorentz group act on
the monomial by scalars that it determines. -/
noncomputable def centralCharge : FieldContent L Q →+ CentralCharge :=
  weight SMField.centralCharge

/-- The number of lepton fields, counting conjugate fields with the same sign. -/
noncomputable def leptonCount : FieldContent L Q →+ ℕ := weight SMField.leptonCount

/-- The number of quark fields, counting conjugate fields with the same sign. -/
noncomputable def quarkCount : FieldContent L Q →+ ℕ := weight SMField.quarkCount

@[simp] theorem massWeight_single (x : SMField L Q) (n : ℕ) :
    massWeight (single x n) = n * x.massWeight := by
  simp [massWeight, weight_single]

@[simp] theorem centralCharge_single (x : SMField L Q) (n : ℕ) :
    centralCharge (single x n) = n • x.centralCharge := by
  simp [centralCharge, weight_single]

@[simp] theorem leptonCount_single (x : SMField L Q) (n : ℕ) :
    leptonCount (single x n) = n * x.leptonCount := by
  simp [leptonCount, weight_single]

@[simp] theorem quarkCount_single (x : SMField L Q) (n : ℕ) :
    quarkCount (single x n) = n * x.quarkCount := by
  simp [quarkCount, weight_single]

/-- Only the empty field content has mass dimension zero. -/
@[simp]
theorem massWeight_eq_zero_iff {c : FieldContent L Q} : massWeight c = 0 ↔ c = 0 := by
  have : NonTorsionWeight ℕ (SMField.massWeight (L := L) (Q := Q)) :=
    nonTorsionWeight_of ℕ _ SMField.massWeight_ne_zero
  exact weight_eq_zero_iff_eq_zero _

/-- With finitely many flavours, there are only finitely many field contents of mass dimension at
most `w / 2`. -/
theorem finite_setOf_massWeight_le [Finite L] [Finite Q] (w : ℕ) :
    {c : FieldContent L Q | massWeight c ≤ w}.Finite := by
  have := Fintype.ofFinite L
  have := Fintype.ofFinite Q
  exact finite_of_nat_weight_le _ SMField.massWeight_ne_zero w

/-- A field content on which a weight does not vanish contains a building block of nonzero
weight. -/
private theorem exists_eq_single_add {w : SMField L Q → ℕ} {c : FieldContent L Q}
    (h : weight w c ≠ 0) : ∃ x c', w x ≠ 0 ∧ c = single x 1 + c' := by
  classical
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (weight_apply w c ▸ h)
  obtain ⟨-, hwx⟩ := smul_ne_zero_iff.mp hne
  have hle : single x 1 ≤ c :=
    single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (mem_support_iff.mp hx))
  exact ⟨x, c - single x 1, hwx, (add_tsub_cancel_of_le hle).symm⟩

/-- An operator of mass dimension at most six with two lepton and two quark fields contains no
further building block: four fermions already have dimension six. -/
theorem exists_eq_of_leptonCount_of_quarkCount {c : FieldContent L Q} (hc : massWeight c ≤ 12)
    (hl : leptonCount c = 2) (hq : quarkCount c = 2) :
    ∃ b₁ ψ₁ p₁ b₂ ψ₂ p₂ b₃ χ₁ s₁ b₄ χ₂ s₂,
      c = single (.lepton b₁ ψ₁ p₁) 1 + single (.lepton b₂ ψ₂ p₂) 1 +
        (single (.quark b₃ χ₁ s₁) 1 + single (.quark b₄ χ₂ s₂) 1) := by
  obtain ⟨x, c, hx, rfl⟩ := exists_eq_single_add (w := SMField.leptonCount) (c := c)
    (by rw [← leptonCount, hl]; simp)
  obtain ⟨b₁, ψ₁, p₁, rfl⟩ := SMField.leptonCount_ne_zero_iff.mp hx
  simp only [map_add, leptonCount_single, quarkCount_single, massWeight_single,
    SMField.leptonCount_lepton, SMField.quarkCount_lepton, SMField.massWeight_lepton] at hc hl hq
  obtain ⟨x, c, hx, rfl⟩ := exists_eq_single_add (w := SMField.leptonCount) (c := c)
    (by rw [← leptonCount]; omega)
  obtain ⟨b₂, ψ₂, p₂, rfl⟩ := SMField.leptonCount_ne_zero_iff.mp hx
  simp only [map_add, leptonCount_single, quarkCount_single, massWeight_single,
    SMField.leptonCount_lepton, SMField.quarkCount_lepton, SMField.massWeight_lepton] at hc hl hq
  obtain ⟨x, c, hx, rfl⟩ := exists_eq_single_add (w := SMField.quarkCount) (c := c)
    (by rw [← quarkCount]; omega)
  obtain ⟨b₃, χ₁, s₁, rfl⟩ := SMField.quarkCount_ne_zero_iff.mp hx
  simp only [map_add, quarkCount_single, massWeight_single, SMField.quarkCount_quark,
    SMField.massWeight_quark] at hc hq
  obtain ⟨x, c, hx, rfl⟩ := exists_eq_single_add (w := SMField.quarkCount) (c := c)
    (by rw [← quarkCount]; omega)
  obtain ⟨b₄, χ₂, s₂, rfl⟩ := SMField.quarkCount_ne_zero_iff.mp hx
  simp only [map_add, massWeight_single, SMField.massWeight_quark] at hc
  obtain rfl : c = 0 := massWeight_eq_zero_iff.mp (by omega)
  exact ⟨b₁, ψ₁, p₁, b₂, ψ₂, p₂, b₃, χ₁, s₁, b₄, χ₂, s₂, by rw [add_zero, add_assoc]⟩

end FieldContent

end EpsilonEridani.QFT.EFT

end
