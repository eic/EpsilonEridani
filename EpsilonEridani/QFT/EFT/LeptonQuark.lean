/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.EFT.EffectiveLagrangian
public import EpsilonEridani.QFT.EFT.FieldContent
public import PhyslibAlpha.QuantumMechanics.AngularMomentum.SelectionRules

/-!
# Four-fermion operators with two leptons and two quarks

The dimension-six operators with two lepton and two quark fields are products of a lepton current
`ψ̄₁ Γ ψ₂` and a quark current `χ̄₁ Γ' χ₂`, coupled to a singlet of the gauge group and of the
Lorentz group. Operators in which a lepton field is contracted with a quark field are linear
combinations of these by the Fierz identities. The colour indices of the two quark fields have a
single invariant contraction. The isospin and spinor indices are contracted by coupling each
current to an irreducible representation, which must be the same for the two currents.

A `CurrentChannel` records the four multiplets and the representation in which the currents are
coupled, and `CurrentChannel.IsInvariant` states the selection rules: conservation of
hypercharge, and the triangle rule for each current and each of the three `SU(2)` factors, namely
isospin and the two factors of the complexified Lorentz group. The channels that satisfy them are
enumerated by the thirteen constructors of `LeptonQuarkStructure`. An operator is such a structure
together with the flavours of the four fields.

The constructors are named after the operators of Grzadkowski et al. That paper lists ten
operators and adds the Hermitian conjugates of the last three. Here an operator and its conjugate
are separate basis elements, so that there are thirteen; a Hermitian Lagrangian has complex
conjugate coefficients on conjugate operators, and hence one real parameter for each of them.

## Main definitions

* `CurrentChannel`, `CurrentChannel.IsInvariant`: the channels and their selection rules.
* `LeptonQuarkStructure`: the thirteen invariant structures.
* `LeptonQuarkOperator L Q`: the operators, with lepton flavours in `L` and quark flavours in `Q`.
* `LeptonQuarkOperator.content`: the field content of an operator.

## Main results

* `LeptonQuarkStructure.existsUnique_channel_eq_iff`: the thirteen structures are exactly the
  invariant channels, without repetition.
* `LeptonQuarkOperator.centralCharge_eq_zero_iff_exists_content_eq`: a field content of mass
  dimension at most six with two lepton and two quark fields has vanishing central charge if and
  only if it is the content of one of the operators.
* `LeptonQuarkOperator.finrank_homogeneousSubmodule_six`: the space of these operators has
  dimension `13 · |L|² · |Q|²`.
* `LeptonQuarkOperator.effectiveLagrangian_eq`: their effective Lagrangian, with the common
  suppression `Λ^(-2)`.

## References

* B. Grzadkowski, M. Iskrzyński, M. Misiak and J. Rosiek, *Dimension-six terms in the Standard
  Model Lagrangian*, JHEP 10 (2010) 085, arXiv:1008.4884, Table 3 for the operators and §7 for
  the classification of the four-fermion operators. The hypercharges there are half of those used
  here.
-/

public section

namespace EpsilonEridani.QFT.EFT

open Finsupp
open EpsilonEridani.QFT.Scattering.DIS.PVES.Electroweak
open PhyslibAlpha.Sl2 (TriangleRule)

/-- A way of coupling a lepton current `ψ̄₁ Γ ψ₂` to a quark current `χ̄₁ Γ' χ₂`. The two currents
transform in the same irreducible representation of isospin and of the complexified Lorentz
group, which is recorded by twice its three spins. The Lorentz representation is `(0, 0)` for
scalar currents, `(1/2, 1/2)` for vector currents, and `(1, 0)` or `(0, 1)` for tensor
currents. -/
@[ext]
structure CurrentChannel where
  /-- The multiplet of the conjugate lepton field `ψ̄₁`. -/
  leptonBar : LeptonMultiplet
  /-- The multiplet of the lepton field `ψ₂`. -/
  lepton : LeptonMultiplet
  /-- The multiplet of the conjugate quark field `χ̄₁`. -/
  quarkBar : QuarkMultiplet
  /-- The multiplet of the quark field `χ₂`. -/
  quark : QuarkMultiplet
  /-- Twice the isospin of either current. -/
  twoI : ℕ
  /-- Twice the left-handed spin of either current. -/
  twoJL : ℕ
  /-- Twice the right-handed spin of either current. -/
  twoJR : ℕ
  deriving DecidableEq

/-- The selection rules for a current `ψ̄₁ Γ ψ₂` of the multiplets `m₁` and `m₂` in the
representation with doubled isospin `twoI` and doubled Lorentz spins `(twoJL, twoJR)`: the
representation occurs in the Clebsch–Gordan decomposition of the product of the two fields, by
`PhyslibAlpha.Sl2.exists_eq_iff_triangleRule`. The conjugate of a left-handed field has
right-handed spin, and conversely. The body is exposed so that the selection rules can be decided
for the finitely many multiplets. -/
@[expose]
def IsAllowedCurrent (m₁ m₂ : Multiplet) (twoI twoJL twoJR : ℕ) : Prop :=
  TriangleRule m₁.twoIsospin m₂.twoIsospin twoI ∧
    TriangleRule m₁.twoRightSpin m₂.twoLeftSpin twoJL ∧
      TriangleRule m₁.twoLeftSpin m₂.twoRightSpin twoJR

instance (m₁ m₂ : Multiplet) (twoI twoJL twoJR : ℕ) :
    Decidable (IsAllowedCurrent m₁ m₂ twoI twoJL twoJR) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem isAllowedCurrent_iff {m₁ m₂ : Multiplet} {twoI twoJL twoJR : ℕ} :
    IsAllowedCurrent m₁ m₂ twoI twoJL twoJR ↔
      TriangleRule m₁.twoIsospin m₂.twoIsospin twoI ∧
        TriangleRule m₁.twoRightSpin m₂.twoLeftSpin twoJL ∧
          TriangleRule m₁.twoLeftSpin m₂.twoRightSpin twoJR := Iff.rfl

/-- A channel is invariant if hypercharge is conserved and both currents exist in the
representation in which they are coupled. The body is exposed for the same reason as that of
`IsAllowedCurrent`. -/
@[expose]
def CurrentChannel.IsInvariant (c : CurrentChannel) : Prop :=
  c.lepton.toMultiplet.Y + c.quark.toMultiplet.Y =
      c.leptonBar.toMultiplet.Y + c.quarkBar.toMultiplet.Y ∧
    IsAllowedCurrent c.leptonBar.toMultiplet c.lepton.toMultiplet c.twoI c.twoJL c.twoJR ∧
      IsAllowedCurrent c.quarkBar.toMultiplet c.quark.toMultiplet c.twoI c.twoJL c.twoJR

instance (c : CurrentChannel) : Decidable c.IsInvariant :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem CurrentChannel.isInvariant_iff {c : CurrentChannel} :
    c.IsInvariant ↔
      c.lepton.toMultiplet.Y + c.quark.toMultiplet.Y =
          c.leptonBar.toMultiplet.Y + c.quarkBar.toMultiplet.Y ∧
        IsAllowedCurrent c.leptonBar.toMultiplet c.lepton.toMultiplet c.twoI c.twoJL c.twoJR ∧
          IsAllowedCurrent c.quarkBar.toMultiplet c.quark.toMultiplet c.twoI c.twoJL c.twoJR :=
  Iff.rfl

/-- The invariant structures of the operators with two lepton and two quark fields. -/
inductive LeptonQuarkStructure where
  /-- `Q_lq^(1) = (l̄ γ_μ l)(q̄ γ^μ q)`, with isospin-singlet currents. -/
  | lq1
  /-- `Q_lq^(3) = (l̄ γ_μ τ^I l)(q̄ γ^μ τ^I q)`, with isospin-triplet currents. -/
  | lq3
  /-- `Q_eu = (ē γ_μ e)(ū γ^μ u)`. -/
  | eu
  /-- `Q_ed = (ē γ_μ e)(d̄ γ^μ d)`. -/
  | ed
  /-- `Q_lu = (l̄ γ_μ l)(ū γ^μ u)`. -/
  | lu
  /-- `Q_ld = (l̄ γ_μ l)(d̄ γ^μ d)`. -/
  | ld
  /-- `Q_qe = (q̄ γ_μ q)(ē γ^μ e)`. -/
  | qe
  /-- `Q_ledq = (l̄^j e)(d̄ q^j)`. -/
  | ledq
  /-- The Hermitian conjugate of `Q_ledq`. -/
  | ledqConj
  /-- `Q_lequ^(1) = (l̄^j e) ε_jk (q̄^k u)`, with scalar currents. -/
  | lequ1
  /-- The Hermitian conjugate of `Q_lequ^(1)`. -/
  | lequ1Conj
  /-- `Q_lequ^(3) = (l̄^j σ_μν e) ε_jk (q̄^k σ^μν u)`, with tensor currents. -/
  | lequ3
  /-- The Hermitian conjugate of `Q_lequ^(3)`. -/
  | lequ3Conj
  deriving DecidableEq, Fintype

namespace LeptonQuarkStructure

/-- The channel of an invariant structure. The body is exposed so that the multiplets and
representations of each structure can be computed. -/
@[expose]
def channel : LeptonQuarkStructure → CurrentChannel
  | lq1 => ⟨.doublet, .doublet, .doublet, .doublet, 0, 1, 1⟩
  | lq3 => ⟨.doublet, .doublet, .doublet, .doublet, 2, 1, 1⟩
  | eu => ⟨.singlet, .singlet, .upSinglet, .upSinglet, 0, 1, 1⟩
  | ed => ⟨.singlet, .singlet, .downSinglet, .downSinglet, 0, 1, 1⟩
  | lu => ⟨.doublet, .doublet, .upSinglet, .upSinglet, 0, 1, 1⟩
  | ld => ⟨.doublet, .doublet, .downSinglet, .downSinglet, 0, 1, 1⟩
  | qe => ⟨.singlet, .singlet, .doublet, .doublet, 0, 1, 1⟩
  | ledq => ⟨.doublet, .singlet, .downSinglet, .doublet, 1, 0, 0⟩
  | ledqConj => ⟨.singlet, .doublet, .doublet, .downSinglet, 1, 0, 0⟩
  | lequ1 => ⟨.doublet, .singlet, .doublet, .upSinglet, 1, 0, 0⟩
  | lequ1Conj => ⟨.singlet, .doublet, .upSinglet, .doublet, 1, 0, 0⟩
  | lequ3 => ⟨.doublet, .singlet, .doublet, .upSinglet, 1, 0, 2⟩
  | lequ3Conj => ⟨.singlet, .doublet, .upSinglet, .doublet, 1, 2, 0⟩

/-- There are thirteen invariant structures. -/
@[simp]
theorem card : Fintype.card LeptonQuarkStructure = 13 := by
  decide

/-- Different structures have different channels. -/
theorem channel_injective : Function.Injective channel := by
  decide

/-- Every structure satisfies the selection rules. -/
theorem isInvariant_channel (t : LeptonQuarkStructure) : t.channel.IsInvariant := by
  revert t
  decide +kernel

/-- Every channel that satisfies the selection rules is the channel of one of the thirteen
structures. -/
theorem exists_channel_eq {c : CurrentChannel} (hc : c.IsInvariant) :
    ∃ t : LeptonQuarkStructure, t.channel = c := by
  -- The triangle rule bounds the three spins, so that finitely many channels remain.
  have key : ∀ (ψ₁ ψ₂ : LeptonMultiplet) (χ₁ χ₂ : QuarkMultiplet) (i a b : Fin 3),
      CurrentChannel.IsInvariant ⟨ψ₁, ψ₂, χ₁, χ₂, i, a, b⟩ →
        ∃ t : LeptonQuarkStructure, t.channel = ⟨ψ₁, ψ₂, χ₁, χ₂, i, a, b⟩ := by
    decide +kernel
  have hbound : ∀ ψ : LeptonMultiplet, ψ.toMultiplet.twoIsospin ≤ 1 ∧
      ψ.toMultiplet.twoLeftSpin ≤ 1 ∧ ψ.toMultiplet.twoRightSpin ≤ 1 := by
    decide +kernel
  obtain ⟨ψ₁, ψ₂, χ₁, χ₂, i, a, b⟩ := c
  obtain ⟨⟨hi, -⟩, ⟨ha, -⟩, ⟨hb, -⟩⟩ := hc.2.1
  have h₁ := hbound ψ₁
  have h₂ := hbound ψ₂
  dsimp only at hi ha hb
  exact key ψ₁ ψ₂ χ₁ χ₂ ⟨i, by omega⟩ ⟨a, by omega⟩ ⟨b, by omega⟩ hc

/-- The thirteen structures enumerate the channels that satisfy the selection rules, without
omission and without repetition. -/
theorem existsUnique_channel_eq_iff {c : CurrentChannel} :
    (∃! t : LeptonQuarkStructure, t.channel = c) ↔ c.IsInvariant := by
  refine ⟨fun ⟨t, ht, _⟩ => ht ▸ t.isInvariant_channel, fun hc => ?_⟩
  obtain ⟨t, rfl⟩ := exists_channel_eq hc
  exact ⟨t, rfl, fun _ h => channel_injective h⟩

/-- The structure of the Hermitian conjugate operator. The first seven structures are
self-conjugate. The body is exposed so that the conjugate of each structure can be computed. -/
@[expose]
def conj : LeptonQuarkStructure → LeptonQuarkStructure
  | ledq => ledqConj
  | ledqConj => ledq
  | lequ1 => lequ1Conj
  | lequ1Conj => lequ1
  | lequ3 => lequ3Conj
  | lequ3Conj => lequ3
  | t => t

/-- Hermitian conjugation of structures is an involution. -/
@[simp]
theorem conj_conj (t : LeptonQuarkStructure) : t.conj.conj = t := by
  cases t <;> rfl

/-- Hermitian conjugation exchanges each field with the conjugate field of its current, and the
two spins of the Lorentz representation. -/
theorem channel_conj (t : LeptonQuarkStructure) :
    t.conj.channel = ⟨t.channel.lepton, t.channel.leptonBar, t.channel.quark, t.channel.quarkBar,
      t.channel.twoI, t.channel.twoJR, t.channel.twoJL⟩ := by
  cases t <;> rfl

/-- A structure is self-conjugate exactly if its currents are vector currents. -/
theorem conj_eq_self_iff {t : LeptonQuarkStructure} :
    t.conj = t ↔ t.channel.twoJL = 1 ∧ t.channel.twoJR = 1 := by
  cases t <;> decide

end LeptonQuarkStructure

/-- A dimension-six operator with two lepton and two quark fields: an invariant structure
together with the flavours of the four fields. The lepton flavours lie in `L` and the quark
flavours in `Q`. -/
@[ext]
structure LeptonQuarkOperator (L Q : Type*) where
  /-- The invariant structure. -/
  form : LeptonQuarkStructure
  /-- The flavour of the conjugate lepton field. -/
  leptonBar : L
  /-- The flavour of the lepton field. -/
  lepton : L
  /-- The flavour of the conjugate quark field. -/
  quarkBar : Q
  /-- The flavour of the quark field. -/
  quark : Q
  deriving DecidableEq, Fintype

namespace LeptonQuarkOperator

variable {L Q : Type*}

/-- An operator with two lepton and two quark fields is a structure and four flavours. -/
def equivProd : LeptonQuarkOperator L Q ≃ LeptonQuarkStructure × (L × L) × (Q × Q) where
  toFun o := (o.form, (o.leptonBar, o.lepton), (o.quarkBar, o.quark))
  invFun x := ⟨x.1, x.2.1.1, x.2.1.2, x.2.2.1, x.2.2.2⟩

/-- There are thirteen operators for each choice of the four flavours. -/
@[simp]
theorem card [Fintype L] [Fintype Q] :
    Fintype.card (LeptonQuarkOperator L Q) = 13 * Fintype.card L ^ 2 * Fintype.card Q ^ 2 := by
  simp only [Fintype.card_congr equivProd, Fintype.card_prod, LeptonQuarkStructure.card]
  ring

/-- The Hermitian conjugate of an operator. It exchanges the flavours of the two fields in each
current. -/
@[expose, simps]
def conj (o : LeptonQuarkOperator L Q) : LeptonQuarkOperator L Q :=
  ⟨o.form.conj, o.lepton, o.leptonBar, o.quark, o.quarkBar⟩

/-- Hermitian conjugation of operators is an involution. -/
@[simp]
theorem conj_conj (o : LeptonQuarkOperator L Q) : o.conj.conj = o := by
  ext <;> simp

/-- The field content of an operator: the fields `ψ̄₁`, `ψ₂`, `χ̄₁` and `χ₂` of its two currents. -/
noncomputable def content (o : LeptonQuarkOperator L Q) : FieldContent L Q :=
  single (.lepton true o.form.channel.leptonBar o.leptonBar) 1 +
      single (.lepton false o.form.channel.lepton o.lepton) 1 +
    (single (.quark true o.form.channel.quarkBar o.quarkBar) 1 +
      single (.quark false o.form.channel.quark o.quark) 1)

theorem content_def (o : LeptonQuarkOperator L Q) :
    o.content = single (.lepton true o.form.channel.leptonBar o.leptonBar) 1 +
        single (.lepton false o.form.channel.lepton o.lepton) 1 +
      (single (.quark true o.form.channel.quarkBar o.quarkBar) 1 +
        single (.quark false o.form.channel.quark o.quark) 1) := (rfl)

/-- The operators have mass weight twelve, that is, mass dimension six. -/
@[simp]
theorem massWeight_content (o : LeptonQuarkOperator L Q) :
    FieldContent.massWeight o.content = 12 := by
  simp [content_def]

/-- The mass dimension of an operator, which is half the mass weight of its field content. -/
noncomputable def massDim (o : LeptonQuarkOperator L Q) : ℕ := FieldContent.massWeight o.content / 2

/-- The operators have mass dimension six. -/
@[simp]
theorem massDim_eq_six (o : LeptonQuarkOperator L Q) : o.massDim = 6 := by
  simp [massDim]

/-- The operator space is homogeneous of mass dimension six. -/
theorem homogeneousSubmodule_six_eq_top (K : Type*) [Field K] :
    homogeneousSubmodule K (massDim (L := L) (Q := Q)) 6 = ⊤ :=
  eq_top_iff.mpr fun _ _ => mem_homogeneousSubmodule_iff.mpr fun o _ => o.massDim_eq_six

/-- The space of operators of mass dimension six with two lepton and two quark fields has
dimension `13 · |L|² · |Q|²`, and in particular dimension thirteen for one generation. -/
theorem finrank_homogeneousSubmodule_six_eq_top (K : Type*) [Field K] [Fintype L] [Fintype Q] :
    Module.finrank K (homogeneousSubmodule K (massDim (L := L) (Q := Q)) 6) =
      13 * Fintype.card L ^ 2 * Fintype.card Q ^ 2 := by
  rw [homogeneousSubmodule_six_eq_top, finrank_top, Module.finrank_finsupp_self, card]

/-- The effective Lagrangian of the operators with two lepton and two quark fields. All of them
are suppressed by the common factor `Λ^(-2)`, unless it is absorbed in the coefficients. -/
theorem effectiveLagrangian_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {N : CoefficientNormalization} (C : WilsonCoefficients N (LeptonQuarkOperator L Q) K) (Λ : K)
    (L₀ : V) (O : LeptonQuarkOperator L Q → V) :
    C.effectiveLagrangian massDim Λ L₀ O =
      L₀ + N.factor Λ 6 • linearCombination K O C.toFinsupp :=
  WilsonCoefficients.effectiveLagrangian_of_mem_homogeneousSubmodule
    (homogeneousSubmodule_six_eq_top K ▸ Submodule.mem_top) Λ L₀ O

/-- The operators contain two lepton fields. -/
@[simp]
theorem leptonCount_content (o : LeptonQuarkOperator L Q) :
    FieldContent.leptonCount o.content = 2 := by
  simp [content_def]

/-- The operators contain two quark fields. -/
@[simp]
theorem quarkCount_content (o : LeptonQuarkOperator L Q) :
    FieldContent.quarkCount o.content = 2 := by
  simp [content_def]

/-- The operators have vanishing central charge. -/
@[simp]
theorem centralCharge_content (o : LeptonQuarkOperator L Q) :
    FieldContent.centralCharge o.content = 0 := by
  have key : ∀ t : LeptonQuarkStructure,
      fermionCentralCharge true t.channel.leptonBar.toMultiplet +
          fermionCentralCharge false t.channel.lepton.toMultiplet +
        (fermionCentralCharge true t.channel.quarkBar.toMultiplet +
          fermionCentralCharge false t.channel.quark.toMultiplet) = 0 := by
    decide +kernel
  simpa [content_def] using key o.form

/-- The field contents of the operators with two lepton and two quark fields, up to mass
dimension six. A field content with two lepton and two quark fields and of mass dimension at most
six has vanishing hypercharge, triality and index parities exactly if it is the content of one of
the operators of `LeptonQuarkOperator`. In particular each such operator conserves lepton and
quark number. -/
theorem centralCharge_eq_zero_iff_exists_content_eq {c : FieldContent L Q}
    (hc : FieldContent.massWeight c ≤ 12) (hl : FieldContent.leptonCount c = 2)
    (hq : FieldContent.quarkCount c = 2) :
    FieldContent.centralCharge c = 0 ↔ ∃ o : LeptonQuarkOperator L Q, o.content = c := by
  refine ⟨fun h => ?_, fun ⟨o, ho⟩ => ho ▸ o.centralCharge_content⟩
  obtain ⟨b₁, ψ₁, p₁, b₂, ψ₂, p₂, b₃, χ₁, s₁, b₄, χ₂, s₂, rfl⟩ :=
    FieldContent.exists_eq_of_leptonCount_of_quarkCount hc hl hq
  -- The central charge does not depend on the flavours, so that finitely many cases remain.
  have key : ∀ x : ((Bool × LeptonMultiplet) × (Bool × LeptonMultiplet)) ×
        ((Bool × QuarkMultiplet) × (Bool × QuarkMultiplet)),
      fermionCentralCharge x.1.1.1 x.1.1.2.toMultiplet +
            fermionCentralCharge x.1.2.1 x.1.2.2.toMultiplet +
          (fermionCentralCharge x.2.1.1 x.2.1.2.toMultiplet +
            fermionCentralCharge x.2.2.1 x.2.2.2.toMultiplet) = 0 →
        ∃ t : LeptonQuarkStructure,
          (x.1 = ((true, t.channel.leptonBar), (false, t.channel.lepton)) ∨
            x.1 = ((false, t.channel.lepton), (true, t.channel.leptonBar))) ∧
          (x.2 = ((true, t.channel.quarkBar), (false, t.channel.quark)) ∨
            x.2 = ((false, t.channel.quark), (true, t.channel.quarkBar))) := by
    decide +kernel
  simp only [map_add, FieldContent.centralCharge_single, one_smul, SMField.centralCharge_lepton,
    SMField.centralCharge_quark] at h
  obtain ⟨t, hlep, hqua⟩ := key (((b₁, ψ₁), (b₂, ψ₂)), ((b₃, χ₁), (b₄, χ₂))) h
  simp only [Prod.mk.injEq] at hlep hqua
  rcases hlep with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩ <;>
    rcases hqua with ⟨⟨rfl, rfl⟩, rfl, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  · exact ⟨⟨t, p₁, p₂, s₁, s₂⟩, content_def _⟩
  · exact ⟨⟨t, p₁, p₂, s₂, s₁⟩, by rw [content_def]; abel⟩
  · exact ⟨⟨t, p₂, p₁, s₁, s₂⟩, by rw [content_def]; abel⟩
  · exact ⟨⟨t, p₂, p₁, s₂, s₁⟩, by rw [content_def]; abel⟩

end LeptonQuarkOperator

end EpsilonEridani.QFT.EFT

end
