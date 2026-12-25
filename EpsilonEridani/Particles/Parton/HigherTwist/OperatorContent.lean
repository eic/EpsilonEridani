/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.Particles.Parton.HigherTwist.Basic

/-!
# Collinear twist of light-cone operators with covariant derivatives

This module extends the collinear twist of `EpsilonEridani.Particles.Parton.HigherTwist.Basic`
from derivative-free field content to operators carrying covariant-derivative insertions.

The covariant derivative `D^μ = ∂^μ - i g A^μ` has mass dimension `1`. In the light-cone basis
`v^+ = n·v`, `v^- = nbar·v`, its components `D^+`, `D^i` (`i` transverse) and `D^-` rescale
under a boost of rapidity `η` along the light-cone axis by `e^{η}`, `1` and `e^{-η}`, so their
light-cone spins are `1`, `0` and `-1` and their twists, dimension minus spin, are `0`, `1` and
`2`.

An operator monomial is recorded by its `OperatorContent`: the multiset of its field insertions
together with the multiset of its covariant-derivative insertions. Which field a derivative acts
on, the light-cone positions and the Dirac and colour structure do not enter the grading. Twist
stays additive and equal to mass dimension minus light-cone spin.

Two features are new compared with derivative-free operators. First, `D^+` has twist zero, so any
number of `D^+` insertions leaves the twist unchanged while raising the mass dimension and the
light-cone spin by one each. These are the local operators `ψbar γ^+ (i D^+)^k ψ` produced by the
Taylor expansion of a light-cone operator with a straight gauge link along its light-like
separation, which all have the twist of the light-cone operator. Twist therefore no longer bounds
the number of insertions; it bounds the number of insertions other than `D^+`
(`OperatorContent.card_add_card_le_twist`).

Second, the classifications acquire `D^i` and `D^-` insertions. A quark-number-neutral operator of
twist three with at least one field is either a derivative-free twist-three operator dressed with
`D^+` insertions, or a twist-two field content with one `D^i`, or a single `F^{+i}` with two `D^i`
or one `D^-`. In particular, up to `D^+` insertions, the twist-three operators bilinear in the quark
field are the two-field operators with a bad component (`ψbar_+ ψ_-`, `ψbar_- ψ_+`), the
transverse-derivative operator `ψbar_+ D^i ψ_+` and the quark-gluon-quark operator
`ψbar_+ F^{+i} ψ_+`. These are the structures that the equations of motion relate. The light-cone
constraint of `EpsilonEridani.Particles.Parton.HigherTwist.QuarkConstraint` expresses `ψ_-` through
`D^i ψ_+` and the quark mass, and `[D^+, D^i] = -i g F^{+i}` relates `D^i` to `F^{+i}`; both sides
of the commutator have twist one.

## Main definitions

* `DerivativeComponent`: a light-cone component `D^+`, `D^i` or `D^-` of the covariant
  derivative, with its light-cone spin and twist.
* `DerivativeContent`: the multiset of covariant-derivative insertions of an operator, with
  `DerivativeContent.massDimension`, `DerivativeContent.lightConeSpin` and
  `DerivativeContent.twist`.
* `OperatorContent`: the field content and derivative content of an operator monomial, with
  `OperatorContent.massDimension`, `OperatorContent.lightConeSpin`, `OperatorContent.twist` and
  `OperatorContent.quarkNumber`.

## Main statements

* `OperatorContent.twist_eq_massDimension_sub_lightConeSpin`: twist is dimension minus spin.
* `OperatorContent.twist_add`: twist is additive under products of operators.
* `DerivativeContent.twist_filter_ne_plus`: `D^+` insertions do not contribute to the twist.
* `DerivativeContent.twist_eq_zero_iff`, `DerivativeContent.twist_eq_one_iff`,
  `DerivativeContent.twist_eq_two_iff`: the derivative contents of twist at most two.
* `OperatorContent.card_add_card_le_twist`: an operator has twist at least its number of fields
  plus its number of `D^i` and `D^-` insertions.
* `OperatorContent.twist_eq_one_iff`, `OperatorContent.twist_eq_two_iff`,
  `OperatorContent.twist_eq_three_iff`: how the twist of an operator with at least one field
  splits between its fields and its derivatives.
* `OperatorContent.twist_eq_one_iff_of_quarkNumber_eq_zero`,
  `OperatorContent.twist_eq_two_iff_of_quarkNumber_eq_zero`,
  `OperatorContent.twist_eq_three_iff_of_quarkNumber_eq_zero`: the quark-number-neutral
  operators with at least one field of twist one, two and three, with covariant derivatives.

## References

* R. L. Jaffe, *Spin, twist and hadron structure in deep inelastic processes*,
  arXiv:hep-ph/9602236.
* V. M. Braun, G. P. Korchemsky, D. Müller, *The uses of conformal symmetry in QCD*,
  Prog. Part. Nucl. Phys. 51 (2003) 311, arXiv:hep-ph/0306057.
-/

public section

namespace EpsilonEridani.Particles.Parton.HigherTwist

/-- The light-cone components of the covariant derivative `D^μ = ∂^μ - i g A^μ`, up to the
transverse index. -/
inductive DerivativeComponent
  /-- The component `D^+ = n·D`, of light-cone spin `1`. -/
  | plus
  /-- The transverse components `D^i`, of light-cone spin `0`. -/
  | transverse
  /-- The component `D^- = nbar·D`, of light-cone spin `-1`. -/
  | minus
  deriving DecidableEq

namespace DerivativeComponent

/-- The light-cone spin of a covariant-derivative component: the exponent of `e^η` by which it
rescales under a boost of rapidity `η` along the light-cone axis. -/
def lightConeSpin : DerivativeComponent → ℚ
  | plus => 1
  | transverse => 0
  | minus => -1

/-- The collinear twist of a covariant-derivative component, its mass dimension `1` minus its
light-cone spin (`twist_eq_one_sub_lightConeSpin`). -/
def twist : DerivativeComponent → ℕ
  | plus => 0
  | transverse => 1
  | minus => 2

@[simp] theorem lightConeSpin_plus : plus.lightConeSpin = 1 := (rfl)

@[simp] theorem lightConeSpin_transverse : transverse.lightConeSpin = 0 := (rfl)

@[simp] theorem lightConeSpin_minus : minus.lightConeSpin = -1 := (rfl)

@[simp, grind =] theorem twist_plus : plus.twist = 0 := (rfl)

@[simp, grind =] theorem twist_transverse : transverse.twist = 1 := (rfl)

@[simp, grind =] theorem twist_minus : minus.twist = 2 := (rfl)

/-- The twist of a covariant-derivative component is its mass dimension `1` minus its light-cone
spin. -/
theorem twist_eq_one_sub_lightConeSpin (d : DerivativeComponent) :
    (d.twist : ℚ) = 1 - d.lightConeSpin := by
  cases d <;> norm_num

/-- The covariant-derivative component of twist zero is `D^+`. -/
@[simp] theorem twist_eq_zero_iff {d : DerivativeComponent} : d.twist = 0 ↔ d = plus := by
  cases d <;> simp

/-- The covariant-derivative components of twist one are the transverse ones. -/
@[simp] theorem twist_eq_one_iff {d : DerivativeComponent} : d.twist = 1 ↔ d = transverse := by
  cases d <;> simp

/-- The covariant-derivative component of twist two is `D^-`. -/
@[simp] theorem twist_eq_two_iff {d : DerivativeComponent} : d.twist = 2 ↔ d = minus := by
  cases d <;> simp

/-- Every covariant-derivative component other than `D^+` has twist at least one. -/
theorem one_le_twist_of_ne_plus {d : DerivativeComponent} (h : d ≠ plus) : 1 ≤ d.twist := by
  cases d <;> simp_all

end DerivativeComponent

/-- The covariant-derivative content of a light-cone operator monomial: the multiset of its
covariant-derivative insertions. -/
abbrev DerivativeContent : Type := Multiset DerivativeComponent

namespace DerivativeContent

/-- The mass dimension of the covariant-derivative insertions, one for each insertion. -/
def massDimension (D : DerivativeContent) : ℚ := Multiset.card D

/-- The light-cone spin of the covariant-derivative insertions, the sum of their light-cone
spins. -/
def lightConeSpin (D : DerivativeContent) : ℚ := (D.map DerivativeComponent.lightConeSpin).sum

/-- The collinear twist of the covariant-derivative insertions, the sum of their twists; it equals
their mass dimension minus their light-cone spin (`twist_eq_massDimension_sub_lightConeSpin`). -/
def twist (D : DerivativeContent) : ℕ := (D.map DerivativeComponent.twist).sum

theorem massDimension_def (D : DerivativeContent) : massDimension D = Multiset.card D := (rfl)

theorem lightConeSpin_def (D : DerivativeContent) :
    lightConeSpin D = (D.map DerivativeComponent.lightConeSpin).sum := (rfl)

theorem twist_def (D : DerivativeContent) : twist D = (D.map DerivativeComponent.twist).sum :=
  (rfl)

@[simp] theorem massDimension_zero : massDimension 0 = 0 := by simp [massDimension_def]

@[simp] theorem lightConeSpin_zero : lightConeSpin 0 = 0 := (rfl)

@[simp, grind =] theorem twist_zero : twist 0 = 0 := (rfl)

@[simp] theorem massDimension_cons (d : DerivativeComponent) (D : DerivativeContent) :
    massDimension (d ::ₘ D) = 1 + massDimension D := by
  simp [massDimension_def, add_comm]

@[simp] theorem lightConeSpin_cons (d : DerivativeComponent) (D : DerivativeContent) :
    lightConeSpin (d ::ₘ D) = d.lightConeSpin + lightConeSpin D := by
  simp [lightConeSpin_def]

@[simp, grind =] theorem twist_cons (d : DerivativeComponent) (D : DerivativeContent) :
    twist (d ::ₘ D) = d.twist + twist D := by
  simp [twist_def]

-- Not `@[simp]`: `simp` already rewrites `insert` to `cons` by `Multiset.insert_eq_cons`. This
-- lets `grind` evaluate derivative contents written in the `{d, d'}` notation.
@[grind =] theorem twist_insert (d : DerivativeComponent) (D : DerivativeContent) :
    twist (insert d D) = d.twist + twist D := by
  simp

@[simp] theorem massDimension_singleton (d : DerivativeComponent) : massDimension {d} = 1 := by
  simp [massDimension_def]

@[simp] theorem lightConeSpin_singleton (d : DerivativeComponent) :
    lightConeSpin {d} = d.lightConeSpin := by
  simp [lightConeSpin_def]

@[simp, grind =] theorem twist_singleton (d : DerivativeComponent) : twist {d} = d.twist := by
  simp [twist_def]

/-- The mass dimension is additive under products of operators. -/
@[simp] theorem massDimension_add (D D' : DerivativeContent) :
    massDimension (D + D') = massDimension D + massDimension D' := by
  simp [massDimension_def]

/-- The light-cone spin is additive under products of operators. -/
@[simp] theorem lightConeSpin_add (D D' : DerivativeContent) :
    lightConeSpin (D + D') = lightConeSpin D + lightConeSpin D' := by
  simp [lightConeSpin_def]

/-- Twist is additive under products of operators. -/
@[simp, grind =] theorem twist_add (D D' : DerivativeContent) :
    twist (D + D') = twist D + twist D' := by
  simp [twist_def]

/-- `k` insertions of a covariant-derivative component have mass dimension `k`. -/
@[simp] theorem massDimension_replicate (k : ℕ) (d : DerivativeComponent) :
    massDimension (Multiset.replicate k d) = k := by
  simp [massDimension_def]

/-- `k` insertions of a covariant-derivative component have `k` times its light-cone spin; for
`D^+` this is `k`. -/
@[simp] theorem lightConeSpin_replicate (k : ℕ) (d : DerivativeComponent) :
    lightConeSpin (Multiset.replicate k d) = k * d.lightConeSpin := by
  simp [lightConeSpin_def]

/-- `k` insertions of a covariant-derivative component have `k` times its twist; for `D^+` this
is zero. -/
@[simp] theorem twist_replicate (k : ℕ) (d : DerivativeComponent) :
    twist (Multiset.replicate k d) = k * d.twist := by
  simp [twist_def]

/-- The twist of covariant-derivative insertions is their mass dimension minus their light-cone
spin. -/
theorem twist_eq_massDimension_sub_lightConeSpin (D : DerivativeContent) :
    (twist D : ℚ) = massDimension D - lightConeSpin D := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons d D ih =>
    simp only [twist_cons, massDimension_cons, lightConeSpin_cons, Nat.cast_add, ih,
      d.twist_eq_one_sub_lightConeSpin, sub_add_sub_comm]

/-- Covariant-derivative insertions have twist zero exactly when they are all `D^+`. -/
@[simp] theorem twist_eq_zero_iff {D : DerivativeContent} :
    twist D = 0 ↔ ∀ d ∈ D, d = .plus := by
  simp [twist_def, Multiset.sum_eq_zero_iff]

/-- The `D^+` insertions do not contribute to the twist: it is carried by the `D^i` and `D^-`
insertions. -/
@[simp] theorem twist_filter_ne_plus (D : DerivativeContent) :
    twist (D.filter (· ≠ .plus)) = twist D := by
  induction D using Multiset.induction_on with
  | empty => simp
  | cons d D ih => cases d <;> simp [ih]

/-- Covariant-derivative insertions none of which is `D^+` have twist at least their number. -/
theorem card_le_twist_of_forall_ne_plus {D : DerivativeContent} (hD : ∀ d ∈ D, d ≠ .plus) :
    Multiset.card D ≤ twist D := by
  simpa [twist_def] using Multiset.card_nsmul_le_sum (a := 1) (s := D.map DerivativeComponent.twist)
    (Multiset.forall_mem_map_iff.2 fun d hd ↦ DerivativeComponent.one_le_twist_of_ne_plus (hD d hd))

/-- Covariant-derivative insertions have twist at least their number of `D^i` and `D^-`
insertions. -/
@[grind .] theorem card_filter_ne_plus_le_twist (D : DerivativeContent) :
    Multiset.card (D.filter (· ≠ .plus)) ≤ twist D :=
  twist_filter_ne_plus D ▸ card_le_twist_of_forall_ne_plus fun _ ↦ Multiset.of_mem_filter

/-- Covariant-derivative insertions have twist one exactly when, apart from `D^+` insertions,
they are a single `D^i`. -/
theorem twist_eq_one_iff {D : DerivativeContent} :
    twist D = 1 ↔ D.filter (· ≠ .plus) = {.transverse} := by
  rw [← twist_filter_ne_plus]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hcard := card_le_twist_of_forall_ne_plus (D := D.filter (· ≠ .plus))
    fun _ ↦ Multiset.of_mem_filter
  generalize D.filter (· ≠ .plus) = E at h hcard ⊢
  obtain h0 | h1 : Multiset.card E = 0 ∨ Multiset.card E = 1 := by omega
  · simp_all
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 h1
    simpa using h

/-- Covariant-derivative insertions have twist two exactly when, apart from `D^+` insertions,
they are two `D^i` or a single `D^-`. -/
theorem twist_eq_two_iff {D : DerivativeContent} :
    twist D = 2 ↔ D.filter (· ≠ .plus) = {.transverse, .transverse} ∨
      D.filter (· ≠ .plus) = {.minus} := by
  rw [← twist_filter_ne_plus]
  refine ⟨fun h ↦ ?_, by rintro (h | h) <;> simp [h]⟩
  have hE : ∀ d ∈ D.filter (· ≠ .plus), d ≠ .plus := fun _ ↦ Multiset.of_mem_filter
  have hcard := card_le_twist_of_forall_ne_plus hE
  generalize D.filter (· ≠ .plus) = E at h hE hcard ⊢
  obtain h0 | h1 | h2 : Multiset.card E = 0 ∨ Multiset.card E = 1 ∨ Multiset.card E = 2 := by
    omega
  · simp_all
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 h1
    exact .inr (by simpa using h)
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 h2
    have ha := hE a (by simp)
    have hb := hE b (by simp)
    cases a <;> cases b <;> simp_all

end DerivativeContent

/-- The content of a light-cone operator monomial with covariant derivatives: the multiset of its
field insertions and the multiset of its covariant-derivative insertions. Which field each
derivative acts on does not enter the grading. The product of two operators has the sum of their
contents. -/
@[ext] structure OperatorContent where
  /-- The field insertions of the operator. -/
  fields : FieldContent
  /-- The covariant-derivative insertions of the operator. -/
  derivatives : DerivativeContent

namespace OperatorContent

instance : Zero OperatorContent := ⟨⟨0, 0⟩⟩

instance : Add OperatorContent :=
  ⟨fun O O' ↦ ⟨O.fields + O'.fields, O.derivatives + O'.derivatives⟩⟩

@[simp] theorem fields_zero : (0 : OperatorContent).fields = 0 := (rfl)

@[simp] theorem derivatives_zero : (0 : OperatorContent).derivatives = 0 := (rfl)

@[simp] theorem fields_add (O O' : OperatorContent) : (O + O').fields = O.fields + O'.fields :=
  (rfl)

@[simp] theorem derivatives_add (O O' : OperatorContent) :
    (O + O').derivatives = O.derivatives + O'.derivatives := (rfl)

instance : AddCommMonoid OperatorContent where
  add_assoc _ _ _ := OperatorContent.ext (by simp [add_assoc]) (by simp [add_assoc])
  zero_add _ := OperatorContent.ext (by simp) (by simp)
  add_zero _ := OperatorContent.ext (by simp) (by simp)
  add_comm _ _ := OperatorContent.ext (by simp [add_comm]) (by simp [add_comm])
  nsmul n O := ⟨n • O.fields, n • O.derivatives⟩
  nsmul_zero _ := OperatorContent.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := OperatorContent.ext (succ_nsmul _ _) (succ_nsmul _ _)

@[simp] theorem fields_nsmul (n : ℕ) (O : OperatorContent) : (n • O).fields = n • O.fields :=
  (rfl)

@[simp] theorem derivatives_nsmul (n : ℕ) (O : OperatorContent) :
    (n • O).derivatives = n • O.derivatives := (rfl)

/-- The mass dimension of an operator, that of its fields plus that of its covariant
derivatives. -/
def massDimension (O : OperatorContent) : ℚ :=
  O.fields.massDimension + O.derivatives.massDimension

/-- The light-cone spin of an operator, that of its fields plus that of its covariant
derivatives. -/
def lightConeSpin (O : OperatorContent) : ℚ :=
  O.fields.lightConeSpin + O.derivatives.lightConeSpin

/-- The collinear twist of an operator, that of its fields plus that of its covariant derivatives;
it equals the mass dimension minus the light-cone spin
(`twist_eq_massDimension_sub_lightConeSpin`). -/
def twist (O : OperatorContent) : ℕ := O.fields.twist + O.derivatives.twist

/-- The quark number of an operator, that of its fields; covariant derivatives carry no quark
number. -/
def quarkNumber (O : OperatorContent) : ℤ := O.fields.quarkNumber

theorem massDimension_def (O : OperatorContent) :
    massDimension O = O.fields.massDimension + O.derivatives.massDimension := (rfl)

theorem lightConeSpin_def (O : OperatorContent) :
    lightConeSpin O = O.fields.lightConeSpin + O.derivatives.lightConeSpin := (rfl)

theorem twist_def (O : OperatorContent) : twist O = O.fields.twist + O.derivatives.twist := (rfl)

theorem quarkNumber_def (O : OperatorContent) : quarkNumber O = O.fields.quarkNumber := (rfl)

@[simp] theorem massDimension_mk (F : FieldContent) (D : DerivativeContent) :
    massDimension ⟨F, D⟩ = F.massDimension + D.massDimension := (rfl)

@[simp] theorem lightConeSpin_mk (F : FieldContent) (D : DerivativeContent) :
    lightConeSpin ⟨F, D⟩ = F.lightConeSpin + D.lightConeSpin := (rfl)

@[simp, grind =] theorem twist_mk (F : FieldContent) (D : DerivativeContent) :
    twist ⟨F, D⟩ = F.twist + D.twist := (rfl)

@[simp, grind =] theorem quarkNumber_mk (F : FieldContent) (D : DerivativeContent) :
    quarkNumber ⟨F, D⟩ = F.quarkNumber := (rfl)

@[simp] theorem massDimension_zero : massDimension 0 = 0 := by simp [massDimension_def]

@[simp] theorem lightConeSpin_zero : lightConeSpin 0 = 0 := by simp [lightConeSpin_def]

@[simp, grind =] theorem twist_zero : twist 0 = 0 := by simp [twist_def]

@[simp, grind =] theorem quarkNumber_zero : quarkNumber 0 = 0 := by simp [quarkNumber_def]

/-- The mass dimension is additive under products of operators. -/
@[simp] theorem massDimension_add (O O' : OperatorContent) :
    massDimension (O + O') = massDimension O + massDimension O' := by
  simp only [massDimension_def, fields_add, derivatives_add, FieldContent.massDimension_add,
    DerivativeContent.massDimension_add, add_add_add_comm]

/-- The light-cone spin is additive under products of operators. -/
@[simp] theorem lightConeSpin_add (O O' : OperatorContent) :
    lightConeSpin (O + O') = lightConeSpin O + lightConeSpin O' := by
  simp only [lightConeSpin_def, fields_add, derivatives_add, FieldContent.lightConeSpin_add,
    DerivativeContent.lightConeSpin_add, add_add_add_comm]

/-- Twist is additive under products of operators. -/
@[simp, grind =] theorem twist_add (O O' : OperatorContent) :
    twist (O + O') = twist O + twist O' := by
  simp only [twist_def, fields_add, derivatives_add, FieldContent.twist_add,
    DerivativeContent.twist_add, add_add_add_comm]

/-- The quark number is additive under products of operators. -/
@[simp, grind =] theorem quarkNumber_add (O O' : OperatorContent) :
    quarkNumber (O + O') = quarkNumber O + quarkNumber O' := by
  simp only [quarkNumber_def, fields_add, FieldContent.quarkNumber_add]

/-- The mass dimension of the `n`-fold product of an operator is `n` times its mass dimension. -/
@[simp] theorem massDimension_nsmul (n : ℕ) (O : OperatorContent) :
    massDimension (n • O) = n * massDimension O := by
  induction n with
  | zero => simp
  | succ n ih => simp [succ_nsmul, ih, add_mul]

/-- The light-cone spin of the `n`-fold product of an operator is `n` times its light-cone
spin. -/
@[simp] theorem lightConeSpin_nsmul (n : ℕ) (O : OperatorContent) :
    lightConeSpin (n • O) = n * lightConeSpin O := by
  induction n with
  | zero => simp
  | succ n ih => simp [succ_nsmul, ih, add_mul]

/-- The twist of the `n`-fold product of an operator is `n` times its twist. -/
@[simp, grind =] theorem twist_nsmul (n : ℕ) (O : OperatorContent) :
    twist (n • O) = n * twist O := by
  induction n with
  | zero => simp
  | succ n ih => simp [succ_nsmul, ih, add_mul]

/-- The quark number of the `n`-fold product of an operator is `n` times its quark number. -/
@[simp, grind =] theorem quarkNumber_nsmul (n : ℕ) (O : OperatorContent) :
    quarkNumber (n • O) = n * quarkNumber O := by
  induction n with
  | zero => simp
  | succ n ih => simp [succ_nsmul, ih, add_mul]

/-- The twist of an operator is its mass dimension minus its light-cone spin. -/
theorem twist_eq_massDimension_sub_lightConeSpin (O : OperatorContent) :
    (twist O : ℚ) = massDimension O - lightConeSpin O := by
  rw [twist_def, massDimension_def, lightConeSpin_def, Nat.cast_add,
    O.fields.twist_eq_massDimension_sub_lightConeSpin,
    O.derivatives.twist_eq_massDimension_sub_lightConeSpin, sub_add_sub_comm]

/-- An operator has twist at least its number of fields plus its number of `D^i` and `D^-`
insertions; the `D^+` insertions are not bounded by the twist. -/
@[grind .] theorem card_add_card_le_twist (O : OperatorContent) :
    Multiset.card O.fields + Multiset.card (O.derivatives.filter (· ≠ .plus)) ≤ twist O :=
  add_le_add O.fields.card_le_twist O.derivatives.card_filter_ne_plus_le_twist

/-- An operator has twist zero exactly when it has no fields and its covariant derivatives are
all `D^+`. -/
@[simp] theorem twist_eq_zero_iff {O : OperatorContent} :
    twist O = 0 ↔ O.fields = 0 ∧ ∀ d ∈ O.derivatives, d = .plus := by
  simp [twist_def]

/-- An operator with at least one field has twist one exactly when its fields have twist one and
its derivatives are all `D^+`. -/
theorem twist_eq_one_iff {O : OperatorContent} (hF : O.fields ≠ 0) :
    twist O = 1 ↔ O.fields.twist = 1 ∧ O.derivatives.twist = 0 := by
  have : O.fields.twist ≠ 0 := by simpa using hF
  rw [twist_def]
  omega

/-- An operator with at least one field has twist two exactly when its fields have twist two and
its derivatives are all `D^+`, or its fields have twist one and its derivatives twist one. -/
theorem twist_eq_two_iff {O : OperatorContent} (hF : O.fields ≠ 0) :
    twist O = 2 ↔ (O.fields.twist = 2 ∧ O.derivatives.twist = 0) ∨
      (O.fields.twist = 1 ∧ O.derivatives.twist = 1) := by
  have : O.fields.twist ≠ 0 := by simpa using hF
  rw [twist_def]
  omega

/-- An operator with at least one field has twist three exactly when the twist of its fields and
of its derivatives is split as `3 + 0`, `2 + 1` or `1 + 2`. -/
theorem twist_eq_three_iff {O : OperatorContent} (hF : O.fields ≠ 0) :
    twist O = 3 ↔ (O.fields.twist = 3 ∧ O.derivatives.twist = 0) ∨
      (O.fields.twist = 2 ∧ O.derivatives.twist = 1) ∨
      (O.fields.twist = 1 ∧ O.derivatives.twist = 2) := by
  have : O.fields.twist ≠ 0 := by simpa using hF
  rw [twist_def]
  omega

open LightConeField in
/-- A quark-number-neutral operator of twist one with at least one field is a single `F^{+i}`
dressed with `D^+` insertions. -/
theorem twist_eq_one_iff_of_quarkNumber_eq_zero {O : OperatorContent} (hF : O.fields ≠ 0)
    (hO : O.quarkNumber = 0) :
    twist O = 1 ↔
      O.fields = {fieldStrength .plusTransverse} ∧ ∀ d ∈ O.derivatives, d = .plus := by
  rw [quarkNumber_def] at hO
  rw [twist_eq_one_iff hF, FieldContent.twist_eq_one_iff_of_quarkNumber_eq_zero hO,
    DerivativeContent.twist_eq_zero_iff]

open LightConeField in
/-- A quark-number-neutral operator of twist two with at least one field is a derivative-free
twist-two operator (`ψbar_+ ψ_+`, `F^{+i} F^{+j}`, `F^{+-}` or `F^{ij}`) dressed with `D^+`
insertions, or a single `F^{+i}` with one `D^i` and any number of `D^+` insertions. -/
theorem twist_eq_two_iff_of_quarkNumber_eq_zero {O : OperatorContent} (hF : O.fields ≠ 0)
    (hO : O.quarkNumber = 0) :
    twist O = 2 ↔
      ((O.fields = {quarkBar .good, quark .good} ∨
        O.fields = {fieldStrength .plusTransverse, fieldStrength .plusTransverse} ∨
        O.fields = {fieldStrength .plusMinus} ∨ O.fields = {fieldStrength .purelyTransverse}) ∧
        ∀ d ∈ O.derivatives, d = .plus) ∨
      (O.fields = {fieldStrength .plusTransverse} ∧
        O.derivatives.filter (· ≠ .plus) = {.transverse}) := by
  rw [quarkNumber_def] at hO
  rw [twist_eq_two_iff hF, FieldContent.twist_eq_two_iff_of_quarkNumber_eq_zero hO,
    FieldContent.twist_eq_one_iff_of_quarkNumber_eq_zero hO, DerivativeContent.twist_eq_zero_iff,
    DerivativeContent.twist_eq_one_iff]

open LightConeField in
/-- A quark-number-neutral operator of twist three with at least one field is one of:
a derivative-free twist-three operator (`ψbar_+ ψ_-`, `ψbar_- ψ_+`, `F^{+i} F^{+-}`,
`F^{+i} F^{jk}`, `ψbar_+ F^{+i} ψ_+`, `F^{+i} F^{+j} F^{+k}` or `F^{-i}`) dressed with `D^+`
insertions; a twist-two field content (`ψbar_+ ψ_+`, `F^{+i} F^{+j}`, `F^{+-}` or `F^{ij}`) with
one `D^i` and any number of `D^+` insertions; or a single `F^{+i}` with two `D^i` or one `D^-`
and any number of `D^+` insertions. -/
theorem twist_eq_three_iff_of_quarkNumber_eq_zero {O : OperatorContent} (hF : O.fields ≠ 0)
    (hO : O.quarkNumber = 0) :
    twist O = 3 ↔
      ((O.fields = {quarkBar .good, quark .bad} ∨ O.fields = {quarkBar .bad, quark .good} ∨
        O.fields = {fieldStrength .plusTransverse, fieldStrength .plusMinus} ∨
        O.fields = {fieldStrength .plusTransverse, fieldStrength .purelyTransverse} ∨
        O.fields = {quarkBar .good, fieldStrength .plusTransverse, quark .good} ∨
        O.fields = {fieldStrength .plusTransverse, fieldStrength .plusTransverse,
          fieldStrength .plusTransverse} ∨
        O.fields = {fieldStrength .minusTransverse}) ∧
        ∀ d ∈ O.derivatives, d = .plus) ∨
      ((O.fields = {quarkBar .good, quark .good} ∨
        O.fields = {fieldStrength .plusTransverse, fieldStrength .plusTransverse} ∨
        O.fields = {fieldStrength .plusMinus} ∨ O.fields = {fieldStrength .purelyTransverse}) ∧
        O.derivatives.filter (· ≠ .plus) = {.transverse}) ∨
      (O.fields = {fieldStrength .plusTransverse} ∧
        (O.derivatives.filter (· ≠ .plus) = {.transverse, .transverse} ∨
          O.derivatives.filter (· ≠ .plus) = {.minus})) := by
  rw [quarkNumber_def] at hO
  rw [twist_eq_three_iff hF, FieldContent.twist_eq_three_iff_of_quarkNumber_eq_zero hO,
    FieldContent.twist_eq_two_iff_of_quarkNumber_eq_zero hO,
    FieldContent.twist_eq_one_iff_of_quarkNumber_eq_zero hO, DerivativeContent.twist_eq_zero_iff,
    DerivativeContent.twist_eq_one_iff, DerivativeContent.twist_eq_two_iff]

end OperatorContent

end EpsilonEridani.Particles.Parton.HigherTwist
