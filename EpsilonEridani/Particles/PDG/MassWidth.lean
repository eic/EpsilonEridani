/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Particles.PDG.Field

/-!
# The mass-and-width file format of the Particle Data Group

The Particle Data Group publishes the masses, widths and Monte Carlo particle numbers of the
*Review of Particle Physics* as a text file of fixed-width lines. A line beginning with `*` is
documentation. Every other line holds one mass entry, at the columns its header states:

| columns   | content                                                         |
|-----------|-----------------------------------------------------------------|
| 1–32      | up to four Monte Carlo numbers, right-justified in 8 columns each |
| 34–51     | the central value of the mass                                   |
| 53–60     | its positive error, printed with `+`                            |
| 62–69     | its negative error, printed with `-`                            |
| 71–88     | the central value of the width                                  |
| 90–97     | its positive error                                              |
| 99–106    | its negative error                                              |
| 108–128   | the name, left-justified, and the charges, right-justified      |

and columns 33, 52, 61, 70, 89, 98 and 107 are blank. A mass or a width that is not quoted is
left blank together with its errors. The charges are listed in the order of the Monte Carlo
numbers, separated by commas, as `-`, `0`, `+`, `++`, or `-1/3` and `+2/3` for quarks. All
masses and widths are in GeV.

This file specifies that format as an object of its own, separate from the content it carries.
A `MassWidth.Row` holds the fields of one data line, with every mass, width and error a
`Catalogue.Decimal` that keeps the digits the file prints, every Monte Carlo number an integer,
and every charge an integer number of thirds;
`MassWidth.printLine` prints a row as a line and `MassWidth.parseLine` reads a line back. The
parser reads each field from its stated columns and, like the `1X` edit descriptors of the
format, does not inspect the blank separator columns. It is a composite of structural recursions
on the characters of the line, and its body is exposed, so that the kernel can evaluate it on
concrete lines of the published file. The printers are not exposed; an importing module unfolds
each through its defining equation (`MassWidth.printLine_def` and those of its field printers).

## Main definitions

* `MassWidth.Quantity`: a printed central value with its two errors.
* `MassWidth.Row`: the Monte Carlo numbers, the optional mass and width, the name and the charges
  of one data line.
* `MassWidth.Row.Fits`: the condition that every field of a row fits its columns.
* `MassWidth.printLine`, `MassWidth.parseLine`: the printer and the parser.

## Main statements

* `MassWidth.parseLine_printLine`: parsing the printed form of a row that fits returns the row.
* `MassWidth.length_printLine`: the printed line has 128 characters, and
  `MassWidth.take_printLine_ids`, `MassWidth.take_drop_printLine_mass`,
  `MassWidth.take_drop_printLine_width` and `MassWidth.drop_printLine_name` place each field at
  its stated columns.
* `MassWidth.parseLine_cons_star`: a line beginning with the comment character `*` parses to no
  row, and `MassWidth.parseLine_eq_some_iff` reads each field of a parsed row from its columns.
* `MassWidth.mass_eq_none_of_parseLine`, `MassWidth.width_eq_none_of_parseLine`: a blank mass or
  width parses to an absent value, and never to zero.

## References

* Particle Data Group, `mass_width_2026.txt`, "Masses, widths, and MC ID numbers from 2026
  edition of RPP", <https://pdg.lbl.gov/2026/mcdata/mass_width_2026.txt>, published under the
  Creative Commons Attribution 4.0 International licence. Its header states the columns above and
  the FORTRAN format `(BN, 4I8, 2(1X,E18.0, 1X,E8.0, 1X,E8.0), 1X,A21)`; the example lines below
  are quoted from it.
-/

public section

namespace EpsilonEridani.Particles.PDG.MassWidth

open Catalogue (Decimal)

/-! ### Rows -/

/-- A tabulated quantity as the file prints it: a central value and the two errors, positive
and negative, each a decimal with the digits printed. The errors are magnitudes, with
nonnegative mantissas: the negative error `-8.0E-03` is stored as the decimal `8.0E-03`. -/
@[ext]
structure Quantity where
  /-- The central value. -/
  value : Decimal
  /-- The positive error. -/
  errPlus : Decimal
  /-- The magnitude of the negative error. -/
  errMinus : Decimal
  /-- The positive error is a magnitude. -/
  errPlus_nonneg : 0 ≤ errPlus.mantissa := by decide
  /-- The negative error is a magnitude. -/
  errMinus_nonneg : 0 ≤ errMinus.mantissa := by decide

/-- One data line of the mass-and-width file: the Monte Carlo numbers, the mass and the width if
they are quoted, the name, and the charges in thirds of the elementary charge. In the file a line
carries at most four Monte Carlo numbers and lists the charges in their order; these are
conventions of the file, not enforced by `Row`. The bound of four is part of `Row.Fits`, and the
correspondence between charges and Monte Carlo numbers is not checked. -/
@[ext]
structure Row where
  /-- The Monte Carlo particle numbers of the charge states on the line. -/
  ids : List ℤ
  /-- The mass in GeV, or `none` if it is not quoted. -/
  mass : Option Quantity
  /-- The width in GeV, or `none` if it is not quoted. -/
  width : Option Quantity
  /-- The name. It is documentation, not a standardised name of the particle. -/
  name : List Char
  /-- The charges in thirds of the elementary charge. -/
  charges : List ℤ

-- Expose the decision procedure so that importing modules can decide concrete equalities.
@[expose] section

deriving instance DecidableEq for Quantity, Row

end

/-! ### Charges -/

/-- A charge, in thirds of the elementary charge, as the name column prints it: `0`; for a
nonzero whole charge, as many `+` or `-` as units of charge; and otherwise its sign, its number
of thirds and `/3`. -/
def chargeChars (q : ℤ) : List Char :=
  if q = 0 then ['0']
  else if 3 ∣ q then List.replicate (q / 3).natAbs (if 0 < q then '+' else '-')
  else (if 0 < q then '+' else '-') :: Nat.toDigits 10 q.natAbs ++ ['/', '3']

/-- The defining equation of `chargeChars`, for unfolding it in an importing module. -/
theorem chargeChars_def (q : ℤ) : chargeChars q =
    if q = 0 then ['0']
    else if 3 ∣ q then List.replicate (q / 3).natAbs (if 0 < q then '+' else '-')
    else (if 0 < q then '+' else '-') :: Nat.toDigits 10 q.natAbs ++ ['/', '3'] :=
  (rfl)

/-- A whole charge, in thirds: `0`, or a nonempty string of `+` or of `-`, one per unit. -/
@[expose] def parseWholeCharge (l : List Char) : Option ℤ :=
  if l = ['0'] then some 0
  else if (!l.isEmpty && l.all (· == '+')) = true then some (3 * l.length)
  else if (!l.isEmpty && l.all (· == '-')) = true then some (-(3 * l.length))
  else none

/-- A charge as the name column prints it, read in thirds of the elementary charge. -/
@[expose] def parseCharge (l : List Char) : Option ℤ :=
  match splitOnChar '/' l with
  | [w] => parseWholeCharge w
  | [n, ['3']] => parseSignedNat n
  | _ => none

private theorem notMem_chargeChars {c : Char} (hc : c.isDigit = false) (h₁ : c ≠ '+')
    (h₂ : c ≠ '-') (h₃ : c ≠ '/') (q : ℤ) : c ∉ chargeChars q := by
  unfold chargeChars
  split_ifs
  · intro h
    rw [List.mem_singleton.mp h] at hc
    exact absurd hc (by decide)
  · exact fun h => h₁ (List.eq_of_mem_replicate h)
  · exact fun h => h₂ (List.eq_of_mem_replicate h)
  all_goals
    intro h
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at h
    rcases h with h | h | h | h
    · first | exact h₁ h | exact h₂ h
    · exact Nat.notMem_toDigits_ten_of_isDigit_eq_false hc _ h
    · exact h₃ h
    · rw [h] at hc
      exact absurd hc (by decide)

private theorem parseWholeCharge_replicate (c : Char) (hc : c = '+' ∨ c = '-') (k : ℕ) :
    parseWholeCharge (List.replicate (k + 1) c) =
      some (if c = '+' then 3 * ((k + 1 : ℕ) : ℤ) else -(3 * ((k + 1 : ℕ) : ℤ))) := by
  rcases hc with rfl | rfl <;> simp [parseWholeCharge, List.replicate_succ]

private theorem splitOn_slash_thirds (c : Char) (hc : c ≠ '/') (n : ℕ) :
    splitOnChar '/' (c :: Nat.toDigits 10 n ++ ['/', '3']) = [c :: Nat.toDigits 10 n, ['3']] := by
  rw [splitOnChar_eq_splitOn, List.splitOn_append_cons_self_of_not_mem
      (by simp [hc.symm, Nat.notMem_toDigits_ten_of_isDigit_eq_false (c := '/') (by decide)]),
    List.splitOn_eq_singleton (by decide)]

/-- Parsing the printed form of a charge returns the charge. -/
@[simp]
theorem parseCharge_chargeChars (q : ℤ) : parseCharge (chargeChars q) = some q := by
  unfold chargeChars
  split_ifs with h0 h3 hq hq
  · rw [parseCharge, splitOnChar_eq_splitOn, List.splitOn_eq_singleton (by decide)]
    simp [parseWholeCharge, h0]
  -- the two whole charges, positive and negative
  iterate 2
    obtain ⟨k, hk⟩ : ∃ k, (q / 3).natAbs = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    rw [parseCharge, splitOnChar_eq_splitOn,
      List.splitOn_eq_singleton (by simp [List.mem_replicate])]
    dsimp only
    rw [hk, parseWholeCharge_replicate _ (by simp)]
    simp only [show ('-' : Char) ≠ '+' by decide, ↓reduceIte, Option.some.injEq]
    omega
  -- the two fractional charges, positive and negative
  all_goals
    rw [parseCharge, splitOn_slash_thirds _ (by decide)]
    simp [parseSignedNat, -Nat.cast_natAbs]
    omega

/-- Every charge prints to a nonempty string. -/
@[simp]
theorem chargeChars_ne_nil (q : ℤ) : chargeChars q ≠ [] := by
  unfold chargeChars
  split_ifs <;> simp <;> omega

/-- The charges of a line, separated by commas. -/
def chargesChars (qs : List ℤ) : List Char :=
  [','].intercalate (qs.map chargeChars)

/-- The defining equation of `chargesChars`, for unfolding it in an importing module. -/
theorem chargesChars_def (qs : List ℤ) : chargesChars qs = [','].intercalate (qs.map chargeChars) :=
  (rfl)

/-- A comma-separated list of charges, read in thirds. -/
@[expose] def parseCharges (l : List Char) : Option (List ℤ) :=
  (splitOnChar ',' l).mapM parseCharge

/-- Parsing each printed charge of a list returns the list. -/
theorem mapM_parseCharge_map_chargeChars (qs : List ℤ) :
    (qs.map chargeChars).mapM parseCharge = some qs := by
  induction qs <;> simp_all [List.mapM_cons]

/-- Parsing the printed form of a nonempty list of charges returns the list. -/
@[simp]
theorem parseCharges_chargesChars {qs : List ℤ} (hqs : qs ≠ []) :
    parseCharges (chargesChars qs) = some qs := by
  rw [parseCharges, chargesChars, splitOnChar_eq_splitOn, List.splitOn_intercalate _ (by
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun q _ => notMem_chargeChars (by decide) (by decide) (by decide) (by decide) q)
    (by simpa using hqs)]
  exact mapM_parseCharge_map_chargeChars qs

/-- A printed list of charges contains no blank, so it is one word of the name field. -/
theorem blank_notMem_chargesChars (qs : List ℤ) : ' ' ∉ chargesChars qs :=
  List.notMem_intercalate (by decide) (by
    simpa using fun q _ => notMem_chargeChars (by decide) (by decide) (by decide) (by decide) q)

/-! ### The name field -/

/-- The name field, columns 108–128: the name left-justified and the charges right-justified in
21 columns. -/
def nameFieldChars (name : List Char) (charges : List ℤ) : List Char :=
  name ++ List.replicate (21 - name.length - (chargesChars charges).length) ' ' ++
    chargesChars charges

/-- The defining equation of `nameFieldChars`, for unfolding it in an importing module. -/
theorem nameFieldChars_def (name : List Char) (charges : List ℤ) :
    nameFieldChars name charges =
      name ++ List.replicate (21 - name.length - (chargesChars charges).length) ' ' ++
        chargesChars charges :=
  (rfl)

/-- The name field read as a name and a list of charges: the field must consist of exactly two
words separated by blanks. -/
@[expose] def parseNameField (l : List Char) : Option (List Char × List ℤ) :=
  match (splitOnChar ' ' l).filter (!·.isEmpty) with
  | [name, cs] => (parseCharges cs).map fun qs => (name, qs)
  | _ => none

/-- Parsing the printed name field returns the name and the charges, when the name is a nonempty
word, the list of charges is nonempty, and the two fit in 21 columns with a blank between
them. -/
@[simp]
theorem parseNameField_nameFieldChars {name : List Char} {qs : List ℤ} (hn : name ≠ [])
    (hn' : ' ' ∉ name) (hqs : qs ≠ []) (hlen : name.length + (chargesChars qs).length < 21) :
    parseNameField (nameFieldChars name qs) = some (name, qs) := by
  obtain ⟨k, hk⟩ : ∃ k, 21 - name.length - (chargesChars qs).length = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by omega)
  have hcs : chargesChars qs ≠ [] := by
    obtain ⟨q, qs, rfl⟩ := List.exists_cons_of_ne_nil hqs
    cases qs <;> simp [chargesChars, List.intercalate_cons_cons, chargeChars_ne_nil]
  rw [parseNameField, splitOnChar_eq_splitOn, nameFieldChars, hk, List.replicate_succ,
    List.append_assoc, List.cons_append, List.splitOn_append_cons_self_of_not_mem hn',
    List.splitOn_replicate_append (blank_notMem_chargesChars qs)]
  simp [List.filter_append, hn, hcs, parseCharges_chargesChars hqs]

/-! ### Quantities -/

/-- An error field: the decimal in scientific notation after a fixed sign character. -/
@[expose] def parseErrorField (sign : Char) : List Char → Option Decimal
  | c :: l => if c = sign then parseScientific l else none
  | [] => none

/-- A value with its two errors, in the 36 columns of the mass or of the width: the value in
18 columns with its sign position first, a blank, the positive error in 8 columns, a blank, and
the negative error in 8 columns. A quantity that is not quoted is 36 blanks. -/
def quantityChars : Option Quantity → List Char
  | none => List.replicate 36 ' '
  | some q => (signedScientificChars q.value).rightpad 18 ' ' ++
      ' ' :: ('+' :: scientificChars q.errPlus).rightpad 8 ' ' ++
      ' ' :: ('-' :: scientificChars q.errMinus).rightpad 8 ' '

/-- A quantity that is not quoted prints as 36 blanks. -/
theorem quantityChars_none : quantityChars none = List.replicate 36 ' ' := (rfl)

/-- A quoted quantity prints as its value, its positive error and its negative error, each padded
to its columns and separated by single blanks. -/
theorem quantityChars_some (q : Quantity) : quantityChars (some q) =
    (signedScientificChars q.value).rightpad 18 ' ' ++
      ' ' :: ('+' :: scientificChars q.errPlus).rightpad 8 ' ' ++
      ' ' :: ('-' :: scientificChars q.errMinus).rightpad 8 ' ' :=
  (rfl)

/-- The 36 columns of a mass or a width read as a quantity. If the value and both errors are
blank the quantity is absent; if all three are present, and the errors are read as magnitudes,
it is read; otherwise the field does not parse. -/
@[expose] def parseQuantity (l : List Char) : Option (Option Quantity) :=
  match parseBlankOr parseSignedScientific (l.take 18),
    parseBlankOr (parseErrorField '+') ((l.drop 19).take 8),
    parseBlankOr (parseErrorField '-') ((l.drop 28).take 8) with
  | some none, some none, some none => some none
  | some (some v), some (some p), some (some m) =>
    if hp : 0 ≤ p.mantissa then
      if hm : 0 ≤ m.mantissa then some (some ⟨v, p, m, hp, hm⟩) else none
    else none
  | _, _, _ => none

/-- A quantity fits its columns when its value, with the sign position, fits in 18 columns and
each error fits, with its sign, in 8 columns. -/
def Quantity.Fits (q : Quantity) : Prop :=
  (signedScientificChars q.value).length ≤ 18 ∧ (scientificChars q.errPlus).length ≤ 7 ∧
    (scientificChars q.errMinus).length ≤ 7

/-- The fitting condition of a quantity spelled out, for unfolding it in an importing module, to
which `Quantity.Fits` is not exposed. -/
theorem Quantity.fits_iff (q : Quantity) : q.Fits ↔ (signedScientificChars q.value).length ≤ 18 ∧
    (scientificChars q.errPlus).length ≤ 7 ∧ (scientificChars q.errMinus).length ≤ 7 := Iff.rfl

/-- Whether a quantity fits its columns is decided by its printed lengths. -/
instance : DecidablePred Quantity.Fits := fun q =>
  decidable_of_iff _ (Quantity.fits_iff q).symm

private theorem parseBlankOr_parseErrorField_rightpad (c : Char) (hc : c ≠ ' ')
    (d : Decimal) (hd : 0 ≤ d.mantissa) (n : ℕ) :
    parseBlankOr (parseErrorField c) ((c :: scientificChars d).rightpad n ' ') = some (some d) := by
  rw [List.rightpad, parseBlankOr_append_replicate _
    (by simp [Ne.symm hc, blank_notMem_scientificChars]) (List.cons_ne_nil _ _)]
  simp only [parseErrorField, ↓reduceIte, parseScientific_scientificChars,
    Decimal.mk_natAbs_of_nonneg hd, Option.map_some]

/-- A quantity that fits its columns, or an absent one, prints to 36 columns. -/
theorem length_quantityChars {q : Option Quantity} (hq : ∀ x ∈ q, x.Fits) :
    (quantityChars q).length = 36 := by
  cases q with
  | none => rfl
  | some q =>
    obtain ⟨h₁, h₂, h₃⟩ := hq q rfl
    simp only [quantityChars, List.length_append, List.length_cons, List.length_rightpad]
    omega

/-- The columns of a quantity read as an absent quantity exactly when the value and both errors
are blank. -/
theorem parseQuantity_eq_some_none_iff {l : List Char} :
    parseQuantity l = some none ↔ (∀ c ∈ l.take 18, c = ' ') ∧
      (∀ c ∈ (l.drop 19).take 8, c = ' ') ∧ ∀ c ∈ (l.drop 28).take 8, c = ' ' := by
  rw [← parseBlankOr_eq_some_none_iff (p := parseSignedScientific),
    ← parseBlankOr_eq_some_none_iff (p := parseErrorField '+'),
    ← parseBlankOr_eq_some_none_iff (p := parseErrorField '-'), parseQuantity]
  constructor
  · intro h
    split at h <;> simp_all
  · rintro ⟨h₁, h₂, h₃⟩
    simp [h₁, h₂, h₃]

/-- Columns that are all blank read as an absent quantity. -/
theorem parseQuantity_eq_some_none_of_forall {l : List Char} (hl : ∀ c ∈ l, c = ' ') :
    parseQuantity l = some none :=
  parseQuantity_eq_some_none_iff.mpr ⟨fun c hc => hl c (List.mem_of_mem_take hc),
    fun c hc => hl c (List.mem_of_mem_drop (List.mem_of_mem_take hc)),
    fun c hc => hl c (List.mem_of_mem_drop (List.mem_of_mem_take hc))⟩

/-- Parsing the printed form of a quantity that fits its columns, or of an absent one, returns
it. -/
@[simp]
theorem parseQuantity_quantityChars {q : Option Quantity} (hq : ∀ x ∈ q, x.Fits) :
    parseQuantity (quantityChars q) = some q := by
  cases q with
  | none => exact parseQuantity_eq_some_none_of_forall fun _ h => List.eq_of_mem_replicate h
  | some q =>
    obtain ⟨h₁, h₂, h₃⟩ := hq q rfl
    have l₁ : ((signedScientificChars q.value).rightpad 18 ' ').length = 18 := by
      rw [List.length_rightpad]; omega
    have l₂ : (('+' :: scientificChars q.errPlus).rightpad 8 ' ').length = 8 := by
      rw [List.length_rightpad, List.length_cons]; omega
    have l₃ : (('-' :: scientificChars q.errMinus).rightpad 8 ' ').length = 8 := by
      rw [List.length_rightpad, List.length_cons]; omega
    have p₁ : parseBlankOr parseSignedScientific
        ((signedScientificChars q.value).rightpad 18 ' ') = some (some q.value) := by
      simp [List.rightpad]
    have p₂ := parseBlankOr_parseErrorField_rightpad '+' (by decide) q.errPlus q.errPlus_nonneg 8
    have p₃ := parseBlankOr_parseErrorField_rightpad '-' (by decide) q.errMinus q.errMinus_nonneg 8
    simp only [quantityChars]
    generalize (signedScientificChars q.value).rightpad 18 ' ' = A at l₁ p₁
    generalize ('+' :: scientificChars q.errPlus).rightpad 8 ' ' = B at l₂ p₂
    generalize ('-' :: scientificChars q.errMinus).rightpad 8 ' ' = C at l₃ p₃
    have e₁ : (A ++ ' ' :: B ++ ' ' :: C).take 18 = A := by
      rw [List.append_assoc, List.take_left' l₁]
    have e₂ : ((A ++ ' ' :: B ++ ' ' :: C).drop 19).take 8 = B := by
      simp [List.drop_append, List.take_append, l₁, l₂]
    have e₃ : ((A ++ ' ' :: B ++ ' ' :: C).drop 28).take 8 = C := by
      simp [List.drop_append, List.drop_of_length_le, l₁, l₂, List.take_of_length_le l₃.le]
    simp only [parseQuantity, e₁, e₂, e₃, p₁, p₂, p₃, q.errPlus_nonneg, q.errMinus_nonneg,
      dite_true]

/-! ### The Monte Carlo numbers -/

/-- A Monte Carlo number right-justified in 8 columns. -/
def idSlotChars (z : ℤ) : List Char := z.repr.toList.leftpad 8 ' '

/-- The defining equation of `idSlotChars`, for unfolding it in an importing module. -/
theorem idSlotChars_def (z : ℤ) : idSlotChars z = z.repr.toList.leftpad 8 ' ' := (rfl)

/-- The Monte Carlo numbers of a line, columns 1–32: each right-justified in 8 columns, followed
by blank columns for the remaining slots. -/
def idsChars (ids : List ℤ) : List Char :=
  (ids.map idSlotChars).flatten ++ List.replicate (8 * (4 - ids.length)) ' '

/-- The defining equation of `idsChars`, for unfolding it in an importing module. -/
theorem idsChars_def (ids : List ℤ) :
    idsChars ids = (ids.map idSlotChars).flatten ++ List.replicate (8 * (4 - ids.length)) ' ' :=
  (rfl)

/-- The Monte Carlo numbers in `n` slots of 8 columns. Blank slots are skipped, so the numbers
are returned in the order in which they appear. -/
@[expose] def parseIds : ℕ → List Char → Option (List ℤ)
  | 0, _ => some []
  | n + 1, l => (parseBlankOr parseInt (l.take 8)).bind fun z =>
      (parseIds n (l.drop 8)).map fun zs => z.toList ++ zs

private theorem parseIds_replicate (n : ℕ) : parseIds n (List.replicate (8 * n) ' ') = some [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parseIds, List.take_replicate, List.drop_replicate,
      parseBlankOr_eq_some_none_iff.mpr fun c hc => List.eq_of_mem_replicate hc,
      show 8 * (n + 1) - 8 = 8 * n by omega, ih]
    simp

private theorem length_idSlotChars {z : ℤ} (hz : z.repr.toList.length ≤ 8) :
    (idSlotChars z).length = 8 := by
  rw [idSlotChars, List.length_leftpad]
  omega

private theorem parseIds_flatten_append_replicate {ids : List ℤ}
    (hids : ∀ z ∈ ids, z.repr.toList.length ≤ 8) {n : ℕ} (hn : ids.length ≤ n) :
    parseIds n ((ids.map idSlotChars).flatten ++ List.replicate (8 * (n - ids.length)) ' ') =
      some ids := by
  induction ids generalizing n with
  | nil => simpa using parseIds_replicate n
  | cons z zs ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have hz := length_idSlotChars (hids z (by simp))
    have hslot : parseBlankOr parseInt (idSlotChars z) = some (some z) := by
      rw [idSlotChars, List.leftpad, parseBlankOr_replicate_append _
        (Int.notMem_toList_repr (by decide) (by decide) z) (Int.toList_repr_ne_nil z)]
      simp
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.length_cons,
      Nat.add_sub_add_right] at hn ⊢
    rw [parseIds, List.take_left' hz, List.drop_left' hz, hslot,
      ih (fun x hx => hids x (by simp [hx])) (by omega)]
    simp

/-- Parsing the printed Monte Carlo numbers of a line returns them, when there are at most four
and each fits in 8 columns. -/
@[simp]
theorem parseIds_idsChars {ids : List ℤ} (h₁ : ids.length ≤ 4)
    (h₂ : ∀ z ∈ ids, z.repr.toList.length ≤ 8) : parseIds 4 (idsChars ids) = some ids :=
  parseIds_flatten_append_replicate h₂ h₁

private theorem length_flatten_map_idSlotChars {ids : List ℤ}
    (h : ∀ z ∈ ids, z.repr.toList.length ≤ 8) :
    ((ids.map idSlotChars).flatten).length = 8 * ids.length := by
  induction ids with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      length_idSlotChars (h z (by simp)), ih fun x hx => h x (by simp [hx])]
    omega

/-- At most four Monte Carlo numbers, each fitting in 8 columns, print to 32 columns. -/
theorem length_idsChars {ids : List ℤ} (h₁ : ids.length ≤ 4)
    (h₂ : ∀ z ∈ ids, z.repr.toList.length ≤ 8) : (idsChars ids).length = 32 := by
  simp only [idsChars, List.length_append, length_flatten_map_idSlotChars h₂,
    List.length_replicate]
  omega

/-- The columns of the Monte Carlo numbers never hold the comment character `*`, so a printed
line is never read as documentation. -/
theorem star_notMem_idsChars (ids : List ℤ) : '*' ∉ idsChars ids := by
  intro h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨_, hl, hc⟩ := List.mem_flatten.mp h
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hl
    rw [idSlotChars, List.leftpad] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact absurd (List.eq_of_mem_replicate hc) (by decide)
    · exact Int.notMem_toList_repr (by decide) (by decide) z hc
  · exact absurd (List.eq_of_mem_replicate h) (by decide)

/-! ### Lines -/

/-- A row fits the columns of the format: at most four Monte Carlo numbers, each fitting in 8
columns; a mass and a width that fit their columns; a nonempty name without blanks; and a
nonempty list of charges which, with the name and at least one blank between them, fits in the
21 columns of the name field. -/
def Row.Fits (r : Row) : Prop :=
  r.ids.length ≤ 4 ∧ (∀ z ∈ r.ids, z.repr.toList.length ≤ 8) ∧ (∀ q ∈ r.mass, q.Fits) ∧
    (∀ q ∈ r.width, q.Fits) ∧ r.name ≠ [] ∧ ' ' ∉ r.name ∧ r.charges ≠ [] ∧
    r.name.length + (chargesChars r.charges).length < 21

/-- The fitting condition of a row spelled out, for unfolding it in an importing module, to which
`Row.Fits` is not exposed. -/
theorem Row.fits_iff (r : Row) : r.Fits ↔ r.ids.length ≤ 4 ∧
    (∀ z ∈ r.ids, z.repr.toList.length ≤ 8) ∧ (∀ q ∈ r.mass, q.Fits) ∧
    (∀ q ∈ r.width, q.Fits) ∧ r.name ≠ [] ∧ ' ' ∉ r.name ∧ r.charges ≠ [] ∧
    r.name.length + (chargesChars r.charges).length < 21 := Iff.rfl

/-- Whether a row fits the columns of the format is decided field by field. -/
instance : DecidablePred Row.Fits := fun r =>
  decidable_of_iff _ (Row.fits_iff r).symm

/-- The printed form of a row: the Monte Carlo numbers, the mass, the width and the name field,
separated by single blank columns. -/
def printLine (r : Row) : List Char :=
  idsChars r.ids ++ ' ' :: quantityChars r.mass ++ ' ' :: quantityChars r.width ++
    ' ' :: nameFieldChars r.name r.charges

/-- The defining equation of `printLine`, for unfolding it in an importing module. -/
theorem printLine_def (r : Row) : printLine r =
    idsChars r.ids ++ ' ' :: quantityChars r.mass ++ ' ' :: quantityChars r.width ++
      ' ' :: nameFieldChars r.name r.charges :=
  (rfl)

/-- A line of the file read as a row. A line beginning with `*` is documentation and gives no
row; so does a line one of whose fields does not parse. The Monte Carlo numbers are read from
columns 1–32, the mass from columns 34–69, the width from columns 71–106, and the name field
from column 108 to the end of the line. -/
@[expose] def parseLine (l : List Char) : Option Row :=
  if l.head? = some '*' then none else
    match parseIds 4 (l.take 32), parseQuantity ((l.drop 33).take 36),
      parseQuantity ((l.drop 70).take 36), parseNameField (l.drop 107) with
    | some ids, some m, some w, some (name, qs) => some ⟨ids, m, w, name, qs⟩
    | _, _, _, _ => none

/-- A line beginning with the comment character `*` gives no row. -/
@[simp]
theorem parseLine_cons_star (l : List Char) : parseLine ('*' :: l) = none := by
  simp [parseLine]

section Columns

variable {r : Row} (hr : r.Fits)
include hr

/-- The printed line of a row that fits has the 128 columns the header of the file states. -/
theorem length_printLine : (printLine r).length = 128 := by
  obtain ⟨h₁, h₂, hm, hw, -, -, -, hn⟩ := hr
  simp only [printLine, nameFieldChars, List.length_append, List.length_cons,
    List.length_replicate, length_idsChars h₁ h₂, length_quantityChars hm,
    length_quantityChars hw]
  omega

/-- Columns 1–32 of the printed line hold the Monte Carlo numbers. -/
theorem take_printLine_ids : (printLine r).take 32 = idsChars r.ids := by
  obtain ⟨h₁, h₂, -⟩ := hr
  rw [printLine, List.append_assoc, List.append_assoc, List.take_left' (length_idsChars h₁ h₂)]

/-- Columns 34–69 of the printed line hold the mass. -/
theorem take_drop_printLine_mass : ((printLine r).drop 33).take 36 = quantityChars r.mass := by
  obtain ⟨h₁, h₂, hm, -⟩ := hr
  simp [printLine, List.drop_append, List.take_append, length_idsChars h₁ h₂,
    length_quantityChars hm]

/-- Columns 71–106 of the printed line hold the width. -/
theorem take_drop_printLine_width : ((printLine r).drop 70).take 36 = quantityChars r.width := by
  obtain ⟨h₁, h₂, hm, hw, -⟩ := hr
  simp [printLine, List.drop_append, List.drop_of_length_le, length_idsChars h₁ h₂,
    length_quantityChars hm, length_quantityChars hw]

/-- Columns 108–128 of the printed line hold the name field. -/
theorem drop_printLine_name : (printLine r).drop 107 = nameFieldChars r.name r.charges := by
  obtain ⟨h₁, h₂, hm, hw, -⟩ := hr
  simp [printLine, List.drop_append, List.drop_of_length_le, length_idsChars h₁ h₂,
    length_quantityChars hm, length_quantityChars hw]

/-- Parsing the printed form of a row that fits its columns returns the row. -/
@[simp]
theorem parseLine_printLine : parseLine (printLine r) = some r := by
  obtain ⟨h₁, h₂, hm, hw, hn, hn', hqs, hlen⟩ := id hr
  have hhead : (printLine r).head? ≠ some '*' := by
    have hne : idsChars r.ids ≠ [] := List.ne_nil_of_length_pos (by
      rw [length_idsChars h₁ h₂]; omega)
    rw [printLine, List.append_assoc, List.append_assoc, List.head?_append_of_ne_nil _ hne]
    exact fun h => star_notMem_idsChars r.ids (List.mem_of_mem_head? h)
  rw [parseLine, ite_eq_right_of_eq_false _ _ (eq_false hhead), take_printLine_ids hr,
    take_drop_printLine_mass hr,
    take_drop_printLine_width hr, drop_printLine_name hr, parseIds_idsChars h₁ h₂,
    parseQuantity_quantityChars hm, parseQuantity_quantityChars hw,
    parseNameField_nameFieldChars hn hn' hqs hlen]

end Columns

/-! ### Blank fields -/

/-- A line parses to a row exactly when it does not begin with `*` and each field, read from its
columns, parses to the corresponding field of the row. -/
theorem parseLine_eq_some_iff {l : List Char} {r : Row} :
    parseLine l = some r ↔ l.head? ≠ some '*' ∧ parseIds 4 (l.take 32) = some r.ids ∧
      parseQuantity ((l.drop 33).take 36) = some r.mass ∧
      parseQuantity ((l.drop 70).take 36) = some r.width ∧
      parseNameField (l.drop 107) = some (r.name, r.charges) := by
  unfold parseLine
  split_ifs with hl
  · simp [hl]
  · rcases h₁ : parseIds 4 (l.take 32) with _ | ids <;>
      rcases h₂ : parseQuantity ((l.drop 33).take 36) with _ | m <;>
      rcases h₃ : parseQuantity ((l.drop 70).take 36) with _ | w <;>
      rcases h₄ : parseNameField (l.drop 107) with _ | ⟨name, qs⟩ <;>
      simp [hl, Row.ext_iff, eq_comm]

/-- A mass left blank in columns 34–69 of a line is read as absent, never as zero. -/
theorem mass_eq_none_of_parseLine {l : List Char} {r : Row} (h : parseLine l = some r)
    (hl : ∀ c ∈ (l.drop 33).take 36, c = ' ') : r.mass = none := by
  obtain ⟨-, -, hm, -, -⟩ := parseLine_eq_some_iff.mp h
  exact Option.some.inj (hm.symm.trans (parseQuantity_eq_some_none_of_forall hl))

/-- A width left blank in columns 71–106 of a line is read as absent, never as zero. -/
theorem width_eq_none_of_parseLine {l : List Char} {r : Row} (h : parseLine l = some r)
    (hl : ∀ c ∈ (l.drop 70).take 36, c = ' ') : r.width = none := by
  obtain ⟨-, -, -, hw, -⟩ := parseLine_eq_some_iff.mp h
  exact Option.some.inj (hw.symm.trans (parseQuantity_eq_some_none_of_forall hl))

/-! ### Examples

Three data lines of `mass_width_2026.txt`, quoted verbatim. -/

/-- The row of the charged pion, a line with a single charge state. -/
private def piRow : Row :=
  ⟨[211], some (.mk ⟨13957039, -8⟩ ⟨18, -8⟩ ⟨18, -8⟩), some (.mk ⟨25284, -21⟩ ⟨50, -22⟩ ⟨50, -22⟩),
    "pi".toList, [3]⟩

-- The line of the charged pion parses to its row, and printing the row gives the line back.
example : parseLine ("     211                          1.3957039E-01     +1.8E-07 -1.8E-07  " ++
    "2.5284E-17        +5.0E-21 -5.0E-21 pi                  +").toList = some piRow := by
  decide +kernel

example : printLine piRow = ("     211                          1.3957039E-01     +1.8E-07 " ++
    "-1.8E-07  2.5284E-17        +5.0E-21 -5.0E-21 pi                  +").toList := by
  simp [piRow, printLine_def, idsChars_def, idSlotChars_def, Int.repr_eq_ite, Nat.toList_repr,
    quantityChars_some,
    signedScientificChars_def, scientificChars_def, exponentChars_def, nameFieldChars_def,
    chargesChars_def, chargeChars_def, Nat.toDigits_eq_ite]

-- A line with three charge states, whose Monte Carlo numbers and charges are listed in the same
-- order.
example : parseLine ("   13112   13212   13222          1.660E+00         +2.0E-02 -2.0E-02  " ++
    "2.0E-01           +1.0E-01 -1.0E-01 Sigma(1660)     -,0,+").toList =
      some ⟨[13112, 13212, 13222], some (.mk ⟨1660, -3⟩ ⟨20, -3⟩ ⟨20, -3⟩),
        some (.mk ⟨20, -2⟩ ⟨10, -2⟩ ⟨10, -2⟩), "Sigma(1660)".toList, [-3, 0, 3]⟩ := by
  decide +kernel

-- The up quark: its width is blank and is read as absent, and its charge is `+2/3`.
example : parseLine ("       2                          2.16E-03          +7.0E-05 -7.0E-05  " ++
    "                                    u                +2/3").toList =
      some ⟨[2], some (.mk ⟨216, -5⟩ ⟨70, -6⟩ ⟨70, -6⟩), none, "u".toList, [2]⟩ := by
  decide +kernel

-- A documentation line gives no row.
example :
    parseLine "* MASSES, WIDTHS, AND MC ID NUMBERS FROM 2026 EDITION OF RPP".toList = none := by
  decide +kernel

end EpsilonEridani.Particles.PDG.MassWidth
