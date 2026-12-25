/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.Mathematics.Data.Nat.Digits.DefsExtensions
public import EpsilonEridani.Mathematics.DataStructures.List.Basic
public import EpsilonEridani.Particles.Catalogue.Decimal
public import Mathlib.Data.List.DropRight

/-!
# Fields of a fixed-column text file

The Particle Data Group publishes its tables of masses and widths as text files of fixed-width
lines, read by FORTRAN `I` and `E` edit descriptors with blanks ignored. This file holds the
printers and parsers for the individual fields of such a line, as functions on `List Char`, and
the theorem for each that parsing what was printed returns what was printed.

* A field is padded with blanks, and the blanks around its content carry nothing:
  `trimBlanks` removes them, and `parseBlankOr p` parses a field that may be left entirely blank,
  returning `some none` for a blank field and never a default value.
* A natural number is a nonempty string of decimal digits (`parseNat`), printed by core's
  `Nat.toDigits`; an integer is one with an optional minus sign (`intChars`, `parseInt`).
* A decimal is printed in scientific notation, as the file prints it: one digit, a decimal
  point, the remaining digits of the mantissa, `E`, a sign and an exponent of at least two digits
  (`scientificChars`, `parseScientific`), as in `1.3957039E-01`. The parsed value is a
  `Catalogue.Decimal`, which keeps every printed digit: `4.70E-03` parses to mantissa `470` and
  exponent `-5`, never through binary floating point.

The parsers are built from structural recursions on lists (`List.dropWhile`, `List.foldl`,
`List.all`, and `splitOnChar`, a restatement of `List.splitOn`), and their bodies are exposed, so
that the kernel can evaluate them on concrete lines, also in an importing module. The printers
are not exposed; an importing module unfolds each through its defining equation (`intChars_def`,
`exponentChars_def`, `scientificChars_def`, `signedScientificChars_def`).

## Main statements

* `trimBlanks_replicate_append_append_replicate`: trimming a blank-free content padded with
  blanks on both sides returns the content.
* `parseBlankOr_eq_some_none_iff`: a field is absent exactly when it is blank.
* `parseNat_toDigits`, `parseInt_intChars`, `parseScientific_scientificChars`,
  `parseBlankOr_signedScientificChars_append_replicate`: each parser inverts its printer.

## References

* Particle Data Group, `mass_width_2026.txt`, "Masses, widths, and MC ID numbers from 2026
  edition of RPP", whose header gives the FORTRAN format `(BN, 4I8, 2(1X,E18.0, 1X,E8.0, 1X,E8.0),
  1X,A21)` of its data lines.
-/

public section

namespace EpsilonEridani.Particles.PDG

open Catalogue (Decimal)

/-! ### Blanks -/

/-- A field with its leading and trailing blanks removed. -/
@[expose] def trimBlanks (l : List Char) : List Char :=
  (l.dropWhile (· == ' ')).rdropWhile (· == ' ')

/-- Trimming a field whose content contains no blank, padded with blanks on either side, returns
the content. -/
theorem trimBlanks_replicate_append_append_replicate {s : List Char} (hs : ' ' ∉ s) (a b : ℕ) :
    trimBlanks (List.replicate a ' ' ++ s ++ List.replicate b ' ') = s := by
  rcases List.eq_nil_or_concat s with rfl | ⟨s, c, rfl⟩
  · simp [trimBlanks, List.rdropWhile]
  · have hc : c ≠ ' ' := fun h => hs (by simp [h])
    have hhead : (s ++ [c] ++ List.replicate b ' ').head? ≠ some ' ' := by
      cases s with
      | nil => simpa using hc
      | cons x _ => simpa using fun h : x = ' ' => hs (h ▸ List.mem_cons_self ..)
    rw [trimBlanks, List.append_assoc, List.dropWhile_replicate_append (by simpa using hhead) a,
      List.rdropWhile, List.reverse_append, List.reverse_replicate,
      List.dropWhile_replicate_append (by simp [hc]) b, List.reverse_reverse]

/-- A field that may be left blank. A blank field (`trimBlanks` empty) is absent, `some none`;
otherwise its content is parsed by `p`, and the field fails to parse when `p` fails. -/
@[expose] def parseBlankOr {α : Type*} (p : List Char → Option α) (l : List Char) :
    Option (Option α) :=
  if (trimBlanks l).isEmpty then some none else (p (trimBlanks l)).map some

/-- A field is absent exactly when it consists of blanks: a blank field is never read as a
value. -/
theorem parseBlankOr_eq_some_none_iff {α : Type*} {p : List Char → Option α} {l : List Char} :
    parseBlankOr p l = some none ↔ ∀ c ∈ l, c = ' ' := by
  constructor
  · intro h
    unfold parseBlankOr at h
    split_ifs at h with he
    · have h₁ : ∀ x ∈ l.dropWhile (· == ' '), x = ' ' := by
        simpa [trimBlanks, List.rdropWhile_eq_nil_iff, List.isEmpty_iff] using he
      have h₂ : l.dropWhile (· == ' ') = [] := by
        by_contra hne
        have := List.head_dropWhile_not (· == ' ') hne
        simp [h₁ _ (List.head_mem hne)] at this
      simpa using List.dropWhile_eq_nil_iff.mp h₂
    · simp at h
  · intro hl
    have h : l.dropWhile (· == ' ') = [] := List.dropWhile_eq_nil_iff.mpr fun c hc => by
      simp [hl c hc]
    simp [parseBlankOr, trimBlanks, h]

/-- A field whose content contains no blank and is nonempty parses as its content. -/
theorem parseBlankOr_replicate_append_append_replicate {α : Type*} (p : List Char → Option α)
    {s : List Char} (hs : ' ' ∉ s) (hne : s ≠ []) (a b : ℕ) :
    parseBlankOr p (List.replicate a ' ' ++ s ++ List.replicate b ' ') = (p s).map some := by
  rw [parseBlankOr, trimBlanks_replicate_append_append_replicate hs]
  simp [hne]

/-- A field whose content contains no blank and is nonempty, padded with blanks on the right,
parses as its content. -/
theorem parseBlankOr_append_replicate {α : Type*} (p : List Char → Option α) {s : List Char}
    (hs : ' ' ∉ s) (hne : s ≠ []) (b : ℕ) :
    parseBlankOr p (s ++ List.replicate b ' ') = (p s).map some := by
  simpa using parseBlankOr_replicate_append_append_replicate p hs hne 0 b

/-- A field whose content contains no blank and is nonempty, padded with blanks on the left,
parses as its content. -/
theorem parseBlankOr_replicate_append {α : Type*} (p : List Char → Option α) {s : List Char}
    (hs : ' ' ∉ s) (hne : s ≠ []) (a : ℕ) :
    parseBlankOr p (List.replicate a ' ' ++ s) = (p s).map some := by
  simpa using parseBlankOr_replicate_append_append_replicate p hs hne a 0

/-- `List.splitOn c`: the pieces of a list between the occurrences of `c`
(`splitOnChar_eq_splitOn`). It is restated by structural recursion so that the kernel can evaluate
it in an importing module, to which the body of `List.splitOn` is not exposed. -/
@[expose] def splitOnChar (c : Char) : List Char → List (List Char)
  | [] => [[]]
  | x :: l => if x = c then [] :: splitOnChar c l else (splitOnChar c l).modifyHead (x :: ·)

/-- `splitOnChar c` is `List.splitOn c`. -/
@[simp]
theorem splitOnChar_eq_splitOn (c : Char) (l : List Char) : splitOnChar c l = l.splitOn c := by
  induction l with
  | nil => rw [List.splitOn_nil]; rfl
  | cons x l ih => rw [splitOnChar, List.splitOn_cons_eq_ite_modifyHead, ih]; simp

/-! ### Natural numbers and integers -/

/-- A nonempty string of decimal digits, read as a natural number. Leading zeros are allowed.
The value is the fold of `Nat.ofDigitChars` (`parseNat_eq_ofDigitChars`), written out so that the
kernel can evaluate it in an importing module, to which the body of `Nat.ofDigitChars` is not
exposed. -/
@[expose] def parseNat (l : List Char) : Option ℕ :=
  if (!l.isEmpty && l.all Char.isDigit) = true then
    some (l.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0)
  else none

/-- `parseNat` reads a string of digits with core's `Nat.ofDigitChars`. -/
theorem parseNat_eq_ofDigitChars (l : List Char) : parseNat l =
    if (!l.isEmpty && l.all Char.isDigit) = true then some (Nat.ofDigitChars 10 l 0) else none := by
  rw [parseNat, Nat.ofDigitChars_eq_foldl]

/-- Parsing the decimal digits of a natural number returns the number. -/
@[simp]
theorem parseNat_toDigits (n : ℕ) : parseNat (Nat.toDigits 10 n) = some n := by
  have h : (Nat.toDigits 10 n).all Char.isDigit = true :=
    List.all_eq_true.mpr fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (le_refl _) hc
  simp [parseNat_eq_ofDigitChars, h, Nat.toDigits_ne_nil]

/-- Leading zeros do not change the value of a string of digits. -/
theorem parseNat_replicate_zero_append (k : ℕ) {l : List Char} (hl : l ≠ []) :
    parseNat (List.replicate k '0' ++ l) = parseNat l := by
  have h0 : ∀ c ∈ List.replicate k '0', c.isDigit = true := by
    intro c hc; rw [List.eq_of_mem_replicate hc]; rfl
  simp only [parseNat_eq_ofDigitChars, List.isEmpty_append, List.all_append,
    Nat.ofDigitChars_append, Nat.ofDigitChars_replicate_zero, Nat.mul_zero,
    List.all_eq_true.mpr h0, Bool.true_and, List.isEmpty_eq_false_iff.mpr hl, Bool.and_false,
    Bool.not_false]

/-- The digits of an integer, preceded by `-` when it is negative. -/
def intChars (z : ℤ) : List Char :=
  if z < 0 then '-' :: Nat.toDigits 10 z.natAbs else Nat.toDigits 10 z.natAbs

/-- The defining equation of `intChars`, for unfolding it in an importing module. -/
theorem intChars_def (z : ℤ) :
    intChars z = if z < 0 then '-' :: Nat.toDigits 10 z.natAbs else Nat.toDigits 10 z.natAbs :=
  (rfl)

/-- A string of digits with an optional leading `-`, read as an integer. -/
@[expose] def parseInt : List Char → Option ℤ
  | '-' :: l => (parseNat l).map fun n => -(n : ℤ)
  | l => (parseNat l).map fun n => (n : ℤ)

/-- A string not beginning with `-` is read as a natural number. -/
theorem parseInt_of_forall_ne_cons_minus {l : List Char} (h : ∀ t, l ≠ '-' :: t) :
    parseInt l = (parseNat l).map fun n => (n : ℤ) := by
  unfold parseInt
  split
  · exact absurd rfl (h _)
  · rfl

/-- Parsing the printed form of an integer returns the integer. -/
@[simp]
theorem parseInt_intChars (z : ℤ) : parseInt (intChars z) = some z := by
  unfold intChars
  split_ifs with hz
  · simp [parseInt, abs_of_neg hz]
  · rw [parseInt_of_forall_ne_cons_minus fun l h =>
      Nat.notMem_toDigits_of_isDigit_eq_false (b := 10) (c := '-') (by decide) (by decide)
        (by decide) z.natAbs (by simp [h])]
    simp [abs_of_nonneg (not_lt.mp hz)]

/-- A character that is neither a digit nor `-` does not occur in the printed form of an
integer. -/
theorem notMem_intChars {c : Char} (hc : c.isDigit = false) (hc' : c ≠ '-') (z : ℤ) :
    c ∉ intChars z := by
  unfold intChars
  split_ifs <;>
    simp [Nat.notMem_toDigits_of_isDigit_eq_false (b := 10) (by decide) (by decide) hc, hc']

/-- Every integer prints to a nonempty string. -/
theorem intChars_ne_nil (z : ℤ) : intChars z ≠ [] := by
  unfold intChars
  split_ifs <;> simp [Nat.toDigits_ne_nil]

/-! ### Decimals in scientific notation -/

/-- An exponent as the file prints it: its sign, `+` or `-`, and at least two digits. -/
def exponentChars (e : ℤ) : List Char :=
  (if e < 0 then '-' else '+') :: (Nat.toDigits 10 e.natAbs).leftpad 2 '0'

/-- The defining equation of `exponentChars`, for unfolding it in an importing module. -/
theorem exponentChars_def (e : ℤ) :
    exponentChars e = (if e < 0 then '-' else '+') :: (Nat.toDigits 10 e.natAbs).leftpad 2 '0' :=
  (rfl)

/-- A sign `+` or `-` followed by a string of digits, read as an integer: the exponent of a
decimal in scientific notation, or the numerator of a charge in thirds. -/
@[expose] def parseSignedNat : List Char → Option ℤ
  | '+' :: l => (parseNat l).map fun n => (n : ℤ)
  | '-' :: l => (parseNat l).map fun n => -(n : ℤ)
  | _ => none

/-- Parsing the printed form of an exponent returns the exponent. -/
@[simp]
theorem parseSignedNat_exponentChars (e : ℤ) : parseSignedNat (exponentChars e) = some e := by
  unfold exponentChars
  split_ifs with he
  · simp [parseSignedNat, List.leftpad, parseNat_replicate_zero_append _ Nat.toDigits_ne_nil,
      abs_of_neg he]
  · simp [parseSignedNat, List.leftpad, parseNat_replicate_zero_append _ Nat.toDigits_ne_nil,
      abs_of_nonneg (not_lt.mp he)]

/-- The magnitude of a decimal in scientific notation, as `1.3957039E-01`: the first digit of the
mantissa, a decimal point, its remaining digits, `E` and the exponent that gives the same value.
The digits printed are exactly those of the mantissa, so trailing zeros are kept and the printed
form determines the magnitude of the decimal (the absolute value of its mantissa and its exponent);
a zero mantissa is printed `0.`. The sign of the mantissa is not printed: `signedScientificChars`
prints the full decimal. -/
def scientificChars (d : Decimal) : List Char :=
  (Nat.toDigits 10 d.mantissa.natAbs).take 1 ++ '.' :: (Nat.toDigits 10 d.mantissa.natAbs).drop 1 ++
    'E' :: exponentChars (d.exponent + ((Nat.toDigits 10 d.mantissa.natAbs).length - 1 : ℕ))

/-- The defining equation of `scientificChars`, for unfolding it in an importing module. -/
theorem scientificChars_def (d : Decimal) :
    scientificChars d = (Nat.toDigits 10 d.mantissa.natAbs).take 1 ++ '.' ::
      (Nat.toDigits 10 d.mantissa.natAbs).drop 1 ++
      'E' :: exponentChars (d.exponent + ((Nat.toDigits 10 d.mantissa.natAbs).length - 1 : ℕ)) :=
  (rfl)

/-- A decimal in scientific notation, read with every printed digit: a nonempty string of digits,
a decimal point, a possibly empty string of digits, `E` and a signed exponent. The mantissa is the
string of all its digits and the exponent is the printed exponent less the number of digits after
the point, so that `4.70E-03` is read as mantissa `470` and exponent `-5`. -/
@[expose] def parseScientific (l : List Char) : Option Decimal :=
  match splitOnChar 'E' l with
  | [m, e] =>
    match splitOnChar '.' m with
    | [i, f] =>
      if i.isEmpty then none else
        (parseNat (i ++ f)).bind fun n => (parseSignedNat e).map fun x => ⟨n, x - f.length⟩
    | _ => none
  | _ => none

private theorem notMem_exponentChars {c : Char} (hc : c.isDigit = false) (h₁ : c ≠ '+')
    (h₂ : c ≠ '-') (e : ℤ) : c ∉ exponentChars e := by
  intro h
  simp only [exponentChars, List.mem_cons, List.leftpad, List.mem_append] at h
  rcases h with h | h | h
  · split_ifs at h <;> simp_all
  · rw [List.eq_of_mem_replicate h] at hc; exact absurd hc (by decide)
  · exact Nat.notMem_toDigits_of_isDigit_eq_false (b := 10) (by decide) (by decide) hc _ h

/-- Parsing the scientific notation of a decimal returns its magnitude, with the same digits and
exponent. -/
@[simp]
theorem parseScientific_scientificChars (d : Decimal) :
    parseScientific (scientificChars d) = some ⟨d.mantissa.natAbs, d.exponent⟩ := by
  set ds := Nat.toDigits 10 d.mantissa.natAbs with hds
  have hne : ds ≠ [] := Nat.toDigits_ne_nil
  have hds' {c : Char} (hc : c.isDigit = false) : c ∉ ds :=
    Nat.notMem_toDigits_of_isDigit_eq_false (b := 10) (by decide) (by decide) hc _
  have hE : 'E' ∉ ds.take 1 ++ '.' :: ds.drop 1 := by
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨fun h => hds' (by decide) (List.mem_of_mem_take h), by decide,
      fun h => hds' (by decide) (List.mem_of_mem_drop h)⟩
  have hsplitE : splitOnChar 'E' (scientificChars d) =
      [ds.take 1 ++ '.' :: ds.drop 1, exponentChars (d.exponent + (ds.length - 1 : ℕ))] := by
    rw [splitOnChar_eq_splitOn, scientificChars, ← hds,
      List.splitOn_append_cons_self_of_not_mem hE,
      List.splitOn_eq_singleton (notMem_exponentChars (by decide) (by decide) (by decide) _)]
  have hsplitDot : splitOnChar '.' (ds.take 1 ++ '.' :: ds.drop 1) = [ds.take 1, ds.drop 1] := by
    rw [splitOnChar_eq_splitOn, List.splitOn_append_cons_self_of_not_mem
        (fun h => hds' (c := '.') (by decide) (List.mem_of_mem_take h)),
      List.splitOn_eq_singleton
        (fun h => hds' (c := '.') (by decide) (List.mem_of_mem_drop h))]
  have htake : (ds.take 1).isEmpty = false := by
    cases h : ds with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  have hlen : (ds.drop 1).length = ds.length - 1 := List.length_drop
  simp only [parseScientific, hsplitE, hsplitDot, htake, Bool.false_eq_true, ↓reduceIte,
    List.take_append_drop]
  rw [hds, parseNat_toDigits, ← hds]
  simp only [Option.bind_some, parseSignedNat_exponentChars, Option.map_some, hlen]
  congr 2
  omega

/-- A decimal with its sign, as a value field of the file prints it: `-` for a negative mantissa
and a blank, in the sign position, otherwise, followed by `scientificChars`. -/
def signedScientificChars (d : Decimal) : List Char :=
  (if d.mantissa < 0 then '-' else ' ') :: scientificChars d

/-- The defining equation of `signedScientificChars`, for unfolding it in an importing module. -/
theorem signedScientificChars_def (d : Decimal) :
    signedScientificChars d = (if d.mantissa < 0 then '-' else ' ') :: scientificChars d :=
  (rfl)

/-- A decimal in scientific notation with an optional leading `-`. -/
@[expose] def parseSignedScientific : List Char → Option Decimal
  | '-' :: l => (parseScientific l).map (- ·)
  | l => parseScientific l

/-- A string beginning with `-` is read as the negative of the decimal after the sign. -/
@[simp]
theorem parseSignedScientific_cons_minus (l : List Char) :
    parseSignedScientific ('-' :: l) = (parseScientific l).map (- ·) := rfl

/-- A string not beginning with `-` is read as an unsigned decimal. -/
theorem parseSignedScientific_of_forall_ne_cons_minus {l : List Char} (h : ∀ t, l ≠ '-' :: t) :
    parseSignedScientific l = parseScientific l := by
  unfold parseSignedScientific
  split
  · exact absurd rfl (h _)
  · rfl

/-- A character other than a digit, `.`, `E`, `+` and `-` does not occur in the scientific
notation of a decimal. -/
theorem notMem_scientificChars {c : Char} (hc : c.isDigit = false) (h₁ : c ≠ '.') (h₂ : c ≠ 'E')
    (h₃ : c ≠ '+') (h₄ : c ≠ '-') (d : Decimal) : c ∉ scientificChars d := by
  have hds :=
    Nat.notMem_toDigits_of_isDigit_eq_false (b := 10) (by decide) (by decide) hc d.mantissa.natAbs
  simp only [scientificChars, List.mem_append, List.mem_cons, not_or]
  exact ⟨⟨fun h => hds (List.mem_of_mem_take h), h₁, fun h => hds (List.mem_of_mem_drop h)⟩, h₂,
    notMem_exponentChars hc h₃ h₄ _⟩

/-- The scientific notation of a decimal contains no blank. -/
theorem blank_notMem_scientificChars (d : Decimal) : ' ' ∉ scientificChars d :=
  notMem_scientificChars (by decide) (by decide) (by decide) (by decide) (by decide) d

/-- Every decimal prints to a nonempty string in scientific notation. -/
theorem scientificChars_ne_nil (d : Decimal) : scientificChars d ≠ [] := by
  simp [scientificChars]

private theorem scientificChars_ne_cons_minus (d : Decimal) (l : List Char) :
    scientificChars d ≠ '-' :: l := by
  intro h
  rcases hds : Nat.toDigits 10 d.mantissa.natAbs with _ | ⟨c, t⟩
  · exact Nat.toDigits_ne_nil hds
  · rw [scientificChars, hds] at h
    simp only [List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
      List.cons.injEq] at h
    have hm : '-' ∈ Nat.toDigits 10 d.mantissa.natAbs := hds ▸ h.1 ▸ List.mem_cons_self
    exact Nat.notMem_toDigits_of_isDigit_eq_false (b := 10) (by decide) (by decide) (by decide)
      _ hm

/-- A value field holding a signed decimal, padded with blanks, parses to that decimal. -/
theorem parseBlankOr_signedScientificChars_append_replicate (d : Decimal) (b : ℕ) :
    parseBlankOr parseSignedScientific (signedScientificChars d ++ List.replicate b ' ') =
      some (some d) := by
  unfold signedScientificChars
  split_ifs with hd
  · rw [parseBlankOr_append_replicate _ (by simpa using blank_notMem_scientificChars d)
        (List.cons_ne_nil _ _) b, parseSignedScientific_cons_minus,
      parseScientific_scientificChars, Option.map_some, Decimal.neg_mk_natAbs_of_neg hd,
      Option.map_some]
  · -- Present the blank sign position as one leading blank of padding, the shape
    -- `parseBlankOr_replicate_append_append_replicate` trims.
    rw [← List.singleton_append, ← List.replicate_one,
      parseBlankOr_replicate_append_append_replicate _ (blank_notMem_scientificChars d)
        (scientificChars_ne_nil d) 1 b,
      parseSignedScientific_of_forall_ne_cons_minus (scientificChars_ne_cons_minus d),
      parseScientific_scientificChars, Decimal.mk_natAbs_of_nonneg (not_lt.mp hd), Option.map_some]

/-! ### Examples -/

-- The printed digits are kept: `4.70E-03` is the decimal with mantissa `470` and exponent `-5`,
-- and it prints back to the same string.
example : parseScientific "4.70E-03".toList = some ⟨470, -5⟩ := by decide +kernel

example : scientificChars ⟨470, -5⟩ = "4.70E-03".toList := by
  simp [scientificChars, exponentChars, Nat.toDigits_eq_ite]

-- Zero is printed `0.E+00`, as in the file.
example : scientificChars ⟨0, 0⟩ = "0.E+00".toList := by
  simp [scientificChars, exponentChars, Nat.toDigits_eq_ite]

-- A blank field is absent, and a field holding `0.E+00` is zero.
example : parseBlankOr parseSignedScientific "                  ".toList = some none := by
  decide +kernel

example : parseBlankOr parseSignedScientific " 0.E+00           ".toList = some (some ⟨0, 0⟩) := by
  decide +kernel

-- A negative value is read with its sign.
example : parseBlankOr parseSignedScientific "-4.70E-03 ".toList = some (some ⟨-470, -5⟩) := by
  decide +kernel

end EpsilonEridani.Particles.PDG
