/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.NRQCD.ColorDecomposition
public import EpsilonEridani.QFT.Quarkonium.NRQCD.SpinDecomposition
public import Mathlib.RingTheory.TensorProduct.Maps
import EpsilonEridani.Mathematics.LinearAlgebra.TensorProduct.MapExtensions
import EpsilonEridani.Mathematics.RingTheory.TensorProduct.Idempotents
import PhyslibAlpha.Particles.StandardModel.GaugeAlgebra.Basis
import TauCeti.LinearAlgebra.End.TensorProduct

/-!
# The state space of a heavy quark-antiquark pair and its four colour-spin channels

A heavy quark-antiquark pair carries colour, spin and relative motion. Its state space is

`(Matrix (Fin N) (Fin N) ℂ ⊗ (ℂ² ⊗ ℂ²)) ⊗ O`,

the colour space `N ⊗ N*` (written as matrices `ψ_{i j}`, quark index `i`, antiquark index `j`,
as in `EpsilonEridani.QFT.Quarkonium.NRQCD.ColorDecomposition`), the spin space `ℂ² ⊗ ℂ²` of the
two spin-`1/2` constituents (with `ℂ² = EuclideanSpace ℂ (Fin 2)`, as in
`EpsilonEridani.QFT.Quarkonium.NRQCD.SpinDecomposition`), and an arbitrary complex vector space
`O` of relative (orbital) wave functions.

The colour space splits into a singlet and an octet channel, and the spin space into a singlet and
a triplet channel. This module indexes the two splittings by the channel labels `ColorChannel` and
`SpinChannel`, attaches to each label its projector, its dimension and the value of the
corresponding quadratic Casimir, and combines them into the four colour-spin channels
`ColorChannel × SpinChannel` of the pair:

* the colour projectors `ColorChannel.proj N c` and the spin projectors `SpinChannel.proj s` are
  complete orthogonal idempotents, and so are their tensor products
  `colorSpinProj N (c, s) = ColorChannel.proj N c ⊗ SpinChannel.proj s`
  (`completeOrthogonalIdempotents_colorSpinProj`, an instance of
  `CompleteOrthogonalIdempotents.tensorProductMap`): the colour-spin space is the direct sum of
  the four channels;
* the colour-spin channel `(c, s)` has dimension `dim c · (2 S + 1)`, with `dim` equal to `1` and
  `N² - 1` and `S` equal to `0` and `1` (`trace_colorSpinProj`);
* each channel is invariant under the colour action and under the total spin
  (`commute_rTensor_ad_colorSpinProj`, `commute_lTensor_diagEnd_colorSpinProj`), and on it the
  colour Casimir takes the value `0` or `N` (`rTensor_casimir_genM_mul_colorSpinProj`), the total
  spin squared the value `S (S + 1)` (`lTensor_Jsq_mul_colorSpinProj`), and the exchange of the two
  spins the value `(-1)^(S + 1)` (`lTensor_comm_mul_colorSpinProj`).

The channel decomposition involves the first two factors only. On the full state space the
channel projectors are `(colorSpinProj N ch).rTensor O`, which act as the identity on the orbital
factor. They are again complete orthogonal idempotents
(`completeOrthogonalIdempotents_rTensor_colorSpinProj`), the channel `(c, s)` has dimension
`dim c · (2 S + 1) · dim O` when `O` is finite-dimensional (`trace_rTensor_colorSpinProj`), and,
being of the form `P ⊗ 1`, they map a product state `x ⊗ φ` to `P x ⊗ φ` and commute with every
operator `1 ⊗ A` acting on the orbital factor alone (`Module.End.commute_rTensor_lTensor`). In
particular an operator of relative motion alone, independent of colour and spin, such as the
kinetic energy of the relative motion, preserves each colour-spin channel. A colour-dependent
potential such as `(T_Q · T_Qbar) ⊗ V(r)` (attractive in the colour singlet and repulsive in the
colour octet) is not of this form. It preserves each channel for a different reason:
`T_Q · T_Qbar = (C_pair - 2 C_F) / 2` is built from the colour Casimir `C_pair` of the
pair, which is constant on each channel (`rTensor_casimir_genM_mul_colorSpinProj`).

## Main definitions

* `ColorChannel`, `SpinChannel`: the colour channels (singlet, octet) and the spin channels
  (singlet, triplet) of the pair.
* `ColorChannel.equivFinTwo`, `SpinChannel.equivFinTwo`: their enumerations by `Fin 2`, singlet
  first, matching the order of the existing two-projector families.
* `ColorChannel.proj`, `SpinChannel.proj`: their projectors.
* `ColorChannel.dim`, `ColorChannel.casimir`: the dimension `1`, `N² - 1` of a colour channel and
  the value `0`, `N` of the colour Casimir on it.
* `SpinChannel.spin`: the total spin `S = 0`, `1` of a spin channel.
* `SpinChannel.bilinearProj`: the spin-channel projectors on the `2 × 2` spin matrices `Γ` of the
  quark-antiquark bilinears `ψ† Γ χ`, the trace part for the singlet and the traceless part for
  the triplet.
* `ColorChannel.BilinearIndex`, `SpinChannel.BilinearIndex`: the component indices of each
  bilinear channel.
* `ColorChannel.bilinearMatrix`, `SpinChannel.bilinearMatrix`: the coefficient matrices of
  the bilinears, fixed by the corresponding projectors
  (`ColorChannel.proj_bilinearMatrix`, `SpinChannel.bilinearProj_bilinearMatrix`).
* `colorSpinProj N (c, s)`: the projector onto the colour-spin channel `(c, s)` of
  `Matrix (Fin N) (Fin N) ℂ ⊗ (ℂ² ⊗ ℂ²)`.

## Main results

* `ColorChannel.completeOrthogonalIdempotents_proj`,
  `SpinChannel.completeOrthogonalIdempotents_proj`, `completeOrthogonalIdempotents_colorSpinProj`,
  `completeOrthogonalIdempotents_rTensor_colorSpinProj`: the channel projectors are complete
  orthogonal idempotents, on the colour, spin, colour-spin and full state spaces; the rewrite
  forms `colorSpinProj_mul_self`, `colorSpinProj_mul_colorSpinProj_of_ne`, `sum_colorSpinProj`
  (and their colour, spin and full-state analogues) are simp lemmas.
* `ColorChannel.trace_proj`, `SpinChannel.trace_proj`, `trace_colorSpinProj`,
  `trace_rTensor_colorSpinProj`: the dimensions of the channels.
* `rTensor_casimir_genM_mul_colorSpinProj`, `lTensor_Jsq_mul_colorSpinProj`,
  `lTensor_comm_mul_colorSpinProj`: the colour Casimir, the total spin squared and the spin
  exchange are constant on each colour-spin channel, as instances of
  `Module.End.rTensor_mul_map_of_mul_eq_smul` and `Module.End.lTensor_mul_map_of_mul_eq_smul`:
  an operator acting on one factor as a scalar on a channel of that factor acts as the same scalar
  on every colour-spin channel above it.

## References

* G. T. Bodwin, E. Braaten and G. P. Lepage, *Rigorous QCD analysis of inclusive annihilation and
  production of heavy quarkonium*, Phys. Rev. D 51 (1995) 1125, Section II and Appendix A.
* N. Brambilla et al., *Heavy quarkonium physics*, CERN-2005-005, hep-ph/0412158.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Quarkonium

open Matrix PauliMatrix TensorProduct EpsilonEridani.QFT.QCD.RepresentationColor.SUNGen
open PhyslibAlpha.Sl2 PhyslibAlpha.Sl2.AngularMomentumRepresentation

attribute [local instance 100] LieRing.ofAssociativeRing

variable {N : ℕ}

/-! ### Colour channels -/

/-- The two colour channels of a quark-antiquark pair, `N ⊗ N* = 1 ⊕ (N² - 1)`. -/
inductive ColorChannel where
  /-- The colour-singlet channel. -/
  | singlet
  /-- The colour-octet (adjoint) channel. -/
  | octet
  deriving DecidableEq, Fintype

namespace ColorChannel

/-- The projector onto a colour channel: `colorSingletProj N` or `colorOctetProj N`. -/
def proj (N : ℕ) : ColorChannel → Module.End ℂ (Matrix (Fin N) (Fin N) ℂ)
  | singlet => colorSingletProj N
  | octet => colorOctetProj N

@[simp]
theorem proj_singlet : proj N singlet = colorSingletProj N := (rfl)

@[simp]
theorem proj_octet : proj N octet = colorOctetProj N := (rfl)

/-- Component indices for the identity or the generators in a colour bilinear. -/
abbrev BilinearIndex (N : ℕ) : ColorChannel → Type
  | singlet => Fin 1
  | octet => SUNIndex N

instance (N : ℕ) (c : ColorChannel) : Fintype (c.BilinearIndex N) :=
  match c with
  | singlet => inferInstanceAs (Fintype (Fin 1))
  | octet => inferInstanceAs (Fintype (SUNIndex N))

/-- The colour matrix in the channel bilinear in the standard generator normalization. -/
def bilinearMatrix (N : ℕ) : (c : ColorChannel) → c.BilinearIndex N →
    Matrix (Fin N) (Fin N) ℂ
  | singlet, _ => 1
  | octet, a => genM N a

@[simp]
theorem bilinearMatrix_singlet (N : ℕ) (a : singlet.BilinearIndex N) :
    singlet.bilinearMatrix N a = 1 := (rfl)

@[simp]
theorem bilinearMatrix_octet (N : ℕ) (a : octet.BilinearIndex N) :
    octet.bilinearMatrix N a = genM N a := (rfl)

/-- The colour matrix is in the image of the corresponding pair-channel projector. -/
@[simp]
theorem proj_bilinearMatrix (N : ℕ) (c : ColorChannel) (a : c.BilinearIndex N) :
    c.proj N (c.bilinearMatrix N a) = c.bilinearMatrix N a := by
  cases c with
  | singlet =>
    rw [proj_singlet, bilinearMatrix_singlet, colorSingletProj_apply_eq_self_iff]
    exact ⟨1, (one_smul ℂ _).symm⟩
  | octet =>
    rw [proj_octet, bilinearMatrix_octet, colorOctetProj_apply_eq_self_iff]
    exact trace_genM a

/-- The dimension of a colour channel: `1` for the singlet and `N² - 1` for the octet. -/
def dim (N : ℕ) : ColorChannel → ℕ
  | singlet => 1
  | octet => N ^ 2 - 1

@[simp]
theorem dim_singlet : dim N singlet = 1 := (rfl)

@[simp]
theorem dim_octet : dim N octet = N ^ 2 - 1 := (rfl)

/-- The value of the quadratic Casimir of the pair on a colour channel: `0` on the singlet and
`N = C_A` on the octet. -/
def casimir (N : ℕ) : ColorChannel → ℕ
  | singlet => 0
  | octet => N

@[simp]
theorem casimir_singlet : casimir N singlet = 0 := (rfl)

@[simp]
theorem casimir_octet : casimir N octet = N := (rfl)

/-- The enumeration of the colour channels by `Fin 2`: the singlet is `0` and the octet is `1`,
matching the order of `![colorSingletProj N, colorOctetProj N]`. -/
def equivFinTwo : ColorChannel ≃ Fin 2 where
  toFun
    | singlet => 0
    | octet => 1
  invFun := ![singlet, octet]
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by decide

@[simp]
theorem equivFinTwo_singlet : equivFinTwo singlet = 0 := (rfl)

@[simp]
theorem equivFinTwo_octet : equivFinTwo octet = 1 := (rfl)

@[simp]
theorem equivFinTwo_symm_zero : equivFinTwo.symm 0 = singlet := (rfl)

@[simp]
theorem equivFinTwo_symm_one : equivFinTwo.symm 1 = octet := (rfl)

/-- The colour projectors are complete orthogonal idempotents: the family
`![colorSingletProj N, colorOctetProj N]`, reindexed by `ColorChannel`. -/
theorem completeOrthogonalIdempotents_proj : CompleteOrthogonalIdempotents (proj N) := by
  have h : proj N = ![colorSingletProj N, colorOctetProj N] ∘ equivFinTwo := by
    ext1 c
    cases c <;> simp
  rw [h]
  exact (CompleteOrthogonalIdempotents.equiv equivFinTwo).2
    completeOrthogonalIdempotents_colorSingletProj_colorOctetProj

@[simp]
theorem proj_mul_self (c : ColorChannel) : proj N c * proj N c = proj N c :=
  (completeOrthogonalIdempotents_proj.idem c).eq

@[simp]
theorem proj_mul_proj_of_ne {c d : ColorChannel} (h : c ≠ d) : proj N c * proj N d = 0 :=
  completeOrthogonalIdempotents_proj.ortho h

@[simp]
theorem sum_proj : ∑ c, proj N c = 1 :=
  completeOrthogonalIdempotents_proj.complete

/-- The colour channel `c` has dimension `c.dim N`. -/
@[simp]
theorem trace_proj [NeZero N] (c : ColorChannel) :
    LinearMap.trace ℂ _ (proj N c) = c.dim N := by
  have h : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ (NeZero.pos N)
  cases c <;> simp [trace_colorOctetProj, Nat.cast_sub h]

/-- Both colour channels are invariant under the colour action of the pair. -/
theorem commute_ad_proj (X : Matrix (Fin N) (Fin N) ℂ) (c : ColorChannel) :
    Commute (LieAlgebra.ad ℂ _ X) (proj N c) := by
  cases c
  · exact commute_ad_colorSingletProj X
  · exact commute_ad_colorOctetProj X

/-- The quadratic Casimir of the pair takes the value `c.casimir N` on the colour channel `c`. -/
@[simp]
theorem casimir_genM_mul_proj (c : ColorChannel) :
    LieModule.casimir ℂ _ _ (genM N) (genM N) * proj N c = (c.casimir N : ℂ) • proj N c := by
  cases c <;> simp

end ColorChannel

/-! ### Spin channels -/

/-- The two spin channels of a pair of spin-`1/2` particles, `2 ⊗ 2 = 1 ⊕ 3`. -/
inductive SpinChannel where
  /-- The spin-singlet channel, of total spin `0`. -/
  | singlet
  /-- The spin-triplet channel, of total spin `1`. -/
  | triplet
  deriving DecidableEq, Fintype

namespace SpinChannel

/-- The projector onto a spin channel: the antisymmetrizer for the singlet and the symmetrizer
for the triplet. -/
def proj : SpinChannel →
    Module.End ℂ (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2))
  | singlet => antisymmetrizer ℂ (EuclideanSpace ℂ (Fin 2))
  | triplet => symmetrizer ℂ (EuclideanSpace ℂ (Fin 2))

@[simp]
theorem proj_singlet : proj singlet = antisymmetrizer ℂ (EuclideanSpace ℂ (Fin 2)) := (rfl)

@[simp]
theorem proj_triplet : proj triplet = symmetrizer ℂ (EuclideanSpace ℂ (Fin 2)) := (rfl)

/-- The total spin `S` of a spin channel: `0` for the singlet and `1` for the triplet. -/
def spin : SpinChannel → ℕ
  | singlet => 0
  | triplet => 1

@[simp]
theorem spin_singlet : spin singlet = 0 := (rfl)

@[simp]
theorem spin_triplet : spin triplet = 1 := (rfl)

/-- The enumeration of the spin channels by `Fin 2`: the singlet is `0` and the triplet is `1`,
matching the order of `![antisymmetrizer, symmetrizer]`. -/
def equivFinTwo : SpinChannel ≃ Fin 2 where
  toFun
    | singlet => 0
    | triplet => 1
  invFun := ![singlet, triplet]
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by decide

@[simp]
theorem equivFinTwo_singlet : equivFinTwo singlet = 0 := (rfl)

@[simp]
theorem equivFinTwo_triplet : equivFinTwo triplet = 1 := (rfl)

@[simp]
theorem equivFinTwo_symm_zero : equivFinTwo.symm 0 = singlet := (rfl)

@[simp]
theorem equivFinTwo_symm_one : equivFinTwo.symm 1 = triplet := (rfl)

/-- The spin projectors are complete orthogonal idempotents: the family
`![antisymmetrizer, symmetrizer]`, reindexed by `SpinChannel`. -/
theorem completeOrthogonalIdempotents_proj : CompleteOrthogonalIdempotents proj := by
  have h : proj = ![antisymmetrizer ℂ (EuclideanSpace ℂ (Fin 2)),
      symmetrizer ℂ (EuclideanSpace ℂ (Fin 2))] ∘ equivFinTwo := by
    ext1 s
    cases s <;> simp
  rw [h]
  exact (CompleteOrthogonalIdempotents.equiv equivFinTwo).2
    (completeOrthogonalIdempotents_antisymmetrizer_symmetrizer ℂ (EuclideanSpace ℂ (Fin 2)))

@[simp]
theorem proj_mul_self (s : SpinChannel) : proj s * proj s = proj s :=
  (completeOrthogonalIdempotents_proj.idem s).eq

@[simp]
theorem proj_mul_proj_of_ne {s t : SpinChannel} (h : s ≠ t) : proj s * proj t = 0 :=
  completeOrthogonalIdempotents_proj.ortho h

@[simp]
theorem sum_proj : ∑ s, proj s = 1 :=
  completeOrthogonalIdempotents_proj.complete

/-- The spin channel `s` has dimension `2 S + 1`. -/
@[simp]
theorem trace_proj (s : SpinChannel) :
    LinearMap.trace ℂ _ (proj s) = 2 * s.spin + 1 := by
  cases s
  · simp [trace_antisymmetrizer_euclideanSpace_fin_two]
  · norm_num [trace_symmetrizer_euclideanSpace_fin_two]

/-- Both spin channels are invariant under the diagonal action `X ⊗ 1 + 1 ⊗ X`; in particular
under the total spin `tensor pauliSpinHalf pauliSpinHalf`, whose components are of this form. -/
theorem commute_diagEnd_proj (X : Module.End ℂ (EuclideanSpace ℂ (Fin 2))) (s : SpinChannel) :
    Commute (diagEnd X X) (proj s) := by
  cases s
  · exact commute_diagEnd_self_antisymmetrizer X
  · exact commute_diagEnd_self_symmetrizer X

/-- The total spin squared takes the value `S (S + 1)` on the spin channel of spin `S`. -/
@[simp]
theorem Jsq_mul_proj (s : SpinChannel) :
    (tensor pauliSpinHalf pauliSpinHalf).Jsq * proj s =
      ((s.spin * (s.spin + 1) : ℕ) : ℂ) • proj s := by
  cases s
  · simp [Jsq_tensor_pauliSpinHalf_mul_antisymmetrizer]
  · simp [Jsq_tensor_pauliSpinHalf_mul_symmetrizer]

/-- The exchange of the two spins takes the value `(-1)^(S + 1)` on the spin channel of spin `S`.
-/
@[simp]
theorem comm_mul_proj (s : SpinChannel) :
    (TensorProduct.comm ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))).toLinearMap *
      proj s = ((-1 : ℂ) ^ (s.spin + 1)) • proj s := by
  cases s
  · rw [proj_singlet, comm_mul_antisymmetrizer, spin_singlet]
    module
  · simp [comm_mul_symmetrizer]

/-- The projector onto a spin channel of the spin matrices `Γ` of the bilinears `ψ† Γ χ`: the
trace part `(Tr Γ / 2) • 1` for the singlet, whose bilinear is `ψ† χ`, and the traceless part for
the triplet, whose bilinears are `ψ† σⁱ χ`. -/
def bilinearProj : SpinChannel → Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ)
  | singlet => tracePart 1
  | triplet => tracelessPart 1

@[simp]
theorem bilinearProj_singlet : bilinearProj singlet = tracePart 1 := (rfl)

@[simp]
theorem bilinearProj_triplet : bilinearProj triplet = tracelessPart 1 := (rfl)

/-- Component indices for the identity or the Pauli matrices in a spin bilinear. -/
abbrev BilinearIndex : SpinChannel → Type
  | singlet => Fin 1
  | triplet => Fin 3

instance (s : SpinChannel) : Fintype s.BilinearIndex :=
  match s with
  | singlet => inferInstanceAs (Fintype (Fin 1))
  | triplet => inferInstanceAs (Fintype (Fin 3))

/-- The spin matrix in the channel bilinear. -/
def bilinearMatrix : (s : SpinChannel) → s.BilinearIndex → Matrix (Fin 2) (Fin 2) ℂ
  | singlet, _ => 1
  | triplet, i => pauliMatrix (Sum.inr i)

@[simp]
theorem bilinearMatrix_singlet (i : singlet.BilinearIndex) :
    singlet.bilinearMatrix i = 1 := (rfl)

@[simp]
theorem bilinearMatrix_triplet (i : triplet.BilinearIndex) :
    triplet.bilinearMatrix i = pauliMatrix (Sum.inr i) := (rfl)

/-- The spin matrices have the trace or traceless form prescribed by the spin channel. -/
@[simp]
theorem bilinearProj_bilinearMatrix (s : SpinChannel) (i : s.BilinearIndex) :
    s.bilinearProj (s.bilinearMatrix i) = s.bilinearMatrix i := by
  cases s with
  | singlet =>
    rw [bilinearProj_singlet, bilinearMatrix_singlet]
    exact tracePart_self (by simp) (by simp)
  | triplet =>
    rw [bilinearProj_triplet, bilinearMatrix_triplet]
    exact (tracelessPart_eq_self_iff (by simp)).2 (by
      simpa only [inv_one, one_mul] using StandardModel.pauliMatrix_inr_trace i)

end SpinChannel

/-! ### The four colour-spin channels -/

/-- The projector onto the colour-spin channel `(c, s)` of a quark-antiquark pair, on its
colour-spin space `Matrix (Fin N) (Fin N) ℂ ⊗ (ℂ² ⊗ ℂ²)`: the tensor product of the colour
projector of `c` and the spin projector of `s`. -/
def colorSpinProj (N : ℕ) (ch : ColorChannel × SpinChannel) :
    Module.End ℂ
      (Matrix (Fin N) (Fin N) ℂ ⊗[ℂ] (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2))) :=
  TensorProduct.map (ch.1.proj N) ch.2.proj

theorem colorSpinProj_def (ch : ColorChannel × SpinChannel) :
    colorSpinProj N ch = TensorProduct.map (ch.1.proj N) ch.2.proj := (rfl)

@[simp]
theorem colorSpinProj_tmul (ch : ColorChannel × SpinChannel) (ψ : Matrix (Fin N) (Fin N) ℂ)
    (χ : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) :
    colorSpinProj N ch (ψ ⊗ₜ χ) = ch.1.proj N ψ ⊗ₜ ch.2.proj χ := (rfl)

/-- The four colour-spin projectors are complete orthogonal idempotents: the colour-spin space of
the pair is the direct sum of the four channels. -/
theorem completeOrthogonalIdempotents_colorSpinProj :
    CompleteOrthogonalIdempotents (colorSpinProj N) := by
  simpa only [← colorSpinProj_def] using
    ColorChannel.completeOrthogonalIdempotents_proj.tensorProductMap
      SpinChannel.completeOrthogonalIdempotents_proj

@[simp]
theorem colorSpinProj_mul_self (ch : ColorChannel × SpinChannel) :
    colorSpinProj N ch * colorSpinProj N ch = colorSpinProj N ch :=
  (completeOrthogonalIdempotents_colorSpinProj.idem ch).eq

@[simp]
theorem colorSpinProj_mul_colorSpinProj_of_ne {ch ch' : ColorChannel × SpinChannel}
    (h : ch ≠ ch') : colorSpinProj N ch * colorSpinProj N ch' = 0 :=
  completeOrthogonalIdempotents_colorSpinProj.ortho h

@[simp]
theorem sum_colorSpinProj : ∑ ch, colorSpinProj N ch = 1 :=
  completeOrthogonalIdempotents_colorSpinProj.complete

/-- The colour-spin channel `(c, s)` has dimension `dim c · (2 S + 1)`. -/
@[simp]
theorem trace_colorSpinProj [NeZero N] (ch : ColorChannel × SpinChannel) :
    LinearMap.trace ℂ _ (colorSpinProj N ch) = ch.1.dim N * (2 * ch.2.spin + 1) := by
  rw [colorSpinProj_def, LinearMap.trace_tensorProduct', ColorChannel.trace_proj,
    SpinChannel.trace_proj]

/-- Each colour-spin channel is invariant under the colour action `X ⊗ 1` of the pair. -/
theorem commute_rTensor_ad_colorSpinProj (X : Matrix (Fin N) (Fin N) ℂ)
    (ch : ColorChannel × SpinChannel) :
    Commute ((LieAlgebra.ad ℂ _ X).rTensor _) (colorSpinProj N ch) := by
  rw [colorSpinProj_def]
  exact (ColorChannel.commute_ad_proj X ch.1).rTensor_map _

/-- Each colour-spin channel is invariant under the diagonal spin action `1 ⊗ (X ⊗ 1 + 1 ⊗ X)`,
in particular under the total spin of the pair. -/
theorem commute_lTensor_diagEnd_colorSpinProj (X : Module.End ℂ (EuclideanSpace ℂ (Fin 2)))
    (ch : ColorChannel × SpinChannel) :
    Commute ((diagEnd X X).lTensor (Matrix (Fin N) (Fin N) ℂ)) (colorSpinProj N ch) := by
  rw [colorSpinProj_def]
  exact (SpinChannel.commute_diagEnd_proj X ch.2).lTensor_map _

/-- The colour Casimir of the pair takes the value `c.casimir N` on the colour-spin channel
`(c, s)`. -/
@[simp]
theorem rTensor_casimir_genM_mul_colorSpinProj (ch : ColorChannel × SpinChannel) :
    (LieModule.casimir ℂ _ _ (genM N) (genM N)).rTensor _ * colorSpinProj N ch =
      (ch.1.casimir N : ℂ) • colorSpinProj N ch := by
  rw [colorSpinProj_def]
  exact Module.End.rTensor_mul_map_of_mul_eq_smul _ (ColorChannel.casimir_genM_mul_proj ch.1)

/-- The total spin squared of the pair takes the value `S (S + 1)` on the colour-spin channel
`(c, s)` of spin `S`. -/
@[simp]
theorem lTensor_Jsq_mul_colorSpinProj (ch : ColorChannel × SpinChannel) :
    (tensor pauliSpinHalf pauliSpinHalf).Jsq.lTensor (Matrix (Fin N) (Fin N) ℂ) *
        colorSpinProj N ch =
      ((ch.2.spin * (ch.2.spin + 1) : ℕ) : ℂ) • colorSpinProj N ch := by
  rw [colorSpinProj_def]
  exact Module.End.lTensor_mul_map_of_mul_eq_smul _ (SpinChannel.Jsq_mul_proj ch.2)

/-- The exchange of the two spins takes the value `(-1)^(S + 1)` on the colour-spin channel
`(c, s)` of spin `S`. -/
@[simp]
theorem lTensor_comm_mul_colorSpinProj (ch : ColorChannel × SpinChannel) :
    (TensorProduct.comm ℂ (EuclideanSpace ℂ (Fin 2))
        (EuclideanSpace ℂ (Fin 2))).toLinearMap.lTensor (Matrix (Fin N) (Fin N) ℂ) *
        colorSpinProj N ch =
      ((-1 : ℂ) ^ (ch.2.spin + 1)) • colorSpinProj N ch := by
  rw [colorSpinProj_def]
  exact Module.End.lTensor_mul_map_of_mul_eq_smul _ (SpinChannel.comm_mul_proj ch.2)

/-! ### The full state space -/

variable (O : Type*) [AddCommGroup O] [Module ℂ O]

/-- On the full state space `(colour ⊗ spin) ⊗ O` of the pair, with an arbitrary orbital space
`O`, the four colour-spin projectors, acting as the identity on the orbital factor, are complete
orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_rTensor_colorSpinProj :
    CompleteOrthogonalIdempotents fun ch ↦ (colorSpinProj N ch).rTensor O := by
  simpa only [Function.comp_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Module.End.rTensorAlgHom_apply] using
    completeOrthogonalIdempotents_colorSpinProj.map (Module.End.rTensorAlgHom ℂ _ O).toRingHom

@[simp]
theorem rTensor_colorSpinProj_mul_self (ch : ColorChannel × SpinChannel) :
    (colorSpinProj N ch).rTensor O * (colorSpinProj N ch).rTensor O =
      (colorSpinProj N ch).rTensor O :=
  ((completeOrthogonalIdempotents_rTensor_colorSpinProj O).idem ch).eq

@[simp]
theorem rTensor_colorSpinProj_mul_rTensor_colorSpinProj_of_ne
    {ch ch' : ColorChannel × SpinChannel} (h : ch ≠ ch') :
    (colorSpinProj N ch).rTensor O * (colorSpinProj N ch').rTensor O = 0 :=
  (completeOrthogonalIdempotents_rTensor_colorSpinProj O).ortho h

@[simp]
theorem sum_rTensor_colorSpinProj : ∑ ch, (colorSpinProj N ch).rTensor O = 1 :=
  (completeOrthogonalIdempotents_rTensor_colorSpinProj O).complete

/-- On the full state space with a finite-dimensional orbital space `O`, the colour-spin channel
`(c, s)` has dimension `dim c · (2 S + 1) · dim O`. -/
@[simp]
theorem trace_rTensor_colorSpinProj [NeZero N] [Module.Finite ℂ O]
    (ch : ColorChannel × SpinChannel) :
    LinearMap.trace ℂ _ ((colorSpinProj N ch).rTensor O) =
      ch.1.dim N * (2 * ch.2.spin + 1) * Module.finrank ℂ O := by
  rw [LinearMap.rTensor_def, LinearMap.trace_tensorProduct', trace_colorSpinProj,
    LinearMap.trace_id]

end EpsilonEridani.QFT.Quarkonium
