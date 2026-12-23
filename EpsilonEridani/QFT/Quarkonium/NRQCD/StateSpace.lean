/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.NRQCD.ColorDecomposition
public import EpsilonEridani.QFT.Quarkonium.NRQCD.SpinDecomposition
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.LinearAlgebra.End.TensorProduct
import TauCeti.RingTheory.Idempotents.Combination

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
  (`completeOrthogonalIdempotents_colorSpinProj`): the colour-spin space is the direct sum of the
  four channels;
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
particular an operator of relative motion alone, such as a spin-independent potential Hamiltonian,
preserves each colour-spin channel.

## Main definitions

* `ColorChannel`, `SpinChannel`: the colour channels (singlet, octet) and the spin channels
  (singlet, triplet) of the pair.
* `ColorChannel.proj`, `SpinChannel.proj`: their projectors.
* `ColorChannel.dim`, `ColorChannel.casimir`: the dimension `1`, `N² - 1` of a colour channel and
  the value `0`, `N` of the colour Casimir on it.
* `SpinChannel.spin`: the total spin `S = 0`, `1` of a spin channel.
* `colorSpinProj N (c, s)`: the projector onto the colour-spin channel `(c, s)` of
  `Matrix (Fin N) (Fin N) ℂ ⊗ (ℂ² ⊗ ℂ²)`.

## Main results

* `ColorChannel.completeOrthogonalIdempotents_proj`,
  `SpinChannel.completeOrthogonalIdempotents_proj`, `completeOrthogonalIdempotents_colorSpinProj`,
  `completeOrthogonalIdempotents_rTensor_colorSpinProj`: the channel projectors are complete
  orthogonal idempotents, on the colour, spin, colour-spin and full state spaces.
* `ColorChannel.trace_proj`, `SpinChannel.trace_proj`, `trace_colorSpinProj`,
  `trace_rTensor_colorSpinProj`: the dimensions of the channels.
* `rTensor_casimir_genM_mul_colorSpinProj`, `lTensor_Jsq_mul_colorSpinProj`,
  `lTensor_comm_mul_colorSpinProj`: the colour Casimir, the total spin squared and the spin
  exchange are constant on each colour-spin channel.

## References

* G. T. Bodwin, E. Braaten and G. P. Lepage, *Rigorous QCD analysis of inclusive annihilation and
  production of heavy quarkonium*, Phys. Rev. D 51 (1995) 1125, Section II and Appendix A.
* N. Brambilla et al., *Heavy quarkonium physics*, CERN-2005-005, hep-ph/0412158.
-/

public section

noncomputable section

namespace EpsilonEridani.QFT.Quarkonium

open Matrix TensorProduct EpsilonEridani.QFT.QCD.RepresentationColor.SUNGen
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

/-- The colour projectors are complete orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_proj : CompleteOrthogonalIdempotents (proj N) where
  idem c := by
    cases c
    · exact isIdempotentElem_colorSingletProj
    · exact isIdempotentElem_colorOctetProj
  ortho c d h := by
    cases c <;> cases d <;> simp_all
  complete := by
    rw [show (Finset.univ : Finset ColorChannel) = {singlet, octet} by decide,
      Finset.sum_pair (by decide)]
    simp

/-- The colour channel `c` has dimension `c.dim N`. -/
theorem trace_proj [NeZero N] (c : ColorChannel) :
    LinearMap.trace ℂ _ (proj N c) = c.dim N := by
  cases c
  · simp
  · rw [proj_octet, trace_colorOctetProj, dim_octet,
      Nat.cast_sub (Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (NeZero.ne N)))]
    simp

/-- Both colour channels are invariant under the colour action of the pair. -/
theorem commute_ad_proj (X : Matrix (Fin N) (Fin N) ℂ) (c : ColorChannel) :
    Commute (LieAlgebra.ad ℂ _ X) (proj N c) := by
  cases c
  · exact commute_ad_colorSingletProj X
  · exact commute_ad_colorOctetProj X

/-- The quadratic Casimir of the pair takes the value `c.casimir N` on the colour channel `c`. -/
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

/-- The spin projectors are complete orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_proj : CompleteOrthogonalIdempotents proj where
  idem s := by
    cases s
    · exact isIdempotentElem_antisymmetrizer ℂ _
    · exact isIdempotentElem_symmetrizer ℂ _
  ortho s t h := by
    cases s <;> cases t <;> simp_all
  complete := by
    rw [show (Finset.univ : Finset SpinChannel) = {singlet, triplet} by decide,
      Finset.sum_pair (by decide)]
    simp

/-- The spin channel `s` has dimension `2 S + 1`. -/
theorem trace_proj (s : SpinChannel) :
    LinearMap.trace ℂ _ (proj s) = 2 * s.spin + 1 := by
  cases s
  · simp [trace_antisymmetrizer_euclideanSpace_fin_two]
  · simp [trace_symmetrizer_euclideanSpace_fin_two]
    norm_num

/-- Both spin channels are invariant under the diagonal action `X ⊗ 1 + 1 ⊗ X`; in particular
under the total spin `tensor pauliSpinHalf pauliSpinHalf`, whose components are of this form. -/
theorem commute_diagEnd_proj (X : Module.End ℂ (EuclideanSpace ℂ (Fin 2))) (s : SpinChannel) :
    Commute (diagEnd X X) (proj s) := by
  cases s
  · exact commute_diagEnd_self_antisymmetrizer X
  · exact commute_diagEnd_self_symmetrizer X

/-- The total spin squared takes the value `S (S + 1)` on the spin channel of spin `S`. -/
theorem Jsq_mul_proj (s : SpinChannel) :
    (tensor pauliSpinHalf pauliSpinHalf).Jsq * proj s =
      ((s.spin * (s.spin + 1) : ℕ) : ℂ) • proj s := by
  cases s
  · simp [Jsq_tensor_pauliSpinHalf_mul_antisymmetrizer]
  · simp [Jsq_tensor_pauliSpinHalf_mul_symmetrizer]

/-- The exchange of the two spins takes the value `(-1)^(S + 1)` on the spin channel of spin `S`.
-/
theorem comm_mul_proj (s : SpinChannel) :
    (TensorProduct.comm ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))).toLinearMap *
      proj s = ((-1 : ℂ) ^ (s.spin + 1)) • proj s := by
  cases s
  · rw [proj_singlet, comm_mul_antisymmetrizer, spin_singlet]
    module
  · simp [comm_mul_symmetrizer]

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

/-- The colour-spin projector is the product of the colour projector acting on the first factor
and the spin projector acting on the second. -/
theorem colorSpinProj_eq_rTensor_mul_lTensor (ch : ColorChannel × SpinChannel) :
    colorSpinProj N ch = (ch.1.proj N).rTensor _ * ch.2.proj.lTensor _ := by
  rw [colorSpinProj_def, Module.End.mul_eq_comp, LinearMap.rTensor_comp_lTensor]

/-- The colour-spin projector is the product of the spin projector acting on the second factor
and the colour projector acting on the first. -/
theorem colorSpinProj_eq_lTensor_mul_rTensor (ch : ColorChannel × SpinChannel) :
    colorSpinProj N ch = ch.2.proj.lTensor _ * (ch.1.proj N).rTensor _ := by
  rw [colorSpinProj_def, Module.End.mul_eq_comp, LinearMap.lTensor_comp_rTensor]

/-- The four colour-spin projectors are complete orthogonal idempotents: the colour-spin space of
the pair is the direct sum of the four channels. -/
theorem completeOrthogonalIdempotents_colorSpinProj :
    CompleteOrthogonalIdempotents (colorSpinProj N) := by
  have hc := (ColorChannel.completeOrthogonalIdempotents_proj (N := N)).map
    (Module.End.rTensorAlgHom ℂ _
      (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2))).toRingHom
  have hs := SpinChannel.completeOrthogonalIdempotents_proj.map
    (Module.End.lTensorAlgHom ℂ _ (Matrix (Fin N) (Fin N) ℂ)).toRingHom
  have h := hc.mul_of_commute hs fun _ _ ↦ Module.End.commute_rTensor_lTensor _ _
  simpa [← colorSpinProj_eq_rTensor_mul_lTensor] using h

/-- The colour-spin channel `(c, s)` has dimension `dim c · (2 S + 1)`. -/
theorem trace_colorSpinProj [NeZero N] (ch : ColorChannel × SpinChannel) :
    LinearMap.trace ℂ _ (colorSpinProj N ch) = ch.1.dim N * (2 * ch.2.spin + 1) := by
  rw [colorSpinProj_def, LinearMap.trace_tensorProduct', ColorChannel.trace_proj,
    SpinChannel.trace_proj]

/-- Each colour-spin channel is invariant under the colour action `X ⊗ 1` of the pair. -/
theorem commute_rTensor_ad_colorSpinProj (X : Matrix (Fin N) (Fin N) ℂ)
    (ch : ColorChannel × SpinChannel) :
    Commute ((LieAlgebra.ad ℂ _ X).rTensor _) (colorSpinProj N ch) := by
  rw [colorSpinProj_eq_rTensor_mul_lTensor]
  exact ((ColorChannel.commute_ad_proj X ch.1).map
    (Module.End.rTensorAlgHom ℂ _ _)).mul_right (Module.End.commute_rTensor_lTensor _ _)

/-- Each colour-spin channel is invariant under the diagonal spin action `1 ⊗ (X ⊗ 1 + 1 ⊗ X)`,
in particular under the total spin of the pair. -/
theorem commute_lTensor_diagEnd_colorSpinProj (X : Module.End ℂ (EuclideanSpace ℂ (Fin 2)))
    (ch : ColorChannel × SpinChannel) :
    Commute ((diagEnd X X).lTensor (Matrix (Fin N) (Fin N) ℂ)) (colorSpinProj N ch) := by
  rw [colorSpinProj_eq_rTensor_mul_lTensor]
  exact (Module.End.commute_rTensor_lTensor _ _).symm.mul_right
    ((SpinChannel.commute_diagEnd_proj X ch.2).map (Module.End.lTensorAlgHom ℂ _ _))

/-- The colour Casimir of the pair takes the value `c.casimir N` on the colour-spin channel
`(c, s)`. -/
theorem rTensor_casimir_genM_mul_colorSpinProj (ch : ColorChannel × SpinChannel) :
    (LieModule.casimir ℂ _ _ (genM N) (genM N)).rTensor _ * colorSpinProj N ch =
      (ch.1.casimir N : ℂ) • colorSpinProj N ch := by
  rw [colorSpinProj_eq_rTensor_mul_lTensor, ← mul_assoc, ← LinearMap.rTensor_mul,
    ColorChannel.casimir_genM_mul_proj, LinearMap.rTensor_smul, smul_mul_assoc]

/-- The total spin squared of the pair takes the value `S (S + 1)` on the colour-spin channel
`(c, s)` of spin `S`. -/
theorem lTensor_Jsq_mul_colorSpinProj (ch : ColorChannel × SpinChannel) :
    (tensor pauliSpinHalf pauliSpinHalf).Jsq.lTensor (Matrix (Fin N) (Fin N) ℂ) *
        colorSpinProj N ch =
      ((ch.2.spin * (ch.2.spin + 1) : ℕ) : ℂ) • colorSpinProj N ch := by
  rw [colorSpinProj_eq_lTensor_mul_rTensor, ← mul_assoc, ← LinearMap.lTensor_mul,
    SpinChannel.Jsq_mul_proj, LinearMap.lTensor_smul, smul_mul_assoc]

/-- The exchange of the two spins takes the value `(-1)^(S + 1)` on the colour-spin channel
`(c, s)` of spin `S`. -/
theorem lTensor_comm_mul_colorSpinProj (ch : ColorChannel × SpinChannel) :
    (TensorProduct.comm ℂ (EuclideanSpace ℂ (Fin 2))
        (EuclideanSpace ℂ (Fin 2))).toLinearMap.lTensor (Matrix (Fin N) (Fin N) ℂ) *
        colorSpinProj N ch =
      ((-1 : ℂ) ^ (ch.2.spin + 1)) • colorSpinProj N ch := by
  rw [colorSpinProj_eq_lTensor_mul_rTensor, ← mul_assoc, ← LinearMap.lTensor_mul,
    SpinChannel.comm_mul_proj, LinearMap.lTensor_smul, smul_mul_assoc]

/-! ### The full state space -/

variable (O : Type*) [AddCommGroup O] [Module ℂ O]

/-- On the full state space `(colour ⊗ spin) ⊗ O` of the pair, with an arbitrary orbital space
`O`, the four colour-spin projectors, acting as the identity on the orbital factor, are complete
orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_rTensor_colorSpinProj :
    CompleteOrthogonalIdempotents fun ch ↦ (colorSpinProj N ch).rTensor O :=
  completeOrthogonalIdempotents_colorSpinProj.map (Module.End.rTensorAlgHom ℂ _ O).toRingHom

/-- On the full state space with a finite-dimensional orbital space `O`, the colour-spin channel
`(c, s)` has dimension `dim c · (2 S + 1) · dim O`. -/
theorem trace_rTensor_colorSpinProj [NeZero N] [Module.Finite ℂ O]
    (ch : ColorChannel × SpinChannel) :
    LinearMap.trace ℂ _ ((colorSpinProj N ch).rTensor O) =
      ch.1.dim N * (2 * ch.2.spin + 1) * Module.finrank ℂ O := by
  rw [LinearMap.rTensor_def, LinearMap.trace_tensorProduct', trace_colorSpinProj,
    LinearMap.trace_id]

end EpsilonEridani.QFT.Quarkonium
