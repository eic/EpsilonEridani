/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import EpsilonEridani.QFT.QCD.EnergyMomentumTensor.GluonPart
public import EpsilonEridani.QFT.QCD.EnergyMomentumTensor.QuarkPart
public import EpsilonEridani.Relativity.CliffordAlgebraExtensions
import EpsilonEridani.Mathematics.LinearAlgebra.Matrix.Symmetric

/-!
# The total symmetric energy-momentum tensor

The symmetric, gauge-invariant (Belinfante) energy-momentum tensor of QCD is the sum
`T_{μν} = T_q{}_{μν} + T_g{}_{μν}` of the quark part
`EpsilonEridani.QFT.QCD.EnergyMomentumTensor.quarkPart` and the gluon part
`EpsilonEridani.QFT.QCD.EnergyMomentumTensor.gluonPart`. This file collects the properties of
the sum that follow pointwise from those of the parts: symmetry, gauge invariance, tensor
transformation, and the classical value of the trace. It also proves that the sum is conserved
on the equations of motion, by adding the divergences of the two parts: each part exchanges
momentum with the other through the colour force density, and the exchange cancels.

The conventions are those of the two parts. The quark field `ψ`, its covariant derivatives
`Dψ`, the Dirac conjugation matrix `β` and the gamma matrices `γ` with a lower index are as in
`EpsilonEridani.QFT.QCD.EnergyMomentumTensor.QuarkPart`. The colour multiplet `F` of field
strengths is as in `EpsilonEridani.QFT.QCD.EnergyMomentumTensor.GluonPart`.

## Main definitions

* `total g β γ ψ Dψ F`: the total tensor `T = T_q + T_g`.

## Main statements

* `isSymm_total`: `T` is symmetric, as an identity and without equations of motion.
* `total_mulVec_gaugeRotate`: `T` is gauge invariant, concretely under a colour rotation of the
  quark field together with an orthogonal rotation of the gluon multiplet
  (`total_mulVec_gaugeRotate_of_mem_unitaryGroup`).
* `total_equivariant`: `T` transforms as a tensor under a transformation preserving `g`.
* `trace_total`: `T^μ{}_μ = Re (ψ‾ i γ^μ D_μ ψ) + (D / 4 - 1) F^a_{αβ} F^{a αβ}` in spacetime
  dimension `D`.
* `trace_total_of_diracEq`: in four dimensions and on solutions of the Dirac equation
  `i γ^μ D_μ ψ = M ψ`, the trace is the classical value `Re (ψ‾ M ψ)`, which is
  `Σ_q m_q ψ‾_q ψ_q` for a mass matrix diagonal in flavour: classically only the quark masses
  break tracelessness. `trace_total_γDown_of_diracEq` is this statement for the
  Dirac-representation gamma matrices acting on the spin index.
* `quarkForceDensity_sum_smul`: the force density of the curvature `Σ_a F^a T_a` on the quark field
  is the colour force density `F^a_{να} J^{a α}` on the quark colour current.
* `tensorDivergence_tensorPartialDeriv_quarkPart_eq_gluonForceDensity`: on the Dirac equation and
  Ricci identity, `∂^μ T_q{}_{μν}` is the colour force density `F^a_{να} J^{a α}` on the quark
  colour current.
* `tensorDivergence_tensorPartialDeriv_total_eq_zero`: `∂^μ T_{μν} = 0` on solutions of the
  Dirac and Yang–Mills equations, for covariant derivatives obeying the Bianchi and Ricci
  identities.

## References

* F. J. Belinfante, *Physica* **7** (1940) 449.
* X. Ji, *Phys. Rev. Lett.* **78** (1997) 610, arXiv:hep-ph/9603249.
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace QCD
namespace EnergyMomentumTensor

open Matrix Complex

variable {n m ι : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype ι]

/-- The total symmetric, gauge-invariant energy-momentum tensor `T_{μν} = T_q{}_{μν} + T_g{}_{μν}`
of a quark field `ψ` with covariant derivatives `Dψ` and a colour multiplet `F` of field
strengths, with lower indices. -/
def total (g : Matrix n n ℝ) (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (ψ : m → ℂ)
    (Dψ : n → m → ℂ) (F : ι → Matrix n n ℝ) : Matrix n n ℝ :=
  quarkPart β γ ψ Dψ + gluonPart g F

lemma total_def (g : Matrix n n ℝ) (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ) (ψ : m → ℂ)
    (Dψ : n → m → ℂ) (F : ι → Matrix n n ℝ) :
    total g β γ ψ Dψ F = quarkPart β γ ψ Dψ + gluonPart g F := (rfl)

variable {g : Matrix n n ℝ} {β : Matrix m m ℂ} {γ : n → Matrix m m ℂ}

/-- The total energy-momentum tensor is symmetric for a symmetric metric. This is an identity:
it uses no equation of motion. -/
@[simp]
theorem isSymm_total (hg : g.IsSymm) (ψ : m → ℂ) (Dψ : n → m → ℂ) (F : ι → Matrix n n ℝ) :
    (total g β γ ψ Dψ F).IsSymm :=
  (isSymm_quarkPart β γ ψ Dψ).add (isSymm_gluonPart hg F)

/-- The total energy-momentum tensor is gauge invariant: it is unchanged when the quark field
and its covariant derivatives are transformed by a `U` preserving the bilinears `ψ‾ γ_μ χ` and
the gluon multiplet is rotated by an orthogonal `R`. -/
theorem total_mulVec_gaugeRotate [DecidableEq ι] {U : Matrix m m ℂ}
    (hU : ∀ μ, Uᴴ * (β * γ μ) * U = β * γ μ) {R : Matrix ι ι ℝ} (hR : R ∈ orthogonalGroup ι ℝ)
    (ψ : m → ℂ) (Dψ : n → m → ℂ) (F : ι → Matrix n n ℝ) :
    total g β γ (U *ᵥ ψ) (fun ν => U *ᵥ Dψ ν) (gaugeRotate R F) = total g β γ ψ Dψ F := by
  rw [total_def, total_def, quarkPart_mulVec hU, gluonPart_gaugeRotate g hR]

/-- The total energy-momentum tensor is invariant under a colour rotation: a unitary `U`
commuting with each `β * γ μ` (for instance, commuting with `β` and with the gamma matrices),
acting on the quark field and its covariant derivatives, together with an orthogonal rotation of
the gluon multiplet. -/
theorem total_mulVec_gaugeRotate_of_mem_unitaryGroup [DecidableEq ι] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ unitaryGroup m ℂ) (h : ∀ μ, Commute U (β * γ μ))
    {R : Matrix ι ι ℝ} (hR : R ∈ orthogonalGroup ι ℝ) (ψ : m → ℂ) (Dψ : n → m → ℂ)
    (F : ι → Matrix n n ℝ) :
    total g β γ (U *ᵥ ψ) (fun ν => U *ᵥ Dψ ν) (gaugeRotate R F) = total g β γ ψ Dψ F :=
  total_mulVec_gaugeRotate (fun μ => (commute_unitary_iff_star_left_conjugate hU).mp (h μ)) hR
    ψ Dψ F

/-- The total energy-momentum tensor transforms as a tensor with two lower indices under a
transformation `Λ` preserving the metric, when the quark field transforms by an `S` under which
the bilinears `ψ‾ γ_μ χ` transform as a vector. -/
theorem total_equivariant {Λ : Matrix n n ℝ} (hΛ : Λᵀ * g * Λ = g) {S : Matrix m m ℂ}
    (hS : ∀ μ, Sᴴ * (β * γ μ) * S = ∑ α, (Λ α μ : ℂ) • (β * γ α)) (ψ : m → ℂ)
    (Dψ : n → m → ℂ) (F : ι → Matrix n n ℝ) :
    total g β γ (S *ᵥ ψ) (fun ν => ∑ α, (Λ α ν : ℂ) • S *ᵥ Dψ α) (fun a => Λᵀ * F a * Λ) =
      Λᵀ * total g β γ ψ Dψ F * Λ := by
  rw [total_def, total_def, quarkPart_equivariant hS, gluonPart_equivariant hΛ, Matrix.mul_add,
    Matrix.add_mul]

/-- The trace `T^μ{}_μ = Re (ψ‾ i γ^μ D_μ ψ) + (D / 4 - 1) F^a_{αβ} F^{a αβ}` of the total
energy-momentum tensor in spacetime dimension `D = card n`. -/
theorem trace_total (hg : g.IsSymm) (hγ : ∀ μ, (β * γ μ).IsHermitian) (ψ : m → ℂ)
    (Dψ : n → m → ℂ) (F : ι → Matrix n n ℝ) :
    trace (g⁻¹ * total g β γ ψ Dψ F) =
      (star ψ ⬝ᵥ β *ᵥ diracOpApply g γ Dψ).re + (Fintype.card n / 4 - 1) * gluonFieldSq g F := by
  rw [total_def, Matrix.mul_add, trace_add, trace_quarkPart hg hγ, trace_gluonPart]

/-- In four spacetime dimensions and on solutions of the Dirac equation `i γ^μ D_μ ψ = M ψ`, the
trace of the total energy-momentum tensor is the classical value `Re (ψ‾ M ψ)`, that is
`Σ_q m_q ψ‾_q ψ_q` for a mass matrix diagonal in flavour: the gluon part is traceless and the
quark part contributes only through the masses. -/
theorem trace_total_of_diracEq (hn : Fintype.card n = 4) (hg : g.IsSymm)
    (hγ : ∀ μ, (β * γ μ).IsHermitian) {M : Matrix m m ℂ} {ψ : m → ℂ} {Dψ : n → m → ℂ}
    (h : diracOpApply g γ Dψ = M *ᵥ ψ) (F : ι → Matrix n n ℝ) :
    trace (g⁻¹ * total g β γ ψ Dψ F) = (star ψ ⬝ᵥ (β * M) *ᵥ ψ).re := by
  rw [total_def, Matrix.mul_add, trace_add, trace_quarkPart_of_diracEq hg hγ h, trace_gluonPart,
    hn]
  norm_num

/-- `trace_total_of_diracEq` for the Dirac-representation gamma matrices `β = γ⁰` and
`γ_μ = spaceTime.γDown μ` acting on the spin index of a single quark, whose Hermiticity hypothesis
is `spaceTime.isHermitian_γ0_mul_γDown`. The spacetime index is the `Fin 4` of `spaceTime.γDown`;
the statement holds for every symmetric metric `g` on it, and `diracOpApply g` is `i γ^μ D_μ ψ`
for the Minkowski metric `minkowskiMatrix.submatrix finSumFinEquiv.symm finSumFinEquiv.symm`
that lowers `spaceTime.γDown`. -/
theorem trace_total_γDown_of_diracEq {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.IsSymm)
    {M : Matrix (Fin 4) (Fin 4) ℂ} {ψ : Fin 4 → ℂ} {Dψ : Fin 4 → Fin 4 → ℂ}
    (h : diracOpApply g spaceTime.γDown Dψ = M *ᵥ ψ) (F : ι → Matrix (Fin 4) (Fin 4) ℝ) :
    trace (g⁻¹ * total g spaceTime.γ0 spaceTime.γDown ψ Dψ F) =
      (spaceTime.diracBilinear ψ M ψ).re := by
  rw [spaceTime.diracBilinear_def]
  exact trace_total_of_diracEq (Fintype.card_fin 4) hg spaceTime.isHermitian_γ0_mul_γDown h F

/-! ### Conservation -/

/-- For the curvature `F_{ρν} = Σ_a F^a_{ρν} T_a` of a colour connection with generators `T_a`
and an antisymmetric colour multiplet `F^a`, the force density `Re (ψ‾ γ^ρ i F_{ρν} ψ)` on the
quark field is the colour force density `F^a_{να} J^{a α}` of the multiplet on the quark colour
current `quarkColorCurrent`. -/
theorem quarkForceDensity_sum_smul (g : Matrix n n ℝ) (β : Matrix m m ℂ) (γ : n → Matrix m m ℂ)
    (T : ι → Matrix m m ℂ) (ψ : m → ℂ) {F : ι → Matrix n n ℝ} (hF : ∀ a, (F a)ᵀ = -F a) :
    quarkForceDensity g β γ ψ (fun ρ ν => ∑ a, (F a ρ ν : ℂ) • T a) =
      gluonForceDensity g F (quarkColorCurrent β γ T ψ) := by
  funext ν
  simp only [quarkForceDensity_apply,
    re_star_dotProduct_mulVec_sum_smul_eq_neg_sum_mul_quarkColorCurrent, ← Finset.sum_neg_distrib,
    ← mul_neg]
  simp only [gluonForceDensity_def, Finset.sum_apply, Electromagnetism.forceDensity_def, mulVec,
    dotProduct, Finset.mul_sum]
  calc _ = ∑ ρ, ∑ a, ∑ μ, g⁻¹ ρ μ * (F a ρ ν * -quarkColorCurrent β γ T ψ a μ) :=
        Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ => by
          rw [apply_eq_neg_of_transpose_eq_neg (hF a) ρ ν]
          ring)

/-- The quark tensor's divergence on the Dirac equation and Ricci identity is the colour
force density `F^a_{να} J^{a α}` on the quark current. The curvature in the quark representation
is the multiplet `F` expanded in the anti-Hermitian colour generators `T`. -/
theorem tensorDivergence_tensorPartialDeriv_quarkPart_eq_gluonForceDensity
    [DecidableEq m] (hg : g.IsSymm)
    (hdet : IsUnit g.det) (hβ : β.IsHermitian) (hββ : β * β = 1)
    (hβγ : ∀ μ, (β * γ μ).IsHermitian)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1) {M : Matrix m m ℂ}
    (hM : (β * M).IsHermitian) (hMγ : ∀ μ, Commute M (γ μ)) {T : ι → Matrix m m ℂ}
    (hT : ∀ a, (T a)ᴴ = -T a) (hTβ : ∀ a, Commute (T a) β)
    (hTγ : ∀ a μ, Commute (T a) (γ μ))
    {ψ : (n → ℝ) → m → ℂ} {Dψ : (n → ℝ) → n → m → ℂ} {x : n → ℝ} {dψ : n → m → ℂ}
    {dDψ : n → n → m → ℂ}
    (hψ : ∀ ρ i, HasLineDerivAt ℝ (fun y => ψ y i) (dψ ρ i) x (Pi.single ρ 1))
    (hDψ : ∀ ρ ν i, HasLineDerivAt ℝ (fun y => Dψ y ν i) (dDψ ρ ν i) x (Pi.single ρ 1))
    {A : n → Matrix m m ℂ} (hA : ∀ ρ μ, (A ρ)ᴴ * (β * γ μ) = -(β * γ μ * A ρ))
    (hDψx : ∀ ρ, Dψ x ρ = dψ ρ + A ρ *ᵥ ψ x) {DDψ : n → n → m → ℂ}
    (hDD : ∀ ρ ν, DDψ ρ ν = dDψ ρ ν + A ρ *ᵥ Dψ x ν)
    (hdirac : diracOpApply g γ (Dψ x) = M *ᵥ ψ x)
    (hdirac' : ∀ ρ, diracOpApply g γ (DDψ ρ) = M *ᵥ Dψ x ρ)
    {F : ι → Matrix n n ℝ} (hF : ∀ a, (F a)ᵀ = -F a)
    (hcurv : ∀ ρ μ, DDψ ρ μ - DDψ μ ρ = (∑ a, (F a ρ μ : ℂ) • T a) *ᵥ ψ x) :
    tensorDivergence g (tensorPartialDeriv (fun y => quarkPart β γ (ψ y) (Dψ y)) x) =
      gluonForceDensity g F (quarkColorCurrent β γ T (ψ x)) := by
  -- the curvature in the quark representation inherits the properties of the generators
  have hX : ∀ ρ μ, ∑ a, (F a μ ρ : ℂ) • T a = -∑ a, (F a ρ μ : ℂ) • T a := fun ρ μ => by
    simp only [← Finset.sum_neg_distrib, ← neg_smul, ← ofReal_neg]
    exact Finset.sum_congr rfl fun a _ => by rw [apply_eq_neg_of_transpose_eq_neg (hF a) ρ μ]
  have hXH : ∀ ρ μ, (∑ a, (F a ρ μ : ℂ) • T a)ᴴ = -∑ a, (F a ρ μ : ℂ) • T a := fun ρ μ => by
    simp only [conjTranspose_sum, conjTranspose_smul, hT, Complex.star_def, conj_ofReal, smul_neg,
      Finset.sum_neg_distrib]
  have hXβ : ∀ ρ μ, Commute (∑ a, (F a ρ μ : ℂ) • T a) β := fun ρ μ =>
    Commute.sum_left _ _ _ fun a _ => (hTβ a).smul_left _
  have hXγ : ∀ ρ μ α, Commute (∑ a, (F a ρ μ : ℂ) • T a) (γ α) := fun ρ μ α =>
    Commute.sum_left _ _ _ fun a _ => (hTγ a α).smul_left _
  rw [tensorDivergence_tensorPartialDeriv_quarkPart hg hdet hβ hββ hβγ hcliff hM hMγ
    hX hXH hXβ hXγ hψ hDψ hA hDψx hDD hdirac hdirac' hcurv,
    quarkForceDensity_sum_smul g β γ T (ψ x) hF]

/-- **Conservation of the energy-momentum tensor of QCD**, `∂^μ T_{μν} = 0`. Let `ψ` be a quark
field with a field `Dψ` of covariant derivatives and `F` a colour multiplet of antisymmetric field
strengths on spacetime `n → ℝ`, with partial derivatives at `x` as in
`tensorDivergence_tensorPartialDeriv_quarkPart` and `tensorDivergence_tensorPartialDeriv_gluonPart`.
Let the curvature acting on the quark field be `F_{ρμ} = Σ_a F^a_{ρμ} T_a` for anti-Hermitian
colour generators `T_a` commuting with `β` and the gamma matrices, through the Ricci identity
`[D_ρ, D_μ] ψ = F_{ρμ} ψ`, and let the covariant derivatives `DF` of the multiplet obey the
Bianchi identity. On solutions of the Dirac equation (and its covariant derivative) and of the
Yang–Mills equation `D^ρ F^a_{ρν} = J^a_ν` with the quark colour current `quarkColorCurrent`,
the total tensor `T = T_q + T_g` is conserved: the momentum the quark part gains from the field,
`∂^μ T_q{}_{μν} = F^a_{να} J^{a α}`, is the momentum the gluon part loses. -/
theorem tensorDivergence_tensorPartialDeriv_total_eq_zero [DecidableEq m] (hg : g.IsSymm)
    (hdet : IsUnit g.det) (hβ : β.IsHermitian) (hββ : β * β = 1)
    (hβγ : ∀ μ, (β * γ μ).IsHermitian)
    (hcliff : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = (2 * g μ ν : ℂ) • 1) {M : Matrix m m ℂ}
    (hM : (β * M).IsHermitian) (hMγ : ∀ μ, Commute M (γ μ)) {T : ι → Matrix m m ℂ}
    (hT : ∀ a, (T a)ᴴ = -T a) (hTβ : ∀ a, Commute (T a) β)
    (hTγ : ∀ a μ, Commute (T a) (γ μ))
    {ψ : (n → ℝ) → m → ℂ} {Dψ : (n → ℝ) → n → m → ℂ} {x : n → ℝ} {dψ : n → m → ℂ}
    {dDψ : n → n → m → ℂ}
    (hψ : ∀ ρ i, HasLineDerivAt ℝ (fun y => ψ y i) (dψ ρ i) x (Pi.single ρ 1))
    (hDψ : ∀ ρ ν i, HasLineDerivAt ℝ (fun y => Dψ y ν i) (dDψ ρ ν i) x (Pi.single ρ 1))
    {A : n → Matrix m m ℂ} (hA : ∀ ρ μ, (A ρ)ᴴ * (β * γ μ) = -(β * γ μ * A ρ))
    (hDψx : ∀ ρ, Dψ x ρ = dψ ρ + A ρ *ᵥ ψ x) {DDψ : n → n → m → ℂ}
    (hDD : ∀ ρ ν, DDψ ρ ν = dDψ ρ ν + A ρ *ᵥ Dψ x ν)
    (hdirac : diracOpApply g γ (Dψ x) = M *ᵥ ψ x)
    (hdirac' : ∀ ρ, diracOpApply g γ (DDψ ρ) = M *ᵥ Dψ x ρ)
    {F : (n → ℝ) → ι → Matrix n n ℝ} (hF : ∀ y a, (F y a)ᵀ = -F y a)
    {dF : n → ι → Matrix n n ℝ}
    (hdF : ∀ ρ a i j, HasLineDerivAt ℝ (fun y => F y a i j) (dF ρ a i j) x (Pi.single ρ 1))
    {ω : n → Matrix ι ι ℝ} (hω : ∀ ρ, (ω ρ)ᵀ = -ω ρ) {DF : n → ι → Matrix n n ℝ}
    (hD : ∀ ρ, DF ρ = dF ρ + gaugeRotate (ω ρ) (F x))
    (hbianchi : ∀ a ρ μ ν, DF ρ a μ ν + DF μ a ν ρ + DF ν a ρ μ = 0)
    (hcurv : ∀ ρ μ, DDψ ρ μ - DDψ μ ρ = (∑ a, (F x a ρ μ : ℂ) • T a) *ᵥ ψ x)
    (hYM : ∀ a, tensorDivergence g (fun ρ => DF ρ a) = quarkColorCurrent β γ T (ψ x) a) :
    tensorDivergence g (tensorPartialDeriv (fun y => total g β γ (ψ y) (Dψ y) (F y)) x) = 0 := by
  -- the partial derivatives of the total are those of the parts
  have hsum : tensorPartialDeriv (fun y => total g β γ (ψ y) (Dψ y) (F y)) x =
      tensorPartialDeriv (fun y => quarkPart β γ (ψ y) (Dψ y)) x +
        tensorPartialDeriv (fun y => gluonPart g (F y)) x := by
    funext ρ
    have hq := hasLineDerivAt_quarkPart_apply (β := β) (γ := γ) (hψ ρ) (hDψ ρ)
    have hgl := hasLineDerivAt_gluonPart_apply g (hdF ρ)
    rw [Pi.add_apply, tensorPartialDeriv_eq_of_hasLineDerivAt hq,
      tensorPartialDeriv_eq_of_hasLineDerivAt hgl]
    exact tensorPartialDeriv_eq_of_hasLineDerivAt fun μ ν => (hq μ ν).add (hgl μ ν)
  rw [hsum, map_add, tensorDivergence_tensorPartialDeriv_quarkPart_eq_gluonForceDensity hg hdet hβ
    hββ hβγ hcliff hM hMγ hT hTβ hTγ hψ hDψ hA hDψx hDD hdirac hdirac' (hF x) hcurv,
    tensorDivergence_tensorPartialDeriv_gluonPart hg hF hdF hω hD hbianchi hYM, add_neg_cancel]

end EnergyMomentumTensor
end QCD
end QFT
end EpsilonEridani
