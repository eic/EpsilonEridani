/-
Copyright (c) 2026 The EpsilonEridani contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The EpsilonEridani contributors
-/
module

public import EpsilonEridani.QFT.Quarkonium.NRQCD.Pair.Kernel
public import EpsilonEridani.QuantumMechanics.AngularMomentum.NormalizedBasisExtensions

/-!
# Pair-kernel angular momentum multiplets

The Cartesian generators act on the orbital word and the Pauli coefficient. A pair multiplet
embeds an integer-spin representation into this kernel space with a fixed momentum order and
charge sign. The bilinear transformation lemmas lift the actions on individual momentum words
to the magnetic components of a multiplet.
-/

public section

open PhyslibAlpha.Sl2
open PhyslibAlpha.Sl2.AngularMomentumRepresentation

namespace EpsilonEridani.QFT.Quarkonium

/-- The Cartesian generator on a pair kernel. Its orbital part replaces each momentum
component in turn by `i εᵢⱼₖ pₖ`. Its spin part commutes the Pauli coefficient with
the spin-half generator `σᵢ / 2`. -/
noncomputable def PairKernel.angularMomentum (i : Fin 3) : Module.End ℂ PairKernel :=
  let S := (2 : ℂ)⁻¹ • SpinChannel.triplet.bilinearMatrix i
  Finsupp.lsum ℂ fun w ↦
    (Finsupp.lsingle w).comp (LinearMap.mulLeft ℂ S - LinearMap.mulRight ℂ S) +
    ∑ a : Fin w.length, ∑ k : Fin 3,
      (Complex.I * (leviCivitaSymbol ![i, w.get a, k] : ℂ)) •
        Finsupp.lsingle (w.set a k)

/-- The angular momentum generator on a single momentum word and spin matrix. -/
@[simp]
theorem PairKernel.angularMomentum_single (i : Fin 3) (w : List (Fin 3))
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    PairKernel.angularMomentum i (Finsupp.single w M) =
      Finsupp.single w (((2 : ℂ)⁻¹ • SpinChannel.triplet.bilinearMatrix i) * M -
        M * ((2 : ℂ)⁻¹ • SpinChannel.triplet.bilinearMatrix i)) +
        ∑ a : Fin w.length, ∑ k : Fin 3,
          (Complex.I * (leviCivitaSymbol ![i, w.get a, k] : ℂ)) • Finsupp.single (w.set a k) M := by
  simp [PairKernel.angularMomentum, LinearMap.sub_apply]

/-- A pair-kernel multiplet of integer total angular momentum `J`. The embedding
intertwines all three physical spin-orbital generators with the standard spin-`J` action. -/
structure PairMultiplet (J : ℕ) where
  /-- The map from the spin-`J` representation to kernels. -/
  toLinearMap : StandardSl2Module ℂ (2 * J) →ₗ[ℂ] PairKernel
  /-- The map embeds the full multiplet. -/
  injective : Function.Injective toLinearMap
  /-- The map preserves each Cartesian angular momentum generator. -/
  intertwines : ∀ i : Fin 3, (PairKernel.angularMomentum i).comp toLinearMap =
    toLinearMap.comp ((standard (2 * J)).Jalong (Pi.single i 1))
  /-- The homogeneous relative momentum order of the multiplet. -/
  momentumOrder : ℕ
  /-- Every momentum word with nonzero coefficient has the declared order. -/
  length_eq_of_mem_support : ∀ a : Fin (2 * J + 1), ∀ w,
    w ∈ (toLinearMap (magneticBasis (2 * J) a)).support → w.length = momentumOrder
  /-- Whether the spin-orbital kernel is odd under charge conjugation. -/
  chargeOdd : Bool
  /-- Charge conjugation reverses the relative momentum and adjugates the Pauli coefficient. -/
  smul_adjugate_eq : ∀ (a : Fin (2 * J + 1)) (w : List (Fin 3)),
    let S := toLinearMap (magneticBasis (2 * J) a) w
    (-1 : ℂ) ^ w.length • S.adjugate = (if chargeOdd then (-1 : ℂ) else 1) • S

/-- The kernel in the normalized magnetic basis, with magnetic number `J - a`. -/
noncomputable def PairMultiplet.kernel {J : ℕ} (K : PairMultiplet J) (a : Fin (2 * J + 1)) :
    PairKernel :=
  K.toLinearMap (magneticBasis (2 * J) a)

/-- The kernel is the image of the corresponding normalized magnetic basis vector. -/
theorem PairMultiplet.kernel_apply {J : ℕ} (K : PairMultiplet J) (a : Fin (2 * J + 1)) :
    K.kernel a = K.toLinearMap (magneticBasis (2 * J) a) := (rfl)

/-- The charge sign of each momentum-word coefficient in the magnetic kernel. -/
theorem PairMultiplet.kernel_smul_adjugate_eq {J : ℕ} (K : PairMultiplet J)
    (a : Fin (2 * J + 1)) (w : List (Fin 3)) :
    (-1 : ℂ) ^ w.length • (K.kernel a w).adjugate =
      (if K.chargeOdd then (-1 : ℂ) else 1) • K.kernel a w :=
  K.smul_adjugate_eq a w

/-- Each supported momentum word in a magnetic kernel has the declared momentum order. -/
theorem PairMultiplet.length_eq_of_mem_support_kernel {J : ℕ} (K : PairMultiplet J)
    (a : Fin (2 * J + 1)) {w : List (Fin 3)} (hw : w ∈ (K.kernel a).support) :
    w.length = K.momentumOrder :=
  K.length_eq_of_mem_support a w hw

/-- The embedding determines the momentum order and charge sign of the multiplet. -/
@[ext]
theorem PairMultiplet.ext {J : ℕ} {K K' : PairMultiplet J}
    (h : K.toLinearMap = K'.toLinearMap) : K = K' := by
  let m : Fin (2 * J + 1) := 0
  have hk : K.kernel m ≠ 0 := by
    intro hm
    exact (magneticBasis (2 * J)).ne_zero m (K.injective (hm.trans (map_zero _).symm))
  have he : K.kernel m = K'.kernel m := by simp only [kernel_apply, h]
  obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr hk
  have hOrder : K.momentumOrder = K'.momentumOrder :=
    (K.length_eq_of_mem_support_kernel m hw).symm.trans
      (K'.length_eq_of_mem_support_kernel m (he ▸ hw))
  have hSign := (K.kernel_smul_adjugate_eq m w).symm.trans
    ((congrArg (fun S : PairKernel ↦ (-1 : ℂ) ^ w.length • (S w).adjugate) he).trans
      (K'.kernel_smul_adjugate_eq m w))
  rw [← he] at hSign
  have hScalar := smul_left_injective ℂ (Finsupp.mem_support_iff.mp hw) hSign
  have hCharge : K.chargeOdd = K'.chargeOdd := by
    cases h₁ : K.chargeOdd <;> cases h₂ : K'.chargeOdd <;> norm_num [h₁, h₂] at hScalar <;> rfl
  cases K
  cases K'
  cases h
  cases hOrder
  cases hCharge
  rfl

private theorem standard_zero_apply (r : Fin 3) :
    (standard 0).Jalong (Pi.single r 1) (magneticBasis 0 0) = 0 := by
  have hE : (ρE : Module.End ℂ (StandardSl2Module ℂ 0)) (magneticBasis 0 0) = 0 := by
    rw [magneticBasis_apply, map_smul]
    have h : (ρE : Module.End ℂ (StandardSl2Module ℂ 0)) (Pi.single 0 1) = 0 := ρE_v_zero
    rw [h, smul_zero]
  have hF : (ρF : Module.End ℂ (StandardSl2Module ℂ 0)) (magneticBasis 0 0) = 0 := by
    rw [magneticBasis_apply, map_smul]
    have h : (ρF : Module.End ℂ (StandardSl2Module ℂ 0)) (Pi.single 0 1) = 0 := ρF_v_last
    rw [h, smul_zero]
  have hH := rhoH_magneticBasis 0 0
  fin_cases r <;>
    simp [Jalong_single_zero, Jalong_single_one, Jalong_single_two, standard, stdJx, stdJy,
      stdJz, LinearMap.add_apply, LinearMap.sub_apply, hE, hF, hH]

private noncomputable def spinZeroMultiplet (K : PairKernel) (deg : ℕ) (odd : Bool)
    (hK : K ≠ 0) (hJ : ∀ i, PairKernel.angularMomentum i K = 0)
    (hdeg : ∀ w ∈ K.support, List.length w = deg)
    (hcharge : ∀ w, (-1 : ℂ) ^ List.length w • (K w).adjugate =
      (if odd then (-1 : ℂ) else 1) • K w) : PairMultiplet 0 where
  toLinearMap := (magneticBasis 0).constr ℂ (fun _ ↦ K)
  injective := by
    intro x y hxy
    apply (magneticBasis 0).repr.injective
    ext i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    subst i
    apply smul_left_injective ℂ hK
    simpa [Module.Basis.constr_apply_fintype] using hxy
  intertwines i := by
    apply (magneticBasis 0).ext
    intro m
    have hm : m = 0 := Fin.ext (by have := m.isLt; omega)
    subst m
    simp [standard_zero_apply, hJ]
  momentumOrder := deg
  length_eq_of_mem_support a w hw := hdeg w (by simpa only [Module.Basis.constr_basis] using hw)
  chargeOdd := odd
  smul_adjugate_eq a w := by simpa only [Module.Basis.constr_basis] using hcharge w

/-- The normalized spin-singlet S-wave multiplet. -/
noncomputable def singletSMultiplet : PairMultiplet 0 :=
  spinZeroMultiplet (monomialKernel .singlet [] 0) 0 false (by simp)
    (by intro i; simp [PairKernel.angularMomentum_single])
    (by
      intro w hw
      by_contra hn
      have hn' : w ≠ [] := fun h ↦ hn (by simp [h])
      exact (Finsupp.mem_support_iff.mp hw) (by simp [Finsupp.single_eq_of_ne hn']))
    (by
      intro w
      by_cases hw : w = []
      · subst w
        simp
      · simp [Finsupp.single_eq_of_ne hw])

/-- The one magnetic kernel of the spin-singlet S wave is the normalized monomial. -/
@[simp]
theorem singletSMultiplet_kernel (a : Fin 1) :
    singletSMultiplet.kernel a = monomialKernel .singlet [] a := by
  rw [PairMultiplet.kernel_apply, singletSMultiplet, spinZeroMultiplet, Module.Basis.constr_basis]
  congr 1
  exact Fin.ext (by have := a.isLt; omega)

/-- Its diagonal contraction is the spin-singlet S-wave production operator. -/
theorem kernelProduction_singletSMultiplet {N : ℕ} {A : Type*}
    [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (DL DR : Fin 3 → Module.End ℂ (PauliField N A)) (χdag ψ : PauliField N A)
    (color : ColorChannel) (Q : A) :
    kernelProduction DL DR χdag ψ color Q singletSMultiplet.kernel singletSMultiplet.kernel =
      fourFermionProduction DL DR χdag ψ color .singlet [] [] Q := by
  rw [show singletSMultiplet.kernel = monomialKernel .singlet [] from
    funext singletSMultiplet_kernel]
  exact kernelProduction_monomialKernel DL DR χdag ψ color Q .singlet [] []

open PauliMatrix in
private theorem angularMomentum_momentumSpinKernel (i j k : Fin 3) :
    PairKernel.angularMomentum i (momentumSpinKernel (j, k)) =
      (∑ l : Fin 3, (Complex.I * (leviCivitaSymbol ![i, k, l] : ℂ)) •
        momentumSpinKernel (j, l)) +
      ∑ l : Fin 3, (Complex.I * (leviCivitaSymbol ![i, j, l] : ℂ)) •
        momentumSpinKernel (l, k) := by
  simp only [momentumSpinKernel_apply, monomialKernel_apply, PairKernel.angularMomentum_single,
    SpinChannel.bilinearMatrix_triplet, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    pauliMatrix_commutator, smul_smul]
  have h : (2 : ℂ)⁻¹ * (2 * Complex.I) = Complex.I := by ring
  rw [h, Finset.smul_sum]
  congr 1
  · simpa only [smul_smul, Finsupp.lsingle_apply, Finsupp.smul_single] using
      (map_sum (Finsupp.lsingle (R := ℂ) [j]) (fun l : Fin 3 ↦
        Complex.I • (leviCivitaSymbol ![i, k, l] : ℂ) • pauliMatrix (Sum.inr l)) Finset.univ)
  · simp

private theorem angularMomentum_tripletP0Kernel (i : Fin 3) :
    PairKernel.angularMomentum i (tripletP0Kernel 0) = 0 := by
  rw [tripletP0Kernel_apply, map_smul]
  simp only [map_sum, angularMomentum_momentumSpinKernel, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j l : Fin 3 ↦
    (Complex.I * (leviCivitaSymbol ![i, j, l] : ℂ)) • momentumSpinKernel (l, j))]
  rw [← Finset.sum_add_distrib]
  refine Eq.trans (congrArg (_ • ·) (Finset.sum_eq_zero fun j _ ↦ ?_)) (smul_zero _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have h : leviCivitaSymbol ![i, l, j] = -leviCivitaSymbol ![i, j, l] := by
    have hs : (![i, l, j] : Fin 3 → Fin 3) = ![i, j, l] ∘ Equiv.swap 1 2 := by
      ext k
      fin_cases k <;> simp [Equiv.swap_apply_def]
    rw [hs, leviCivitaSymbol_comp_swap _ (by decide : (1 : Fin 3) ≠ 2)]
  rw [h, Int.cast_neg, mul_neg, neg_smul, add_neg_cancel]

private theorem tripletP0Kernel_apply_word (w : List (Fin 3)) :
    tripletP0Kernel 0 w = match w with
      | [j] => ((√3 : ℝ) : ℂ)⁻¹ • SpinChannel.triplet.bilinearMatrix j
      | _ => 0 := by
  simp only [tripletP0Kernel_apply, smul_apply, momentumSpinKernel_apply, monomialKernel_apply]
  obtain _ | ⟨j, _ | ⟨k, rest⟩⟩ := w
  · simp
  · simp only [sum_apply]
    congr 1
    calc
      _ = (Finsupp.single [j] (SpinChannel.triplet.bilinearMatrix j)) [j] := by
        apply Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
        intro i _ hij
        have hji : [j] ≠ [i] := fun he ↦ hij (List.cons.inj he).1.symm
        exact Finsupp.single_eq_of_ne hji
      _ = _ := Finsupp.single_eq_same
  · simp

/-- The normalized spin-triplet P-wave scalar multiplet. -/
noncomputable def tripletP0Multiplet : PairMultiplet 0 :=
  spinZeroMultiplet (tripletP0Kernel 0) 1 false
    (by
      intro he
      have h := congrArg (fun K : PairKernel ↦ K [0] 0 1) he
      simp [tripletP0Kernel_apply_word, SpinChannel.bilinearMatrix_triplet,
        PauliMatrix.pauliMatrix] at h)
    angularMomentum_tripletP0Kernel
    (by
      intro w hw
      obtain _ | ⟨j, _ | ⟨k, rest⟩⟩ := w
      · exact False.elim ((Finsupp.mem_support_iff.mp hw) (tripletP0Kernel_apply_word []))
      · rfl
      · exact False.elim
          ((Finsupp.mem_support_iff.mp hw) (tripletP0Kernel_apply_word (j :: k :: rest))))
    (by
      intro w
      rw [tripletP0Kernel_apply_word]
      obtain _ | ⟨j, _ | ⟨k, rest⟩⟩ := w
      · simp
      · rw [Matrix.adjugate_smul]
        fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
          simp [SpinChannel.bilinearMatrix_triplet, PauliMatrix.pauliMatrix,
            Matrix.adjugate_fin_two]
      · simp)

/-- The scalar P-wave multiplet uses the normalized `³P₀` kernel. -/
@[simp]
theorem tripletP0Multiplet_kernel (a : Fin 1) :
    tripletP0Multiplet.kernel a = tripletP0Kernel a := by
  rw [PairMultiplet.kernel_apply, tripletP0Multiplet, spinZeroMultiplet, Module.Basis.constr_basis]
  rw [show a = 0 from Fin.ext (by have := a.isLt; omega)]

/-- The diagonal magnetic contraction is the normalized `³P₀` operator. -/
theorem kernelProduction_tripletP0Multiplet {N : ℕ} {A : Type*}
    [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (DL DR : Fin 3 → Module.End ℂ (PauliField N A)) (χdag ψ : PauliField N A)
    (color : ColorChannel) (Q : A) :
    kernelProduction DL DR χdag ψ color Q tripletP0Multiplet.kernel tripletP0Multiplet.kernel =
      kernelProduction DL DR χdag ψ color Q tripletP0Kernel tripletP0Kernel := by
  rw [show tripletP0Multiplet.kernel = tripletP0Kernel from funext tripletP0Multiplet_kernel]

open scoped Matrix in
/-- Converts normalized spin-one magnetic components to Cartesian coordinates. -/
noncomputable def spinOneBasisChange : Matrix (Fin 3) (Fin 3) ℂ :=
  let r := (Real.sqrt 2 : ℂ) / 2
  !![-r, 0, r; -Complex.I * r, 0, -Complex.I * r; 0, 1, 0]

open scoped Matrix in
/-- The normalized spin-one basis change is unitary. -/
theorem spinOneBasisChange_mem_unitary :
    spinOneBasisChange ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose]
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [spinOneBasisChange, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
      Matrix.one_apply, star_div, star_mul, Complex.I_sq] <;>
    ring_nf <;> norm_num [hs, Complex.I_sq, map_ofNat]

private noncomputable def cartesianSpinOne (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun n j ↦ Complex.I * (leviCivitaSymbol ![i, j, n] : ℂ)

private theorem standard_magnetic_matrix (d : ℕ) (i : Fin 3) :
    LinearMap.toMatrix (magneticBasis d) (magneticBasis d)
      ((standard d).Jalong (Pi.single i 1)) =
      ![(1 / 2 : ℂ) • (TauCeti.SU2.loweringMatrix d + TauCeti.SU2.raisingMatrix d),
        (-Complex.I / 2) • (TauCeti.SU2.loweringMatrix d - TauCeti.SU2.raisingMatrix d),
        (1 / 2 : ℂ) • Matrix.diagonal (fun j : Fin (d + 1) ↦ (d : ℂ) - 2 * (j : ℕ))] i := by
  fin_cases i
  · change LinearMap.toMatrix _ _ ((standard d).Jalong (Pi.single 0 1)) = _
    rw [Jalong_single_zero, show (standard d).Jx = stdJx d from rfl, stdJx,
      map_smul, map_add, toMatrix_rhoE, toMatrix_rhoF]
    rfl
  · change LinearMap.toMatrix _ _ ((standard d).Jalong (Pi.single 1 1)) = _
    rw [Jalong_single_one, show (standard d).Jy = stdJy d from rfl, stdJy,
      map_smul, map_sub, toMatrix_rhoE, toMatrix_rhoF]
    rfl
  · change LinearMap.toMatrix _ _ ((standard d).Jalong (Pi.single 2 1)) = _
    rw [Jalong_single_two, standard_Jz, map_smul, toMatrix_rhoH]
    rfl

private theorem leviCivitaSymbol_fin_three (g : Fin 3 → Fin 3) :
    leviCivitaSymbol g = Matrix.det (Matrix.of fun i j : Fin 3 ↦
      if g i = j then (1 : ℤ) else 0) := by
  simp only [leviCivitaSymbol_eq_det, KroneckerDelta.kroneckerDelta, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  rfl

private theorem cartesianSpinOne_mul_basisChange (i : Fin 3) :
    cartesianSpinOne i * spinOneBasisChange = spinOneBasisChange *
      LinearMap.toMatrix (magneticBasis 2) (magneticBasis 2)
        ((standard 2).Jalong (Pi.single i 1)) := by
  rw [standard_magnetic_matrix]
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [cartesianSpinOne, spinOneBasisChange, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.diagonal_apply, leviCivitaSymbol_fin_three, Matrix.det_fin_three, Matrix.of_apply,
      TauCeti.SU2.loweringMatrix_apply, TauCeti.SU2.raisingMatrix_apply] <;>
    ring_nf <;> norm_num [hs, Complex.I_sq, map_ofNat] <;> ring

open scoped Matrix in
private noncomputable def kernelFamilyMap {ι : Type*} [Fintype ι] (K : ι → PairKernel) :
    (ι → ℂ) →ₗ[ℂ] PairKernel :=
  (Pi.basisFun ℂ ι).constr ℂ K

private theorem kernelFamilyMap_apply {ι : Type*} [Fintype ι]
    (K : ι → PairKernel) (v : ι → ℂ) :
    kernelFamilyMap K v = ∑ n, v n • K n := by
  simp [kernelFamilyMap, Module.Basis.constr_apply_fintype]

open scoped Matrix in
private noncomputable def magneticEmbedding {ι : Type*} [Fintype ι] {J : ℕ}
    (W : Matrix ι (Fin (2 * J + 1)) ℂ) (K : ι → PairKernel) :
    StandardSl2Module ℂ (2 * J) →ₗ[ℂ] PairKernel :=
  (kernelFamilyMap K).comp (W.mulVecLin.comp (magneticBasis (2 * J)).equivFun.toLinearMap)

open scoped Matrix in
private theorem magneticEmbedding_basis {ι : Type*} [Fintype ι] {J : ℕ}
    (W : Matrix ι (Fin (2 * J + 1)) ℂ) (K : ι → PairKernel) (m : Fin (2 * J + 1)) :
    magneticEmbedding W K (magneticBasis (2 * J) m) = ∑ n, W n m • K n := by
  simp only [magneticEmbedding, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Module.Basis.equivFun_apply, Module.Basis.repr_self, Matrix.mulVecLin_apply,
    Finsupp.coe_single, Matrix.mulVec_single_one, kernelFamilyMap_apply, Matrix.col_apply]

open scoped Matrix in
private noncomputable def multipletOfIsometry {ι : Type*} [Fintype ι] {J : ℕ}
    (W : Matrix ι (Fin (2 * J + 1)) ℂ) (hW : Wᴴ * W = 1)
    (G : Fin 3 → Matrix ι ι ℂ)
    (hG : ∀ i, G i * W = W * LinearMap.toMatrix (magneticBasis (2 * J)) (magneticBasis (2 * J))
      ((standard (2 * J)).Jalong (Pi.single i 1)))
    (K : ι → PairKernel) (deg : ℕ) (odd : Bool) (hK : LinearIndependent ℂ K)
    (hJ : ∀ i j, PairKernel.angularMomentum i (K j) =
      ∑ n, G i n j • K n)
    (hdeg : ∀ n w, w.length ≠ deg → K n w = 0)
    (htrace : ∀ n w, K n w 0 0 + K n w 1 1 = 0)
    (hSign : (-1 : ℂ) ^ deg * (-1) = if odd then -1 else 1) : PairMultiplet J where
  toLinearMap := magneticEmbedding W K
  injective := by
    have hF : Function.Injective (kernelFamilyMap K) := by
      apply LinearMap.ker_eq_bot.mp
      rw [LinearMap.ker_eq_bot']
      intro v hv
      apply funext
      exact Fintype.linearIndependent_iff.mp hK v (by rwa [← kernelFamilyMap_apply])
    have hWi : Function.Injective W.mulVec := by
      intro v w h
      have h' := congrArg (fun z ↦ Wᴴ *ᵥ z) h
      simpa only [Matrix.mulVec_mulVec, hW,
        Matrix.one_mulVec] using h'
    exact hF.comp (hWi.comp (magneticBasis (2 * J)).equivFun.injective)
  intertwines i := by
    have hi (v : ι → ℂ) : PairKernel.angularMomentum i (kernelFamilyMap K v) =
        kernelFamilyMap K (G i *ᵥ v) := by
      simp only [kernelFamilyMap_apply, map_sum, map_smul, hJ, Finset.smul_sum, smul_smul,
        Matrix.mulVec_apply_eq_sum, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_comm (v j)]
    apply LinearMap.ext
    intro u
    simp only [LinearMap.comp_apply, magneticEmbedding, LinearEquiv.coe_toLinearMap,
      Matrix.mulVecLin_apply, hi, Module.Basis.equivFun_apply]
    rw [Matrix.mulVec_mulVec, hG, ← Matrix.mulVec_mulVec,
      LinearMap.toMatrix_mulVec_repr]
  momentumOrder := deg
  length_eq_of_mem_support m w hw := by
    by_contra hn
    apply Finsupp.mem_support_iff.mp hw
    rw [magneticEmbedding_basis, sum_apply]
    simp [hdeg _ _ hn]
  chargeOdd := odd
  smul_adjugate_eq m w := by
    rw [magneticEmbedding_basis, sum_apply]
    by_cases hw : w.length = deg
    · let S : Matrix (Fin 2) (Fin 2) ℂ := ∑ n, W n m • K n w
      have hs : S 0 0 + S 1 1 = 0 := by
        simp only [S, Matrix.sum_apply, Matrix.smul_apply, ← Finset.sum_add_distrib, ← smul_add,
          htrace, smul_zero, Finset.sum_const_zero]
      have hAdj : S.adjugate = -S := by
        rw [Matrix.adjugate_fin_two]
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.neg_apply]
        · exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hs)
        · exact eq_neg_of_add_eq_zero_left hs
      change (-1 : ℂ) ^ w.length • S.adjugate = (if odd then (-1 : ℂ) else 1) • S
      rw [hAdj, ← neg_one_smul ℂ S, smul_smul, hw, hSign]
    · simp [hdeg _ _ hw]

open scoped Matrix in
private theorem multipletOfIsometry_kernel {ι : Type*} [Fintype ι] {J : ℕ}
    (W : Matrix ι (Fin (2 * J + 1)) ℂ) (hW : Wᴴ * W = 1)
    (G : Fin 3 → Matrix ι ι ℂ)
    (hG : ∀ i, G i * W = W * LinearMap.toMatrix (magneticBasis (2 * J)) (magneticBasis (2 * J))
      ((standard (2 * J)).Jalong (Pi.single i 1)))
    (K : ι → PairKernel) (deg : ℕ) (odd : Bool) (hK : LinearIndependent ℂ K)
    (hJ : ∀ i j, PairKernel.angularMomentum i (K j) = ∑ n, G i n j • K n)
    (hdeg : ∀ n w, w.length ≠ deg → K n w = 0)
    (htrace : ∀ n w, K n w 0 0 + K n w 1 1 = 0)
    (hSign : (-1 : ℂ) ^ deg * (-1) = if odd then -1 else 1) (m : Fin (2 * J + 1)) :
    (multipletOfIsometry W hW G hG K deg odd hK hJ hdeg htrace hSign).kernel m =
      ∑ n, W n m • K n := by
  rw [PairMultiplet.kernel_apply, multipletOfIsometry]
  exact magneticEmbedding_basis W K m

open PauliMatrix in
private theorem angularMomentum_tripletS (i j : Fin 3) :
    PairKernel.angularMomentum i (monomialKernel .triplet [] j) =
      ∑ n, cartesianSpinOne i n j • monomialKernel .triplet [] n := by
  simp only [monomialKernel_apply, PairKernel.angularMomentum_single,
    SpinChannel.bilinearMatrix_triplet,
    mul_smul_comm, smul_mul_assoc, ← smul_sub, pauliMatrix_commutator, smul_smul,
    List.length_nil, Finset.univ_eq_empty, Finset.sum_empty, add_zero, cartesianSpinOne,
    Matrix.of_apply]
  have h : (2 : ℂ)⁻¹ * (2 * Complex.I) = Complex.I := by ring
  rw [h, Finset.smul_sum]
  simpa only [smul_smul, Finsupp.lsingle_apply, Finsupp.smul_single] using
    (map_sum (Finsupp.lsingle (R := ℂ) []) (fun n : Fin 3 ↦
      Complex.I • (leviCivitaSymbol ![i, j, n] : ℂ) • pauliMatrix (Sum.inr n)) Finset.univ)

open PauliMatrix in
private theorem tripletS_independent : LinearIndependent ℂ (monomialKernel .triplet []) := by
  rw [Fintype.linearIndependent_iff]
  intro g h
  have equation (a b : Fin 2) := congrArg (fun K : PairKernel ↦ K [] a b) h
  have h0 := equation 0 0
  have h1 := equation 0 1
  have h2 := equation 1 0
  norm_num [Fin.sum_univ_three, pauliMatrix] at h0 h1 h2
  have hg0 : g 0 = 0 := by linear_combination (h1 + h2) / 2
  have hg1 : g 1 = 0 := by
    rw [hg0, zero_add] at h2
    exact (mul_eq_zero.mp h2).resolve_right Complex.I_ne_zero
  intro i
  fin_cases i <;> assumption

/-- The normalized spin-triplet S-wave multiplet. -/
noncomputable def tripletSMultiplet : PairMultiplet 1 :=
  multipletOfIsometry spinOneBasisChange
    (Matrix.mem_unitaryGroup_iff'.mp spinOneBasisChange_mem_unitary)
    cartesianSpinOne cartesianSpinOne_mul_basisChange (monomialKernel .triplet []) 0 true
    tripletS_independent angularMomentum_tripletS
    (by intro n w hw; simp [Finsupp.single_eq_of_ne (show w ≠ [] from fun h ↦ hw (h ▸ rfl))])
    (by
      intro n w
      by_cases hw : w = []
      · subst w
        fin_cases n <;> simp [SpinChannel.bilinearMatrix_triplet, PauliMatrix.pauliMatrix]
      · simp [Finsupp.single_eq_of_ne hw])
    (by norm_num)

open scoped Matrix in
/-- The triplet S-wave magnetic kernels are obtained from the Cartesian Pauli kernels
by the normalized spin-one change of basis. -/
theorem tripletSMultiplet_kernel (a : Fin 3) :
    tripletSMultiplet.kernel a = ∑ n, spinOneBasisChange n a • monomialKernel .triplet [] n := by
  rw [tripletSMultiplet, multipletOfIsometry_kernel]

/-- The diagonal magnetic contraction is the normalized spin-triplet S-wave operator. -/
theorem kernelProduction_tripletSMultiplet {N : ℕ} {A : Type*}
    [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (DL DR : Fin 3 → Module.End ℂ (PauliField N A)) (χdag ψ : PauliField N A)
    (color : ColorChannel) (Q : A) :
    kernelProduction DL DR χdag ψ color Q tripletSMultiplet.kernel tripletSMultiplet.kernel =
      fourFermionProduction DL DR χdag ψ color .triplet [] [] Q := by
  rw [← kernelProduction_monomialKernel]
  simpa only [StarAlgHom.coe_id, id_eq] using
    map_kernelProduction_eq_of_mul_conjTranspose_eq_one DL DR χdag ψ
      (StarAlgHom.id ℂ A) (StarAlgHom.id ℂ A)
      color Q tripletSMultiplet.kernel tripletSMultiplet.kernel
      (monomialKernel .triplet []) (monomialKernel .triplet [])
      spinOneBasisChange (Matrix.mem_unitaryGroup_iff.mp spinOneBasisChange_mem_unitary)
      (by
        intro a m
        simp only [StarAlgHom.coe_id, id_eq, tripletSMultiplet_kernel, map_sum, map_smul])
      (by
        intro a m
        simp only [StarAlgHom.coe_id, id_eq, tripletSMultiplet_kernel, map_sum, map_smul]) rfl

private theorem angularMomentum_tripletP1 (i j : Fin 3) :
    PairKernel.angularMomentum i (tripletP1Kernel j) =
      ∑ n, cartesianSpinOne i n j • tripletP1Kernel n := by
  simp only [tripletP1Kernel_apply, map_smul, map_sub, angularMomentum_momentumSpinKernel,
    cartesianSpinOne, Matrix.of_apply, Finset.smul_sum, smul_add, smul_sub, smul_smul]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_three, leviCivitaSymbol_fin_three, Matrix.det_fin_three, Matrix.of_apply,
      ← smul_smul] <;> module

open PauliMatrix in
private theorem tripletP1_independent : LinearIndependent ℂ tripletP1Kernel := by
  rw [Fintype.linearIndependent_iff]
  intro g h
  have equation (w : List (Fin 3)) (a b : Fin 2) := congrArg (fun K : PairKernel ↦ K w a b) h
  have h0 := equation [1] 0 0
  have h1 := equation [0] 0 0
  have h2 := equation [0] 0 1
  simp [Fin.sum_univ_three, tripletP1Kernel_apply, momentumSpinKernel_apply,
    pauliMatrix] at h0 h1 h2
  intro i
  fin_cases i <;> assumption

/-- The normalized spin-triplet P-wave vector multiplet. -/
noncomputable def tripletP1Multiplet : PairMultiplet 1 :=
  multipletOfIsometry spinOneBasisChange
    (Matrix.mem_unitaryGroup_iff'.mp spinOneBasisChange_mem_unitary)
    cartesianSpinOne cartesianSpinOne_mul_basisChange tripletP1Kernel 1 false
    tripletP1_independent angularMomentum_tripletP1
    (by
      intro n w hw
      have h (j : Fin 3) : w ≠ [j] := fun he ↦ hw (he ▸ rfl)
      simp [tripletP1Kernel_apply, momentumSpinKernel_apply, Finsupp.single_eq_of_ne (h _)])
    (by
      intro n w
      fin_cases n <;>
        simp [tripletP1Kernel_apply, momentumSpinKernel_apply, Finsupp.single_apply,
          SpinChannel.bilinearMatrix_triplet, PauliMatrix.pauliMatrix] <;>
        split_ifs <;>
          norm_num [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, Matrix.zero_apply])
    (by norm_num)

/-- The normalized magnetic `³P₁` components are the unitary change of Cartesian components. -/
theorem tripletP1Multiplet_kernel (a : Fin 3) :
    tripletP1Multiplet.kernel a = ∑ n, spinOneBasisChange n a • tripletP1Kernel n := by
  rw [tripletP1Multiplet, multipletOfIsometry_kernel]

/-- The diagonal magnetic contraction is the normalized Cartesian `³P₁` operator. -/
theorem kernelProduction_tripletP1Multiplet {N : ℕ} {A : Type*}
    [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (DL DR : Fin 3 → Module.End ℂ (PauliField N A)) (χdag ψ : PauliField N A)
    (color : ColorChannel) (Q : A) :
    kernelProduction DL DR χdag ψ color Q tripletP1Multiplet.kernel tripletP1Multiplet.kernel =
      kernelProduction DL DR χdag ψ color Q tripletP1Kernel tripletP1Kernel := by
  simpa only [StarAlgHom.coe_id, id_eq] using
    map_kernelProduction_eq_of_mul_conjTranspose_eq_one DL DR χdag ψ
      (StarAlgHom.id ℂ A) (StarAlgHom.id ℂ A)
      color Q tripletP1Multiplet.kernel tripletP1Multiplet.kernel tripletP1Kernel tripletP1Kernel
      spinOneBasisChange (Matrix.mem_unitaryGroup_iff.mp spinOneBasisChange_mem_unitary)
      (by
        intro a m
        simp only [StarAlgHom.coe_id, id_eq, tripletP1Multiplet_kernel, map_sum, map_smul])
      (by
        intro a m
        simp only [StarAlgHom.coe_id, id_eq, tripletP1Multiplet_kernel, map_sum, map_smul]) rfl

open scoped Matrix in
private noncomputable def spinTwoBasisChange : Matrix (Fin 3 × Fin 3) (Fin 5) ℂ :=
  let I := Complex.I
  let r := (Real.sqrt 6 : ℂ) / 6
  let T : Fin 5 → Matrix (Fin 3) (Fin 3) ℂ :=
    ![(1 / 2 : ℂ) • !![1, I, 0; I, -1, 0; 0, 0, 0],
      (1 / 2 : ℂ) • !![0, 0, -1; 0, 0, -I; -1, -I, 0],
      r • !![-1, 0, 0; 0, -1, 0; 0, 0, 2],
      (1 / 2 : ℂ) • !![0, 0, 1; 0, 0, -I; 1, -I, 0],
      (1 / 2 : ℂ) • !![1, -I, 0; -I, -1, 0; 0, 0, 0]]
  Matrix.of fun ij m ↦ T m ij.1 ij.2

private theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem sqrt_six_sq : (Real.sqrt 6 : ℂ) ^ 2 = 6 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)

open scoped Matrix in
private theorem spinTwoBasisChange_isometry : spinTwoBasisChangeᴴ * spinTwoBasisChange = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [spinTwoBasisChange, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type,
      Fin.sum_univ_three, Matrix.one_apply, star_div, star_mul, Complex.I_sq] <;>
    ring_nf <;> norm_num [sqrt_six_sq, Complex.I_sq, map_ofNat]

private noncomputable def cartesianMomentumSpin (i : Fin 3) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun a b ↦ (if a.1 = b.1 then cartesianSpinOne i a.2 b.2 else 0) +
    if a.2 = b.2 then cartesianSpinOne i a.1 b.1 else 0

private theorem angularMomentum_momentumSpin (i : Fin 3) (j : Fin 3 × Fin 3) :
    PairKernel.angularMomentum i (momentumSpinKernel j) =
      ∑ n, cartesianMomentumSpin i n j • momentumSpinKernel n := by
  rcases j with ⟨j, k⟩
  rw [angularMomentum_momentumSpinKernel]
  simp only [cartesianMomentumSpin, Matrix.of_apply, cartesianSpinOne, add_smul,
    Finset.sum_add_distrib, Fintype.sum_prod_type, ite_smul, zero_smul]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ ↦ by simp [Finset.sum_ite_eq']
  · exact Finset.sum_congr rfl fun n _ ↦ by simp

open scoped Matrix in
private theorem cartesianMomentumSpin_mul_apply {κ : Type*} (i a b : Fin 3)
    (W : Matrix (Fin 3 × Fin 3) κ ℂ) (m : κ) :
    (cartesianMomentumSpin i * W) (a, b) m =
      (∑ j : Fin 3, cartesianSpinOne i b j * W (a, j) m) +
        ∑ j : Fin 3, cartesianSpinOne i a j * W (j, b) m := by
  simp only [Matrix.mul_apply, cartesianMomentumSpin, Matrix.of_apply, Fintype.sum_prod_type,
    add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  congr 1
  · simp [Finset.sum_ite_eq]
  · simp

private theorem cartesianMomentumSpin_mul_basisChange_0 (a : Fin 3 × Fin 3) (m : Fin 5) :
    (cartesianMomentumSpin 0 * spinTwoBasisChange) a m =
      (spinTwoBasisChange * LinearMap.toMatrix (magneticBasis 4) (magneticBasis 4)
        ((standard 4).Jalong (Pi.single 0 1))) a m := by
  rcases a with ⟨a, b⟩
  rw [cartesianMomentumSpin_mul_apply, standard_magnetic_matrix]
  fin_cases a <;> fin_cases b <;> fin_cases m <;>
    norm_num [cartesianSpinOne, spinTwoBasisChange, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.sum_univ_succ, Matrix.diagonal_apply, leviCivitaSymbol_fin_three, Matrix.det_fin_three,
      Matrix.of_apply, TauCeti.SU2.loweringMatrix_apply, TauCeti.SU2.raisingMatrix_apply, sqrt_four,
      Complex.ofReal_mul] <;>
    ring_nf <;> norm_num [sqrt_six_sq, Complex.I_sq, map_ofNat]

private theorem cartesianMomentumSpin_mul_basisChange_1 (a : Fin 3 × Fin 3) (m : Fin 5) :
    (cartesianMomentumSpin 1 * spinTwoBasisChange) a m =
      (spinTwoBasisChange * LinearMap.toMatrix (magneticBasis 4) (magneticBasis 4)
        ((standard 4).Jalong (Pi.single 1 1))) a m := by
  rcases a with ⟨a, b⟩
  rw [cartesianMomentumSpin_mul_apply, standard_magnetic_matrix]
  fin_cases a <;> fin_cases b <;> fin_cases m <;>
    norm_num [cartesianSpinOne, spinTwoBasisChange, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.sum_univ_succ, Matrix.diagonal_apply, leviCivitaSymbol_fin_three, Matrix.det_fin_three,
      Matrix.of_apply, TauCeti.SU2.loweringMatrix_apply, TauCeti.SU2.raisingMatrix_apply, sqrt_four,
      Complex.ofReal_mul] <;>
    ring_nf <;> norm_num [sqrt_six_sq, Complex.I_sq, map_ofNat] <;> ring

private theorem cartesianMomentumSpin_mul_basisChange_2 (a : Fin 3 × Fin 3) (m : Fin 5) :
    (cartesianMomentumSpin 2 * spinTwoBasisChange) a m =
      (spinTwoBasisChange * LinearMap.toMatrix (magneticBasis 4) (magneticBasis 4)
        ((standard 4).Jalong (Pi.single 2 1))) a m := by
  rcases a with ⟨a, b⟩
  rw [cartesianMomentumSpin_mul_apply, standard_magnetic_matrix]
  fin_cases a <;> fin_cases b <;> fin_cases m <;>
    norm_num [cartesianSpinOne, spinTwoBasisChange, Matrix.mul_apply, Fin.sum_univ_three,
      Fin.sum_univ_succ, Matrix.diagonal_apply, leviCivitaSymbol_fin_three, Matrix.det_fin_three,
      Matrix.of_apply, TauCeti.SU2.loweringMatrix_apply, TauCeti.SU2.raisingMatrix_apply, sqrt_four,
      Complex.ofReal_mul] <;>
    ring_nf <;> norm_num [sqrt_six_sq, Complex.I_sq, map_ofNat]

private theorem cartesianMomentumSpin_mul_basisChange (i : Fin 3) :
    cartesianMomentumSpin i * spinTwoBasisChange = spinTwoBasisChange *
      LinearMap.toMatrix (magneticBasis 4) (magneticBasis 4)
        ((standard 4).Jalong (Pi.single i 1)) := by
  ext a m
  fin_cases i
  · exact cartesianMomentumSpin_mul_basisChange_0 a m
  · exact cartesianMomentumSpin_mul_basisChange_1 a m
  · exact cartesianMomentumSpin_mul_basisChange_2 a m

private theorem momentumSpinKernel_independent : LinearIndependent ℂ momentumSpinKernel := by
  rw [Fintype.linearIndependent_iff]
  intro g h ij
  let ev : PairKernel →ₗ[ℂ] PairKernel :=
    (Finsupp.lsingle (R := ℂ) []).comp (FunLike.evalLinearMap ℂ PairKernel [ij.1])
  have he := congrArg ev h
  have hEval (a b : Fin 3) : ev (momentumSpinKernel (a, b)) =
      if a = ij.1 then monomialKernel .triplet [] b else 0 := by
    by_cases hab : a = ij.1
    · subst a
      simp [ev, momentumSpinKernel_apply]
    · simp [ev, momentumSpinKernel_apply, Ne.symm hab, hab]
  have hs : ∑ j : Fin 3, g (ij.1, j) • monomialKernel .triplet [] j = 0 := by
    simp only [map_sum, map_smul, map_zero, Fintype.sum_prod_type, hEval, smul_ite, smul_zero] at he
    rw [Finset.sum_comm] at he
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using he
  exact Fintype.linearIndependent_iff.mp tripletS_independent _ hs ij.2

/-- The normalized spin-triplet P-wave tensor multiplet. -/
noncomputable def tripletP2Multiplet : PairMultiplet 2 :=
  multipletOfIsometry spinTwoBasisChange spinTwoBasisChange_isometry
    cartesianMomentumSpin cartesianMomentumSpin_mul_basisChange
    momentumSpinKernel 1 false momentumSpinKernel_independent angularMomentum_momentumSpin
    (by
      rintro ⟨i, j⟩ w hw
      have h : w ≠ [i] := fun he ↦ hw (he ▸ rfl)
      simp [momentumSpinKernel_apply, Finsupp.single_eq_of_ne h])
    (by
      rintro ⟨i, j⟩ w
      by_cases hw : w = [i]
      · subst w
        fin_cases j <;> simp [momentumSpinKernel_apply, PauliMatrix.pauliMatrix]
      · simp [momentumSpinKernel_apply, Finsupp.single_eq_of_ne hw])
    (by norm_num)

open scoped Matrix in
private theorem tripletP2Multiplet_kernel (a : Fin 5) :
    tripletP2Multiplet.kernel a = ∑ n, spinTwoBasisChange n a • momentumSpinKernel n := by
  rw [tripletP2Multiplet, multipletOfIsometry_kernel]

open scoped Matrix in
private theorem spinTwo_projector_apply (a b : Fin 3 × Fin 3) :
    (spinTwoBasisChange * spinTwoBasisChangeᴴ) a b =
      ((if a = b then (1 / 2 : ℂ) else 0) + if a = b.swap then (1 / 2 : ℂ) else 0) -
        if a.1 = a.2 ∧ b.1 = b.2 then (1 / 3 : ℂ) else 0 := by
  rcases a with ⟨i, j⟩
  rcases b with ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [spinTwoBasisChange, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
      star_div, star_mul, Complex.I_sq] <;>
    ring_nf <;> norm_num [sqrt_six_sq, Complex.I_sq, map_ofNat]

open scoped Matrix in
private theorem tripletP2Kernel_eq_sum (b : Fin 3 × Fin 3) :
    tripletP2Kernel b = ∑ m, spinTwoBasisChangeᴴ m b • tripletP2Multiplet.kernel m := by
  simp only [tripletP2Multiplet_kernel, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h (a : Fin 3 × Fin 3) : (∑ m, spinTwoBasisChangeᴴ m b * spinTwoBasisChange a m) =
      (spinTwoBasisChange * spinTwoBasisChangeᴴ) a b := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  simp_rw [h, spinTwo_projector_apply, sub_smul, add_smul, ite_smul, zero_smul]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [tripletP2Kernel_apply, smul_add, show (b.2, b.1) = b.swap by cases b; rfl]
  simp only [one_div]
  congr 1
  by_cases hb : b.1 = b.2
  · simp only [hb, and_true, ite_true]
    rw [Fintype.sum_prod_type, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  · simp [hb]

/-- The diagonal magnetic contraction is the normalized Cartesian `³P₂` operator. -/
theorem kernelProduction_tripletP2Multiplet {N : ℕ} {A : Type*}
    [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (DL DR : Fin 3 → Module.End ℂ (PauliField N A)) (χdag ψ : PauliField N A)
    (color : ColorChannel) (Q : A) :
    kernelProduction DL DR χdag ψ color Q tripletP2Multiplet.kernel tripletP2Multiplet.kernel =
      kernelProduction DL DR χdag ψ color Q tripletP2Kernel tripletP2Kernel := by
  symm
  simpa only [StarAlgHom.coe_id, id_eq] using
    map_kernelProduction_eq_of_mul_conjTranspose_eq_one DL DR χdag ψ
      (StarAlgHom.id ℂ A) (StarAlgHom.id ℂ A) color Q tripletP2Kernel tripletP2Kernel
      tripletP2Multiplet.kernel tripletP2Multiplet.kernel spinTwoBasisChange.conjTranspose
      (by rw [Matrix.conjTranspose_conjTranspose, spinTwoBasisChange_isometry])
      (by
        intro a m
        rw [tripletP2Kernel_eq_sum]
        simp only [StarAlgHom.coe_id, id_eq, map_sum, map_smul])
      (by
        intro a m
        rw [tripletP2Kernel_eq_sum]
        simp only [StarAlgHom.coe_id, id_eq, map_sum, map_smul]) rfl

section ChargeConjugation

variable {N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
  (DL DR : Fin 3 → Module.End ℂ (PauliField N A)) (χdag ψ : PauliField N A)
  (θ : A →⋆ₐ[ℂ] A)

/-- If charge conjugation reverses the relative momenta and adjugates the spin matrix of
each monomial singlet bilinear, a multiplet bilinear transforms by its charge sign. -/
theorem PairMultiplet.map_kernelBilinear_one {J : ℕ} (K : PairMultiplet J)
    (hθ : ∀ w S, θ (pairAnnihilationBilinear DL DR χdag ψ w 1 S) =
      pairAnnihilationBilinear DL DR χdag ψ w 1 ((-1 : ℂ) ^ w.length • S.adjugate))
    (m : Fin (2 * J + 1)) :
    θ (kernelBilinear DL DR χdag ψ 1 (K.kernel m)) =
      (if K.chargeOdd then (-1 : ℂ) else 1) • kernelBilinear DL DR χdag ψ 1 (K.kernel m) := by
  simp only [kernelBilinear_apply, Finsupp.sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hθ, K.kernel_smul_adjugate_eq, map_smul]

end ChargeConjugation

section Parity

variable {N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
  (DL DR : Fin 3 → Module.End ℂ (PauliField N A)) (χdag ψ : PauliField N A)
  (θ : A →⋆ₐ[ℂ] A) (c : ColorChannel)
  (hθ : ∀ (a : c.BilinearIndex N) w S,
    θ (pairAnnihilationBilinear DL DR χdag ψ w (c.bilinearMatrix N a) S) =
      (-1 : ℂ) ^ (w.length + 1) •
        pairAnnihilationBilinear DL DR χdag ψ w (c.bilinearMatrix N a) S)

include hθ in
/-- A homogeneous multiplet bilinear transforms by its intrinsic parity sign when parity
acts with that sign on each momentum word. -/
theorem PairMultiplet.map_kernelBilinear_of_parity {J : ℕ} (K : PairMultiplet J)
    (a : c.BilinearIndex N) (m : Fin (2 * J + 1)) :
    θ (kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (K.kernel m)) =
      (-1 : ℂ) ^ (K.momentumOrder + 1) •
        kernelBilinear DL DR χdag ψ (c.bilinearMatrix N a) (K.kernel m) := by
  simp only [kernelBilinear_apply, Finsupp.sum, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun w hw ↦ by rw [hθ, K.length_eq_of_mem_support_kernel m hw]

end Parity

end EpsilonEridani.QFT.Quarkonium
