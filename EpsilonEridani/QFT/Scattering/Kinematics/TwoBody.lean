/-
Copyright (c) 2026 Wouter Deconinck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wouter Deconinck
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Two-body kinematics and the bound-state pole

The triangle (Källén) function `λ(x, y, z) = x ^ 2 + y ^ 2 + z ^ 2 - 2 x y - 2 y z - 2 z x`
(`kallen`) governs the kinematics of two bodies of masses `m₁`, `m₂` in a state of invariant mass
`M`. It factorises as `λ(M ^ 2, m₁ ^ 2, m₂ ^ 2) = (M ^ 2 - (m₁ + m₂) ^ 2) (M ^ 2 - (m₁ - m₂) ^ 2)`
(`kallen_sq_sq`), so `λ(s, m₁ ^ 2, m₂ ^ 2)` is negative when `(m₁ - m₂) ^ 2 < s < (m₁ + m₂) ^ 2`
(`kallen_sq_sq_neg_of_lt`), in particular for `s = M ^ 2` with `M` strictly between the
pseudo-threshold `|m₁ - m₂|` and the threshold `m₁ + m₂` (`kallen_sq_sq_neg`).

In the rest frame of the state, two bodies on their mass shells with opposite three-momenta have
momentum magnitude `√λ / (2M)` above threshold (`twoBodyMomentum`) and
energies `E₁ = (M ^ 2 + m₁ ^ 2 - m₂ ^ 2) / (2 M)` (`twoBodyEnergy M m₁ m₂`) and
`E₂ = twoBodyEnergy M m₂ m₁`, which add up to `M`. Where `λ(M ^ 2, m₁ ^ 2, m₂ ^ 2) < 0` (for
non-negative masses and `M`, strictly between the pseudo-threshold and the threshold) the
three-momenta are imaginary, `± i κ`, with the *binding momentum*
`κ = √(-λ(M ^ 2, m₁ ^ 2, m₂ ^ 2)) / (2 M)` (`bindingMomentum`): `E₁ ^ 2 + κ ^ 2 = m₁ ^ 2`
(`twoBodyEnergy_sq_add_bindingMomentum_sq`). Explicitly
`κ ^ 2 = ((m₁ + m₂) ^ 2 - M ^ 2) (M ^ 2 - (m₁ - m₂) ^ 2) / (4 M ^ 2)`
(`bindingMomentum_sq_eq_mul_div`), and `κ ^ 2 = m B - B ^ 2 / 4` with `B = 2 m - M` for equal
masses `m` (`bindingMomentum_sq_of_eq`). Wherever `λ ≥ 0`, `bindingMomentum` is `0`
(`bindingMomentum_eq_zero_of_kallen_nonneg`).

Where moreover both energies are non-negative, which for `M > 0` is `|m₁ ^ 2 - m₂ ^ 2| ≤ M ^ 2`,
`√(m₁ ^ 2 - κ ^ 2) + √(m₂ ^ 2 - κ ^ 2) = M` (`sqrt_add_sqrt_bindingMomentum_eq`): this is the
bound-state pole, and `κ` is the only non-negative momentum at which it occurs
(`sqrt_add_sqrt_eq_iff_eq_bindingMomentum`). Both conditions hold for a bound state of
non-negative masses, `m₁, m₂ < M < m₁ + m₂`. The non-relativistic binding momentum `√(2 μ B)`,
with the reduced mass `μ = m₁ m₂ / (m₁ + m₂)` (`reducedMass`) and the binding energy
`B = m₁ + m₂ - M`, is an upper bound: `κ ^ 2 ≤ 2 μ B` (`bindingMomentum_sq_le`), already for
`|m₁ - m₂| < M < m₁ + m₂`.

The energy condition cannot be dropped: for `m₁ = 1`, `m₂ = 10`, `M = 19 / 2`, `λ < 0` but
`m₂ ^ 2 - m₁ ^ 2 > M ^ 2`, so `E₁ < 0`, `√(m₁ ^ 2 - κ ^ 2) = -E₁` and the two square roots add up
to `E₂ - E₁ ≠ M`.

## Main definitions

* `kallen`: the triangle function `λ(x, y, z)`.
* `reducedMass`: `μ = m₁ m₂ / (m₁ + m₂)`.
* `twoBodyEnergy M m₁ m₂`: `(M ^ 2 + m₁ ^ 2 - m₂ ^ 2) / (2 M)`.
* `twoBodyMomentum M m₁ m₂`: `√λ(M ^ 2, m₁ ^ 2, m₂ ^ 2) / (2 M)`, the common rest-frame
  momentum magnitude above threshold.
* `invariantFlux s m₁ m₂`: `2 √λ(s, m₁ ^ 2, m₂ ^ 2)`, the flux factor of a two-particle collision.
* `bindingMomentum M m₁ m₂`: `√(-λ(M ^ 2, m₁ ^ 2, m₂ ^ 2)) / (2 M)`, which is `0` wherever
  `λ ≥ 0`.

## References

* E. Byckling and K. Kajantie, *Particle Kinematics*, Wiley (1973), §II.3 (two-body kinematics
  and the Källén function).
* C. Møller, *General properties of the characteristic matrix in the theory of elementary
  particles I*, Kgl. Danske Vidensk. Selsk. Mat.-fys. Medd. **23**, no. 1 (1945) (the invariant
  flux).
* J. J. de Swart, C. P. F. Terheggen and V. G. J. Stoks, *The low-energy np scattering parameters
  and the deuteron*, arXiv:nucl-th/9509032 (1995), §3 (the relativistic relation between the
  binding energy and the binding momentum).
-/

public section

noncomputable section

namespace EpsilonEridani
namespace QFT
namespace Scattering
namespace Kinematics

/-! ### The triangle function -/

/-- The triangle (Källén) function `λ(x, y, z) = x ^ 2 + y ^ 2 + z ^ 2 - 2 x y - 2 y z - 2 z x`. -/
def kallen (x y z : ℝ) : ℝ := x ^ 2 + y ^ 2 + z ^ 2 - 2 * x * y - 2 * y * z - 2 * z * x

theorem kallen_def (x y z : ℝ) :
    kallen x y z = x ^ 2 + y ^ 2 + z ^ 2 - 2 * x * y - 2 * y * z - 2 * z * x := (rfl)

/-- The triangle function is symmetric in its last two arguments. -/
theorem kallen_right_comm (x y z : ℝ) : kallen x y z = kallen x z y := by
  simp only [kallen_def]
  ring

/-- The triangle function is symmetric in its first two arguments; with `kallen_right_comm`, it
is symmetric under every permutation of its arguments. -/
theorem kallen_comm (x y z : ℝ) : kallen x y z = kallen y x z := by
  simp only [kallen_def]
  ring

/-- The factorisation `λ(s, m₁ ^ 2, m₂ ^ 2) = (s - (m₁ + m₂) ^ 2) (s - (m₁ - m₂) ^ 2)` into the
threshold and pseudo-threshold factors. -/
theorem kallen_sq_sq (s m₁ m₂ : ℝ) :
    kallen s (m₁ ^ 2) (m₂ ^ 2) = (s - (m₁ + m₂) ^ 2) * (s - (m₁ - m₂) ^ 2) := by
  rw [kallen_def]
  ring

/-- Strictly between its roots `(m₁ - m₂) ^ 2` and `(m₁ + m₂) ^ 2`, the triangle function
`λ(s, m₁ ^ 2, m₂ ^ 2)` is negative. -/
theorem kallen_sq_sq_neg_of_lt {s m₁ m₂ : ℝ} (h₁ : (m₁ - m₂) ^ 2 < s) (h₂ : s < (m₁ + m₂) ^ 2) :
    kallen s (m₁ ^ 2) (m₂ ^ 2) < 0 := by
  rw [kallen_sq_sq]
  exact mul_neg_of_neg_of_pos (sub_neg.2 h₂) (sub_pos.2 h₁)

/-- Strictly between the pseudo-threshold `|m₁ - m₂|` and the threshold `m₁ + m₂`, the triangle
function `λ(M ^ 2, m₁ ^ 2, m₂ ^ 2)` is negative. -/
theorem kallen_sq_sq_neg {M m₁ m₂ : ℝ} (h₁ : |m₁ - m₂| < M) (h₂ : M < m₁ + m₂) :
    kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2) < 0 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans h₁.le
  refine kallen_sq_sq_neg_of_lt ?_ (pow_lt_pow_left₀ h₂ hM two_ne_zero)
  rw [← sq_abs (m₁ - m₂)]
  exact pow_lt_pow_left₀ h₁ (abs_nonneg _) two_ne_zero

/-- The Källén function at the squared masses is positive above the two-body threshold. -/
theorem kallen_sq_sq_pos {M m₁ m₂ : ℝ}
    (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (hM : m₁ + m₂ < M) :
    0 < kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2) := by
  have hs : (m₁ + m₂) ^ 2 < M ^ 2 :=
    (sq_lt_sq₀ (by positivity) (by linarith)).2 hM
  rw [kallen_sq_sq]
  exact mul_pos (sub_pos.mpr hs) (by nlinarith [mul_nonneg h₁ h₂])

/-! ### The reduced mass -/

/-- The reduced mass `μ = m₁ m₂ / (m₁ + m₂)` of two bodies, the inertial mass of their relative
motion. -/
def reducedMass (m₁ m₂ : ℝ) : ℝ := m₁ * m₂ / (m₁ + m₂)

theorem reducedMass_def (m₁ m₂ : ℝ) : reducedMass m₁ m₂ = m₁ * m₂ / (m₁ + m₂) := (rfl)

/-- The reduced mass is symmetric in the two masses. -/
theorem reducedMass_comm (m₁ m₂ : ℝ) : reducedMass m₂ m₁ = reducedMass m₁ m₂ := by
  rw [reducedMass_def, reducedMass_def, mul_comm, add_comm]

theorem reducedMass_pos {m₁ m₂ : ℝ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) : 0 < reducedMass m₁ m₂ := by
  rw [reducedMass_def]
  positivity

/-! ### The energies and momentum magnitude in the rest frame -/

/-- The energy `E₁ = (M ^ 2 + m₁ ^ 2 - m₂ ^ 2) / (2 M)` of the first of two bodies of masses `m₁`
and `m₂` on their mass shells with opposite three-momenta, in the rest frame of their state of
invariant mass `M`. The three-momenta are imaginary, `± i κ` with `κ = bindingMomentum M m₁ m₂`,
where `λ(M ^ 2, m₁ ^ 2, m₂ ^ 2) < 0` (for non-negative masses and `M`, strictly between the
pseudo-threshold `|m₁ - m₂|` and the threshold `m₁ + m₂`), and real where `λ ≥ 0`. The energy of
the second body is `twoBodyEnergy M m₂ m₁`. -/
def twoBodyEnergy (M m₁ m₂ : ℝ) : ℝ := (M ^ 2 + m₁ ^ 2 - m₂ ^ 2) / (2 * M)

theorem twoBodyEnergy_def (M m₁ m₂ : ℝ) :
    twoBodyEnergy M m₁ m₂ = (M ^ 2 + m₁ ^ 2 - m₂ ^ 2) / (2 * M) := (rfl)

/-- The two energies add up to the invariant mass. -/
@[simp]
theorem twoBodyEnergy_add_twoBodyEnergy {M : ℝ} (hM : M ≠ 0) (m₁ m₂ : ℝ) :
    twoBodyEnergy M m₁ m₂ + twoBodyEnergy M m₂ m₁ = M := by
  rw [twoBodyEnergy_def, twoBodyEnergy_def]
  field_simp
  ring

/-- The first body has positive energy when `m₂ ^ 2 - m₁ ^ 2 < M ^ 2`. -/
theorem twoBodyEnergy_pos {M m₁ m₂ : ℝ} (hM : 0 < M) (h : m₂ ^ 2 - m₁ ^ 2 < M ^ 2) :
    0 < twoBodyEnergy M m₁ m₂ := by
  rw [twoBodyEnergy_def]
  exact div_pos (by linarith) (by positivity)

/-- The first body has non-negative energy when `m₂ ^ 2 - m₁ ^ 2 ≤ M ^ 2`. -/
theorem twoBodyEnergy_nonneg {M m₁ m₂ : ℝ} (hM : 0 ≤ M) (h : m₂ ^ 2 - m₁ ^ 2 ≤ M ^ 2) :
    0 ≤ twoBodyEnergy M m₁ m₂ := by
  rw [twoBodyEnergy_def]
  exact div_nonneg (by linarith) (by positivity)

/-- The common spatial momentum magnitude for a two-body final state of total rest energy
`M` above threshold. -/
def twoBodyMomentum (M m₁ m₂ : ℝ) : ℝ :=
  √(kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2)) / (2 * M)

/-- The momentum magnitude in terms of the Källén function. -/
theorem twoBodyMomentum_def (M m₁ m₂ : ℝ) :
    twoBodyMomentum M m₁ m₂ = √(kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2)) / (2 * M) := (rfl)

/-- Exchanging the masses preserves the common spatial momentum magnitude. -/
theorem twoBodyMomentum_comm (M m₁ m₂ : ℝ) :
    twoBodyMomentum M m₁ m₂ = twoBodyMomentum M m₂ m₁ := by
  rw [twoBodyMomentum_def, twoBodyMomentum_def, kallen_right_comm]

/-- The common spatial momentum is nonnegative for nonnegative rest energy. -/
theorem twoBodyMomentum_nonneg {M : ℝ} (hM : 0 ≤ M) (m₁ m₂ : ℝ) :
    0 ≤ twoBodyMomentum M m₁ m₂ := by
  rw [twoBodyMomentum_def]
  positivity

/-- The momentum formula gives zero wherever the Källén function is nonpositive. -/
theorem twoBodyMomentum_eq_zero_of_kallen_nonpos {M m₁ m₂ : ℝ}
    (h : kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2) ≤ 0) : twoBodyMomentum M m₁ m₂ = 0 := by
  rw [twoBodyMomentum_def, Real.sqrt_eq_zero'.2 h, zero_div]

/-- The square of the common spatial momentum in terms of the Källén function. -/
theorem twoBodyMomentum_sq {M m₁ m₂ : ℝ}
    (h : 0 ≤ kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2)) :
    twoBodyMomentum M m₁ m₂ ^ 2 = kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2) / (4 * M ^ 2) := by
  rw [twoBodyMomentum_def, div_pow, Real.sq_sqrt h]
  ring

/-- For two massless bodies with rest energy `M`, the momentum formula gives `M / 2`. -/
@[simp]
theorem twoBodyMomentum_zero_zero (M : ℝ) : twoBodyMomentum M 0 0 = M / 2 := by
  have hk : kallen (M ^ 2) (0 ^ 2) (0 ^ 2) = (M ^ 2) ^ 2 := by simp [kallen_def]
  rw [twoBodyMomentum_def, hk, Real.sqrt_sq (sq_nonneg M)]
  by_cases hM : M = 0
  · simp [hM]
  · field_simp

/-- The spatial momentum magnitude is positive for positive rest energy and Källén function. -/
theorem twoBodyMomentum_pos {M m₁ m₂ : ℝ} (hM : 0 < M)
    (h : 0 < kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2)) : 0 < twoBodyMomentum M m₁ m₂ := by
  rw [twoBodyMomentum_def]
  exact div_pos (Real.sqrt_pos.2 h) (by positivity)

/-- For real momentum, the first on-shell energy is the kinematic energy of the first body
when that energy is nonnegative. -/
theorem sqrt_sq_add_twoBodyMomentum_sq {M m₁ m₂ : ℝ} (hM : 0 < M)
    (h : 0 ≤ kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2)) (h₂ : m₂ ^ 2 - m₁ ^ 2 ≤ M ^ 2) :
    √(m₁ ^ 2 + twoBodyMomentum M m₁ m₂ ^ 2) = twoBodyEnergy M m₁ m₂ := by
  have hE := twoBodyEnergy_nonneg hM.le h₂
  rw [← Real.sqrt_sq hE]
  congr 1
  rw [twoBodyMomentum_sq h, twoBodyEnergy_def, kallen_def]
  field_simp [hM.ne']
  ring

/-- For real momentum and nonnegative kinematic energies, the two on-shell energies at
the common momentum sum to the rest energy. -/
theorem sqrt_add_sqrt_twoBodyMomentum_eq {M m₁ m₂ : ℝ} (hM : 0 < M)
    (h : 0 ≤ kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2)) (hE : |m₁ ^ 2 - m₂ ^ 2| ≤ M ^ 2) :
    √(m₁ ^ 2 + twoBodyMomentum M m₁ m₂ ^ 2) +
      √(m₂ ^ 2 + twoBodyMomentum M m₁ m₂ ^ 2) = M := by
  obtain ⟨hE₁, hE₂⟩ := abs_sub_le_iff.1 hE
  rw [sqrt_sq_add_twoBodyMomentum_sq hM h hE₂, twoBodyMomentum_comm M m₁ m₂,
    sqrt_sq_add_twoBodyMomentum_sq hM (by rwa [kallen_right_comm]) hE₁,
    twoBodyEnergy_add_twoBodyEnergy hM.ne']

/-- At or above the two-body threshold, the difference of the squared masses is bounded
in absolute value by the squared rest energy. -/
theorem abs_sq_sub_sq_le_sq_of_add_le {M m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂)
    (hM : m₁ + m₂ ≤ M) : |m₁ ^ 2 - m₂ ^ 2| ≤ M ^ 2 := by
  have hs := (sq_le_sq₀ (add_nonneg h₁ h₂) ((add_nonneg h₁ h₂).trans hM)).2 hM
  rw [abs_sub_le_iff]
  constructor <;> nlinarith [sq_nonneg m₁, sq_nonneg m₂, mul_nonneg h₁ h₂]

/-- Above the two-body threshold, the on-shell energies at the common momentum sum to `M`. -/
theorem sqrt_add_sqrt_twoBodyMomentum_eq_of_lt {M m₁ m₂ : ℝ}
    (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (hM : m₁ + m₂ < M) :
    √(m₁ ^ 2 + twoBodyMomentum M m₁ m₂ ^ 2) +
      √(m₂ ^ 2 + twoBodyMomentum M m₁ m₂ ^ 2) = M :=
  sqrt_add_sqrt_twoBodyMomentum_eq ((add_nonneg h₁ h₂).trans_lt hM)
    (kallen_sq_sq_pos h₁ h₂ hM).le (abs_sq_sub_sq_le_sq_of_add_le h₁ h₂ hM.le)

/-- The sum of the two on-shell energies strictly increases with nonnegative radial momentum. -/
theorem strictMonoOn_sqrt_add_sqrt_sq (m₁ m₂ : ℝ) :
    StrictMonoOn (fun r : ℝ => √(m₁ ^ 2 + r ^ 2) + √(m₂ ^ 2 + r ^ 2)) (Set.Ici 0) := by
  intro r hr s _ hrs
  have hsq := (sq_lt_sq₀ hr (hr.trans hrs.le)).2 hrs
  exact add_lt_add (Real.sqrt_lt_sqrt (by positivity) (add_lt_add_right hsq _))
    (Real.sqrt_lt_sqrt (by positivity) (add_lt_add_right hsq _))

/-- At nonzero momentum the sum of the two on-shell energies exceeds the sum of the masses. -/
theorem add_lt_sqrt_add_sqrt {m₁ m₂ r : ℝ} (hr : r ≠ 0) :
    m₁ + m₂ < √(m₁ ^ 2 + r ^ 2) + √(m₂ ^ 2 + r ^ 2) := by
  have hr₂ := sq_pos_of_ne_zero hr
  exact add_lt_add (Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ hr₂))
    (Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ hr₂))

/-- For nonnegative masses, the sum of the on-shell energies ranges over all rest energies
strictly above threshold as the radial momentum ranges over the positive reals. -/
theorem image_sqrt_add_sqrt_sq_Ioi {m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) :
    (fun r => √(m₁ ^ 2 + r ^ 2) + √(m₂ ^ 2 + r ^ 2)) '' Set.Ioi 0 = Set.Ioi (m₁ + m₂) := by
  refine Set.Subset.antisymm
    (Set.image_subset_iff.mpr fun _ hr => add_lt_sqrt_add_sqrt (Set.mem_Ioi.mp hr).ne') ?_
  intro M hM
  have hM' := (add_nonneg h₁ h₂).trans_lt (Set.mem_Ioi.mp hM)
  exact ⟨twoBodyMomentum M m₁ m₂, twoBodyMomentum_pos hM' (kallen_sq_sq_pos h₁ h₂ hM),
    sqrt_add_sqrt_twoBodyMomentum_eq_of_lt h₁ h₂ hM⟩

/-- When the Källén function and both on-shell energies are nonnegative, the common momentum
is the unique nonnegative momentum whose two on-shell energies sum to the positive rest energy. -/
theorem sqrt_add_sqrt_eq_iff_eq_twoBodyMomentum {M m₁ m₂ k : ℝ} (hM : 0 < M)
    (h : 0 ≤ kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2)) (hE : |m₁ ^ 2 - m₂ ^ 2| ≤ M ^ 2) (hk : 0 ≤ k) :
    √(m₁ ^ 2 + k ^ 2) + √(m₂ ^ 2 + k ^ 2) = M ↔ k = twoBodyMomentum M m₁ m₂ := by
  simpa only [sqrt_add_sqrt_twoBodyMomentum_eq hM h hE] using
    (strictMonoOn_sqrt_add_sqrt_sq m₁ m₂).injOn.eq_iff hk (twoBodyMomentum_nonneg hM.le m₁ m₂)

/-- The common momentum recovers the positive radius from the sum of the on-shell energies. -/
theorem twoBodyMomentum_sqrt_add_sqrt {m₁ m₂ r : ℝ} (hr : 0 < r) :
    twoBodyMomentum (√(m₁ ^ 2 + r ^ 2) + √(m₂ ^ 2 + r ^ 2)) m₁ m₂ = r := by
  let M := √(m₁ ^ 2 + r ^ 2) + √(m₂ ^ 2 + r ^ 2)
  have hM : |m₁| + |m₂| < M := by
    simpa only [M, sq_abs] using add_lt_sqrt_add_sqrt (m₁ := |m₁|) (m₂ := |m₂|) hr.ne'
  have hM' := (add_nonneg (abs_nonneg m₁) (abs_nonneg m₂)).trans_lt hM
  apply (strictMonoOn_sqrt_add_sqrt_sq m₁ m₂).injOn (twoBodyMomentum_nonneg hM'.le _ _) hr.le
  simpa only [twoBodyMomentum_def, sq_abs] using
    sqrt_add_sqrt_twoBodyMomentum_eq_of_lt (abs_nonneg m₁) (abs_nonneg m₂) hM

/-! ### The invariant flux -/

/-- The Lorentz-invariant flux factor `F = 2 √λ(s, m₁ ^ 2, m₂ ^ 2)` of two colliding particles of
masses `m₁`, `m₂` at squared total energy `s`, by which a transition rate is divided to give a cross
section when one-particle states have the relativistic normalisation `2E (2π)³ δ³(p - p')`. In the
centre-of-mass frame it is `4 p √s`, with `p` the common momentum (`invariantFlux_sq`), and in terms
of the product `p₁ · p₂` of the two four-momenta it is `4 √((p₁ · p₂) ^ 2 - m₁ ^ 2 m₂ ^ 2)`
(`invariantFlux_sq_add_sq_add`). -/
def invariantFlux (s m₁ m₂ : ℝ) : ℝ := 2 * √(kallen s (m₁ ^ 2) (m₂ ^ 2))

theorem invariantFlux_def (s m₁ m₂ : ℝ) :
    invariantFlux s m₁ m₂ = 2 * √(kallen s (m₁ ^ 2) (m₂ ^ 2)) := (rfl)

/-- The flux factor is symmetric in the two masses. -/
theorem invariantFlux_comm (s m₁ m₂ : ℝ) : invariantFlux s m₁ m₂ = invariantFlux s m₂ m₁ := by
  rw [invariantFlux_def, invariantFlux_def, kallen_right_comm]

theorem invariantFlux_nonneg (s m₁ m₂ : ℝ) : 0 ≤ invariantFlux s m₁ m₂ := by
  rw [invariantFlux_def]
  positivity

/-- The flux factor is positive above threshold. -/
theorem invariantFlux_sq_pos {M m₁ m₂ : ℝ} (h₁ : 0 ≤ m₁) (h₂ : 0 ≤ m₂) (hM : m₁ + m₂ < M) :
    0 < invariantFlux (M ^ 2) m₁ m₂ := by
  rw [invariantFlux_def]
  exact mul_pos two_pos (Real.sqrt_pos.2 (kallen_sq_sq_pos h₁ h₂ hM))

/-- In the centre-of-mass frame the flux factor is `4 M p`, with `M` the total energy and `p` the
common momentum of the two particles. -/
theorem invariantFlux_sq {M : ℝ} (hM : M ≠ 0) (m₁ m₂ : ℝ) :
    invariantFlux (M ^ 2) m₁ m₂ = 4 * M * twoBodyMomentum M m₁ m₂ := by
  rw [invariantFlux_def, twoBodyMomentum_def]
  field_simp
  ring

/-- For two massless particles the flux factor is `2 s`. -/
@[simp]
theorem invariantFlux_zero_zero {s : ℝ} (hs : 0 ≤ s) : invariantFlux s 0 0 = 2 * s := by
  simp [invariantFlux_def, kallen_def, Real.sqrt_sq hs]

/-- **Møller's form of the flux factor.** With `x = p₁ · p₂` the product of the two four-momenta,
so that `s = m₁ ^ 2 + m₂ ^ 2 + 2 x`, the flux factor is `4 √(x ^ 2 - m₁ ^ 2 m₂ ^ 2)`. -/
theorem invariantFlux_sq_add_sq_add (m₁ m₂ x : ℝ) :
    invariantFlux (m₁ ^ 2 + m₂ ^ 2 + 2 * x) m₁ m₂ = 4 * √(x ^ 2 - m₁ ^ 2 * m₂ ^ 2) := by
  have h : kallen (m₁ ^ 2 + m₂ ^ 2 + 2 * x) (m₁ ^ 2) (m₂ ^ 2) =
      2 ^ 2 * (x ^ 2 - m₁ ^ 2 * m₂ ^ 2) := by
    rw [kallen_def]
    ring
  rw [invariantFlux_def, h, Real.sqrt_mul (by positivity), Real.sqrt_sq two_pos.le]
  ring

/-! ### The binding momentum -/

/-- The binding momentum `κ = √(-λ(M ^ 2, m₁ ^ 2, m₂ ^ 2)) / (2 M)`: where `λ < 0` (for
non-negative masses and `M`, strictly between the pseudo-threshold `|m₁ - m₂|` and the threshold
`m₁ + m₂`), the magnitude of the imaginary three-momenta `± i κ` of two bodies of masses `m₁`,
`m₂` on their mass shells in the rest frame of their state of invariant mass `M`. Wherever
`λ ≥ 0` it is `0` (`bindingMomentum_eq_zero_of_kallen_nonneg`). -/
def bindingMomentum (M m₁ m₂ : ℝ) : ℝ := √(-kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2)) / (2 * M)

theorem bindingMomentum_def (M m₁ m₂ : ℝ) :
    bindingMomentum M m₁ m₂ = √(-kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2)) / (2 * M) := (rfl)

/-- The binding momentum is symmetric in the two masses. -/
theorem bindingMomentum_comm (M m₁ m₂ : ℝ) : bindingMomentum M m₂ m₁ = bindingMomentum M m₁ m₂ := by
  rw [bindingMomentum_def, bindingMomentum_def, kallen_right_comm]

theorem bindingMomentum_nonneg {M : ℝ} (hM : 0 ≤ M) (m₁ m₂ : ℝ) :
    0 ≤ bindingMomentum M m₁ m₂ := by
  rw [bindingMomentum_def]
  positivity

/-- Wherever `λ(M ^ 2, m₁ ^ 2, m₂ ^ 2) ≥ 0`, the binding momentum is `0`. -/
theorem bindingMomentum_eq_zero_of_kallen_nonneg {M m₁ m₂ : ℝ}
    (h : 0 ≤ kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2)) : bindingMomentum M m₁ m₂ = 0 := by
  rw [bindingMomentum_def, Real.sqrt_eq_zero'.2 (neg_nonpos.2 h), zero_div]

/-- The square of the binding momentum, `κ ^ 2 = -λ(M ^ 2, m₁ ^ 2, m₂ ^ 2) / (4 M ^ 2)`. -/
theorem bindingMomentum_sq {M m₁ m₂ : ℝ} (h : kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2) ≤ 0) :
    bindingMomentum M m₁ m₂ ^ 2 = -kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2) / (4 * M ^ 2) := by
  rw [bindingMomentum_def, div_pow, Real.sq_sqrt (neg_nonneg.2 h)]
  ring

/-- The square of the binding momentum in factorised form,
`κ ^ 2 = ((m₁ + m₂) ^ 2 - M ^ 2) (M ^ 2 - (m₁ - m₂) ^ 2) / (4 M ^ 2)`. -/
theorem bindingMomentum_sq_eq_mul_div {M m₁ m₂ : ℝ} (h : kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2) ≤ 0) :
    bindingMomentum M m₁ m₂ ^ 2 =
      ((m₁ + m₂) ^ 2 - M ^ 2) * (M ^ 2 - (m₁ - m₂) ^ 2) / (4 * M ^ 2) := by
  rw [bindingMomentum_sq h, kallen_sq_sq]
  ring

/-- For equal masses, the binding momentum is `κ ^ 2 = m₁ B - B ^ 2 / 4` with the binding energy
`B = m₁ + m₂ - M`: the non-relativistic `2 μ B = m₁ B` with the relativistic correction
`- B ^ 2 / 4`. -/
theorem bindingMomentum_sq_of_eq {M m₁ m₂ : ℝ} (hM : M ≠ 0)
    (h : kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2) ≤ 0) (h₁₂ : m₁ = m₂) :
    bindingMomentum M m₁ m₂ ^ 2 = m₁ * (m₁ + m₂ - M) - (m₁ + m₂ - M) ^ 2 / 4 := by
  subst h₁₂
  rw [bindingMomentum_sq h, kallen_def]
  field_simp
  ring

theorem bindingMomentum_pos {M m₁ m₂ : ℝ} (hM : 0 < M) (h : kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2) < 0) :
    0 < bindingMomentum M m₁ m₂ := by
  rw [bindingMomentum_def]
  exact div_pos (Real.sqrt_pos.2 (neg_pos.2 h)) (by positivity)

/-- The first body is on its mass shell with three-momentum `i κ`: `E₁ ^ 2 + κ ^ 2 = m₁ ^ 2`. -/
theorem twoBodyEnergy_sq_add_bindingMomentum_sq {M m₁ m₂ : ℝ} (hM : M ≠ 0)
    (h : kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2) ≤ 0) :
    twoBodyEnergy M m₁ m₂ ^ 2 + bindingMomentum M m₁ m₂ ^ 2 = m₁ ^ 2 := by
  rw [bindingMomentum_sq h, twoBodyEnergy_def, kallen_def]
  field_simp
  ring

/-- The binding momentum is smaller than the mass `m₁ ≥ 0` of the first body when
`m₂ ^ 2 - m₁ ^ 2 < M ^ 2`. -/
theorem bindingMomentum_lt {M m₁ m₂ : ℝ} (hM : 0 < M) (h : kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2) ≤ 0)
    (h₁ : 0 ≤ m₁) (h₂ : m₂ ^ 2 - m₁ ^ 2 < M ^ 2) : bindingMomentum M m₁ m₂ < m₁ := by
  have := twoBodyEnergy_pos hM h₂
  refine (pow_lt_pow_iff_left₀ (bindingMomentum_nonneg hM.le m₁ m₂) h₁ two_ne_zero).1 ?_
  nlinarith [twoBodyEnergy_sq_add_bindingMomentum_sq hM.ne' h]

/-- The energy of the first body at the bound-state pole is `√(m₁ ^ 2 - κ ^ 2)`, when it is
non-negative, `m₂ ^ 2 - m₁ ^ 2 ≤ M ^ 2`. -/
theorem sqrt_sq_sub_bindingMomentum_sq {M m₁ m₂ : ℝ} (hM : 0 < M)
    (h : kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2) ≤ 0) (h₂ : m₂ ^ 2 - m₁ ^ 2 ≤ M ^ 2) :
    √(m₁ ^ 2 - bindingMomentum M m₁ m₂ ^ 2) = twoBodyEnergy M m₁ m₂ := by
  rw [← twoBodyEnergy_sq_add_bindingMomentum_sq hM.ne' h, add_sub_cancel_right,
    Real.sqrt_sq (twoBodyEnergy_nonneg hM.le h₂)]

/-- The bound-state pole: where `λ(M ^ 2, m₁ ^ 2, m₂ ^ 2) ≤ 0` and both energies are non-negative,
`|m₁ ^ 2 - m₂ ^ 2| ≤ M ^ 2`, two bodies on their mass shells with three-momenta `± i κ` have total
energy `M`, `√(m₁ ^ 2 - κ ^ 2) + √(m₂ ^ 2 - κ ^ 2) = M`. -/
theorem sqrt_add_sqrt_bindingMomentum_eq {M m₁ m₂ : ℝ} (hM : 0 < M)
    (h : kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2) ≤ 0) (hE : |m₁ ^ 2 - m₂ ^ 2| ≤ M ^ 2) :
    √(m₁ ^ 2 - bindingMomentum M m₁ m₂ ^ 2) + √(m₂ ^ 2 - bindingMomentum M m₁ m₂ ^ 2) = M := by
  obtain ⟨hE₁, hE₂⟩ := abs_sub_le_iff.1 hE
  rw [sqrt_sq_sub_bindingMomentum_sq hM h hE₂, ← bindingMomentum_comm,
    sqrt_sq_sub_bindingMomentum_sq hM (by rwa [kallen_right_comm]) hE₁,
    twoBodyEnergy_add_twoBodyEnergy hM.ne']

/-- Where `λ(M ^ 2, m₁ ^ 2, m₂ ^ 2) ≤ 0` and `|m₁ ^ 2 - m₂ ^ 2| ≤ M ^ 2`, the binding momentum is
the only momentum `k ≥ 0` for which two bodies on their mass shells with three-momenta `± i k`
have total energy `M`. -/
theorem sqrt_add_sqrt_eq_iff_eq_bindingMomentum {M m₁ m₂ k : ℝ} (hM : 0 < M)
    (h : kallen (M ^ 2) (m₁ ^ 2) (m₂ ^ 2) ≤ 0) (hE : |m₁ ^ 2 - m₂ ^ 2| ≤ M ^ 2) (hk : 0 ≤ k) :
    √(m₁ ^ 2 - k ^ 2) + √(m₂ ^ 2 - k ^ 2) = M ↔ k = bindingMomentum M m₁ m₂ := by
  refine ⟨fun hs => ?_, fun hκ => hκ ▸ sqrt_add_sqrt_bindingMomentum_eq hM h hE⟩
  obtain ⟨hE₁, hE₂⟩ := abs_sub_le_iff.1 hE
  -- If `k ^ 2 > a ^ 2`, the first root vanishes, so the second is `M` and
  -- `k ^ 2 = b ^ 2 - M ^ 2 ≤ a ^ 2`; so `k ^ 2 ≤ m₁ ^ 2`, and likewise `k ^ 2 ≤ m₂ ^ 2`.
  have hle {a b : ℝ} (hba : b ^ 2 - a ^ 2 ≤ M ^ 2)
      (hab : √(a ^ 2 - k ^ 2) + √(b ^ 2 - k ^ 2) = M) : k ^ 2 ≤ a ^ 2 := by
    by_contra hka
    have hka : a ^ 2 < k ^ 2 := not_le.1 hka
    rw [Real.sqrt_eq_zero'.2 (by linarith), zero_add] at hab
    have hb := Real.sq_sqrt (Real.sqrt_pos.1 (hab ▸ hM)).le
    rw [hab] at hb
    linarith
  -- `a = √(m₁ ^ 2 - k ^ 2)` and `b = √(m₂ ^ 2 - k ^ 2)` satisfy `a + b = M` and
  -- `a ^ 2 - b ^ 2 = m₁ ^ 2 - m₂ ^ 2`, so `a = E₁` and `k ^ 2 = m₁ ^ 2 - E₁ ^ 2 = κ ^ 2`.
  have ha := Real.sq_sqrt (sub_nonneg.2 (hle hE₂ hs))
  have hb := Real.sq_sqrt (sub_nonneg.2 (hle hE₁ ((add_comm _ _).trans hs)))
  set a := √(m₁ ^ 2 - k ^ 2)
  set b := √(m₂ ^ 2 - k ^ 2)
  have hab : a = twoBodyEnergy M m₁ m₂ := by
    rw [twoBodyEnergy_def, eq_div_iff (mul_pos two_pos hM).ne', ← hs]
    linear_combination ha - hb
  have hk2 : k ^ 2 = bindingMomentum M m₁ m₂ ^ 2 := by
    linear_combination ha - hab * (a + twoBodyEnergy M m₁ m₂) -
      twoBodyEnergy_sq_add_bindingMomentum_sq hM.ne' h
  exact (pow_left_inj₀ hk (bindingMomentum_nonneg hM.le _ _) two_ne_zero).1 hk2

/-- The relativistic binding momentum lies below its non-relativistic value `√(2 μ B)`, with the
binding energy `B = m₁ + m₂ - M`: `κ ^ 2 ≤ 2 μ B`, strictly between the pseudo-threshold and the
threshold. -/
theorem bindingMomentum_sq_le {M m₁ m₂ : ℝ} (h₁ : |m₁ - m₂| < M) (h₂ : M < m₁ + m₂) :
    bindingMomentum M m₁ m₂ ^ 2 ≤ 2 * reducedMass m₁ m₂ * (m₁ + m₂ - M) := by
  obtain ⟨h₁', h₁''⟩ := abs_sub_lt_iff.1 h₁
  have hM : 0 < M := (abs_nonneg _).trans_lt h₁
  have hm₁ : 0 < m₁ := by linarith
  have hm₂ : 0 < m₂ := by linarith
  have hS : 0 < m₁ + m₂ := by linarith
  -- With `S = m₁ + m₂` and `B = S - M`, the difference `2 μ B - κ ^ 2` is the manifestly
  -- non-negative
  -- `B ^ 2 ((S B - 2 (m₁ ^ 2 + m₂ ^ 2)) ^ 2 + 4 m₁ m₂ (m₁ - m₂) ^ 2) / (4 S ^ 2 M ^ 2)`.
  have e : 2 * reducedMass m₁ m₂ * (m₁ + m₂ - M) - bindingMomentum M m₁ m₂ ^ 2 =
      (m₁ + m₂ - M) ^ 2 * (((m₁ + m₂) * (m₁ + m₂ - M) - 2 * (m₁ ^ 2 + m₂ ^ 2)) ^ 2 +
        4 * m₁ * m₂ * (m₁ - m₂) ^ 2) / (4 * (m₁ + m₂) ^ 2 * M ^ 2) := by
    rw [bindingMomentum_sq (kallen_sq_sq_neg h₁ h₂).le, reducedMass_def, kallen_def]
    field_simp
    ring
  exact sub_nonneg.1 (e ▸ by positivity)

end Kinematics
end Scattering
end QFT
end EpsilonEridani
