import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.AnnulusDefs
import Hilbert16.TerminalModels.AnnulusRootZone
import Hilbert16.TerminalModels.AnnulusWeightBin
import Hilbert16.TerminalModels.AnnulusZoneChart
import Hilbert16.TerminalModels.AnnulusZoneRootPkg
/-! # Box data of the resonance zone and the slope at realized points

The box layout of the resonance zone: ordinary arguments `o`, generators
parallel to the resonant weight pinned as `c_j = b_j u_res^(s_j)`, the other
generators as pure-time profiles `Y_j = b_j u_res^(s_j) τ^(a_j - q s_j)`.
At a realized point near the resonance the state slice of the box field is
small and has slope at least `1/4`.
Source: 09-subdivision.tex:370–378,556–650.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Metric Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

section data

variable {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)

/-- Weighted clock exponent of a generator for the resonant weight. -/
def zExp (j : Fin N.profiles.count) : ℚ :=
  N.profiles.clockPower j - annulusResonantWeight N * N.profiles.statePower j

/-- The pinned generators. -/
def zC (p : Space a) : Space N.profiles.count := fun j =>
  if zExp N j = 0 then N.profiles.coefficient j p * zoneU N p ^ (N.profiles.statePower j : ℝ)
  else 0

/-- The profile coefficients. -/
def zCoef (j : Fin N.profiles.count) (p : Space a) : ℝ :=
  if zExp N j = 0 then 0 else N.profiles.coefficient j p * zoneU N p ^ (N.profiles.statePower j : ℝ)

/-- The profile clock powers. -/
def zCp (j : Fin N.profiles.count) : ℚ := if zExp N j = 0 then 1 else zExp N j

/-- The box profiles (pure time). -/
def zProfiles : ScalarProfiles a where
  count := N.profiles.count
  coefficient := zCoef N
  clockPower := zCp N
  statePower := fun _ => 0
  nonconstant := fun j => by
    left; unfold zCp; split_ifs with h
    · exact one_ne_zero
    · exact h

/-- The sign of the resonant weight. -/
def zSigma : ℝ := if 0 < annulusResonantWeight N then 1 else -1

/-- The box ordinary arguments. -/
def zOrd (p : Space a) : Space (N.factor.ordinaryCount + N.profiles.count) :=
  Fin.append (N.factor.ordinary p) (zC N p)

end data

theorem zProfiles_value {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (p : Space a) {τ : ℝ} (hτ : 0 < τ) (j : Fin N.profiles.count) :
    (zProfiles N).value p τ 1 j =
      if zExp N j = 0 then 0 else N.profiles.coefficient j p *
        zoneU N p ^ (N.profiles.statePower j : ℝ) * τ ^ (zExp N j : ℝ) := by
  simp only [zProfiles, ScalarProfiles.value, zCoef, zCp, Rat.cast_zero, Real.rpow_zero,
    mul_one]
  split_ifs <;> simp [Real.rpow_eq_pow]

/-- The pinned and profile parts rebuild the actual generators. -/
theorem zone_gen_eq {P : ScalarIdentityPiece A} {ε : ℝ} (N : AnnulusForm P ε)
    (hR : annulusResonantRate N ≠ 0) {x : Space (a + 2)} (hx : x ∈ P.region)
    (j : Fin N.profiles.count) :
    annulusGen N x j = (zC N (fun i => x (Fin.castAdd 2 i)) j +
      (zProfiles N).value (fun i => x (Fin.castAdd 2 i)) (P.coordinate x).1 1 j) *
      zoneV N x ^ (N.profiles.statePower j : ℝ) := by
  have hτ := P.positive_clock x hx
  have hz := N.positive_state x hx
  have hu := zoneU_pos N hR hx
  rw [zProfiles_value N _ hτ]
  have hg := weighted_gen_eq (N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i))) hτ hz hu
    (annulusResonantWeight N) (N.profiles.clockPower j) (N.profiles.statePower j)
  have hX : annulusGen N x j = N.profiles.coefficient j (fun i => x (Fin.castAdd 2 i)) *
      Real.rpow (P.coordinate x).1 (N.profiles.clockPower j : ℝ) *
      Real.rpow (P.coordinate x).2 (N.profiles.statePower j : ℝ) := rfl
  rw [hX, hg]
  have hv : zoneV N x = (P.coordinate x).2 * Real.rpow (P.coordinate x).1
      (annulusResonantWeight N : ℝ) / zoneU N (fun i => x (Fin.castAdd 2 i)) := rfl
  rw [hv]
  have hz' : ((N.profiles.clockPower j - annulusResonantWeight N * N.profiles.statePower j : ℚ) : ℝ)
      = (zExp N j : ℝ) := rfl
  rw [hz']
  by_cases hj : zExp N j = 0
  · simp only [zC, hj, ↓reduceIte, add_zero, Rat.cast_zero]
    simp [Real.rpow_eq_pow]
  · simp only [zC, hj, ↓reduceIte, zero_add]
    simp [Real.rpow_eq_pow]

/-- A positive number with a power of exponent at least one in absolute value
near one is near one. -/
theorem near_one_of_pow {v α : ℝ} (hv : 0 < v) (hα : 1 ≤ |α|) (h1 : 3 / 4 ≤ v ^ α)
    (h2 : v ^ α ≤ 17 / 12) : 12 / 17 ≤ v ∧ v ≤ 17 / 12 := by
  rcases le_or_gt 0 α with hα0 | hα0
  · rw [abs_of_nonneg hα0] at hα
    constructor
    · by_contra h; push Not at h
      have h3 : v ^ α ≤ v ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hv (by linarith) hα
      rw [Real.rpow_one] at h3; linarith
    · by_contra h; push Not at h
      have h3 : v ^ (1 : ℝ) ≤ v ^ α := Real.rpow_le_rpow_of_exponent_le (by linarith) hα
      rw [Real.rpow_one] at h3; linarith
  · rw [abs_of_neg hα0] at hα
    constructor
    · by_contra h; push Not at h
      have h3 : v ^ (-1 : ℝ) ≤ v ^ α := Real.rpow_le_rpow_of_exponent_ge hv (by linarith) (by linarith)
      rw [Real.rpow_neg_one] at h3
      have : 17 / 12 < v⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) hv]; linarith
      linarith
    · by_contra h; push Not at h
      have h3 : v ^ α ≤ v ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rw [Real.rpow_neg_one] at h3
      have : v⁻¹ < 12 / 17 := by
        rw [inv_lt_comm₀ hv (by norm_num)]; linarith
      linarith

end Hilbert16.TerminalModels
