import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.ArgsAdmit
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogField
import Hilbert16.TerminalAnnuli.LogSpec
/-!
# Logarithmic mixed specs from annulus data in the bounded-slope regime

At a center slope `A₀ᶜ` with sign `κ`, the profile rate is
`ρⱼ = aⱼ + βⱼ A₀ᶜ` with `aⱼ = σₛ·αⱼ`. Profiles with `ρⱼ < 0` go left,
the rest go right. The mixed slope center is `|A₀ᶜ|`, so that
`κ · |A₀ᶜ| = A₀ᶜ` and the mixed rates at the center are exactly `∓ρⱼ`.
If every `|ρⱼ| ≥ m`, the spec with fast lower bound `m` is valid.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Finset

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- The profile rate at a center slope. -/
def l2Rate (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε) (A0c : ℝ)
    (j : Fin N.profiles.count) : ℝ :=
  ((C.sign * N.profiles.clockPower j : ℚ) : ℝ) + ((N.profiles.statePower j : ℚ) : ℝ) * A0c

/-- Profiles decaying to the right (negative rate) at the center. -/
def l2LeftSet (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε) (A0c : ℝ) :
    Finset (Fin N.profiles.count) :=
  Finset.univ.filter (fun j => l2Rate C N A0c j < 0)

theorem l2LeftSet_mem (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε) (A0c : ℝ)
    (j : Fin N.profiles.count) : j ∈ l2LeftSet C N A0c ↔ l2Rate C N A0c j < 0 := by
  simp [l2LeftSet]

/-- Mixed left rate at the center equals the negated profile rate. -/
theorem l2_mixed_left_eq (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (kap : ℚ) (A0c : ℝ) (hkap : (kap : ℝ) * |A0c| = A0c)
    (i : Fin (leftCount (l2LeftSet C N A0c))) :
    MixedRateList.rate
      (logLeftRates (partitionEquiv (l2LeftSet C N A0c))
        (fun j => C.sign * N.profiles.clockPower j) N.profiles.statePower kap) |A0c| i =
      -(l2Rate C N A0c (partitionEquiv (l2LeftSet C N A0c) (Sum.inl i))) := by
  rw [logLeftRates_rate]
  simp only [l2Rate]
  push_cast
  rw [hkap]

/-- Mixed right rate at the center equals the profile rate. -/
theorem l2_mixed_right_eq (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (kap : ℚ) (A0c : ℝ) (hkap : (kap : ℝ) * |A0c| = A0c)
    (i : Fin (rightCount (l2LeftSet C N A0c))) :
    MixedRateList.rate
      (logRightRates (partitionEquiv (l2LeftSet C N A0c))
        (fun j => C.sign * N.profiles.clockPower j) N.profiles.statePower kap) |A0c| i =
      l2Rate C N A0c (partitionEquiv (l2LeftSet C N A0c) (Sum.inr i)) := by
  rw [logRightRates_rate]
  simp only [l2Rate]
  push_cast
  rw [hkap]

theorem l2_left_fast_aux (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (kap : ℚ) (A0c : ℝ) (hkap : (kap : ℝ) * |A0c| = A0c) (m : ℝ)
    (hsep : ∀ j, m ≤ |l2Rate C N A0c j|) (i : Fin (leftCount (l2LeftSet C N A0c))) :
    m ≤ MixedRateList.rate
      (logLeftRates (partitionEquiv (l2LeftSet C N A0c))
        (fun j => C.sign * N.profiles.clockPower j) N.profiles.statePower kap) |A0c| i := by
  rw [l2_mixed_left_eq C N kap A0c hkap i]
  have hmem := partitionEquiv_inl (l2LeftSet C N A0c) i
  have hneg : l2Rate C N A0c (partitionEquiv (l2LeftSet C N A0c) (Sum.inl i)) < 0 :=
    (l2LeftSet_mem C N A0c _).mp hmem
  have h := hsep (partitionEquiv (l2LeftSet C N A0c) (Sum.inl i))
  rw [abs_of_neg hneg] at h
  linarith

theorem l2_right_fast_aux (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (kap : ℚ) (A0c : ℝ) (hkap : (kap : ℝ) * |A0c| = A0c) (m : ℝ)
    (hsep : ∀ j, m ≤ |l2Rate C N A0c j|) (i : Fin (rightCount (l2LeftSet C N A0c))) :
    m ≤ MixedRateList.rate
      (logRightRates (partitionEquiv (l2LeftSet C N A0c))
        (fun j => C.sign * N.profiles.clockPower j) N.profiles.statePower kap) |A0c| i := by
  rw [l2_mixed_right_eq C N kap A0c hkap i]
  have hmem := partitionEquiv_inr (l2LeftSet C N A0c) i
  have hnn : 0 ≤ l2Rate C N A0c (partitionEquiv (l2LeftSet C N A0c) (Sum.inr i)) := by
    by_contra h
    exact hmem ((l2LeftSet_mem C N A0c _).mpr (lt_of_not_ge h))
  have h := hsep (partitionEquiv (l2LeftSet C N A0c) (Sum.inr i))
  rw [abs_of_nonneg hnn] at h
  exact h

/-- The logarithmic spec data at a separated center. -/
def l2SpecData (C : LogChartAtlas P) {ε : ℝ} (N : AnnulusForm P ε)
    (kap : ℚ) (A0c : ℝ) (hkap : (kap : ℝ) * |A0c| = A0c) (hA0 : A0c ≠ 0) (m : ℝ) (hm : 0 < m)
    (hsep : ∀ j, m ≤ |l2Rate C N A0c j|)
    (Amax : ℝ) (hAmax : 0 < Amax)
    (stateRadius parameterRadius profileRadius : ℝ)
    (hsR : 0 < stateRadius) (hpR : 0 < parameterRadius) (hprR : 0 < profileRadius)
    (parameterCenter : Space (N.factor.ordinaryCount + 1))
    (room : ∀ (E : ComplexSpace (leftCount (l2LeftSet C N A0c)))
      (H : ComplexSpace (rightCount (l2LeftSet C N A0c))) (z : ℂ)
      (η : ComplexSpace (N.factor.ordinaryCount + 1)),
      ‖E‖ < profileRadius → ‖H‖ < profileRadius → ‖z‖ < stateRadius →
      ‖η - complexify parameterCenter‖ < parameterRadius →
        Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η ∈
          (logField (partitionEquiv (l2LeftSet C N A0c)) N.profiles.statePower
            N.factor.field Amax hAmax).domain) :
    LogSpecData (leftCount (l2LeftSet C N A0c)) (rightCount (l2LeftSet C N A0c))
      N.profiles.count N.factor.ordinaryCount where
  σ := partitionEquiv (l2LeftSet C N A0c)
  a := fun j => C.sign * N.profiles.clockPower j
  β := N.profiles.statePower
  κ := kap
  factor := N.factor.field
  Amax := Amax
  Amax_pos := hAmax
  slope := |A0c|
  slope_nonneg := abs_nonneg _
  lower := m
  lower_pos := hm
  fastL := Finset.univ
  fastR := Finset.univ
  left_fast := fun i _ => l2_left_fast_aux C N kap A0c hkap m hsep i
  right_fast := fun i _ => l2_right_fast_aux C N kap A0c hkap m hsep i
  limit_pos := fun _ => ⟨fun i => lt_of_lt_of_le hm (l2_left_fast_aux C N kap A0c hkap m hsep i),
    fun i => lt_of_lt_of_le hm (l2_right_fast_aux C N kap A0c hkap m hsep i)⟩
  zero_rates := fun h => absurd h (abs_pos.mpr hA0).ne'
  stateRadius := stateRadius
  stateRadius_pos := hsR
  parameterCenter := parameterCenter
  parameterRadius := parameterRadius
  parameterRadius_pos := hpR
  profileRadius := profileRadius
  profileRadius_pos := hprR
  room := room
  flat := fun E H z η _ _ _ _ hE hH => logField_flat_univ _ _ _ _ _ E H z η hE hH

#print axioms l2_mixed_left_eq
#print axioms l2SpecData

end Hilbert16.TerminalAnnuli
