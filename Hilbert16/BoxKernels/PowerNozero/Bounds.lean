import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.BoxPath
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.ClockPath
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Bounds on power-clock passages of actual box paths

Between two times of an actual path of a nozero box with nonzero time
exponent, the state in the normalized power clock has derivative
`Δ f/λ`; the mean value theorem and the nozero margin bound the increment
`|Δ| m ≤ |λ| |Δz|`. Every normalized profile of the passage is an actual
profile at an intermediate time, so it keeps the room of the factor.
Source: 10-terminal.tex:143-194.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}
variable {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε) (hlam : N.clockPower ≠ 0)
  (V : PolynomialVectorField) (hV : V.DegreeLE d) (γ : ℝ → Plane) (α β : ℝ)
  (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
  (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)

include hlam hV hγ hreg in
/-- The normalized power clock between two times of an actual path. -/
theorem clock_normalized {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc α β) (h₂ : t₂ ∈ Icc α β) (hne : t₁ ≠ t₂) :
    powerClockAlong N V γ t₁ ≠ powerClockAlong N V γ t₂ ∧
    ∃ W : ℝ → ℝ, W 0 = (chartAlong P V γ t₁).2 ∧ W 1 = (chartAlong P V γ t₂).2 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∃ s ∈ uIcc t₁ t₂,
        (powerClockAlong N V γ s - powerClockAlong N V γ t₁) /
          (powerClockAlong N V γ t₂ - powerClockAlong N V γ t₁) = u ∧
        W u = (chartAlong P V γ s).2 ∧
        HasDerivAt W ((powerClockAlong N V γ t₂ - powerClockAlong N V γ t₁) *
          (N.factor.value (A.parameter V)
            (N.profiles.value (A.parameter V) (chartAlong P V γ s).1 1)
            (chartAlong P V γ s).2 / (N.clockPower : ℝ))) u := by
  have hsub : uIcc t₁ t₂ ⊆ Icc α β := uIcc_subset_Icc h₁ h₂
  exact normalized_clock hne (fun s hs => (box_power_dynamics N hlam V hV γ s (hγ s (hsub hs))
    (hreg s (hsub hs))).1) (fun s hs => (box_power_dynamics N hlam V hV γ s (hγ s (hsub hs))
    (hreg s (hsub hs))).2.1) (fun s hs => (box_power_dynamics N hlam V hV γ s (hγ s (hsub hs))
    (hreg s (hsub hs))).2.2)

include hlam hV hγ hreg in
/-- The power-clock increment is bounded by the state change over the nozero
margin. -/
theorem clock_increment_le {m : ℝ}
    (hm : ∀ s ∈ Icc α β, m ≤ |N.factor.value (A.parameter V)
      (N.profiles.value (A.parameter V) (chartAlong P V γ s).1 1) (chartAlong P V γ s).2|)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc α β) (h₂ : t₂ ∈ Icc α β) (hne : t₁ ≠ t₂) :
    |powerClockAlong N V γ t₂ - powerClockAlong N V γ t₁| * m ≤
      |(N.clockPower : ℝ)| * |(chartAlong P V γ t₂).2 - (chartAlong P V γ t₁).2| := by
  obtain ⟨_, W, hW0, hW1, hWd⟩ := clock_normalized N hlam V hV γ α β hγ hreg h₁ h₂ hne
  have hsub : uIcc t₁ t₂ ⊆ Icc α β := uIcc_subset_Icc h₁ h₂
  have hWdiff : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt W (deriv W u) u := fun u hu => by
    obtain ⟨s, _, _, _, hd⟩ := hWd u hu
    exact hd.differentiableAt.hasDerivAt
  have hc : ContinuousOn W (Icc 0 1) := fun u hu => (hWdiff u hu).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope W (deriv W) zero_lt_one hc
    (fun u hu => hWdiff u (Ioo_subset_Icc_self hu))
  obtain ⟨s, hs, -, -, hd⟩ := hWd ξ (Ioo_subset_Icc_self hξ)
  have hξd := (hWdiff ξ (Ioo_subset_Icc_self hξ)).unique hd
  rw [hW1, hW0, sub_zero, div_one] at hslope
  rw [← hslope, hξd, abs_mul, abs_div]
  have hlam' : (0 : ℝ) < |(N.clockPower : ℝ)| := abs_pos.mpr (by exact_mod_cast hlam)
  have hms := hm s (hsub hs)
  have e : ∀ A F : ℝ, |(N.clockPower : ℝ)| * (A * (F / |(N.clockPower : ℝ)|)) = A * F := by
    intro A F; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hms (abs_nonneg _)

include hlam hV hγ hreg in
/-- Every normalized profile of a power-clock passage between two times of an
actual path is the actual profile at an intermediate time. -/
theorem clock_profiles_actual {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc α β) (h₂ : t₂ ∈ Icc α β)
    (hne : t₁ ≠ t₂) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ s ∈ Icc α β, clockProfiles (fun j => (N.profiles.clockPower j : ℝ) / N.clockPower)
      (powerClockAlong N V γ t₂ / powerClockAlong N V γ t₁) u
      (N.profiles.value (A.parameter V) (chartAlong P V γ t₁).1 1) =
      N.profiles.value (A.parameter V) (chartAlong P V γ s).1 1 := by
  obtain ⟨hvne, W, -, -, hWd⟩ := clock_normalized N hlam V hV γ α β hγ hreg h₁ h₂ hne
  obtain ⟨s, hs, hsu, -, -⟩ := hWd u hu
  have hsub : uIcc t₁ t₂ ⊆ Icc α β := uIcc_subset_Icc h₁ h₂
  refine ⟨s, hsub hs, ?_⟩
  have hτpos : ∀ s ∈ Icc α β, 0 < (chartAlong P V γ s).1 := fun s hs =>
    P.positive_clock _ (hreg s hs)
  have hB : 0 < N.amplitude (A.parameter V) := by
    have := N.amplitude_positive _ (hreg t₁ h₁)
    rwa [append_castAdd_param] at this
  have hlam' : (N.clockPower : ℝ) ≠ 0 := by exact_mod_cast hlam
  have hone : ∀ τ : ℝ, N.profiles.value (A.parameter V) τ 1 =
      fun j => N.profiles.coefficient j (A.parameter V) *
        Real.rpow τ (N.profiles.clockPower j : ℝ) := by
    intro τ; funext j
    simp only [ScalarProfiles.value, Real.rpow_eq_pow, Real.one_rpow, mul_one]
  rw [← hsu, hone, hone]
  exact clockProfiles_at _ _ _ hlam' _ _ _ _ hB (hτpos t₁ h₁) (hτpos t₂ h₂) (hτpos s (hsub hs))
    (sub_ne_zero.mpr (Ne.symm hvne))

#print axioms clock_increment_le
#print axioms clock_profiles_actual

end Hilbert16.BoxKernels
