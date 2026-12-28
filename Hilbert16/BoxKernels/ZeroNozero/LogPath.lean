import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.BoxPath
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.SmallFieldFlow
import Hilbert16.BoxKernels.ZeroNozero.LogFlow
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Logarithmic-clock transfers along actual box paths

Along an actual path of a nozero box with zero time exponent the logarithmic
clock `ℓ = log τ` is regular and the chart state solves `z' = B f ℓ'`.
Between two times of the path the logarithmic-clock passage with prefactor
`B Δℓ`, length `Δℓ`, start profiles and ordinary block transfers the actual
start state to the actual end state. The mean value theorem and the nozero
margin bound the prefactor `|B Δℓ| m ≤ |Δz|`, and every normalized profile of
the passage is an actual profile at an intermediate time.
Source: 10-terminal.tex:159-178.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The logarithmic clock `log τ` along a curve. -/
def logClockAlong {P : ScalarIdentityPiece A} (V : PolynomialVectorField) (curve : ℝ → Plane)
    (s : ℝ) : ℝ :=
  Real.log (chartAlong P V curve s).1

/-- Logarithmic-clock dynamics of a box with zero time exponent:
`ℓ' = τ'/τ` and `z' = B f ℓ'`. -/
theorem box_log_dynamics {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (hlam : N.clockPower = 0)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane) (s : ℝ)
    (hsol : HasDerivAt curve (V.toFun (curve s)) s)
    (hs : Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ P.region) :
    HasDerivAt (logClockAlong (P := P) V curve)
      (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
        (chartAlong P V curve s).1) s ∧
    P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
        (chartAlong P V curve s).1 ≠ 0 ∧
    HasDerivAt (fun s => (chartAlong P V curve s).2)
      (N.amplitude (A.parameter V) * N.factor.value (A.parameter V)
          (N.profiles.value (A.parameter V) (chartAlong P V curve s).1 1)
          (chartAlong P V curve s).2 *
        (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s))) /
          (chartAlong P V curve s).1)) s := by
  obtain ⟨hτd, hcv, hzd⟩ := box_chart_dynamics N V hV curve s hsol hs
  set x := Fin.append (A.parameter V) (planeCoordinates (curve s)) with hx
  have hτ : 0 < (chartAlong P V curve s).1 := P.positive_clock x hs
  refine ⟨?_, div_ne_zero hcv hτ.ne', ?_⟩
  · have h := (Real.hasDerivAt_log hτ.ne').comp s hτd
    rw [div_eq_inv_mul]
    exact h
  · convert hzd using 1
    rw [hlam]
    simp only [Rat.cast_zero, Real.rpow_eq_pow, Real.rpow_zero, mul_one]
    ring

/-- The logarithmic-clock passage parameter between two times of a curve. -/
def logAt {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (t₁ t₂ : ℝ) :
    ClockPar N.profiles.count N.factor.ordinaryCount :=
  clockPar (N.amplitude (A.parameter V) *
      (logClockAlong (P := P) V curve t₂ - logClockAlong (P := P) V curve t₁))
    (logClockAlong (P := P) V curve t₂ - logClockAlong (P := P) V curve t₁)
    (N.profiles.value (A.parameter V) (chartAlong P V curve t₁).1 1)
    (N.factor.ordinary (A.parameter V))

/-- Profiles at an intermediate time of the logarithmic clock. -/
theorem expProfiles_at {r : ℕ} (coef : Fin r → ℝ) (ρ : Fin r → ℝ) (τ₁ τ₂ τ : ℝ)
    (h₁ : 0 < τ₁) (hτ : 0 < τ) (hne : Real.log τ₂ - Real.log τ₁ ≠ 0) :
    expProfiles ρ (Real.log τ₂ - Real.log τ₁)
      ((Real.log τ - Real.log τ₁) / (Real.log τ₂ - Real.log τ₁))
      (fun j => coef j * Real.rpow τ₁ (ρ j)) =
      fun j => coef j * Real.rpow τ (ρ j) := by
  funext j
  simp only [expProfiles]
  have e : ρ j * (Real.log τ₂ - Real.log τ₁) *
      ((Real.log τ - Real.log τ₁) / (Real.log τ₂ - Real.log τ₁)) =
      Real.log τ * ρ j - Real.log τ₁ * ρ j := by
    field_simp
  simp only [Real.rpow_eq_pow]
  rw [e, Real.exp_sub, Real.rpow_def_of_pos h₁, Real.rpow_def_of_pos hτ]
  have : Real.exp (Real.log τ₁ * ρ j) ≠ 0 := (Real.exp_pos _).ne'
  field_simp

/-- The normalized logarithmic clock between two times of an actual path. -/
theorem log_normalized {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (hlam : N.clockPower = 0)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (γ : ℝ → Plane) (α β : ℝ)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc α β) (h₂ : t₂ ∈ Icc α β) (hne : t₁ ≠ t₂) :
    logClockAlong (P := P) V γ t₁ ≠ logClockAlong (P := P) V γ t₂ ∧
    ∃ W : ℝ → ℝ, W 0 = (chartAlong P V γ t₁).2 ∧ W 1 = (chartAlong P V γ t₂).2 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∃ s ∈ uIcc t₁ t₂,
        (logClockAlong (P := P) V γ s - logClockAlong (P := P) V γ t₁) /
          (logClockAlong (P := P) V γ t₂ - logClockAlong (P := P) V γ t₁) = u ∧
        W u = (chartAlong P V γ s).2 ∧
        HasDerivAt W ((logClockAlong (P := P) V γ t₂ - logClockAlong (P := P) V γ t₁) *
          (N.amplitude (A.parameter V) * N.factor.value (A.parameter V)
            (N.profiles.value (A.parameter V) (chartAlong P V γ s).1 1)
            (chartAlong P V γ s).2)) u := by
  have hsub : uIcc t₁ t₂ ⊆ Icc α β := uIcc_subset_Icc h₁ h₂
  exact normalized_clock hne (fun s hs => (box_log_dynamics N hlam V hV γ s (hγ s (hsub hs))
    (hreg s (hsub hs))).1) (fun s hs => (box_log_dynamics N hlam V hV γ s (hγ s (hsub hs))
    (hreg s (hsub hs))).2.1) (fun s hs => (box_log_dynamics N hlam V hV γ s (hγ s (hsub hs))
    (hreg s (hsub hs))).2.2)

theorem profiles_rpow_form {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (p : Space a) (τ : ℝ) :
    N.profiles.value p τ 1 =
      fun j => N.profiles.coefficient j p * Real.rpow τ (N.profiles.clockPower j : ℝ) := by
  funext j
  simp only [ScalarProfiles.value, Real.rpow_eq_pow, Real.one_rpow, mul_one]

/-- Every normalized profile of a logarithmic-clock passage between two times
of an actual path is the actual profile at an intermediate time. -/
theorem log_profiles_actual {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (hlam : N.clockPower = 0)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (γ : ℝ → Plane) (α β : ℝ)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc α β) (h₂ : t₂ ∈ Icc α β) (hne : t₁ ≠ t₂)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ s ∈ Icc α β, expProfiles (fun j => (N.profiles.clockPower j : ℝ))
      (logClockAlong (P := P) V γ t₂ - logClockAlong (P := P) V γ t₁) u
      (N.profiles.value (A.parameter V) (chartAlong P V γ t₁).1 1) =
      N.profiles.value (A.parameter V) (chartAlong P V γ s).1 1 := by
  obtain ⟨hvne, W, -, -, hWd⟩ := log_normalized N hlam V hV γ α β hγ hreg h₁ h₂ hne
  obtain ⟨s, hs, hsu, -, -⟩ := hWd u hu
  have hsub : uIcc t₁ t₂ ⊆ Icc α β := uIcc_subset_Icc h₁ h₂
  refine ⟨s, hsub hs, ?_⟩
  have hτpos : ∀ s ∈ Icc α β, 0 < (chartAlong P V γ s).1 := fun s hs =>
    P.positive_clock _ (hreg s hs)
  rw [← hsu, profiles_rpow_form, profiles_rpow_form]
  exact expProfiles_at _ _ _ _ _ (hτpos t₁ h₁) (hτpos s (hsub hs))
    (sub_ne_zero.mpr (Ne.symm hvne))

/-- The logarithmic-clock prefactor is bounded by the state change over the
nozero margin. -/
theorem log_increment_le {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (hlam : N.clockPower = 0)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (γ : ℝ → Plane) (α β : ℝ)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    {m : ℝ}
    (hm : ∀ s ∈ Icc α β, m ≤ |N.factor.value (A.parameter V)
      (N.profiles.value (A.parameter V) (chartAlong P V γ s).1 1) (chartAlong P V γ s).2|)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc α β) (h₂ : t₂ ∈ Icc α β) (hne : t₁ ≠ t₂) :
    |N.amplitude (A.parameter V) *
        (logClockAlong (P := P) V γ t₂ - logClockAlong (P := P) V γ t₁)| * m ≤
      |(chartAlong P V γ t₂).2 - (chartAlong P V γ t₁).2| := by
  obtain ⟨_, W, hW0, hW1, hWd⟩ := log_normalized N hlam V hV γ α β hγ hreg h₁ h₂ hne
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
  rw [← hslope, hξd]
  have hms := hm s (hsub hs)
  have e : (logClockAlong (P := P) V γ t₂ - logClockAlong (P := P) V γ t₁) *
      (N.amplitude (A.parameter V) * N.factor.value (A.parameter V)
        (N.profiles.value (A.parameter V) (chartAlong P V γ s).1 1) (chartAlong P V γ s).2) =
      (N.amplitude (A.parameter V) *
        (logClockAlong (P := P) V γ t₂ - logClockAlong (P := P) V γ t₁)) *
      N.factor.value (A.parameter V)
        (N.profiles.value (A.parameter V) (chartAlong P V γ s).1 1) (chartAlong P V γ s).2 := by
    ring
  rw [e, abs_mul (N.amplitude (A.parameter V) * _)]
  exact mul_le_mul_of_nonneg_left hms (abs_nonneg _)

/-- The logarithmic-clock passage transfers the actual state between two times
of an actual path. -/
theorem box_log_transfer {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (hlam : N.clockPower = 0)
    (C : LogFlowData N.profiles.count N.factor.ordinaryCount)
    (hCf : C.field = N.factor.field)
    (hCρ : ∀ j, C.ρ j = (N.profiles.clockPower j : ℝ))
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (γ : ℝ → Plane) (α β : ℝ)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc α β) (h₂ : t₂ ∈ Icc α β) (hne : t₁ ≠ t₂)
    (hin : (logAt N V γ t₁ t₂, (chartAlong P V γ t₁).2) ∈ C.flow.inputs) :
    C.transfer (logAt N V γ t₁ t₂) (chartAlong P V γ t₁).2 = (chartAlong P V γ t₂).2 := by
  set p := A.parameter V with hp
  have hsub : uIcc t₁ t₂ ⊆ Icc α β := uIcc_subset_Icc h₁ h₂
  obtain ⟨hvne, W, hW0, hW1, hWd⟩ := log_normalized N hlam V hV γ α β hγ hreg h₁ h₂ hne
  have hτpos : ∀ s ∈ Icc α β, 0 < (chartAlong P V γ s).1 := fun s hs =>
    P.positive_clock _ (hreg s hs)
  have hfield : ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivAt W (C.flow.field (logAt N V γ t₁ t₂, u, W u)) u := by
    intro u hu
    obtain ⟨s, hs, hsu, hWs, hd⟩ := hWd u hu
    convert hd using 1
    show cpInc (logAt N V γ t₁ t₂) *
      C.field.realValue (C.args (logAt N V γ t₁ t₂) u (W u)) = _
    have hprof : expProfiles C.ρ (cpRatio (logAt N V γ t₁ t₂)) u
        (cpStart (logAt N V γ t₁ t₂)) = N.profiles.value p (chartAlong P V γ s).1 1 := by
      have hρ : C.ρ = fun j => (N.profiles.clockPower j : ℝ) := funext hCρ
      simp only [logAt, cpRatio_clockPar, cpStart_clockPar, hρ]
      rw [← hsu, profiles_rpow_form, profiles_rpow_form]
      exact expProfiles_at _ _ _ _ _ (hτpos t₁ h₁) (hτpos s (hsub hs))
        (sub_ne_zero.mpr (Ne.symm hvne))
    have hargs : C.args (logAt N V γ t₁ t₂) u (W u) =
        Fin.append (Fin.append (N.factor.ordinary p) (N.profiles.value p (chartAlong P V γ s).1 1))
          (fun _ : Fin 1 => (chartAlong P V γ s).2) := by
      simp only [LogFlowData.args]
      rw [hprof, hWs]
      simp only [logAt, cpOrd_clockPar]
      rfl
    rw [hargs, hCf]
    simp only [logAt, cpInc_clockPar, ScalarFactor.value, ScalarFactor.arguments]
    ring
  have hyc : ContinuousOn W (Icc 0 1) := fun u hu =>
    (hfield u hu).continuousAt.continuousWithinAt
  have hu := C.flow.actual_unique hin W hW0 (fun u hu _ => hfield u hu) hyc
  have h1 := hu (right_mem_Icc.mpr zero_le_one)
  rw [hW1] at h1
  exact h1.symm

#print axioms box_log_dynamics
#print axioms log_increment_le
#print axioms log_profiles_actual
#print axioms box_log_transfer

end Hilbert16.BoxKernels
