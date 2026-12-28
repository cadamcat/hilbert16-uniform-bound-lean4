import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.BoxPath
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.SmallFieldFlow
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Power-clock transfers along actual box paths

Between two times of an actual path of a nozero box with nonzero time
exponent, the power-clock passage with the actual increment, ratio, start
profiles and ordinary block transfers the actual start state to the actual
end state, in either time direction.
Source: 10-terminal.tex:179-194.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

/-- The power-clock passage parameter between two times of a curve. -/
def clockAt {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (t₁ t₂ : ℝ) :
    ClockPar N.profiles.count N.factor.ordinaryCount :=
  clockPar (powerClockAlong N V curve t₂ - powerClockAlong N V curve t₁)
    (powerClockAlong N V curve t₂ / powerClockAlong N V curve t₁)
    (N.profiles.value (A.parameter V) (chartAlong P V curve t₁).1 1)
    (N.factor.ordinary (A.parameter V))

/-- Profiles at an intermediate time of the power clock. -/
theorem clockProfiles_at {r : ℕ} (coef : Fin r → ℝ) (ρ : Fin r → ℝ) (lam : ℝ) (hlam : lam ≠ 0)
    (B τ₁ τ₂ τ : ℝ) (hB : 0 < B) (h₁ : 0 < τ₁) (h₂ : 0 < τ₂) (hτ : 0 < τ)
    (hne : B * Real.rpow τ₂ lam - B * Real.rpow τ₁ lam ≠ 0) :
    clockProfiles (fun j => ρ j / lam) ((B * Real.rpow τ₂ lam) / (B * Real.rpow τ₁ lam))
      ((B * Real.rpow τ lam - B * Real.rpow τ₁ lam) /
        (B * Real.rpow τ₂ lam - B * Real.rpow τ₁ lam))
      (fun j => coef j * Real.rpow τ₁ (ρ j)) =
      fun j => coef j * Real.rpow τ (ρ j) := by
  simp only [Real.rpow_eq_pow] at hne ⊢
  have hB0 : B ≠ 0 := hB.ne'
  have hp₁ : τ₁ ^ lam ≠ 0 := (Real.rpow_pos_of_pos h₁ _).ne'
  have hbase : 1 + (B * τ₂ ^ lam / (B * τ₁ ^ lam) - 1) *
      ((B * τ ^ lam - B * τ₁ ^ lam) / (B * τ₂ ^ lam - B * τ₁ ^ lam)) = (τ / τ₁) ^ lam := by
    have hba : τ₂ ^ lam - τ₁ ^ lam ≠ 0 := by
      intro h; apply hne; rw [← mul_sub, h, mul_zero]
    have hba' : B * τ₂ ^ lam - B * τ₁ ^ lam = B * (τ₂ ^ lam - τ₁ ^ lam) := by ring
    have hca' : B * τ ^ lam - B * τ₁ ^ lam = B * (τ ^ lam - τ₁ ^ lam) := by ring
    rw [Real.div_rpow hτ.le h₁.le, hba', hca', mul_div_mul_left _ _ hB0,
      mul_div_mul_left _ _ hB0]
    field_simp
    ring
  funext j
  simp only [clockProfiles, Real.rpow_eq_pow]
  have hm : lam * (ρ j / lam) = ρ j := by field_simp
  rw [hbase, ← Real.rpow_mul (div_pos hτ h₁).le, hm, Real.div_rpow hτ.le h₁.le]
  have : (τ₁ ^ ρ j) ≠ 0 := (Real.rpow_pos_of_pos h₁ _).ne'
  field_simp

/-- The power-clock passage transfers the actual state between two times of an
actual path. -/
theorem box_clock_transfer {P : ScalarIdentityPiece A} {ε : ℝ} (N : TerminalBoxForm P ε)
    (hlam : N.clockPower ≠ 0)
    (C : ClockFlowData N.profiles.count N.factor.ordinaryCount)
    (hCf : C.field = N.factor.field) (hCl : C.lam = N.clockPower)
    (hCμ : ∀ j, C.μ j = (N.profiles.clockPower j : ℝ) / N.clockPower)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (γ : ℝ → Plane) (α β : ℝ)
    (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc α β) (h₂ : t₂ ∈ Icc α β) (hne : t₁ ≠ t₂)
    (hin : (clockAt N V γ t₁ t₂, (chartAlong P V γ t₁).2) ∈ C.flow.inputs) :
    C.transfer (clockAt N V γ t₁ t₂) (chartAlong P V γ t₁).2 = (chartAlong P V γ t₂).2 := by
  set p := A.parameter V with hp
  have hsub : uIcc t₁ t₂ ⊆ Icc α β := uIcc_subset_Icc h₁ h₂
  set v := powerClockAlong N V γ with hv
  set τf : ℝ → ℝ := fun s => (chartAlong P V γ s).1 with hτf
  set zf : ℝ → ℝ := fun s => (chartAlong P V γ s).2 with hzf
  set θ' : ℝ → ℝ := fun s => (N.clockPower : ℝ) * v s *
    (P.clockVelocity (Fin.append p (planeCoordinates (γ s))) / τf s) with hθ'
  set G : ℝ → ℝ := fun s => N.factor.value p (N.profiles.value p (τf s) 1) (zf s) /
    (N.clockPower : ℝ) with hG
  have hdyn : ∀ s ∈ uIcc t₁ t₂, HasDerivAt v (θ' s) s ∧ θ' s ≠ 0 ∧
      HasDerivAt zf (G s * θ' s) s := fun s hs =>
    box_power_dynamics N hlam V hV γ s (hγ s (hsub hs)) (hreg s (hsub hs))
  obtain ⟨hvne, W, hW0, hW1, hWd⟩ := normalized_clock hne (fun s hs => (hdyn s hs).1)
    (fun s hs => (hdyn s hs).2.1) (fun s hs => (hdyn s hs).2.2)
  have hτpos : ∀ s ∈ Icc α β, 0 < τf s := fun s hs => P.positive_clock _ (hreg s hs)
  have hB : 0 < N.amplitude p := by
    have := N.amplitude_positive _ (hreg t₁ h₁)
    rwa [append_castAdd_param] at this
  have hlam' : (N.clockPower : ℝ) ≠ 0 := by exact_mod_cast hlam
  -- the field identity along the normalized clock
  have hfield : ∀ u ∈ Icc (0 : ℝ) 1,
      HasDerivAt W (C.flow.field (clockAt N V γ t₁ t₂, u, W u)) u := by
    intro u hu
    obtain ⟨s, hs, hsu, hWs, hd⟩ := hWd u hu
    convert hd using 1
    show cpInc (clockAt N V γ t₁ t₂) / C.lam *
      C.field.realValue (C.args (clockAt N V γ t₁ t₂) u (W u)) = _
    have hprof : clockProfiles C.μ (cpRatio (clockAt N V γ t₁ t₂)) u
        (cpStart (clockAt N V γ t₁ t₂)) = N.profiles.value p (τf s) 1 := by
      have hμ : C.μ = fun j => (N.profiles.clockPower j : ℝ) / N.clockPower := funext hCμ
      simp only [clockAt, cpRatio_clockPar, cpStart_clockPar, hμ]
      rw [← hsu]
      have hone : ∀ τ : ℝ, N.profiles.value p τ 1 =
          fun j => N.profiles.coefficient j p * Real.rpow τ (N.profiles.clockPower j : ℝ) := by
        intro τ; funext j
        simp only [ScalarProfiles.value, Real.rpow_eq_pow, Real.one_rpow, mul_one]
      rw [hone, hone]
      exact clockProfiles_at _ _ _ hlam' _ _ _ _ hB (hτpos t₁ h₁) (hτpos t₂ h₂)
        (hτpos s (hsub hs)) (sub_ne_zero.mpr (Ne.symm hvne))
    have hargs : C.args (clockAt N V γ t₁ t₂) u (W u) =
        Fin.append (Fin.append (N.factor.ordinary p) (N.profiles.value p (τf s) 1))
          (fun _ : Fin 1 => zf s) := by
      simp only [ClockFlowData.args]
      rw [hprof, hWs]
      simp only [clockAt, cpOrd_clockPar]
      rfl
    rw [hargs, hCf, hCl]
    simp only [clockAt, cpInc_clockPar, hG, ScalarFactor.value, ScalarFactor.arguments]
    ring
  have hyc : ContinuousOn W (Icc 0 1) := fun u hu =>
    (hfield u hu).continuousAt.continuousWithinAt
  have hu := C.flow.actual_unique hin W hW0 (fun u hu _ => hfield u hu) hyc
  have h1 := hu (right_mem_Icc.mpr zero_le_one)
  rw [hW1] at h1
  exact h1.symm

#print axioms box_clock_transfer

end Hilbert16.BoxKernels
