import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.ClockActual
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.ClockSet
import Hilbert16.BoxKernels.ZeroNozero.LogFlow
import Hilbert16.BoxKernels.ZeroNozero.LogPath
import Hilbert16.BoxKernels.ZeroNozero.LogSet
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.LogAtlas
/-!
# Actual logarithmic-clock passage arguments

The packed arguments of the logarithmic-clock passage between two times of
an actual path of a nozero box with zero time exponent, with bounded
logarithmic length, lie in the compact argument set; the reversed passage is
the passage between the same times in the other order.
Source: 10-terminal.tex:159-178.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable (N : TerminalBoxForm P ε) (hlam : N.clockPower = 0)
  (V : PolynomialVectorField) (hV : V.DegreeLE d) (γ : ℝ → Plane) (α β : ℝ)
  (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
  (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)

include hlam hV hγ hreg in
/-- Actual passage arguments lie in the compact argument set. -/
theorem actual_mem_logSet {m : ℝ} (hm : 0 < m) (center : Space a → ℝ)
    (hcen : ∀ x ∈ P.region,
      |(P.coordinate x).2 - center (fun i => x (Fin.castAdd 2 i))| < ε ∧
      m ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
        (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
        (P.coordinate x).2|)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Icc α β) (h₂ : t₂ ∈ Icc α β) (hne : t₁ ≠ t₂) (Λ : ℝ)
    (hΛ : |Real.log (chartAlong P V γ t₂).1 - Real.log (chartAlong P V γ t₁).1| ≤ Λ) :
    Fin.append (logAt N V γ t₁ t₂) (fun _ : Fin 1 => (chartAlong P V γ t₁).2) ∈
      logSet N (2 * ε / m) Λ := by
  set p := A.parameter V with hp
  have hcen' : ∀ s ∈ Icc α β, |(chartAlong P V γ s).2 - center p| < ε ∧
      m ≤ |N.factor.value p (N.profiles.value p (chartAlong P V γ s).1 1)
        (chartAlong P V γ s).2| := by
    intro s hs
    have h := hcen _ (hreg s hs)
    rw [append_castAdd_param] at h
    exact h
  have hroom : ∀ s ∈ Icc α β, complexify (N.factor.arguments p
      (N.profiles.value p (chartAlong P V γ s).1 1) (chartAlong P V γ s).2) ∈
        ball N.factor.center N.factor.radius := by
    intro s hs
    have h := N.room _ (hreg s hs)
    rw [append_castAdd_param] at h
    exact h
  refine ⟨?_, ?_, fun u hu => ?_, ?_⟩
  · -- the prefactor
    simp only [blk1_append, logAt, cpInc_clockPar]
    have hinc := log_increment_le N hlam V hV γ α β hγ hreg (fun s hs => (hcen' s hs).2)
      h₁ h₂ hne
    have hz : |(chartAlong P V γ t₂).2 - (chartAlong P V γ t₁).2| < 2 * ε := by
      have a1 := (hcen' t₁ h₁).1
      have a2 := (hcen' t₂ h₂).1
      calc |(chartAlong P V γ t₂).2 - (chartAlong P V γ t₁).2|
          ≤ |(chartAlong P V γ t₂).2 - center p| + |center p - (chartAlong P V γ t₁).2| :=
            abs_sub_le _ _ _
        _ < ε + ε := by rw [abs_sub_comm (center p)]; exact add_lt_add a2 a1
        _ = 2 * ε := by ring
    rw [le_div_iff₀ hm]
    linarith
  · -- the length
    simp only [blk1_append, logAt, cpRatio_clockPar]
    exact hΛ
  · -- the profiles
    obtain ⟨s, hs, hX⟩ := log_profiles_actual N hlam V hV γ α β hγ hreg h₁ h₂ hne u hu
    simp only [blk1_append, logAt, cpRatio_clockPar, cpStart_clockPar, cpOrd_clockPar]
    have hρ : boxρ N = fun j => (N.profiles.clockPower j : ℝ) := rfl
    rw [hρ, hX]
    exact (factor_args_head_lt (hroom s hs)).1.le
  · -- the start state
    simp only [blk2_append]
    exact (factor_args_head_lt (hroom t₁ h₁)).2.le

/-- The reversed logarithmic-clock passage between two times is the passage in
the other order. -/
theorem logAt_rev (C : LogFlowData N.profiles.count N.factor.ordinaryCount)
    (hCρ : C.ρ = boxρ N) {t₁ t₂ : ℝ}
    (h₁ : 0 < (chartAlong P V γ t₁).1) (h₂ : 0 < (chartAlong P V γ t₂).1) :
    C.rev (logAt N V γ t₁ t₂) = logAt N V γ t₂ t₁ := by
  simp only [LogFlowData.rev, logAt, cpInc_clockPar, cpRatio_clockPar, cpStart_clockPar,
    cpOrd_clockPar]
  congr 1
  · ring
  · ring
  · funext j
    rw [hCρ]
    simp only [boxρ, logClockAlong]
    rw [profiles_rpow_form, profiles_rpow_form]
    simp only [Real.rpow_eq_pow]
    rw [Real.rpow_def_of_pos h₁, Real.rpow_def_of_pos h₂, mul_assoc, ← Real.exp_add]
    congr 2
    ring

#print axioms actual_mem_logSet
#print axioms logAt_rev

end Hilbert16.BoxKernels
