import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.PowerAnnuli.Pending.UnitClockDynamics
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ReparamIcc
/-!
# Trim times along actual paths: `path_trim_times`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (sgnB)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/- Proof sketch. `θ s = sgnB σ · clockAt P V (γ s)` is continuous on `Icc α β` (the clock is
`exp` of the differentiable `log T`, `unit_clock_dynamics`) and strictly monotone or antitone
there (`(log T)' ≠ 0`, `clock_reparam_Icc`); the hypotheses say `θ α < σ T₁ < σ T₂ < θ β`, so it
is strictly monotone. `intermediate_value_Icc` gives `t₁, t₂ ∈ Icc α β` with `θ t₁ = σ T₁`,
`θ t₂ = σ T₂`; the strict inequalities and monotonicity give `α < t₁ < t₂ < β`; multiply by
`sgnB σ` (`sgnB_sq`). -/
/-- Along an actual path in the piece, clocks strictly between the end clocks
in the orientation `σ` are taken at interior times in the same order. -/
theorem path_trim_times (N : AnnulusData P ε) (hc : N.clockPower = 1)
    {V : PolynomialVectorField} (hV : V.DegreeLE d) {γ : ℝ → Plane} {α β : ℝ} (hαβ : α < β)
    (hsol : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (σ : Bool) {T₁ T₂ : ℝ} (h1 : 0 < sgnB σ * (T₁ - clockAt P V (γ α)))
    (h2 : 0 < sgnB σ * (T₂ - T₁)) (h3 : 0 < sgnB σ * (clockAt P V (γ β) - T₂)) :
    ∃ t₁ t₂, α < t₁ ∧ t₁ < t₂ ∧ t₂ < β ∧ clockAt P V (γ t₁) = T₁ ∧ clockAt P V (γ t₂) = T₂ := by
  set q : ℝ := sgnB σ with hq
  have hq2 : q * q = 1 := by
    rw [hq]
    exact Hilbert16.BoxKernels.sgnB_sq σ
  have hq0 : q ≠ 0 := by
    intro hqz
    rw [hqz, zero_mul] at hq2
    exact zero_ne_one hq2
  have hτpos : ∀ s ∈ Icc α β, 0 < clockAt P V (γ s) := fun s hs =>
    P.positive_clock _ (hreg s hs)
  have hlog : ∀ s ∈ Icc α β,
      HasDerivAt (fun t => Real.log (clockAt P V (γ t)))
        (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (γ s))) /
          clockAt P V (γ s)) s ∧
      P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (γ s))) /
          clockAt P V (γ s) ≠ 0 := by
    intro s hs
    obtain ⟨hτd, hcv, _⟩ := unit_clock_dynamics N hc V hV γ s (hsol s hs) (hreg s hs)
    exact ⟨hτd, hcv⟩
  -- Oriented clock, equal on the interval to `q` times the exponential of `log T`.
  let θe : ℝ → ℝ := fun t => q * Real.exp (Real.log (clockAt P V (γ t)))
  let θ : ℝ → ℝ := fun t => q * clockAt P V (γ t)
  have hagree : EqOn θe θ (Icc α β) := by
    intro s hs
    unfold θe θ
    rw [Real.exp_log (hτpos s hs)]
  let θ' : ℝ → ℝ := fun s =>
    q * (Real.exp (Real.log (clockAt P V (γ s))) *
      (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (γ s))) /
        clockAt P V (γ s)))
  have hθed : ∀ s ∈ Icc α β, HasDerivAt θe (θ' s) s := by
    intro s hs
    simpa [θe, θ'] using ((hlog s hs).1.exp.const_mul q)
  have hθe0 : ∀ s ∈ Icc α β, θ' s ≠ 0 := by
    intro s hs
    exact mul_ne_zero hq0 (mul_ne_zero (Real.exp_pos _).ne' (hlog s hs).2)
  obtain ⟨_, hmonoE, _, _⟩ := clock_reparam_Icc (θ := θe) (v := fun _ => (0 : ℝ))
    (θ' := θ') (G := fun _ => (0 : ℝ)) hαβ hθed hθe0
    (fun s _ => by simpa using hasDerivAt_const s (0 : ℝ))
  have hmonoθ : StrictMonoOn θ (Icc α β) ∨ StrictAntiOn θ (Icc α β) := by
    rcases hmonoE with hm | ha
    · exact Or.inl (hm.congr hagree)
    · exact Or.inr (ha.congr hagree)
  have hconte : ContinuousOn θe (Icc α β) :=
    fun s hs => (hθed s hs).continuousAt.continuousWithinAt
  have hcont : ContinuousOn θ (Icc α β) := ContinuousOn.congr hconte hagree.symm
  have hchain : θ α < q * T₁ ∧ q * T₁ < q * T₂ ∧ q * T₂ < θ β := by
    unfold θ
    refine ⟨?_, ?_, ?_⟩
    · have hdis : q * (T₁ - clockAt P V (γ α)) =
          q * T₁ - q * clockAt P V (γ α) := by ring
      linarith
    · have hdis : q * (T₂ - T₁) = q * T₂ - q * T₁ := by ring
      linarith
    · have hdis : q * (clockAt P V (γ β) - T₂) =
          q * clockAt P V (γ β) - q * T₂ := by ring
      linarith
  have hmono : StrictMonoOn θ (Icc α β) := by
    rcases hmonoθ with hm | ha
    · exact hm
    · exfalso
      have hrev := ha (left_mem_Icc.mpr hαβ.le) (right_mem_Icc.mpr hαβ.le) hαβ
      linarith [hchain.1, hchain.2.1, hchain.2.2]
  obtain ⟨t₁, ht₁, ht₁θ⟩ := intermediate_value_Icc hαβ.le hcont
    ⟨hchain.1.le, (hchain.2.1.trans hchain.2.2).le⟩
  obtain ⟨t₂, ht₂, ht₂θ⟩ := intermediate_value_Icc hαβ.le hcont
    ⟨(hchain.1.trans hchain.2.1).le, hchain.2.2.le⟩
  have hαI : α ∈ Icc α β := left_mem_Icc.mpr hαβ.le
  have hβI : β ∈ Icc α β := right_mem_Icc.mpr hαβ.le
  have hαt₁ : α < t₁ := by
    apply (hmono.lt_iff_lt hαI ht₁).mp
    rw [ht₁θ]
    exact hchain.1
  have ht₁₂ : t₁ < t₂ := by
    apply (hmono.lt_iff_lt ht₁ ht₂).mp
    rw [ht₁θ, ht₂θ]
    exact hchain.2.1
  have ht₂β : t₂ < β := by
    apply (hmono.lt_iff_lt ht₂ hβI).mp
    rw [ht₂θ]
    exact hchain.2.2
  have hclock₁ : clockAt P V (γ t₁) = T₁ := by
    have hmul : q * clockAt P V (γ t₁) = q * T₁ := by
      simpa [θ] using ht₁θ
    calc
      clockAt P V (γ t₁) = q * (q * clockAt P V (γ t₁)) := by
        rw [← mul_assoc, hq2, one_mul]
      _ = q * (q * T₁) := by rw [hmul]
      _ = T₁ := by rw [← mul_assoc, hq2, one_mul]
  have hclock₂ : clockAt P V (γ t₂) = T₂ := by
    have hmul : q * clockAt P V (γ t₂) = q * T₂ := by
      simpa [θ] using ht₂θ
    calc
      clockAt P V (γ t₂) = q * (q * clockAt P V (γ t₂)) := by
        rw [← mul_assoc, hq2, one_mul]
      _ = q * (q * T₂) := by rw [hmul]
      _ = T₂ := by rw [← mul_assoc, hq2, one_mul]
  exact ⟨t₁, t₂, hαt₁, ht₁₂, ht₂β, hclock₁, hclock₂⟩

end Hilbert16.PowerAnnuli
