import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.PowerNozero.LongSubarc
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.PowerAnnuli.Pending.UnitClockDynamics
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.ReparamIcc
/-!
# Trim times of weight increment `Δ`: `ly_trim_times`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open Hilbert16.BoxKernels (sgnB exists_trim_times)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}

/- Proof sketch. Let `κ' = |A| > 0`, `w₀ = weightAt = κ' T` (`weightAt_eq`, Large/LargeActual
or directly from `logPowerWeight`), `σ = decide (w₀(start) < w₀(finish))`, `θ s = sgnB σ · T(s)`.
`unit_clock_dynamics` gives `HasDerivAt (log T) (τ' / T)` with `τ' ≠ 0` on `Icc start finish`,
so `clock_reparam_Icc` makes `log T` strictly monotone or antitone there; hence `T` and `θ`
(`T = exp (log T)`, `Real.exp` strictly monotone; `sgnB σ = ±1`) are strictly monotone or
antitone and continuous (`Real.continuous_exp.comp` of the continuous `log T`). The gap:
`θ finish - θ start = |T(finish) - T(start)| = |w₀(finish) - w₀(start)| / κ' > 2 Δ / κ'`
(the sign of `T(finish) - T(start)` is `σ`; if they were equal the gap would be `0`).
`exists_trim_times` (BoxKernels/PowerNozero/LongSubarc.lean) with offset `Δ / κ'` gives `t₁, t₂`
with `θ t₁ = θ start + Δ/κ'`, `θ t₂ = θ finish - Δ/κ'`, distinct from the ends; strict
monotonicity of `θ` (it increases: `θ start < θ finish`) orders `start < t₁ < t₂ < finish`
(compare `θ` values). Finally `T t₁ = T start + sgnB σ Δ / κ'` multiplies `θ t₁` by `sgnB σ`
(`sgnB_sq`). -/
/-- A subarc whose end weights differ by more than `2 Δ` has interior times at
weight increments `Δ` from both ends, in the order of the subarc. -/
theorem ly_trim_times (N : AnnulusData P ε) (hc : N.clockPower = 1) {V : PolynomialVectorField}
    {curve : ℝ → Plane} {start finish : ℝ} (h : ScalarSubarc P V curve start finish) {Δ : ℝ}
    (hΔ : 0 < Δ) (hA : 0 < |N.amplitude (A.parameter V)|)
    (hgap : 2 * Δ < |weightAt N V (curve finish) - weightAt N V (curve start)|) :
    ∃ t₁ t₂, start < t₁ ∧ t₁ < t₂ ∧ t₂ < finish ∧
      clockAt P V (curve t₁) = clockAt P V (curve start) +
        sgnB (decide (weightAt N V (curve start) < weightAt N V (curve finish))) * Δ /
          |N.amplitude (A.parameter V)| ∧
      clockAt P V (curve t₂) = clockAt P V (curve finish) -
        sgnB (decide (weightAt N V (curve start) < weightAt N V (curve finish))) * Δ /
          |N.amplitude (A.parameter V)| := by
  let κ := |N.amplitude (A.parameter V)|
  let wS := weightAt N V (curve start)
  let wF := weightAt N V (curve finish)
  let σ := decide (wS < wF)
  let q := sgnB σ
  let δ := Δ / κ
  let θ : ℝ → ℝ := fun t => q * clockAt P V (curve t)
  let θ' : ℝ → ℝ := fun t => q *
    P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve t)))
  have hκ : 0 < κ := by simpa [κ] using hA
  have hδ : 0 < δ := div_pos hΔ hκ
  have hq2 : q * q = 1 := by simpa [q] using Hilbert16.BoxKernels.sgnB_sq σ
  have hq : q ≠ 0 := by
    intro hq0
    rw [hq0, zero_mul] at hq2
    norm_num at hq2
  have hw : ∀ z, weightAt N V z = κ * clockAt P V z := by
    intro z
    simp [κ, weightAt, logPowerWeight, clockAt,
      Hilbert16.TerminalAnnuli.append_castAdd_param]
  have hwS : wS = κ * clockAt P V (curve start) := hw _
  have hwF : wF = κ * clockAt P V (curve finish) := hw _
  have hgapW : 2 * Δ < |wF - wS| := by simpa [wS, wF] using hgap
  have hσdiff : q * (wF - wS) = |wF - wS| := by
    by_cases hlt : wS < wF
    · have hσ : σ = true := by simpa [σ] using hlt
      change sgnB σ * (wF - wS) = |wF - wS|
      rw [hσ]
      simp [sgnB, abs_of_pos (sub_pos.mpr hlt)]
    · have hne : wF ≠ wS := by
        intro heq
        have hz : |wF - wS| = 0 := by rw [heq]; simp
        linarith
      have hrev : wF < wS := lt_of_le_of_ne (le_of_not_gt hlt) hne
      have hσ : σ = false := by simp [σ, hlt]
      change sgnB σ * (wF - wS) = |wF - wS|
      rw [hσ]
      simp [sgnB, abs_of_neg (sub_neg.mpr hrev)]
  have hweightDiff : wF - wS = κ *
      (clockAt P V (curve finish) - clockAt P V (curve start)) := by
    rw [hwF, hwS]
    ring
  have hscaledGap : 2 * Δ < κ *
      (q * (clockAt P V (curve finish) - clockAt P V (curve start))) := by
    calc
      2 * Δ < |wF - wS| := hgapW
      _ = q * (wF - wS) := hσdiff.symm
      _ = κ * (q * (clockAt P V (curve finish) - clockAt P V (curve start))) := by
        rw [hweightDiff]
        ring
  have hdivGap : (2 * Δ) / κ <
      q * (clockAt P V (curve finish) - clockAt P V (curve start)) := by
    apply (div_lt_iff₀ hκ).2
    nlinarith [hscaledGap]
  have hθgap : θ start + 2 * δ < θ finish := by
    dsimp [θ, δ]
    have htwice : (2 * Δ) / κ = 2 * (Δ / κ) := by ring
    rw [← htwice]
    linarith [hdivGap]
  have hθd : ∀ t ∈ Icc start finish, HasDerivAt θ (θ' t) t := by
    intro t ht
    have hd := Hilbert16.TerminalAnnuli.chartAlong_hasDerivAt P V h.degree curve t
      (h.solution t) (h.admissible t ht)
    have hclock : HasDerivAt (fun s => clockAt P V (curve s))
        (P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve t)))) t := by
      simpa [clockAt, Hilbert16.TerminalAnnuli.chartAlong] using hd.1
    simpa [θ, θ'] using hclock.const_mul q
  have hθ0 : ∀ t ∈ Icc start finish, θ' t ≠ 0 := by
    intro t ht
    have hcv := P.clock_nonzero (Fin.append (A.parameter V) (planeCoordinates (curve t)))
      (h.admissible t ht)
    exact mul_ne_zero hq hcv
  have hcont : ContinuousOn θ (Icc start finish) := by
    intro t ht
    exact (hθd t ht).continuousAt.continuousWithinAt
  obtain ⟨_, hmono, _, _⟩ := clock_reparam_Icc (θ := θ) (v := fun _ => (0 : ℝ))
    (θ' := θ') (G := fun _ => 0) h.ordered hθd hθ0
    (fun t _ => by simpa using hasDerivAt_const t (0 : ℝ))
  obtain ⟨t₁, t₂, ht₁, ht₂, hθ₁, hθ₂, hstartNe, h12Ne, hfinishNe⟩ :=
    exists_trim_times h.ordered hcont hmono hθgap hδ
  have hmono' : StrictMonoOn θ (Icc start finish) := by
    rcases hmono with hm | ha
    · exact hm
    · exfalso
      have hrev := ha (left_mem_Icc.mpr h.ordered.le)
        (right_mem_Icc.mpr h.ordered.le) h.ordered
      linarith [hθgap, hδ]
  have hθ12 : θ t₁ < θ t₂ := by
    rw [hθ₁, hθ₂]
    linarith [hθgap, hδ]
  have ht₁start : start < t₁ := lt_of_le_of_ne ht₁.1 hstartNe
  have ht₂finish : t₂ < finish := lt_of_le_of_ne ht₂.2 hfinishNe.symm
  have ht₁₂ : t₁ < t₂ := by
    rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · exact hlt
    · subst t₂
      exact (h12Ne rfl).elim
    · have hrev := hmono' ht₂ ht₁ hgt
      linarith
  have hclock₁ : clockAt P V (curve t₁) = clockAt P V (curve start) + q * δ := by
    dsimp [θ] at hθ₁
    calc
      clockAt P V (curve t₁) = q * (q * clockAt P V (curve t₁)) := by
        rw [← mul_assoc, hq2, one_mul]
      _ = q * (q * clockAt P V (curve start) + δ) := congrArg (fun x : ℝ => q * x) hθ₁
      _ = clockAt P V (curve start) + q * δ := by
        rw [mul_add, ← mul_assoc, hq2, one_mul]
  have hclock₂ : clockAt P V (curve t₂) = clockAt P V (curve finish) - q * δ := by
    dsimp [θ] at hθ₂
    calc
      clockAt P V (curve t₂) = q * (q * clockAt P V (curve t₂)) := by
        rw [← mul_assoc, hq2, one_mul]
      _ = q * (q * clockAt P V (curve finish) - δ) := congrArg (fun x : ℝ => q * x) hθ₂
      _ = clockAt P V (curve finish) - q * δ := by
        rw [mul_sub, ← mul_assoc, hq2, one_mul]
  have hclock₁' : clockAt P V (curve t₁) =
      clockAt P V (curve start) + q * Δ / κ := by
    rw [hclock₁]
    dsimp [δ]
    ring
  have hclock₂' : clockAt P V (curve t₂) =
      clockAt P V (curve finish) - q * Δ / κ := by
    rw [hclock₂]
    dsimp [δ]
    ring
  refine ⟨t₁, t₂, ht₁start, ht₁₂, ht₂finish, ?_, ?_⟩
  · simpa [q, σ, wS, wF, κ] using hclock₁'
  · simpa [q, σ, wS, wF, κ] using hclock₂'

end Hilbert16.PowerAnnuli
