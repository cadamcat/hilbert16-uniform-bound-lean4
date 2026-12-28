import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.TerminalLocalLateral
import Hilbert16.CleanRoom.Calculus.TerminalShortBarrier
import Hilbert16.CleanRoom.Calculus.TerminalShortWindows
import Hilbert16.Separation.Pending.WindowBarrierBound
/-! # Terminal limits from ordinary windows chosen for the accuracy -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Separation

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

private theorem terminalLocal_value_lt (A : ControlledTerminalFamily V p ell a last)
    (B : TerminalCauchyWindows A) (c : ℂ) {r δ ηp ηm ε : ℝ}
    (r0 : 0 < r) (r1 : r ≤ 1) (δ0 : 0 < δ) (δp : δ < Real.pi / 4) (ηp0 : 0 < ηp) (ηm0 : 0 < ηm)
    (up : ∀ᶠ q in atTop, ∀ u, |u - A.anchor q| ≤ r →
      ‖A.corrected q (atHeight true u (((A.isolated q).narrowing.geometry.room true p).good u)) - c‖ ≤ ηp)
    (down : ∀ᶠ q in atTop, ∀ u, |u - A.anchor q| ≤ r →
      ‖A.corrected q (atHeight false u (((A.isolated q).narrowing.geometry.room false p).good u)) - c‖ ≤ ηm)
    (z : ℕ → ℂ) (inside : ∀ q, z q ∈ A.domain q) (column : ∀ q, (z q).re = A.anchor q)
    (flat : ∀ q, ((Real.log ηp - Real.log ηm) / (Real.pi - 2 * δ)) * (A.coordinate q (z q)).im = 0)
    (small : Real.exp ((Real.log ηp + Real.log ηm) / 2 +
      |(Real.log ηp - Real.log ηm) / (Real.pi - 2 * δ)| * (2 * δ)) < ε) :
    ∀ᶠ q in atTop, ‖A.value q (z q) - c‖ < ε := by
  let κ : ℝ := 1 / 2
  have κ0 : 0 < κ := by norm_num [κ]
  have κp : κ * (Real.pi / 2 + δ) < Real.pi / 2 := by dsimp [κ]; linarith [Real.pi_pos]
  obtain ⟨dist, distFar, comp⟩ := terminalShortWindow_bound A B c r0 r1
  have major := comp δ0 δp κ0 κp ηp0 ηm0 up down
  let β := (Real.log ηp - Real.log ηm) / (Real.pi - 2 * δ)
  let γ := (Real.log ηp + Real.log ηm) / 2 + |β| * (2 * δ)
  let K := max 0 ((Real.log (B.correctedBound + ‖c‖) - (γ - |β| * (Real.pi / 2 + δ))) /
    Real.cos (κ * (Real.pi / 2 + δ)))
  have expZero : Tendsto (fun q => Real.exp (-(κ * dist q))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (distFar.const_mul_atTop κ0)
  have barrierLimit : Tendsto (fun q => Real.exp (γ + 2 * K * Real.exp (-(κ * dist q))))
      atTop (𝓝 (Real.exp γ)) := by
    have sum := (expZero.const_mul (2 * K)).const_add γ
    simpa only [Function.comp_def, mul_zero, add_zero] using Real.continuous_exp.continuousAt.tendsto.comp sum
  have leftFar : Tendsto A.left atTop atTop := by
    apply tendsto_atTop.mpr
    intro x
    filter_upwards [A.anchors_far.eventually_ge_atTop (x + A.backstep)] with q anchor
    exact (by linarith : x ≤ A.anchor q - A.backstep).trans (A.left_backstep q)
  have correctionLimit : Tendsto (fun q => B.correctionConstant * Real.exp (-A.left q)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp leftFar).const_mul B.correctionConstant
  have totalLimit : Tendsto (fun q => B.correctionConstant * Real.exp (-A.left q) +
      Real.exp (γ + 2 * K * Real.exp (-(κ * dist q)))) atTop (𝓝 (Real.exp γ)) := by
    simpa only [zero_add] using correctionLimit.add barrierLimit
  filter_upwards [major, totalLimit.eventually (eventually_lt_nhds small)] with q bound done
  have memWindow : z q ∈ A.shortWindow r q := ⟨inside q, by simp [column q, r0]⟩
  have corrected := bound (z q) (subset_closure memWindow) (column q)
  have formula :
      windowMajorant δ κ ηp ηm (B.correctedBound + ‖c‖)
        ((A.coordinate q (z q)).re - dist q) ((A.coordinate q (z q)).re + dist q) (A.coordinate q (z q)) =
        γ + 2 * K * Real.exp (-(κ * dist q)) := by
    unfold windowMajorant
    change γ + β * (A.coordinate q (z q)).im + K *
      (Real.exp (-κ * ((A.coordinate q (z q)).re - ((A.coordinate q (z q)).re - dist q))) +
        Real.exp (-κ * (((A.coordinate q (z q)).re + dist q) - (A.coordinate q (z q)).re))) = _
    rw [show β * (A.coordinate q (z q)).im = 0 from flat q, add_zero, sub_sub_cancel, add_sub_cancel_left, neg_mul]
    ring
  rw [formula] at corrected
  have hcor : ‖A.value q (z q) - A.corrected q (z q)‖ ≤ B.correctionConstant * Real.exp (-A.left q) := by
    rw [norm_sub_rev]
    exact B.correction_bound q (z q)
  have normSplit := norm_add_le (A.value q (z q) - A.corrected q (z q)) (A.corrected q (z q) - c)
  rw [sub_add_sub_cancel] at normSplit
  exact normSplit.trans_lt ((add_le_add hcor corrected).trans_lt done)

private theorem exists_smallAngularSlack (ηp ηm : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi / 4 ∧
      |(Real.log ηp - Real.log ηm) / (Real.pi - 2 * δ)| * (2 * δ) < Real.log 2 := by
  let g (δ : ℝ) := |(Real.log ηp - Real.log ηm) / (Real.pi - 2 * δ)| * (2 * δ)
  have denominator : ContinuousAt (fun δ : ℝ => Real.pi - 2 * δ) 0 :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt
  have divider := (continuousAt_const (y := Real.log ηp - Real.log ηm)).div denominator (by simp [Real.pi_ne_zero])
  have cont : ContinuousAt g 0 := divider.abs.mul (continuous_const.mul continuous_id).continuousAt
  have ln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨ρ, ρ0, close⟩ := Metric.continuousAt_iff.mp cont _ ln2
  let δ := min (Real.pi / 8) (ρ / 2)
  have δ0 : 0 < δ := lt_min (by positivity) (half_pos ρ0)
  have δp : δ < Real.pi / 4 :=
    (min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
  have near : dist δ 0 < ρ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos δ0]
    exact (min_le_right _ _).trans_lt (half_lt_self ρ0)
  have estimate := close near
  have zero : g 0 = 0 := by simp [g]
  rw [zero, Real.dist_eq, sub_zero] at estimate
  exact ⟨δ, δ0, δp, (le_abs_self (g δ)).trans_lt estimate⟩

/-- Each lateral coefficient gives the real limit at the sampled columns
using ordinary control on windows chosen for the accuracy. -/
theorem terminalLocal_real_limit (A : ControlledTerminalFamily V p ell a last)
    (B : TerminalCauchyWindows A) (t : Space n) (window : TerminalLocalOrdinaryWindow A t) (sign : Bool) :
    Tendsto (fun q => A.value q (A.anchor q)) atTop (𝓝 (A.coefficient sign t)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε ε0
  let c := A.coefficient sign t
  let M := B.correctedBound + ‖c‖
  have M0 : 0 < M := add_pos_of_pos_of_nonneg B.correctedBound_positive (norm_nonneg _)
  let η := (ε / 8) ^ 2 / M
  have η0 : 0 < η := div_pos (sq_pos_of_pos (by linarith)) M0
  obtain ⟨r, r0, r1, lateral⟩ := terminalLocal_lateral_limits A B t window η0
  let ηp := if sign then η else M
  let ηm := if sign then M else η
  have ηp0 : 0 < ηp := by
    cases sign
    · exact M0
    · exact η0
  have ηm0 : 0 < ηm := by
    cases sign
    · exact η0
    · exact M0
  have bothBounded : ∀ᶠ q in atTop, ∀ (s : Bool) u, |u - A.anchor q| ≤ r →
      ‖A.corrected q (atHeight s u (((A.isolated q).narrowing.geometry.room s p).good u)) - c‖ ≤ M := by
    filter_upwards [B.lateral_covered] with q covered s u near
    have bounded := B.corrected_bound q _ (closure_mono inter_subset_left (covered s u (near.trans r1)))
    exact (norm_sub_le _ _).trans (add_le_add bounded le_rfl)
  have up : ∀ᶠ q in atTop, ∀ u, |u - A.anchor q| ≤ r →
      ‖A.corrected q (atHeight true u (((A.isolated q).narrowing.geometry.room true p).good u)) - c‖ ≤ ηp := by
    cases sign
    · exact bothBounded.mono fun q read => read true
    · exact lateral.mono fun q read => read true
  have down : ∀ᶠ q in atTop, ∀ u, |u - A.anchor q| ≤ r →
      ‖A.corrected q (atHeight false u (((A.isolated q).narrowing.geometry.room false p).good u)) - c‖ ≤ ηm := by
    cases sign
    · exact lateral.mono fun q read => read false
    · exact bothBounded.mono fun q read => read false
  obtain ⟨δ, δ0, δp, angular⟩ := exists_smallAngularSlack ηp ηm
  have prod : ηp * ηm = (ε / 8) ^ 2 := by
    have base : η * M = (ε / 8) ^ 2 := div_mul_cancel₀ _ M0.ne'
    cases sign
    · simpa [ηp, ηm, mul_comm M η] using base
    · exact base
  have logs : (Real.log ηp + Real.log ηm) / 2 = Real.log (ε / 8) := by
    rw [← Real.log_mul ηp0.ne' ηm0.ne', prod, Real.log_pow]
    ring
  have small : Real.exp ((Real.log ηp + Real.log ηm) / 2 +
      |(Real.log ηp - Real.log ηm) / (Real.pi - 2 * δ)| * (2 * δ)) < ε := by
    rw [logs, Real.exp_add, Real.exp_log (by linarith : 0 < ε / 8)]
    have expLt := Real.exp_lt_exp.mpr angular
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at expLt
    nlinarith
  have left (q : ℕ) : A.left q < A.anchor q := by linarith [A.window_room q]
  have values := terminalLocal_value_lt A B c r0 r1 δ0 δp ηp0 ηm0 up down
    (fun q => (A.anchor q : ℂ)) (fun q => B.ray_covered q _ (left q)) (by simp)
    (fun q => by rw [B.coordinate_real q _ (left q), mul_zero]) small
  exact eventually_atTop.mp (by simpa only [dist_eq_norm, c] using values)

/-- Both lateral values and the inner limit at the sampled columns follow
from the local ordinary window. -/
theorem terminalLocal_window_limits (A : ControlledTerminalFamily V p ell a last)
    (B : TerminalCauchyWindows A) (t : Space n) (window : TerminalLocalOrdinaryWindow A t) :
    TerminalWindowLimits A t := by
  have real := terminalLocal_real_limit A B t window
  have equal := tendsto_nhds_unique (real true) (real false)
  refine ⟨real, fun z inside column => Metric.tendsto_atTop.mpr ?_⟩
  intro ε ε0
  let η := ε / 2
  have η0 : 0 < η := half_pos ε0
  obtain ⟨r, r0, r1, lateral⟩ := terminalLocal_lateral_limits A B t window η0
  have up := lateral.mono fun q read => read true
  have down : ∀ᶠ q in atTop, ∀ u, |u - A.anchor q| ≤ r →
      ‖A.corrected q (atHeight false u (((A.isolated q).narrowing.geometry.room false p).good u)) -
        A.coefficient true t‖ ≤ η := by
    filter_upwards [lateral] with q read u around
    rw [equal]
    exact read false u around
  have δ0 : 0 < Real.pi / 8 := by positivity
  have δp : Real.pi / 8 < Real.pi / 4 := by linarith [Real.pi_pos]
  have flat (q : ℕ) : ((Real.log η - Real.log η) / (Real.pi - 2 * (Real.pi / 8))) *
      (A.coordinate q (z q)).im = 0 := by simp
  have small : Real.exp ((Real.log η + Real.log η) / 2 +
      |(Real.log η - Real.log η) / (Real.pi - 2 * (Real.pi / 8))| * (2 * (Real.pi / 8))) < ε := by
    simp only [sub_self, zero_div, abs_zero, zero_mul, add_zero]
    rw [show (Real.log η + Real.log η) / 2 = Real.log η by ring, Real.exp_log η0]
    exact half_lt_self ε0
  have values := terminalLocal_value_lt A B (A.coefficient true t) r0 r1 δ0 δp η0 η0 up down z inside column flat small
  exact eventually_atTop.mp (by simpa only [dist_eq_norm] using values)

#print axioms terminalLocal_real_limit
#print axioms terminalLocal_window_limits

end Hilbert16.Separation
