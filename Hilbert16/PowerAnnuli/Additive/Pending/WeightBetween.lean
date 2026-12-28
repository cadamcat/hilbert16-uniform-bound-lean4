import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.LogBase
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalAnnuli.ReparamIcc
/-!
# Weights along a subarc lie between the end weights
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/- Proof sketch. Along the subarc the clock `t ↦ clockAt P V (curve t)` has derivative
`P.clockVelocity (…) ≠ 0` at every point of `Icc start finish` (`chartAlong_hasDerivAt`,
`P.clock_nonzero`, `h.admissible`). By Darboux (`exists_hasDerivWithinAt_eq_of_gt_of_lt` /
`HasDerivWithinAt` sign constancy) the derivative has one sign, so the clock is strictly monotone
on `Icc start finish` (`strictMonoOn_of_deriv_pos` / `strictAntiOn_of_deriv_neg`); the amplitude
term `|A(p)|` is constant. Hence `weightAt = |A| · clock` lies between its end values. -/
/-- On a subarc the weight lies between its end values. -/
theorem subarc_weight_between {ε : ℝ} (N : AnnulusData P ε) {V : PolynomialVectorField}
    {curve : ℝ → Plane} {start finish : ℝ} (h : ScalarSubarc P V curve start finish)
    {t : ℝ} (ht : t ∈ Icc start finish) :
    min (weightAt N V (curve start)) (weightAt N V (curve finish)) ≤ weightAt N V (curve t) ∧
      weightAt N V (curve t) ≤ max (weightAt N V (curve start)) (weightAt N V (curve finish)) := by
  let θ : ℝ → ℝ := fun s => clockAt P V (curve s)
  let θ' : ℝ → ℝ := fun s =>
    P.clockVelocity (Fin.append (A.parameter V) (planeCoordinates (curve s)))
  have hθ : ∀ s ∈ Icc start finish, HasDerivAt θ (θ' s) s := by
    intro s hs
    obtain ⟨hτd, _⟩ := chartAlong_hasDerivAt P V h.degree curve s (h.solution s)
      (h.admissible s hs)
    simpa [θ, θ', clockAt, chartAlong] using hτd
  have hθ0 : ∀ s ∈ Icc start finish, θ' s ≠ 0 := by
    intro s hs
    exact P.clock_nonzero _ (h.admissible s hs)
  have hzero : ∀ s ∈ Icc start finish,
      HasDerivAt (fun _ : ℝ => (0 : ℝ)) (0 * θ' s) s := by
    intro s _
    simpa using hasDerivAt_const s (0 : ℝ)
  obtain ⟨_, hmono, _, _⟩ := clock_reparam_Icc h.ordered hθ hθ0 hzero
  have hbetween : min (θ start) (θ finish) ≤ θ t ∧
      θ t ≤ max (θ start) (θ finish) := by
    rcases hmono with hmono | hanti
    · have hstart : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
      have hfinish : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
      have hleft : θ start ≤ θ t := by
        rcases eq_or_lt_of_le ht.1 with rfl | hst
        · exact le_rfl
        · exact (hmono hstart ht hst).le
      have hright : θ t ≤ θ finish := by
        rcases eq_or_lt_of_le ht.2 with rfl | htf
        · exact le_rfl
        · exact (hmono ht hfinish htf).le
      exact ⟨le_trans (min_le_left _ _) hleft, le_trans hright (le_max_right _ _)⟩
    · have hstart : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
      have hfinish : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
      have hleft : θ t ≤ θ start := by
        rcases eq_or_lt_of_le ht.1 with rfl | hst
        · exact le_rfl
        · exact (hanti hstart ht hst).le
      have hright : θ finish ≤ θ t := by
        rcases eq_or_lt_of_le ht.2 with rfl | htf
        · exact le_rfl
        · exact (hanti ht hfinish htf).le
      exact ⟨le_trans (min_le_right _ _) hright, le_trans hleft (le_max_left _ _)⟩
  have hweight (s : ℝ) : weightAt N V (curve s) =
      |N.amplitude (A.parameter V)| * θ s := by
    simp [weightAt, logPowerWeight, θ, clockAt]
  have hmin : min (|N.amplitude (A.parameter V)| * θ start)
      (|N.amplitude (A.parameter V)| * θ finish) =
        |N.amplitude (A.parameter V)| * min (θ start) (θ finish) := by
    by_cases hsf : θ start ≤ θ finish
    · rw [min_eq_left (mul_le_mul_of_nonneg_left hsf (abs_nonneg _)), min_eq_left hsf]
    · have hfs : θ finish ≤ θ start := le_of_not_ge hsf
      rw [min_eq_right (mul_le_mul_of_nonneg_left hfs (abs_nonneg _)), min_eq_right hfs]
  have hmax : max (|N.amplitude (A.parameter V)| * θ start)
      (|N.amplitude (A.parameter V)| * θ finish) =
        |N.amplitude (A.parameter V)| * max (θ start) (θ finish) := by
    by_cases hsf : θ start ≤ θ finish
    · rw [max_eq_right (mul_le_mul_of_nonneg_left hsf (abs_nonneg _)), max_eq_right hsf]
    · have hfs : θ finish ≤ θ start := le_of_not_ge hsf
      rw [max_eq_left (mul_le_mul_of_nonneg_left hfs (abs_nonneg _)), max_eq_left hfs]
  constructor
  · rw [hweight start, hweight finish, hweight t, hmin]
    exact mul_le_mul_of_nonneg_left hbetween.1 (abs_nonneg _)
  · rw [hweight start, hweight finish, hweight t, hmax]
    exact mul_le_mul_of_nonneg_left hbetween.2 (abs_nonneg _)

end Hilbert16.PowerAnnuli
