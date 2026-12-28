import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledFringeLeading
import Hilbert16.CleanRoom.Calculus.ScheduledFringePhase
import Hilbert16.CleanRoom.Calculus.ScheduledFringeRoom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerBarrier
/-! # Cutoff logarithms above the fourth power threshold

At a large earlier reference the loss of one speed in the
leading scale is harmless, since the current speed is eventually
bounded by the square of its reference logarithm.
Source: `02-flags.tex:305–336`, `03-separation.tex:959–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

private theorem largeReference {f r g D δ : ℝ} (pos : 0 < δ) (bound : 0 < D)
    (one : 1 ≤ f) (large : D + Real.exp 1 / δ ≤ f) (quad : r ≤ f ^ 2)
    (huge : f ^ 4 ≤ g) :
    Real.exp 1 * r * f ≤ δ * (g - D) := by
  have f0 := zero_le_one.trans one
  have check : D + Real.exp 1 / δ * (r * f) ≤ g := by
    calc
      _ ≤ D * f ^ 3 + Real.exp 1 / δ * (f ^ 2 * f) :=
        add_le_add (le_mul_of_one_le_right bound.le (one_le_pow₀ one))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right quad f0) (by positivity))
      _ = (D + Real.exp 1 / δ) * f ^ 3 := by ring
      _ ≤ f * f ^ 3 := mul_le_mul_of_nonneg_right large (by positivity)
      _ ≤ g := by linarith
  rw [div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ pos] at check
  linarith

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {j q : Fin m}

set_option maxHeartbeats 1800000 in
theorem fringeLarge (A : ControlledPacketTests F b R ι) (j q : Fin m) :
    ∃ H, CommonFar A H ∧ ∀ i s (z : ℂ) M, H.Ready (A.test i).path z.re →
      let T := A.test i
      FringePhase T.geometry s j q z.re M → 1026 ≤ M →
      (T.geometry.room s j).good z.re ≤ signedHeight s z →
      signedHeight s z ≤ (T.geometry.room s j).good z.re + 256 / T.path.rate j z.re ^ 2 →
      ∀ r, r ∉ Set.range F.freeNode → (∀ l, l < q → F.coefficient r l = 0) →
        T.path.referenceLog j z.re ^ 4 ≤ T.path.referenceLog r z.re →
        T.path.referenceLog j z.re - (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
          ((T.geometry.determination s q).logarithm r z).re := by
  obtain ⟨δ, pos, coef⟩ := exists_coefficient_tail_tolerance F.coefficient
  obtain ⟨t, high, sq⟩ := exists_polylog_speed_quadratic_threshold A.commonBound 1 A.polylogBound
    A.commonBound_positive zero_lt_one
  obtain ⟨H, ch, late⟩ := controlledFamily_lateFloors A (max t (A.commonBound + Real.exp 1 / δ))
    (by positivity : 0 < δ / (2 * Real.exp 2) ^ 2)
  obtain ⟨J, cj, time⟩ := bandClockThreshold A 0
  refine ⟨⟨H.comparisons ++ J.comparisons⟩, ch.append cj, ?_⟩
  intro i s z M ready T phase big low width r dep clean huge
  obtain ⟨rh, rj⟩ := (RateThreshold.ready_append H J).mp ready
  have clock := time i z.re phase.past rj
  have inside := (phase.room low width).1
  rw [atHeight_signedHeight] at inside
  obtain ⟨err, large, _⟩ := late i z.re (T.geometry.path_start.trans_lt phase.past) rh
  have small := (le_div_iff₀ (by positivity : 0 < (2 * Real.exp 2) ^ 2)).mp
    ((A.geometry_error_bound i z.re (T.cut_le_re_of_mem_room inside)).trans err)
  rw [mul_comm] at small
  have bound := fringeLeading phase big low width clock.ordered (clock.strip inside) pos small coef dep clean
  let f := T.path.referenceLog j z.re
  have far : t ≤ f := (le_max_left _ _).trans (large j).1
  have four := high.trans far
  have one : 1 ≤ f := by linarith
  have log : 1 ≤ 1 + Real.log f := le_add_of_nonneg_right (Real.log_nonneg one)
  have f0 := zero_le_one.trans one
  have speed := phase.positive j
  have upper : T.path.rate j z.re ≤ A.commonBound * f * (1 + Real.log f) ^ A.polylogBound :=
    (T.geometry.real_rate_bounds s j j z.re (phase.started j)).2.trans
      (mul_le_mul (mul_le_mul_of_nonneg_right (A.geometry_bound i) f0)
        (pow_le_pow_right₀ log (A.polylog_bound i)) (pow_nonneg (zero_le_one.trans log) _)
        (mul_nonneg A.commonBound_positive.le f0))
  have quad : T.path.rate j z.re ≤ f ^ 2 := by linarith [sq _ _ far upper]
  have pay := largeReference pos A.commonBound_positive one ((le_max_right _ _).trans (large j).1) quad huge
  exact sub_le_iff_le_add.mpr ((mul_le_mul_iff_right₀ (mul_pos (Real.exp_pos _) speed)).mp (pay.trans bound))

#print axioms fringeLarge

end Hilbert16.CleanRoom.Route
