import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledFringeDisc
import Hilbert16.CleanRoom.Calculus.ScheduledFringeGate
import Hilbert16.CleanRoom.Calculus.ScheduledFringeLog
import Hilbert16.CleanRoom.Calculus.ScheduledFringePhase
import Hilbert16.CleanRoom.Calculus.ScheduledFringeRaw
import Hilbert16.CleanRoom.Calculus.ScheduledFringeSource
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Separation.RateDefects
/-! # Growth and defect at the same numerical threshold

Choose the phase margin after the loss in the logarithms.
The same small parameter pays the raw growth and the clock.
Source: `03-separation.tex:959–1058,1335–1374`, `04-calculus.tex:455–489`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {j q : Fin m} {c : ℝ}

set_option maxHeartbeats 1500000 in
theorem fringePrices (B : DifferentiatedPacketBounds A E) (rates : CommonFar A A.threshold)
    (next : j.val + 1 = q.val) (angles : ∀ l, R.maximumJoinEpsilon l ≤ 1) (pos : 0 < c) :
    ∃ H, CommonFar A H ∧ ∀ i s (z : ℂ), (A.test i).geometry.commonStart < z.re →
      H.Ready (A.test i).path z.re →
      let T := A.test i
      fringeFloor T.geometry s j q z.re ≤ signedHeight s z →
      signedHeight s z ≤ (T.geometry.room s j).good z.re + 256 / T.path.rate j z.re ^ 2 →
      ∀ α : Space q.val, (s, (⟨q.castSucc, α⟩ : PacketLabel m)) ∈ R.labels →
      ∀ w ∈ R.derivatives,
      let f := ((E i).raw s ⟨q.castSucc, α⟩).jet w
      |z.im| ≤ 1 ∧ ContDiffAt ℝ 1 f z ∧ ‖f z‖ ≤ Real.exp (c * T.path.joinCost j z.re / 128) ∧
        (fringeFloor T.geometry s j q z.re < signedHeight s z →
        ‖pathDefect f z‖ ≤ Real.exp (-(c * T.path.joinCost j z.re)) *
          (((B.sourceCount : ℝ) * B.constant) * Real.exp (-z.re))) := by
  obtain ⟨L, H, ch, logs⟩ := fringeLog B rates next
  have large := B.constant_positive
  have precision := B.sourcePrecision_positive
  let δ := c / (256 * B.constant)
  let a := B.sourcePrecision * B.sourcePrecision * Real.exp (-L)
  let M := max 1026 ((c + δ) / a)
  have a0 : 0 < a := by unfold a; positivity
  have d0 : 0 < δ := by unfold δ; positivity
  have big : 1026 ≤ M := le_max_left _ _
  have pay : c + δ ≤ B.sourcePrecision * B.sourcePrecision * (Real.exp (-L) * M) := by
    have le : (c + δ) / a ≤ M := le_max_right _ _
    rw [← mul_assoc, mul_comm _ M]
    exact (div_le_iff₀ a0).mp le
  obtain ⟨J, cj, gate⟩ := fringeGate B rates next angles d0 (by linarith : 0 ≤ M)
  obtain ⟨N, cn, time⟩ := bandClockThreshold A 0
  have base : CommonFar A B.threshold := by
    intro e he
    obtain ⟨x, hx, eq⟩ := B.threshold_expressions e he
    rw [eq]
    exact rates x hx
  refine ⟨⟨H.comparisons ++ J.comparisons ++ N.comparisons ++ B.threshold.comparisons⟩,
    ((ch.append cj).append cn).append base, ?_⟩
  intro i s z past ready T edge width α label w hw f
  obtain ⟨r₁, rb⟩ := (RateThreshold.ready_append _ B.threshold).mp ready
  obtain ⟨r₀, rn⟩ := (RateThreshold.ready_append _ N).mp r₁
  obtain ⟨rh, rj⟩ := (RateThreshold.ready_append H J).mp r₀
  have level := gate i z.re past rj
  have phase := level.phase s
  have low : (T.geometry.room s j).good z.re ≤ signedHeight s z := by
    rw [fringeFloor_eq _ _ next past] at edge
    exact (le_add_of_nonneg_right ((T.geometry.room s j).collar_positive _ (phase.started j)).le).trans edge
  have clock := time i z.re past rn
  have hit := (level.room low width).1
  obtain ⟨smooth, growth⟩ := fringeRaw B i α label w hw rb level low width
  refine ⟨clock.strip hit.1, smooth, growth.trans_eq ?_, fun above => fringeSource B level above width
    (logs i s z M rh phase big low width) pay rb α label w hw⟩
  congr 1
  unfold δ T
  field_simp
  <;> ring

#print axioms fringePrices

end Hilbert16.CleanRoom.Route
