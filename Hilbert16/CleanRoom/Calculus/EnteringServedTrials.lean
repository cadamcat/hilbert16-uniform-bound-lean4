import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.EnteringReadyWindows
import Hilbert16.CleanRoom.Calculus.EnteringRejoinReady
import Hilbert16.CleanRoom.Calculus.EnteringRejoinedTrials
import Hilbert16.CleanRoom.Calculus.TrialPlaces
/-! # Rejoined old trials through all ready entering points

The consecutive floor of the old trials follows from the reference
paths and bounded backgrounds. The trials can then be rejoined strictly
after a ready preparation column, with a prescribed reserve remaining
before the complex read. Source: `02-flags.tex:288–336,389–419,581–697`;
`03-separation.tex:91–124,149–172`; `04-calculus.tex:46–77,101–127`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {C : PacketCore Tag F n b} {R : PacketRequest m n₁ k b₁} {W : PacketRequest m n k b}
  {ι κ : Type} {A : ControlledPacketTests F b₁ R ι}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {power : ℝ}
  {near : Set (ComplexSpace n)} {order : ℕ} {X : FrameTrials C near order A}
  {pick : κ → ι}

/-- The consecutive floor of the reference is inherited by a family
with the same free logs and bounded real backgrounds on its worked ray. -/
theorem exists_floor_of_ready_starts {actual : ControlledPacketTests F b W κ}
    (start : κ → ℝ) (sameLog : ∀ a, (actual.test a).path.freeLog = (A.test (pick a)).path.freeLog)
    (started : ∀ a, start a ≤ (actual.test a).geometry.commonStart)
    (shape : LeftSlack.BlockShape F) :
    ∃ gate : RateThreshold m, CommonFar A gate ∧
      ∀ a, (A.test (pick a)).workingAnchor - R.backstep < start a →
        gate.Ready (A.test (pick a)).path (start a) →
        ∀ t, (actual.test a).geometry.commonStart < t →
          (LeftSlack.consecutiveFloor m).Ready (actual.test a).path t := by
  have realA (a : κ) (t : ℝ) (j : Fin m) (past : (A.test (pick a)).geometry.commonStart < t) :
      |(A.test (pick a)).path.referenceBackground t j| ≤ max A.commonBound actual.commonBound := by
    rw [(A.test (pick a)).geometry_backstep] at past
    have h := reference_jet_le A (pick a) past j (a := 0) (Nat.zero_le _)
    change ‖((A.test (pick a)).path.referenceBackground t j : ℂ)‖ ≤ A.commonBound at h
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)
  have realS (a : κ) (t : ℝ) (j : Fin m) (past : (actual.test a).geometry.commonStart < t) :
      |(actual.test a).path.referenceBackground t j| ≤ max A.commonBound actual.commonBound := by
    rw [(actual.test a).geometry_backstep] at past
    have h := reference_jet_le actual a past j (a := 0) (Nat.zero_le _)
    change ‖((actual.test a).path.referenceBackground t j : ℂ)‖ ≤ actual.commonBound at h
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans (le_max_right _ _)
  obtain ⟨floorGate, floorCommon, oldFloor⟩ := LeftSlack.far_reads (A := A.reindex pick)
    (A' := actual) shape sameLog realA realS (LeftSlack.consecutiveFloor m) LeftSlack.consecutiveFloor_rateGap
  obtain ⟨gate, common, ray⟩ := CommonFar.exists_readyRay A (far := floorGate) floorCommon
  refine ⟨gate, common, fun a past ready t after => ?_⟩
  have later := (started a).trans after.le
  have sourcePast : (A.test (pick a)).geometry.commonStart < t :=
    ((A.test (pick a)).geometry_backstep.trans_lt past).trans_le later
  exact oldFloor a t sourcePast after (ray (pick a) _ past ready t later)

end Hilbert16.CleanRoom
