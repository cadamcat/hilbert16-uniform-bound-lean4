import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LeftSlackTwoPath
import Hilbert16.CleanRoom.Calculus.OwnPathEstimates
import Hilbert16.CleanRoom.Calculus.ReadyRay
import Hilbert16.CleanRoom.Calculus.Targets
/-! # The consecutive floor on served analytic trials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Hilbert16.Blueprint

variable {m n n₁ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₁ : Space n₁}
  {R : PacketRequest m n k b} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}

/-- The reference trials give one numerical threshold ensuring the
consecutive floor after the served starts. The threshold is read at the
earlier physical column, and the two families may use different backgrounds.
Source: `02-flags.tex:288–336,429–487`; `04-calculus.tex:46–77,795–855`. -/
theorem exists_floor_of_servedTrials (reference : ControlledPacketTests F b₁ R₁ ι)
    (served : ControlledPacketTests F b R ι) (shape : LeftSlack.BlockShape F)
    (same : ∀ i, (served.test i).path.freeLog = (reference.test i).path.freeLog) :
    ∃ gate : RateThreshold m, CommonFar reference gate ∧
      ∀ i start, (reference.test i).workingAnchor - R₁.backstep < start →
        start ≤ (served.test i).geometry.commonStart →
        gate.Ready (reference.test i).path start →
        ∀ u, (served.test i).geometry.commonStart < u →
          (LeftSlack.consecutiveFloor m).Ready (served.test i).path u := by
  have refBound (i : ι) (u : ℝ) (j : Fin m) (past : (reference.test i).geometry.commonStart < u) :
      |(reference.test i).path.referenceBackground u j| ≤ max reference.commonBound served.commonBound := by
    rw [(reference.test i).geometry_backstep] at past
    have bound := reference_jet_le reference i past j (a := 0) (Nat.zero_le _)
    change ‖((reference.test i).path.referenceBackground u j : ℂ)‖ ≤ reference.commonBound at bound
    rw [Complex.norm_real, Real.norm_eq_abs] at bound
    exact bound.trans (le_max_left _ _)
  have servedBound (i : ι) (u : ℝ) (j : Fin m) (past : (served.test i).geometry.commonStart < u) :
      |(served.test i).path.referenceBackground u j| ≤ max reference.commonBound served.commonBound := by
    rw [(served.test i).geometry_backstep] at past
    have bound := reference_jet_le served i past j (a := 0) (Nat.zero_le _)
    change ‖((served.test i).path.referenceBackground u j : ℂ)‖ ≤ served.commonBound at bound
    rw [Complex.norm_real, Real.norm_eq_abs] at bound
    exact bound.trans (le_max_right _ _)
  obtain ⟨floor, commonFloor, transfer⟩ := LeftSlack.far_reads (A := reference) (A' := served)
    shape same refBound servedBound (LeftSlack.consecutiveFloor m) LeftSlack.consecutiveFloor_rateGap
  obtain ⟨gate, common, ray⟩ := CommonFar.exists_readyRay reference (far := floor) commonFloor
  refine ⟨gate, common, fun i start inReference before ready u past => ?_⟩
  have later := before.trans past.le
  have pastReference : (reference.test i).geometry.commonStart < u := by
    rw [(reference.test i).geometry_backstep]
    exact inReference.trans_le later
  exact transfer i u pastReference past (ray i start inReference ready u later)

#print axioms exists_floor_of_servedTrials

end Hilbert16.CleanRoom.PositiveAnalytic
