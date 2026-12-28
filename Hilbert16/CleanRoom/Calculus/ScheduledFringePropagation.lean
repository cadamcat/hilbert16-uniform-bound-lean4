import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.ScheduledBandClock
import Hilbert16.CleanRoom.Calculus.ScheduledFringeColumn
import Hilbert16.CleanRoom.Calculus.ScheduledFringeColumns
import Hilbert16.CleanRoom.Calculus.ScheduledFringeDisc
import Hilbert16.CleanRoom.Calculus.ScheduledFringePrices
import Hilbert16.CleanRoom.Calculus.ScheduledFringeRates
import Hilbert16.CleanRoom.Calculus.ScheduledFringeTransfer
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Separation.RateDefects
/-! # Propagation of an isolated derivative estimate to the fringe

The collar estimate is used only one unit to the left of the
tested point. The loss of rate is a fixed numerical factor,
independent of the requested derivative order.
Source: `03-separation.tex:959–1058,1335–1374`, `04-calculus.tex:407–429,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {j q : Fin m} {c : ℝ} {J : RateThreshold m}

set_option maxHeartbeats 1800000 in
theorem fringePropagation (B : DifferentiatedPacketBounds A E) (rates : CommonFar A A.threshold)
    (shape : LeftSlack.BlockShape F)
    (explicit : ∀ i, ExplicitRulesTo (A.test i).path ((A.test i).workingAnchor - R.backstep))
    (empty : [] ∈ R.derivatives) (next : j.val + 1 = q.val)
    (angles : ∀ l, R.maximumJoinEpsilon l ≤ 1) (pos : 0 < c) (named : CommonFar A J) :
    ∃ H, CommonFar A H ∧ ∀ i s z, z ∈ ((A.test i).geometry.room s j).fringe →
      (A.test i).geometry.commonStart + 4 < z.re → H.Ready (A.test i).path z.re →
      ∀ α : Space q.val, (s, (⟨q.castSucc, α⟩ : PacketLabel m)) ∈ R.labels →
      ∀ w ∈ R.derivatives, ∀ D : ℝ, 1 ≤ D →
      let f := ((E i).raw s ⟨q.castSucc, α⟩).jet w
      let T := A.test i
      (∀ v ∈ (T.geometry.room s j).collar, z.re - 1 ≤ v.re → J.Ready T.path v.re →
        ‖f v‖ ≤ D * Real.exp (-c * T.path.joinCost j v.re)) →
      ‖f z‖ ≤ (D + 2) * Real.exp (-(c / 16) * T.path.joinCost j z.re) := by
  obtain ⟨G, cg, price⟩ := fringePrices B rates next angles pos
  have large := B.constant_positive
  obtain ⟨start, transfer⟩ := fringeTransfer (F := F)
    (by positivity : 0 ≤ (B.sourceCount : ℝ) * B.constant)
  obtain ⟨H, ch, column⟩ := fringeColumns B rates shape explicit empty j (angles j) start (named.append cg)
  refine ⟨H, ch, ?_⟩
  intro i s z hit late ready α label w hw D one f T collar
  obtain ⟨h, window⟩ := column i s z hit late ready
  refine transfer next h.positive pos.le (zero_le_one.trans one) hit ?_ ?_ ?_
  · intro u near
    have clock := (window u near).2.1
    exact ⟨clock.past, clock.late, h.room next near, (h.cost near).1⟩
  · intro v mem near
    have win := window v.re near
    exact collar v mem win.1 ((RateThreshold.ready_append J G).mp win.2.2).1
  intro v close edge
  have near : |v.re - z.re| ≤ fringeRadius T.path j z.re := (Complex.abs_re_le_norm (v - z)).trans close
  have win := window v.re near
  obtain ⟨strip, smooth, growth, decay⟩ := price i s v win.2.1.past
    ((RateThreshold.ready_append J G).mp win.2.2).2 edge (h.discHeight close) α label w hw
  obtain ⟨below, above⟩ := h.cost near
  refine ⟨strip, smooth, growth.trans ?_, fun beyond => (decay beyond).trans ?_⟩
  · refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le one)
    exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left above pos.le])
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left below pos.le])) (by positivity)

#print axioms fringePropagation

end Hilbert16.CleanRoom.Route
