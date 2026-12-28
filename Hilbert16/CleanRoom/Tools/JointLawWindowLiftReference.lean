import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.EarlierAnchor
import Hilbert16.CleanRoom.Calculus.EarlierFamilyTests
import Hilbert16.CleanRoom.Calculus.ExactAnchors
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.LeftSlackControl
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.LeftSlackOneFamily
import Hilbert16.CleanRoom.Calculus.OrderCeilings
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawDepthPositive
import Hilbert16.CleanRoom.Tools.JointLawLiftThinnerFamily
import Hilbert16.CleanRoom.Tools.JointLawServedLift
import Hilbert16.CleanRoom.Tools.JointLawTrackedLift
import Hilbert16.RequestRooms.AngularRooms
/-! # The prepared comparison family for a bounded tracked lift -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C}
  {near : Set (ComplexSpace n)} {R W : PacketRequest m n k b} {ι : Type}

/-- The selected comparison family keeps the free and ordinary functions,
physical cuts and usable points of the original tests. Its first edges can
be compared with the wider bounded trials.
Source: `02-flags.tex:305–336,581–634`; `04-calculus.tex:46–77,795–817`. -/
structure WindowLiftReference (depth : RayDepth V.chart) (A : ControlledPacketTests F b W ι)
    (carried : V.Carries A) {s : ℝ} (s0 : 0 < s) where
  family : ControlledPacketTests F b (JointGrowth.withBackstep W s s0) ι
  path : ∀ i, (family.test i).path = ((testsAtEarlier A carried.tunedRules s0).test i).path
  ordinary : ∀ i, (family.test i).ordinary = (A.test i).ordinary
  anchor : ∀ i, (family.test i).workingAnchor = (A.test i).workingAnchor - W.backstep + s
  cut : ∀ i, (family.test i).workingAnchor - s = (A.test i).workingAnchor - W.backstep
  usable : ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 ≤ signedHeight sign z →
    z ∈ usablePacketBand (family.test i) sign j
  carried : V.Carries family
  angular : family.InAngularRooms
  explicit : ∀ i, ExplicitPath (family.test i).path ((family.test i).workingAnchor - s)
  thin : SlackThinRooms depth family
  floor : FloorAfterStarts family

/-- Clip only the reading window, obtain positive depth at the prepared
columns, then use the existing thin first rooms without imposing small
jets on the full forward family.
Source: `02-flags.tex:305–336,581–634`; `04-calculus.tex:46–77,795–817`. -/
theorem exists_windowLiftReference (S : RoomService V near) {depth : RayDepth V.chart} {ceiling : ℕ → Fin m → ℝ}
    (serve : ∀ R' : PacketRequest m n k b, BelowCeilings ceiling R' →
      ServesRoomsIn V.chart V.mark V.order V.power near depth R') (anchors : PacketRegimeWitness C₀)
    (R : PacketRequest m n k b) (within : R.ordinary.larger ⊆ near) (below : BelowCeilings ceiling R)
    {minimum : ℝ} :
    ∃ (jets : ℕ) (s : ℝ) (s0 : 0 < s), minimum < s ∧
      ∀ {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι) (carried : V.Carries A),
        jets ≤ W.jetOrder → jets ≤ W.taylorOrder → W.ordinary.larger ⊆ R.ordinary.smaller → A.InAngularRooms →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - W.backstep)) → FloorAfterStarts A →
        Nonempty (WindowLiftReference depth A carried s0) := by
  obtain ⟨jets, d, d0, depthPos⟩ := exists_depthPositive S serve anchors R within below
  let s := max (minimum + 1) (d + 1)
  have s0 : 0 < s := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  refine ⟨jets, s, s0, (lt_add_one minimum).trans_le (le_max_left _ _),
    fun {W} {ι} A carried jet taylor boxes angular explicit floor => ?_⟩
  let A₁ := testsAtEarlier A carried.tunedRules s0
  have cut₁ (i : ι) : (A₁.test i).workingAnchor - s = (A.test i).workingAnchor - W.backstep :=
    testAtEarlier_cut (A.test i) s0
  have carried₁ : V.carrier.Carries A₁ :=
    { tuned := fun i => (explicitRulesTo_earlier (carried.tuned i) (earlierAnchor_late (A.test i) s0)).mono (cut₁ i).ge
      side_power := carried.side_power
      references := fun i t late => carried.references i t (by rwa [← cut₁ i])
      taylor := testsAtEarlier_taylor A carried.tunedRules s0 carried.taylor }
  have angular₁ : AngularRoomsBesideWidths A₁ := by
    obtain ⟨p, weight, held⟩ := angular
    exact ⟨p, weight, fun i => let ⟨eps, side, _, power, first⟩ := held i; ⟨eps, side, power, first⟩⟩
  have explicit₁ (i : _) : ExplicitPath (A₁.test i).path ((A₁.test i).workingAnchor - s) := by
    rw [cut₁ i]
    exact (explicit i).earlier (earlierAnchor_late (A.test i) s0)
  have floor₁ : FloorAfterStarts A₁ := fun i v late =>
    (testAtEarlier_ready_iff (A.test i) s0 (fun e he => (LeftSlack.consecutiveFloor_rateGap e he).clockFree) v).2
      (floor i v late)
  obtain ⟨Θ, commonΘ, positiveΘ⟩ := depthPos A₁ jet taylor (V.carrier_carries.mp carried₁) explicit₁ boxes
  have short : d < s := (lt_add_one d).trans_le (le_max_right _ _)
  let shape : LeftSlack.BlockShape F := LeftSlack.blockShape_of_saturated anchors.flag_saturated
  obtain ⟨H, commonH, slack⟩ := LeftSlack.far_ready_before short (LeftSlack.back_consecutive shape d0 short floor₁) Θ commonΘ
  have positive (i : _) (u : ℝ) (past : (A₁.test i).workingAnchor ≤ u) (ready : H.Ready (A₁.test i).path u) :
      0 < depth.value (A₁.test i).path.freeLog u (packetRealSourcePath (A₁.test i) u) := by
    have tune := (A₁.test i).working_anchor_after_tuning
    have back : (A₁.test i).geometry.commonStart = (A₁.test i).workingAnchor - s := (A₁.test i).geometry_backstep
    exact positiveΘ i u (tune.trans past) (by linarith) (slack i u past ready)
  obtain ⟨A₂, tests, _, _, keeps, sides, _, carried₂, angular₂, thin, _⟩ :=
    exists_liftThinnerFamily depth shape A₁ angular₁ carried₁ floor₁ commonH positive
  refine ⟨⟨A₂, fun i => (tests i).1, fun i => (tests i).2.1, fun i => (tests i).2.2.1,
    fun i => ?_, fun i sign j z held above => ?_, V.carrier_carries.mp carried₂, angular₂, fun i => ?_, thin,
    fun i v late => ?_⟩⟩
  · rw [(tests i).2.2.1, cut₁ i]
  · exact ⟨keeps i sign j z held.1 above held.2, by rw [sides]; exact held.2⟩
  · rw [(tests i).1, (tests i).2.2.1]
    exact explicit₁ i
  · rw [(tests i).1]
    rw [(tests i).2.2.2] at late
    exact floor₁ i v late

#print axioms exists_windowLiftReference

end Hilbert16.CleanRoom.JointGrowth
