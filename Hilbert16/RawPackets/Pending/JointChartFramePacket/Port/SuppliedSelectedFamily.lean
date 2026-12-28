import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedSelectedFamily
import Hilbert16.OneRateLayers.PathSupply.SuppliedFamilies
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Context
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Dispersal
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.FreeRuleStateData
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.JointGood
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Members
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.Seeds
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Port.SuppliedFamilies
/-! # Chart path supply in a chart frame: `SuppliedSelectedFamily`

The declarations of the chart path supply that read a chart dispersal, for a dispersal in a
chart frame (`FrameDispersal`). Source: `02-flags.tex:288–774`; `03-separation.tex:78–112`. -/

noncomputable section

namespace Hilbert16.RawPackets.FrameDispersal
open Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply Hilbert16.RawPackets
open Hilbert16.RawPackets.FramePathSupply

open Set Filter Hilbert16.Blueprint Hilbert16.RawPackets.FramePathSupply

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/- Proof sketch. `X.chart_bounds R ℕ I` (the plan has no comparisons, `X.plan_comparisons R`,
so `I.Covers (X.plan R).comparisons` is vacuous; the chart rooms are the last component of `hI`)
applied to `Ev` and its chart background
evaluations gives evaluations `Ev'` with family bounds `B`, the lifts of `Ev` and chart background
evaluations. Each member state `chartMemberState I Ev' B q` (PathSupply/Context.lean:110) is a
`PlannedFreeStateWithRooms X`: its evaluation `Ev' q` is a chart background evaluation, its test
`I.test q` is supplied with the lift of `Ev' q` (= the lift of `Ev q`), its path follows the free
rules, its request is the planned request `(X.plan R).working` (`⟨R, rfl⟩`), and its test has the
chart rooms (the last component of `hI`).
`hall` gives a history `h q` with exactly that state. Take `family := I`, `evaluation := Ev'`,
`bounds := B`, `history := h`; the request, the tests (`HEq.rfl`) and the lifts are read off the
member state, and `forward`, `clock_split`, `controls` (a choice from the `Nonempty`),
`anchors_far` and `rate` are the components of `hI`. `Exact` holds by the choice of `h`; the other
conclusions are `rfl`.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77. -/
/-- A supplied free-node family at a planned request is the family of a selected history family
of every availability containing all selected chart states at planned requests with explicit
free-node paths, with
each member state exactly its member.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77. -/
theorem exists_suppliedSelectedFamily (X : FrameDispersal E)
    (V : PacketAvailability X.core X.plan)
    (hall : ∀ s, JointGood X s → ∃ h, V.state h = s)
    (R : PacketRequest m n k b)
    (I : ControlledPacketTests F b (X.plan R).working ℕ)
    (Ev : ∀ q, PacketEvaluation X.core (I.test q)) (hI : SuppliedFreeFamily X I Ev)
    (hready : ∀ q, MemberReady X (I.test q)) :
    ∃ S : SelectedHistoryFamily V 2 (X.plan R).working,
      S.family = I ∧ S.Exact ∧ (∀ q, S.family.test q = I.test q) ∧
        S.family.threshold = I.threshold ∧ ∀ q, (S.evaluation q).lift = (Ev q).lift := by
  classical
  have hcov : I.Covers (X.plan R).comparisons := by
    intro e he
    rw [X.plan_comparisons R] at he
    cases he
  obtain ⟨Ev', ⟨B⟩, hEvLift, hEvBG⟩ :=
    X.chart_bounds R ℕ I hcov hI.2.2.2.2.2.2.2.2 Ev hI.1
  let memberState (q : ℕ) : PacketPathState X.core :=
    chartMemberState I Ev' B q
  have hmember (q : ℕ) : JointGood X (memberState q) := by
    refine ⟨⟨⟨?_, R, rfl⟩, ?_⟩, hready q⟩
    swap
    · change ChartTestRooms E (I.test q)
      exact hI.2.2.2.2.2.2.2.2 q
    constructor
    · constructor
      · change ChartFrameBackgroundEvaluation E X.regular (Ev' q)
        exact hEvBG q
      · change SuppliedTest E (I.test q) (Ev' q).lift
        rw [hEvLift q]
        exact hI.2.1 q
    · change FollowsFreeRules (I.test q).path
      exact hI.2.2.1 q
  let history : ℕ → V.History := fun q =>
    Classical.choose (hall (memberState q) (hmember q))
  have hhistory (q : ℕ) : V.state (history q) = memberState q :=
    Classical.choose_spec (hall (memberState q) (hmember q))
  let S : SelectedHistoryFamily V 2 (X.plan R).working :=
    { family := I
      evaluation := Ev'
      bounds := B
      history := history
      request := fun q => by
        rw [hhistory q]
        rfl
      tests := fun q => by
        rw [hhistory q]
        exact HEq.rfl
      lifts := fun q => by
        rw [hhistory q]
        rfl
      forward := hI.2.2.2.1
      clock_split := hI.2.2.2.2.1
      controls := Classical.choice hI.2.2.2.2.2.1
      anchors_far := hI.2.2.2.2.2.2.1
      rate := hI.2.2.2.2.2.2.2.1 }
  refine ⟨S, rfl, ?_, ?_, rfl, ?_⟩
  · intro q
    exact ⟨_, hhistory q⟩
  · intro q
    rfl
  · exact hEvLift

end Hilbert16.RawPackets.FrameDispersal
