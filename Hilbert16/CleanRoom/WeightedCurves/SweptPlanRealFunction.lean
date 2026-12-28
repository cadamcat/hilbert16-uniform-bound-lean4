import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
import Hilbert16.CleanRoom.WeightedCurves.SweptOwnPlans
import Hilbert16.RawPackets.Pending.ChartDispersalPrimitiveIdentificationTrace
import Hilbert16.RequestRooms.AngularRooms
/-! # Swept replies under an identification of the real jet

Changing the represented real function by agreement on its room keeps
its raw atlas, finite plans, sweeps and the estimates on those sweeps.
Source: `04-calculus.tex:95–127,223–241`; `10-terminal.tex:1031–1043`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers

open private PacketCore.traceFunction PacketFlagEvaluation.traceOriginal PacketEvaluation.traceFunction
  PacketLabelGrowth.traceFunction DifferentiatedPacketBounds.traceFunction SafeColumn.traceFunction
  PacketSourceIndex.traceOriginal traceCrossControl sourceMechanism_trace_indices
  from Hilbert16.RawPackets.Pending.ChartDispersalPrimitiveIdentificationTrace

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Z : FrameAtom C}
  {g : PacketRequest m n k b → ℝ}

/-- The same atom with a represented function equal on its real room. -/
def FrameAtom.traceRealFunction (Z : FrameAtom C) (f : Space (n + k) → ℂ)
    (same : EqOn f Z.core.realFunction Z.core.realDomain) : FrameAtom C :=
  { Z with core := PacketCore.traceFunction Z.core f same }

/-- The common requests are determined by the unchanged atlas. -/
private def tracePlanRequests (own : OwnPlanRequests Z) (f : Space (n + k) → ℂ)
    (same : EqOn f Z.core.realFunction Z.core.realDomain) : OwnPlanRequests (FrameAtom.traceRealFunction Z f same) where
  plan := own.plan
  plan_later := own.plan_later
  plan_closed R := ⟨(own.plan_closed R).uses, (own.plan_closed R).labels⟩
  plan_transitions := own.plan_transitions
  plan_joins := own.plan_joins
  plan_named := own.plan_named
  plan_items := own.plan_items
  plan_listItems := own.plan_listItems
  plan_before := own.plan_before
  jetFloor := own.jetFloor
  taylorFloor := own.taylorFloor
  plan_floor := own.plan_floor
  plan_orders := own.plan_orders
  plan_keeps := own.plan_keeps
  plan_fits := own.plan_fits
  box := own.box
  box_open := own.box_open
  box_germ := own.box_germ
  box_ordinary := own.box_ordinary
  background_fits := own.background_fits

/-- The identified function keeps the selected bounds and every native
short good window of the original reply. -/
def SweptOwnPlans.traceRealFunction (own : SweptOwnPlans V Z g) (f : Space (n + k) → ℂ)
    (same : EqOn f Z.core.realFunction Z.core.realDomain) : SweptOwnPlans V (FrameAtom.traceRealFunction Z f same) g where
  toOwnPlanRequests := tracePlanRequests own.toOwnPlanRequests f same
  good := own.good
  good_fits := own.good_fits
  good_orders := own.good_orders
  reply R O J closed planned later fits box _ _ A angular carried rates seed lifts δ positive := by
    let seeds := fun e i => PacketFlagEvaluation.traceOriginal Z.core f same (seed e i)
    let originalClosed : ClosedDemands Z.core J := ⟨closed.uses, closed.labels⟩
    obtain ⟨E, D, lift, cutoff, cuts, back, grows, names, sources, cross, columns⟩ :=
      own.reply R O J originalClosed planned later fits box A angular carried rates seeds lifts δ positive
    refine ⟨fun i => PacketEvaluation.traceFunction Z.core f same (E i), DifferentiatedPacketBounds.traceFunction Z.core f same D, lift, cutoff, cuts, back,
      fun Q sub => PacketLabelGrowth.traceFunction Z.core f same (grows Q sub), names, ?_, traceCrossControl Z.core f same D cross, ?_⟩
    · intro src
      let original := PacketSourceIndex.traceOriginal Z.core f same src
      exact (sourceMechanism_trace_indices Z.core f same original.term.mechanism).2.trans (sources original)
    · intro i x start ready good
      exact SafeColumn.traceFunction Z.core f same (columns i x start ready good)

#print axioms SweptOwnPlans.traceRealFunction

end Hilbert16.CleanRoom.JointGrowth
