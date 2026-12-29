import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.CleanRoom.Calculus.ChartLeaf
import Hilbert16.RawPackets.ChartFrameProvenance
/-! # Chart dispersals as primitive leaves

A packet in a chart frame is a primitive leaf when it has chart plans and the named bounds (`ChartPlans`,
`PlannedChartBounds`). Both read only the core of the packet, its plans and its chart frame. So a chart dispersal
whose core and plans have the laws of chart plans and the named bounds gives a primitive leaf in the chart frame of its
own extension and free room; and an array is realized by primitive leaves in every chart frame inside an own one when
the restriction of one chart dispersal to each such frame can be chosen with these laws. Forgetting the two laws gives
back the realization of the array in every chart frame inside an own one.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:34–77,90–158`; `07-regular.tex:511–641`;
`11-counting.tex:838–871`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {κ : ScalarKernel a} {model : PrimitiveCertificate κ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {G : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {array : PairedArray m n b}

/-- The laws of chart plans, read on one core and its plans: the plans read the angles only by keeping them, have
closed demands, keep the named domains, read only the items, the list items and the data before the ceiling, and raise
the orders at most to fixed floors which every plan reaches.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:34–77,128–158`. -/
structure PlanLaws (core : PacketCore (FlagLift F) F n b)
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R) : Prop where
  angles : ∀ (R : PacketRequest m n k b) (c : Fin m → ℝ) (positive : ∀ j, 0 < c j),
    (plan (R.lowerAngles c positive)).working = (plan R).working.lowerAngles c positive
  closed : ∀ R, ClosedDemands core (plan R).working
  named : ∀ R, (plan R).working.ordinaryDomainRequirements = R.ordinaryDomainRequirements
  items : ∀ {R R' : PacketRequest m n k b}, R.SameItems R' → (plan R).working.SameItems (plan R').working
  listItems : ∀ {R R' : PacketRequest m n k b}, R.SameListItems R' →
    (plan R).working.SameListItems (plan R').working
  before : ∀ {R R' : PacketRequest m n k b}, R.SameBeforeCeiling R' →
    (plan R).working.SameBeforeCeiling (plan R').working
  floor : ∃ jet taylor : ℕ, ∀ R : PacketRequest m n k b,
    (jet ≤ (plan R).working.jetOrder ∧ taylor ≤ (plan R).working.taylorOrder) ∧
    (plan R).working.jetOrder ≤ max R.jetOrder jet ∧ (plan R).working.taylorOrder ≤ max R.taylorOrder taylor

/-- A chart packet has chart plans exactly when its core and plans have the laws of chart plans. -/
theorem chartPlans_iff_planLaws {V : Set (Space k)} (U : ChartFramePacket G word E V) :
    ChartPlans U ↔ PlanLaws U.core U.data.plan :=
  ⟨fun h => ⟨h.angles, h.closed, h.named, h.items, h.listItems, h.before, h.floor⟩,
    fun h => ⟨h.angles, h.closed, h.named, h.items, h.listItems, h.before, h.floor⟩⟩

/-- A chart dispersal is a primitive leaf when its core and plans have the laws of chart plans and, at the regular
chart frame of its extension, the named bounds.
Source: `03-separation.tex:91–112,149–205`; `04-calculus.tex:34–77,90–158`; `07-regular.tex:511–641`. -/
structure DispersalLeaf (X : ChartDispersal G word array E) : Prop where
  plans : PlanLaws X.core X.plan
  bounds : PlannedBoundsAll E (flagChartRegular E) X.core X.plan

end Hilbert16.CleanRoom.JointGrowth
