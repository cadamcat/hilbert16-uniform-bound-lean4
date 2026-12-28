import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartLeaf
import Hilbert16.CleanRoom.Calculus.DispersalChartLeaf
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Plan
import Hilbert16.OneRateLayers.Pending.ChartDispersalRestrict.Transport
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
/-! # The plans of a chart dispersal on a smaller chart frame

A chart dispersal restricts to every chart frame inside its own: the restricted raw jet keeps the raw atlas, the tree
and the cutoffs, and plans a request by the plan of the request with its room fitted into the room set of the smaller
chart. Fitting changes only the room, so it keeps the angles, the items, the list items, the data before the ceiling
and the orders; and the demands of a plan are read on the trees only, which the restricted core keeps. So the laws of
chart plans pass from the dispersal to its restriction, and every packet which a dispersal leaves on a smaller chart
frame with its plan trace has chart plans when the dispersal has the laws.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:34–77,90–158`; `11-counting.tex:838–871`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.RawPackets

variable {a m n k : ℕ} {κ : ScalarKernel a} {model : PrimitiveCertificate κ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {G : PrimitiveFlagMap model C} {word : List (Fin a)} {E E' : FlagChartExtension C}
  {array : PairedArray m n b}

/-- Fitting the room keeps the items. -/
theorem fitChartRequest_sameItems {R R' : PacketRequest m n k b} (h : R.SameItems R') :
    (E'.fitChartRequest R).SameItems (E'.fitChartRequest R') :=
  ⟨h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations, congrArg E'.fitChartRoom h.ordinary,
    h.ordinaryDomainRequirements⟩

/-- Fitting the room keeps the list items. -/
theorem fitChartRequest_sameListItems {R R' : PacketRequest m n k b} (h : R.SameListItems R') :
    (E'.fitChartRequest R).SameListItems (E'.fitChartRequest R') :=
  ⟨h.labels, h.retainedJoins, h.domainUses, h.transitions, h.normalizations, h.ordinaryDomainRequirements⟩

/-- Fitting the room keeps the data before the ceiling. -/
theorem fitChartRequest_sameBeforeCeiling {R R' : PacketRequest m n k b} (h : R.SameBeforeCeiling R') :
    (E'.fitChartRequest R).SameBeforeCeiling (E'.fitChartRequest R') :=
  ⟨h.labels, h.retainedJoins, h.domainUses, h.derivatives, h.transitions, h.normalizations, h.jetOrder,
    h.taylorOrder, h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant,
    congrArg E'.fitChartRoom h.ordinary, h.ordinaryDomainRequirements⟩

/-- Fitting the room commutes with lowering the angles. -/
theorem fitChartRequest_lowerAngles (R : PacketRequest m n k b) (c : Fin m → ℝ) (positive : ∀ j, 0 < c j) :
    E'.fitChartRequest (R.lowerAngles c positive) = (E'.fitChartRequest R).lowerAngles c positive :=
  rfl

/-- **The laws of chart plans pass to the restriction of a chart dispersal** to a smaller chart frame. -/
theorem PlanLaws.restrict {X : ChartDispersal G word array E} (laws : PlanLaws X.core X.plan)
    (S : X.toFlagRawJet.ChartShrink E') : PlanLaws (S.jet.toCore X.nodes_pos) (X.restrictPlan S) where
  angles R c positive := by
    show (X.plan (E'.fitChartRequest (R.lowerAngles c positive))).working =
      (X.plan (E'.fitChartRequest R)).working.lowerAngles c positive
    rw [fitChartRequest_lowerAngles]
    exact laws.angles _ c positive
  closed R := ⟨(laws.closed (E'.fitChartRequest R)).uses, (laws.closed (E'.fitChartRequest R)).labels⟩
  named R := laws.named (E'.fitChartRequest R)
  items h := laws.items (fitChartRequest_sameItems h)
  listItems h := laws.listItems (fitChartRequest_sameListItems h)
  before h := laws.before (fitChartRequest_sameBeforeCeiling h)
  floor := by
    obtain ⟨jet, taylor, floor⟩ := laws.floor
    exact ⟨jet, taylor, fun R => floor (E'.fitChartRequest R)⟩

/-- A packet which a chart dispersal leaves on a smaller chart frame with its plan trace has chart plans when the
dispersal has the laws of chart plans. -/
theorem ChartFrameCohortPlanTrace.chartPlans {X : ChartDispersal G word array E} {V : Set (Space k)}
    {Q : ChartFramePacket G word E' V} (trace : ChartFrameCohortPlanTrace X Q) (laws : PlanLaws X.core X.plan) :
    ChartPlans Q := by
  have transport : ∀ (core : PacketCore (FlagLift F) F n b)
      (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest core R),
      core = trace.shrink.jet.toCore X.nodes_pos → HEq plan (X.restrictPlan trace.shrink) → PlanLaws core plan := by
    rintro core plan rfl same
    obtain rfl := eq_of_heq same
    exact laws.restrict trace.shrink
  exact (chartPlans_iff_planLaws Q).mpr (transport Q.core Q.data.plan trace.core trace.plan)

/-- **A chart dispersal with the laws of chart plans and its plan trace leaves packets with chart plans** in every
chart frame inside its own: for every chart extension inside its own and every open free domain inside its own which
contains a tail of the free reference inputs, a packet in that chart frame realizing the array with chart plans. -/
theorem ChartFramedWithCohortPlanTrace.chartPlans {X : ChartDispersal G word array E}
    (h : ChartFramedWithCohortPlanTrace X) (laws : PlanLaws X.core X.plan) :
    ∀ E' : FlagChartExtension C, E'.Inside E → ∀ V : Set (Space k), IsOpen V → V ⊆ X.freeDomain →
      (∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) →
      ∃ Q : ChartFramePacket G word E' V, Q.core.tree.array = array ∧ (∀ t, Q.core.transitionDomains t = []) ∧
        (∀ x, Q.core.labelDomains x = []) ∧ (∀ u, Q.core.useDomains u = []) ∧ ChartPlans Q ∧
        Nonempty (ChartFrameCohortPlanTrace X Q) := by
  intro E' inside V opened sub reference
  obtain ⟨Q, harray, htrans, hlabels, huses, ⟨trace⟩⟩ := h E' inside V opened sub reference
  exact ⟨Q, harray, htrans, hlabels, huses, ChartFrameCohortPlanTrace.chartPlans trace laws, ⟨trace⟩⟩

#print axioms fitChartRequest_sameItems
#print axioms fitChartRequest_sameListItems
#print axioms fitChartRequest_sameBeforeCeiling
#print axioms fitChartRequest_lowerAngles
#print axioms PlanLaws.restrict
#print axioms ChartFrameCohortPlanTrace.chartPlans
#print axioms ChartFramedWithCohortPlanTrace.chartPlans

end Hilbert16.CleanRoom.JointGrowth
