import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.ChargePrefixData
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DispersalChartLeaf
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.RawPackets.CanonicalAdditiveDispersal
/-! # The plans of additive charge data

The request plans of additive charge data on their own prefix data keep the angles, the named domains and the orders,
and read only the items, the list items and the data before the ceiling: the working room is a refinement of the room
of the request inside the box of the charge, the components of the terminal coefficients of the uses and labels, and
the ball of the prefix data, which does not depend on the request.
Source: `04-calculus.tex:34–77,128–158`; `06-additive.tex:1209–1235`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.AdditiveA

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b}

section Plans

variable (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
  (word : List (Fin a))

/-- The plan of a request at lower angles is its plan read at those angles. -/
theorem additivePlan_lowerAngles (R : PacketRequest m n k b) (c : Fin m → ℝ) (positive : ∀ j, 0 < c j) :
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) (R.lowerAngles c positive)).working =
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.lowerAngles c positive :=
  rfl

/-- The plan of a request keeps its named domains. -/
theorem additivePlan_named (R : PacketRequest m n k b) :
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.ordinaryDomainRequirements =
      R.ordinaryDomainRequirements :=
  rfl

/-- The plan of a request keeps its orders. -/
theorem additivePlan_orders (R : PacketRequest m n k b) :
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.jetOrder = R.jetOrder ∧
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.taylorOrder =
        R.taylorOrder :=
  ⟨rfl, rfl⟩

/-- The plans of requests with the same items have the same items. -/
theorem additivePlan_sameItems {R R' : PacketRequest m n k b} (h : R.SameItems R') :
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.SameItems
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working := by
  cases R
  cases R'
  obtain ⟨labels, joins, uses, transitions, normalizations, ordinary, named⟩ := h
  dsimp only at labels joins uses transitions normalizations ordinary named
  subst labels joins uses transitions normalizations ordinary named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The plans of requests with the same list items have the same list items. -/
theorem additivePlan_sameListItems {R R' : PacketRequest m n k b} (h : R.SameListItems R') :
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.SameListItems
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working := by
  cases R
  cases R'
  obtain ⟨labels, joins, uses, transitions, normalizations, named⟩ := h
  dsimp only at labels joins uses transitions normalizations named
  subst labels joins uses transitions normalizations named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The plans of requests which agree before the ceiling agree before the ceiling. -/
theorem additivePlan_before {R R' : PacketRequest m n k b} (h : R.SameBeforeCeiling R') :
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.SameBeforeCeiling
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working := by
  cases R
  cases R'
  obtain ⟨labels, joins, uses, derivatives, transitions, normalizations, jet, taylor, buffers, safe, collar, ordinary,
    named⟩ := h
  dsimp only at labels joins uses derivatives transitions normalizations jet taylor buffers safe collar ordinary named
  subst labels joins uses derivatives transitions normalizations jet taylor buffers safe collar ordinary named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The plan of a request has closed demands: the source plan of its demands adds no use and no label. -/
theorem additivePlan_closed (R : PacketRequest m n k b) :
    ClosedDemands ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working :=
  have closed := closedDemands_plan ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
      (additiveMap_nodes_pos hmodel G)) R
    (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.ordinary
  ⟨closed.uses, closed.labels⟩

/-- **The plans of additive charge data on their own prefix data have the laws of chart plans.** -/
theorem additivePlan_laws :
    PlanLaws ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
        (additiveMap_nodes_pos hmodel G))
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word)) where
  angles := additivePlan_lowerAngles hmodel X G word
  closed := additivePlan_closed hmodel X G word
  named := additivePlan_named hmodel X G word
  items h := additivePlan_sameItems hmodel X G word h
  listItems h := additivePlan_sameListItems hmodel X G word h
  before h := additivePlan_before hmodel X G word h
  floor := ⟨0, 0, fun R => ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, (additivePlan_orders hmodel X G word R).1.le.trans
    (le_max_left _ _), (additivePlan_orders hmodel X G word R).2.le.trans (le_max_left _ _)⟩⟩

/-- **The canonical chart dispersal of additive charge data has the laws of chart plans**: its prefix data are the
explicit ones. -/
theorem canonicalAdditive_planLaws :
    PlanLaws (Hilbert16.RawPackets.canonicalAdditiveChartDispersal hmodel X G word).core
      (Hilbert16.RawPackets.canonicalAdditiveChartDispersal hmodel X G word).plan :=
  additivePlan_laws hmodel X G word

end Plans

#print axioms additivePlan_lowerAngles
#print axioms additivePlan_named
#print axioms additivePlan_orders
#print axioms additivePlan_sameItems
#print axioms additivePlan_sameListItems
#print axioms additivePlan_before
#print axioms additivePlan_closed
#print axioms additivePlan_laws
#print axioms canonicalAdditive_planLaws

end Hilbert16.CleanRoom.JointGrowth
