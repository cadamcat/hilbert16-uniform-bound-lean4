import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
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
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
/-! # The plans of a mixed charge chart

The request plans of a mixed charge chart are source plans on rooms fitted into the box of the chart, the components of
the terminal coefficients of the uses and labels, and the inner box, none of which reads the angles, the derivatives or
the side weight: they keep the angles, the named domains and the orders, have closed demands, and read only the items,
the list items and the data before the ceiling.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:34–77,128–158`; `08-mixed.tex:1138–1423`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers Hilbert16.MixedLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

section Plans

variable (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)

/-- The plan of a request at lower angles is its plan read at those angles. -/
theorem mixedChargePlan_lowerAngles (Q : PacketRequest m n k b) (c : Fin m → ℝ) (positive : ∀ j, 0 < c j) :
    (X.plan array (Q.lowerAngles c positive)).working =
      (X.plan array Q).working.lowerAngles c positive :=
  rfl

/-- The plan of a request has closed demands: the source plan of its demands adds no use and no label. -/
theorem mixedChargePlan_closed (Q : PacketRequest m n k b) :
    ClosedDemands ((X.jet array).toCore X.nodes_pos) (X.plan array Q).working :=
  have closed := closedDemands_plan ((X.jet array).toCore X.nodes_pos) Q (X.plan array Q).working.ordinary
  ⟨closed.uses, closed.labels⟩

/-- The plan of a request keeps its named domains. -/
theorem mixedChargePlan_named (Q : PacketRequest m n k b) :
    (X.plan array Q).working.ordinaryDomainRequirements = Q.ordinaryDomainRequirements :=
  rfl

/-- The plans of requests with the same items have the same items. -/
theorem mixedChargePlan_sameItems {Q Q' : PacketRequest m n k b} (h : Q.SameItems Q') :
    (X.plan array Q).working.SameItems (X.plan array Q').working := by
  cases Q
  cases Q'
  obtain ⟨labels, joins, uses, transitions, normalizations, ordinary, named⟩ := h
  dsimp only at labels joins uses transitions normalizations ordinary named
  subst labels joins uses transitions normalizations ordinary named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The plans of requests with the same list items have the same list items. -/
theorem mixedChargePlan_sameListItems {Q Q' : PacketRequest m n k b} (h : Q.SameListItems Q') :
    (X.plan array Q).working.SameListItems (X.plan array Q').working := by
  cases Q
  cases Q'
  obtain ⟨labels, joins, uses, transitions, normalizations, named⟩ := h
  dsimp only at labels joins uses transitions normalizations named
  subst labels joins uses transitions normalizations named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The plans of requests which agree before the ceiling agree before the ceiling. -/
theorem mixedChargePlan_before {Q Q' : PacketRequest m n k b} (h : Q.SameBeforeCeiling Q') :
    (X.plan array Q).working.SameBeforeCeiling (X.plan array Q').working := by
  cases Q
  cases Q'
  obtain ⟨labels, joins, uses, words, transitions, normalizations, jet, taylor, buffers, safe, collar, room, named⟩ := h
  dsimp only at labels joins uses words transitions normalizations jet taylor buffers safe collar room named
  subst labels joins uses words transitions normalizations jet taylor buffers safe collar room named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The plans of a mixed charge chart have the laws of chart plans**, with the floors zero. -/
theorem mixedChargePlan_laws : PlanLaws ((X.jet array).toCore X.nodes_pos) (X.plan array) where
  angles := mixedChargePlan_lowerAngles X array
  closed := mixedChargePlan_closed X array
  named := mixedChargePlan_named X array
  items h := mixedChargePlan_sameItems X array h
  listItems h := mixedChargePlan_sameListItems X array h
  before h := mixedChargePlan_before X array h
  floor := ⟨0, 0, fun _ => ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, le_max_left _ _, le_max_left _ _⟩⟩

end Plans

#print axioms mixedChargePlan_lowerAngles
#print axioms mixedChargePlan_closed
#print axioms mixedChargePlan_sameItems
#print axioms mixedChargePlan_sameListItems
#print axioms mixedChargePlan_before
#print axioms mixedChargePlan_laws

end Hilbert16.CleanRoom.JointGrowth
