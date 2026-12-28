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
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
/-! # The plans of a weighted chart

The request plans of a weighted chart are source plans with the jet order raised to two, on rooms fitted into the box
of the chart, the components of the terminal coefficients of the uses and labels, and the inner box, none of which
reads the angles: they keep the angles and the named domains, have closed demands, read only the items, the list items
and the data before the ceiling, and raise the jet order at most to two and the Taylor order not at all. These are the
laws of chart plans with the floors two and zero, as for the plans of a charge chart with the floors zero.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:34–77,128–158`; `08-mixed.tex:1138–1225`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers Hilbert16.CleanRoom
open Hilbert16.CleanRoom.JointGrowth

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart

variable (X : MixedWeightedChart word A) (array : PairedArray m n b)

/-- The plan of a request at lower angles is its plan read at those angles. -/
theorem weightedPlan_lowerAngles (Q : PacketRequest m n k b) (c : Fin m → ℝ) (positive : ∀ j, 0 < c j) :
    (X.plan array (Q.lowerAngles c positive)).working =
      (X.plan array Q).working.lowerAngles c positive :=
  rfl

/-- The plan of a request has closed demands: the source plan of its demands adds no use and no label. -/
theorem weightedPlan_closed (Q : PacketRequest m n k b) :
    ClosedDemands ((X.jet array).toCore X.nodes_pos) (X.plan array Q).working :=
  have closed := closedDemands_plan ((X.jet array).toCore X.nodes_pos) Q (X.plan array Q).working.ordinary
  ⟨closed.uses, closed.labels⟩

/-- The plan of a request keeps its named domains. -/
theorem weightedPlan_named (Q : PacketRequest m n k b) :
    (X.plan array Q).working.ordinaryDomainRequirements = Q.ordinaryDomainRequirements :=
  rfl

/-- The plans of requests with the same items have the same items. -/
theorem weightedPlan_sameItems {Q Q' : PacketRequest m n k b} (h : Q.SameItems Q') :
    (X.plan array Q).working.SameItems (X.plan array Q').working := by
  cases Q
  cases Q'
  obtain ⟨labels, joins, uses, transitions, normalizations, ordinary, named⟩ := h
  dsimp only at labels joins uses transitions normalizations ordinary named
  subst labels joins uses transitions normalizations ordinary named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The plans of requests with the same list items have the same list items. -/
theorem weightedPlan_sameListItems {Q Q' : PacketRequest m n k b} (h : Q.SameListItems Q') :
    (X.plan array Q).working.SameListItems (X.plan array Q').working := by
  cases Q
  cases Q'
  obtain ⟨labels, joins, uses, transitions, normalizations, named⟩ := h
  dsimp only at labels joins uses transitions normalizations named
  subst labels joins uses transitions normalizations named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The plans of requests which agree before the ceiling agree before the ceiling. -/
theorem weightedPlan_before {Q Q' : PacketRequest m n k b} (h : Q.SameBeforeCeiling Q') :
    (X.plan array Q).working.SameBeforeCeiling (X.plan array Q').working := by
  cases Q
  cases Q'
  obtain ⟨labels, joins, uses, words, transitions, normalizations, jet, taylor, buffers, safe, collar, room, named⟩ := h
  dsimp only at labels joins uses words transitions normalizations jet taylor buffers safe collar room named
  subst labels joins uses words transitions normalizations jet taylor buffers safe collar room named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The plans raise the jet order to at least two and at most to two, and keep the Taylor order. -/
theorem weightedPlan_floor : ∃ jet taylor : ℕ, ∀ R : PacketRequest m n k b,
    (jet ≤ (X.plan array R).working.jetOrder ∧ taylor ≤ (X.plan array R).working.taylorOrder) ∧
    (X.plan array R).working.jetOrder ≤ max R.jetOrder jet ∧
      (X.plan array R).working.taylorOrder ≤ max R.taylorOrder taylor :=
  ⟨2, 0, fun R => ⟨⟨X.plan_jetOrder array R, Nat.zero_le _⟩, le_rfl, le_max_left _ _⟩⟩

end MixedWeightedChart

#print axioms MixedWeightedChart.weightedPlan_lowerAngles
#print axioms MixedWeightedChart.weightedPlan_closed
#print axioms MixedWeightedChart.weightedPlan_named
#print axioms MixedWeightedChart.weightedPlan_sameItems
#print axioms MixedWeightedChart.weightedPlan_sameListItems
#print axioms MixedWeightedChart.weightedPlan_before
#print axioms MixedWeightedChart.weightedPlan_floor

end Hilbert16.MixedLayers
