import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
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
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableBoxRoom
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
/-! # The plans of a one-rate stable jet

The request plans of a one-rate stable jet are source plans on fitted rooms with the Taylor order raised to one, as for
a layer jet: they keep the angles and the named domains, have closed demands, read only the items, the list items and
the data before the ceiling, and raise the Taylor order at most to one.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:34–77,128–158`; `07-regular.tex:433–641`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {S : StableSpec} {N : StableFormalNormalization S} {B : StableLibrarySize N} {Φ : StableComplexPassage B}
  {a : ℕ} {K : ScalarKernel a} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

section Plans

variable (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
  (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))

/-- The plan of a request at lower angles is its plan read at those angles. -/
theorem stablePlan_lowerAngles (Q : PacketRequest m n k b) (c : Fin m → ℝ) (positive : ∀ j, 0 < c j) :
    (stableRequestPlan X C hC A word (Q.lowerAngles c positive)).working =
      (stableRequestPlan X C hC A word Q).working.lowerAngles c positive :=
  rfl

/-- The plan of a request has closed demands: the source plan of its demands adds no use and no label. -/
theorem stablePlan_closed (Q : PacketRequest m n k b) :
    ClosedDemands (stableCore X C hC A word) (stableRequestPlan X C hC A word Q).working :=
  have closed := closedDemands_plan (stableCore X C hC A word) Q (stableRequestPlan X C hC A word Q).working.ordinary
  ⟨closed.uses, closed.labels⟩

/-- The plan of a request keeps its named domains. -/
theorem stablePlan_named (Q : PacketRequest m n k b) :
    (stableRequestPlan X C hC A word Q).working.ordinaryDomainRequirements = Q.ordinaryDomainRequirements :=
  rfl

/-- The plans of requests with the same items have the same items. -/
theorem stablePlan_sameItems {Q Q' : PacketRequest m n k b} (h : Q.SameItems Q') :
    (stableRequestPlan X C hC A word Q).working.SameItems (stableRequestPlan X C hC A word Q').working := by
  cases Q
  cases Q'
  obtain ⟨labels, joins, uses, transitions, normalizations, ordinary, named⟩ := h
  dsimp only at labels joins uses transitions normalizations ordinary named
  subst labels joins uses transitions normalizations ordinary named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The plans of requests with the same list items have the same list items. -/
theorem stablePlan_sameListItems {Q Q' : PacketRequest m n k b} (h : Q.SameListItems Q') :
    (stableRequestPlan X C hC A word Q).working.SameListItems (stableRequestPlan X C hC A word Q').working := by
  cases Q
  cases Q'
  obtain ⟨labels, joins, uses, transitions, normalizations, named⟩ := h
  dsimp only at labels joins uses transitions normalizations named
  subst labels joins uses transitions normalizations named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The plans of requests which agree before the ceiling agree before the ceiling. -/
theorem stablePlan_before {Q Q' : PacketRequest m n k b} (h : Q.SameBeforeCeiling Q') :
    (stableRequestPlan X C hC A word Q).working.SameBeforeCeiling (stableRequestPlan X C hC A word Q').working := by
  cases Q
  cases Q'
  obtain ⟨labels, joins, uses, words, transitions, normalizations, jet, taylor, buffers, safe, collar, room, named⟩ := h
  dsimp only at labels joins uses words transitions normalizations jet taylor buffers safe collar room named
  subst labels joins uses words transitions normalizations jet taylor buffers safe collar room named
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The plans of a one-rate stable jet have the laws of chart plans**, with the floors zero and one. -/
theorem stablePlan_laws : PlanLaws (stableCore X C hC A word) (stableRequestPlan X C hC A word) where
  angles := stablePlan_lowerAngles X C hC A word
  closed := stablePlan_closed X C hC A word
  named := stablePlan_named X C hC A word
  items h := stablePlan_sameItems X C hC A word h
  listItems h := stablePlan_sameListItems X C hC A word h
  before h := stablePlan_before X C hC A word h
  floor := ⟨0, 1, fun _ => ⟨⟨Nat.zero_le _, le_max_right _ _⟩, le_max_left _ _, le_rfl⟩⟩

end Plans

#print axioms stablePlan_lowerAngles
#print axioms stablePlan_closed
#print axioms stablePlan_sameItems
#print axioms stablePlan_sameListItems
#print axioms stablePlan_before
#print axioms stablePlan_laws

end Hilbert16.CleanRoom.JointGrowth
