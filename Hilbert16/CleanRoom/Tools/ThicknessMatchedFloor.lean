import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedFloor
import Hilbert16.CleanRoom.Tools.PermittedAlong
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RelativePrimitiveLibrary
import Hilbert16.CleanRoom.Tools.ThicknessCaseAssembly
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The common floor for the completed center choices

The active and center blocks already have a common clock. Select the
numerical extension on that clock and retain the same center choices
on the further saturation subsequence. Source: `05-elimination.tex:636–649,870–898,1009–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The primitive relative test on an extension with its selected
completed and projected center clocks. Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:636–649,870–898`. -/
def CommonClockPrimitive (source : RootCertificate P A) : Prop :=
  ∀ {X I V : Endpoint source} (R : FloorPlan I) (B : Segment X I V)
    (centers : List (ActiveCenter source)) (v : ℕ → ℕ), StrictMono v →
    (∀ a, R.extension.subsequence a = I.indexAt V B.earlier (v a)) →
    (∀ center ∈ centers, ∃ l : ℕ → ℕ, StrictMono l ∧
      ∀ a, center.completed.index (l a) = V.index (v a)) →
    FloorPlan.Rows R.extension (fun _ _ => True) → Tendsto R.value atTop (𝓝 0) →
    R.Permitted B centers

/-- The numerical part imposes no extra requirement on the common
clock. The primitive relative test then supplies permission. -/
theorem match_thickness_of_common_clock (origin : RootCertificate P A)
    (primitive : CommonClockPrimitive origin.prepared) : MatchThickness origin := by
  intro given X Z I V i j l δ θ B count refs plan head rest commitment
  obtain ⟨v,hv,centers⟩ := commitment.2.2.2.2.2.1
  obtain ⟨R,u,hu,clock,index,realizes,value,rows⟩ := FloorPlan.at_completed B δ v hv
  refine ⟨R,realizes,primitive R B (head :: rest) (v ∘ u) (hv.comp hu) clock ?_ rows realizes.1⟩
  intro center mem
  obtain ⟨l,hl,eq⟩ := centers center mem
  exact ⟨l ∘ u,hl.comp hu,fun a => eq (u a)⟩

/-- The common primitive test is supplied by the relative primitive library. -/
theorem match_thickness_of_library (origin : RootCertificate P A)
    (library : RelativePrimitiveLibrary origin.prepared) : MatchThickness origin := by
  apply match_thickness_of_common_clock origin
  intro X I V R B centers v hv clock centerClock rows lim
  exact R.permitted_along_of_library B centers v hv clock centerClock library rows lim

#print axioms match_thickness_of_common_clock
#print axioms match_thickness_of_library

end Hilbert16.CleanRoom.InductionCases
