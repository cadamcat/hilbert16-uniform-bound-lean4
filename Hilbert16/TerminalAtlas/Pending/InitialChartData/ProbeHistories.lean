import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.Availability
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CanonicalEvaluation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.DifferentiatedBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeFamilyData
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeFamilyFacts
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeGeometrySpec
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeValueProfiles
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SelectedFamilyFacts
import Hilbert16.TerminalAtlas.Pending.InitialChartData.StateContinuation
/-! # Actual bounded selected histories on the exponential probe tests -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open private standardKind_clockFree
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests

/-- Canonical chart evaluations and differentiated bounds realize the actual
probe tests as selected histories, with their original controls and paths. -/
def probeSelectedFamily (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub)
      (initialChartFittedPlan C E hm hV hVsub R).working)
    (D : ProbeFamilyData (initialChartFittedPlan C E hm hV hVsub R).working T) :
    SelectedHistoryFamily (fittedAvailability C hm E hV hVsub) 2
      (initialChartFittedPlan C E hm hV hVsub R).working := by
  classical
  let hchart := initialChartFittedPlan_chart C E hm hV hVsub R
  let seed : ∀ q, PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) (D.family.test q) :=
    fun q => selectedFlagEvaluation (D.family.test q) hchart
      (D.geometry q).supplied_test (D.log_region q)
  let Ev := fun q => canonicalEvaluation (D.family.test q) hchart (seed q)
  let B := fittedDifferentiatedBounds C hm E hV hVsub R D.profileFamily seed
  let s := fun q => chartMemberState D.profileFamily Ev B q
  have good : ∀ q, FittedSelectedState C hm E hV hVsub (s q) :=
    fun q => ⟨(D.geometry q).supplied_test, (D.geometry q).rooms, R, rfl⟩
  let hist : ℕ → (fittedAvailability C hm E hV hVsub).History := fun q => ⟨s q, good q⟩
  exact
    { family := D.profileFamily
      evaluation := Ev
      bounds := B
      history := hist
      request := fun _ => rfl
      tests := fun _ => HEq.rfl
      lifts := fun _ => rfl
      forward := D.forward.clockFree
      clock_split := fun e he => Or.inl (standardKind_clockFree (D.threshold_kind e he))
      controls := D.controls
      anchors_far := D.anchors_far
      rate := D.rate }

/-- The selected probe evaluations retain the prescribed band lifts. -/
theorem probeSelectedFamily_lift (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) (R : PacketRequest m n k b)
    (T : PacketTargets (initialChartCore C hm E V hV hVsub)
      (initialChartFittedPlan C E hm hV hVsub R).working)
    (D : ProbeFamilyData (initialChartFittedPlan C E hm hV hVsub R).working T) (q : ℕ) :
    ((probeSelectedFamily C hm E hV hVsub R T D).evaluation q).lift =
      fun _ j => flagBandLift (D.family.test q).path j := rfl

end Hilbert16.TerminalAtlas.InitialChartData
