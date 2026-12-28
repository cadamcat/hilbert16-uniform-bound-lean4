import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.ValueOffsetProfiles
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ActualJetBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.AimedFamilyData
import Hilbert16.TerminalAtlas.Pending.InitialChartData.AimedFamilyFacts
import Hilbert16.TerminalAtlas.Pending.InitialChartData.AimedHistories
import Hilbert16.TerminalAtlas.Pending.InitialChartData.AimedValueProfiles
import Hilbert16.TerminalAtlas.Pending.InitialChartData.Availability
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SelectedFamilyFacts
/-! # Certified aimed production with common growth and full slow profiles -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every prescribed target sequence in an ordinary affine subspace has an
actual certified aimed family with the same common request-level growth. -/
theorem fittedFamily_aimed (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) :
    CertifiedAimedGrowthClause (fittedAvailability C hm E hV hVsub) 2
      (requestGrowthBound E) (fittedFamilyCertified C hm E hV hVsub) := by
  intro p M R T hT
  obtain ⟨D⟩ := aimedFamilyData_exists (initialChartFittedPlan C E hm hV hVsub R).working T
    (initialChartFittedPlan_chart C E hm hV hVsub R)
    (initialChartFittedPlan_ordinary C E hm hV hVsub R)
  let S := aimedSelectedFamily C hm E hV hVsub R T D
  refine ⟨D.subsequence, D.lead, S, D.subsequence_strict, D.lead_nonnegative,
    D.lead_tendsto, D.path_anchor, D.hit, ?_, (fun b _ => D.slow_strips b),
    D.ordinary_constraint M hT, ?_, ?_, ?_⟩
  · intro q
    rw [aimedSelectedFamily_lift]
    exact D.band_lift q
  · exact fittedFamily_certified C hm E hV hVsub S D.starts
  · exact fittedFamily_growthAt C hm E hV hVsub S R
      (initialChartFittedPlan C E hm hV hVsub R).refines
  · exact Hilbert16.PacketCalculus.slowValueOffsetProfile_of_tests (fun _ => rfl)
      (aimedFamily_slowProfile D)

end Hilbert16.TerminalAtlas.InitialChartData
