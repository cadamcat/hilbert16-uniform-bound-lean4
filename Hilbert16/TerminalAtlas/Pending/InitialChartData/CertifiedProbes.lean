import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests
import Hilbert16.PacketCalculus.ValueOffsetProfiles
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ActualJetBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.Availability
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeFamilyData
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeFamilyFacts
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeHistories
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeRequest
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeTargets
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeValueProfiles
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SelectedFamilyFacts
/-! # Certified exponential probes at every prescribed finite request -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.OneRateLayers.PathSupply
open scoped Topology

open private probeTargets_reindex
  from Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeProbeTests

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every regime supplies exponential probe targets at a prescribed request,
with exact affine constraints, scalar profiles and common request-level growth. -/
theorem fittedFamily_probes (C : RealFlagCoordinates F n b) (hm : 0 < m)
    (E : FlagChartExtension C) {V : Set (Space k)} (hV : IsOpen V)
    (hVsub : V ⊆ C.freeDomain) (K : Set (ComplexSpace n)) (_hK : IsCompact K)
    (hKb : K ∈ 𝓝 (fun j => (b j : ℂ))) :
    CertifiedRequestProbeGrowthClause (fittedAvailability C hm E hV hVsub) 2
      (requestGrowthBound E) (fittedFamilyCertified C hm E hV hVsub) K := by
  intro A p M R₀ hR₀
  obtain ⟨R₁, room, hR₁, hopen, hb, hjoins, hKroom, hsmall, hord⟩ :=
    initialProbe_working_request_at (C := C) (hm := hm) (E := E)
      (hV := hV) (hVsub := hVsub) R₀ hR₀ K hKb
  refine ⟨room, hopen, hb, fun t ht hM => ?_⟩
  obtain ⟨T₀, hTord, hTfree⟩ := initialProbeTargets_along A t (hord t ht) (hsmall t ht)
  obtain ⟨D⟩ := probeFamilyData_exists (initialChartFittedPlan C E hm hV hVsub R₁).working T₀
    (initialChartFittedPlan_chart C E hm hV hVsub R₁)
    (initialChartFittedPlan_ordinary C E hm hV hVsub R₁)
  let S := probeSelectedFamily C hm E hV hVsub R₁ T₀ D
  let targets := probeTargets_reindex T₀ D.subsequence D.subsequence_strict
  refine ⟨R₁, (initialChartFittedPlan C E hm hV hVsub R₁).working, S, targets, D.lead,
    hR₁, (initialChartFittedPlan C E hm hV hVsub R₁).refines,
    hjoins, hKroom, hsmall t ht, D.lead_nonnegative, D.lead_tendsto,
    D.path_anchor, (fun q j => hTord (D.subsequence q) j), D.hit, ?_,
    probeFamily_windows D t hTord, D.ordinary_constraint t hTord M hM, ?_, ?_, ?_,
    D.subsequence, D.subsequence_strict, ?_⟩
  · intro q
    rw [probeSelectedFamily_lift]
    exact D.band_lift q
  · exact fittedFamily_certified C hm E hV hVsub S D.starts
  · exact fittedFamily_growthAt C hm E hV hVsub S R₁
      (initialChartFittedPlan C E hm hV hVsub R₁).refines
  · exact Hilbert16.PacketCalculus.valueOffsetProfile_of_tests (fun _ => rfl)
      (probeFamily_valueProfile D t hTord)
  · intro q
    funext j
    exact hTfree (D.subsequence q) j

end Hilbert16.TerminalAtlas.InitialChartData
