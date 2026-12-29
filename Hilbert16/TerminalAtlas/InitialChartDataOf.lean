import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.TerminalAtlas.Pending.InitialChartData.FlagEvaluation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CertifiedProbes
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ForwardProduction
/-!
# The literal initial chart data

The constant chart's plans, availability and fitted responses are retained
as one transparent data object, before taking a weaker existential witness.
Source: 04-calculus.tex:90–158; 11-counting.tex:838–871.
-/

noncomputable section

namespace Hilbert16.TerminalAtlas

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

/-- Full initial chart data with the chosen fitted responses exposed. -/
def initialChartDataOf {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
    {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)
    (htail : ∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) :
    PacketData (initialChartCore C hm E V hV hVsub) := by
  let Reg := (initialChartCore_regime C hm E hV hVsub htail).some
  let plan := initialChartFittedPlan C E hm hV hVsub
  let availability := InitialChartData.fittedAvailability C hm E hV hVsub
  exact
    { regime := Reg
      plan := plan
      coherenceOrder := 0
      coherence := initialChartCore_coherence C hm E hV hVsub plan
      availability := availability
      uniform_forward_anchors := InitialChartData.fittedUniformForwardAnchors C hm E hV hVsub Reg
      ordinary_room := fun R t ht => initialChartFittedPlan_ordinary C E hm hV hVsub R t ht
      independent_tests := initialChartIndependentTests_exists C hm E hV hVsub
      planned_response := fun R _ A _ _ seed => InitialChartData.fittedResponse C hm E hV hVsub R A seed
      planned_transition := fun R _ A _ _ seed t ht =>
        InitialChartData.fittedResponse_transition C hm E hV hVsub R A seed t ht
      planned_background := fun R _ A _ _ seed l sign j t ht =>
        InitialChartData.fittedResponse_background C hm E hV hVsub R A seed l sign j t ht
      planned_growth := fun R _ A _ _ seed L hL =>
        InitialChartData.fittedResponse_growth C hm E hV hVsub R A seed L hL }

end Hilbert16.TerminalAtlas
