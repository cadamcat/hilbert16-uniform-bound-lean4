import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.CertifiedBackground
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.FamilyStarts
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ActualJetBounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.Availability
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CertifiedAimed
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CertifiedContinuation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CertifiedProbes
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProfiledHistories
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ReferenceRegime
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RequestGrowth
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SelectedFamilyFacts
/-! # Uniform forward anchor production for the constant chart atlas -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
  {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)

/-- The selected chart families satisfy all four forward family clauses. -/
theorem fittedForwardFamilies :
    ForwardFamilyClauses (fittedAvailability C hm E hV hVsub) 2
      (requestGrowthBound E) (fittedFamilyCertified C hm E hV hVsub) :=
  ⟨fittedFamily_successors C hm E hV hVsub,
    fittedFamily_probes C hm E hV hVsub,
    fittedFamily_aimed C hm E hV hVsub,
    fittedFamily_rebase C hm E hV hVsub⟩

/-- The closed room of every selected chart state lies in the analytic domain of the chart, which
is the domain of every terminal background coefficient.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–53,141–158. -/
theorem fittedAvailability_closedRoom (h : (fittedAvailability C hm E hV hVsub).History) :
    closure ((fittedAvailability C hm E hV hVsub).state h).request.ordinary.larger ⊆ E.domain := by
  obtain ⟨R₀, same⟩ := (fittedAvailability_selected C hm E hV hVsub h).2.2
  rw [same]
  exact initialChartFittedPlan_closure_chart C E hm hV hVsub R₀

/-- Independent profiled anchors, their continuing histories and the certified
forward families use the same request constants and the common rate two. -/
def fittedUniformForwardAnchors
    (Reg : PacketRegimeWitness (initialChartCore C hm E V hV hVsub)) :
    UniformForwardAnchorProduction (initialChartCore C hm E V hV hVsub)
      (initialChartFittedPlan C E hm hV hVsub) (fittedAvailability C hm E hV hVsub) where
  targets := fun R => Reg.targets_nonempty (initialChartFittedPlan C E hm hV hVsub R).working
  growthBound := requestGrowthBound E
  growthBound_sameShape := fun _ _ h => requestGrowthBound_sameShape E h
  rateConstant := 2
  rateConstant_positive := by norm_num
  produce := by
    intro R T
    obtain ⟨I, -, -, hB, hG, hF, hRate, hGrowth, hHist⟩ :=
      profiledAnchorHistories_exists C hm E hV hVsub 0 (fun i => Fin.elim0 i) R T
        (fun _ i => Fin.elim0 i)
    exact ⟨I, hB, hG, hF, hRate, hGrowth, hHist⟩
  next_growth := (fittedAvailability_growth C hm E hV hVsub).next
  subspace_produce := profiledAnchorHistories_exists C hm E hV hVsub
  certified := fittedFamilyCertified C hm E hV hVsub
  certified_growth := fun _ _ h => h.1
  certified_background := certifiedBackground_of_closedRooms (fittedFamilyCertified C hm E hV hVsub)
    (fun _ _ _ => Subset.rfl) (fittedAvailability_closedRoom C hm E hV hVsub)
  certified_background_later := fun _ S _ Q later _ _ => backgroundLater_of_closedRooms
    (fun _ _ _ => Subset.rfl) (fittedAvailability_closedRoom C hm E hV hVsub) S Q later
  forward_families := fittedForwardFamilies C hm E hV hVsub

end Hilbert16.TerminalAtlas.InitialChartData
