import Hilbert16.TerminalAtlas.PrimaryClock.Pending.CompatibleRoom
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateStable.Package
import Hilbert16.OneRateLayers.Library
import Hilbert16.OneRateLayers.StableLibrary
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableFastTimeOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.ConstructiveStablePackets
import Hilbert16.RawPackets.PrimitiveLibrarySourceRetention
/-! # Actual source libraries and admitted residual stable arguments -/

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.TerminalModels Hilbert16.BoxKernels
open scoped Topology

/-- A numerical room and its own canonical library are fixed before the
fast cut length or any independent argument is chosen. -/
structure StableResidualSource {S : StableSpec} {η : Space S.ordinaryDimension}
    (b : StableResidualField S η) where
  room : StRoom b.spec
  library : RetestablePrimitiveLibrary (.stable b.spec room.certificate)
  sources : PrimitiveLibraryChartCohortSources library

theorem stableResidualParameter_tendsto {p : ℕ} {η : ℕ → Space p} {δ : ℕ → ℝ}
    {η₀ : Space p} {δ₀ : ℝ} (hη : Tendsto η atTop (𝓝 η₀))
    (hδ : Tendsto δ atTop (𝓝 δ₀)) :
    Tendsto (fun n => stableResidualParameter (η n) (δ n)) atTop
      (𝓝 (stableResidualParameter η₀ δ₀)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa only [stableResidualParameter, Fin.append_left] using
      (tendsto_pi_nhds.mp hη i)
  · simpa only [stableResidualParameter, Fin.append_right] using hδ

def stableResidualArguments {a : ℕ} {K : ScalarKernel a} {S : StableSpec}
    (C : StableCertificate K S) (A : ℝ) (x : Space a) :
    Space ((S.ordinaryDimension + 1) + 1 + 1) :=
  (stableLayout (S.ordinaryDimension + 1)).symm
    ((C.layout x).1 - A, K.solution x (A / (C.layout x).1),
      stableResidualParameter (C.layout x).2.2 (A / (C.layout x).1))

end Hilbert16.RawPackets
