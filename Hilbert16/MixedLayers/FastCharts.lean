import Hilbert16.MixedLayers.Pending.BalancedIndicesFinite
import Hilbert16.MixedLayers.FastChartBuild
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastCompatibleChartsStatement
/-!
# Compatible one-sided charts for fast damping

On one common positive room, the output graph, the input coordinate, the
balanced detuning and the normalized output fibers are constructed once for
every charge by their triangular coefficient equations. A chart of a cutoff
pair is their restriction to its charge quotients, so charts of smaller cutoffs
are literal restrictions; the meromorphic endpoint and fiber operations obey
polynomial pole bounds.
-/

noncomputable section

namespace Hilbert16.Blueprint.Packages

open Hilbert16.MixedLayers

/-- The fast-damping graph and input contractions in the opposite one-sided
charge rings, with the common balanced normalization and all smaller-quotient
identities. Source: `08-mixed.tex:770–927,1000–1070,1391–1423`. -/
theorem mixed_fast_compatible_charts_proof :
    delta% @_root_.Hilbert16.Blueprint.Packages.mixed_fast_compatible_charts_wiredStatement := by
  obtain ⟨κ, hκ, hR⟩ := exists_fastChartRoom
  refine ⟨κ, hκ, fun S h => ?_⟩
  obtain ⟨R, hRm, hRa, hRs, hRp⟩ := hR S h
  exact ⟨fastChartLibrary h R hRm (fun N => (mixedBalancedIndices_finite S h N).toFinset)
    (fun N μ => by simp), hRa, hRs, hRp⟩

end Hilbert16.Blueprint.Packages
