import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.AdditiveInputs
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.StableLayerInputs
/-! # The exact library arrays of actual chart call inputs -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- The chart response source on the canonical array of this exact input. -/
def CallInputChartSources {d m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : PrimitiveCall d} {C : RealFlagCoordinates F n b}
    {map : Space (n + k) → Space d} (I : TerminalCallFlagInput P C map) : Prop :=
  match I with
  | .ordinary .. => True
  | .primitive A _ => ∀ word,
      ChartFramedWithCohortSource A word
        (P.primitive.library.packet m n k F b C A word).core.tree.array

/-- The original library's source factory applies to the actual selected
input and its exact derivative-word array.
Source: 04-calculus.tex:95–122; 11-counting.tex:864–871. -/
theorem callInputChartSources_of_library {d m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : PrimitiveCall d} {C : RealFlagCoordinates F n b}
    {map : Space (n + k) → Space d}
    (sources : PrimitiveLibraryChartCohortSources P.primitive.library)
    (I : TerminalCallFlagInput P C map) : CallInputChartSources I := by
  cases I with
  | ordinary => trivial
  | primitive A => exact sources m n k F b C A

end Hilbert16.RawPackets
