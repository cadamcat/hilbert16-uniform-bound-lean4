import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.ChartFrameCohortSource
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.NonmixedCallInputs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
/-! # The exact library arrays of actual chart call inputs -/

set_option autoImplicit false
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

/-- A nonmixed call retains its actual input together with the sources of
that input's own canonical library arrays. -/
def NonmixedCallFrameInput {d m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : PrimitiveCall d) (C : RealFlagCoordinates F n b)
    (map : Space (n + k) → Space d) : Prop :=
  match P.primitive.model with
  | .mixed .. => True
  | _ => ∃ I : TerminalCallFlagInput P C map, CallInputChartSources I

/-- Retain the library arrays while reading the actual nonmixed input. -/
theorem nonmixedCallFrameInput_of_sources {d m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : PrimitiveCall d} {C : RealFlagCoordinates F n b}
    {map : Space (n + k) → Space d}
    (sources : PrimitiveLibraryChartCohortSources P.primitive.library)
    (hinput : NonmixedCallInput P C map) : NonmixedCallFrameInput P C map := by
  cases hmodel : P.primitive.model <;>
    simp only [NonmixedCallInput, NonmixedCallFrameInput, hmodel] at hinput ⊢
  all_goals
    first
    | trivial
    | obtain ⟨I⟩ := hinput
      exact ⟨I, callInputChartSources_of_library sources I⟩

end Hilbert16.RawPackets
