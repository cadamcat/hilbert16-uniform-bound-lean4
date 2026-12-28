import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.ChartFrameCohortSource
/-! # Retained chart response sources for one primitive library

The chart witnesses refer to the arrays of the library's actual packet
selector. The library keeps its original constructions and retest diagrams;
packets in smaller common chart frames are chosen with their source witnesses.
Source: `04-calculus.tex:90–158,245–313`; `11-counting.tex:838–871`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}

/-- Forgetting the extra source gives the original chart realization while
keeping its selected packet and all item-domain conclusions.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/
theorem ChartFramedWithCohortSource.chartFramed
    (h : ChartFramedWithCohortSource A word array) : ChartFramed A word array := by
  obtain ⟨E₀, V₀, hopen, href, h⟩ := h
  refine ⟨E₀, V₀, hopen, href, fun E hE V hopen hV href => ?_⟩
  obtain ⟨Q, harray, htransitions, hlabels, huses, _⟩ := h E hE V hopen hV href
  exact ⟨Q, harray, htransitions, hlabels, huses⟩

/-- Every array selected by this same retestable library has a chart-frame
realization with its concrete common-threshold response source retained.
The source belongs to each selected chart packet, not to an independently
chosen realization of that packet's real function.
Source: `04-calculus.tex:90–158,245–313`; `11-counting.tex:838–871`. -/
def PrimitiveLibraryChartCohortSources (L : RetestablePrimitiveLibrary model) : Prop :=
  ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
    (C : RealFlagCoordinates F n b) (A : PrimitiveFlagMap model C) (word : List (Fin a)),
    ChartFramedWithCohortSource A word (L.packet m n k F b C A word).core.tree.array

end Hilbert16.RawPackets
