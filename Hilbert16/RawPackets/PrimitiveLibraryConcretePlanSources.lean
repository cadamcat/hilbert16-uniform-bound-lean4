import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
/-! # Concrete plan sources on a primitive library's selected arrays

Each source retains its original concrete dispersal before the smaller
chart and free room are selected. The array is the one selected by this
same library's packet constructor.
Source: `04-calculus.tex:90–158,245–313`; `11-counting.tex:838–871`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}

/-- Concrete plan provenance is retained on every actual selected array of
this library, with its own original chart dispersal fixed before restriction. -/
def PrimitiveLibraryConcretePlanSources (L : RetestablePrimitiveLibrary model) : Prop :=
  ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
    (C : RealFlagCoordinates F n b) (A : PrimitiveFlagMap model C) (word : List (Fin a)),
    ChartFramedWithConcretePlanSource A word (L.packet m n k F b C A word).core.tree.array

/-- The old source is projected on the same library and its same selector. -/
theorem PrimitiveLibraryConcretePlanSources.cohortSources
    {L : RetestablePrimitiveLibrary model} (h : PrimitiveLibraryConcretePlanSources L) :
    PrimitiveLibraryChartCohortSources L :=
  fun m n k F b C A word => (h m n k F b C A word).cohortSource

end Hilbert16.RawPackets
