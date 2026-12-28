import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.LocalElimination.Source.ForwardCohortRoom
import Hilbert16.LocalElimination.Source.ForwardConcreteCohort
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
/-! # Forward coverage and concrete plans of selected primitive packets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.Blueprint Hilbert16.LocalElimination

variable {a : ℕ} {K : ScalarKernel a}

/-- The forward room and the original primitive chart responses are selected
on the array of the same library packet.
Source: 04-calculus.tex:90–158,245–313; 08-mixed.tex:1491–1570. -/
def PrimitiveLibraryForwardCohorts {model : PrimitiveCertificate K}
    (L : RetestablePrimitiveLibrary model) : Prop :=
  ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
    (D : RealFlagCoordinates F n b) (A : PrimitiveFlagMap model D) (word : List (Fin a)),
    ForwardFreeRoomCohort A word (L.packet m n k F b D A word).core.tree.array

/-- The ordinary library source is the projection on the same selected array. -/
theorem PrimitiveLibraryForwardCohorts.cohortSources {model : PrimitiveCertificate K}
    {L : RetestablePrimitiveLibrary model} (h : PrimitiveLibraryForwardCohorts L) :
    PrimitiveLibraryChartCohortSources L :=
  fun m n k F b D A word => (h m n k F b D A word).cohortSource

/-- The library retains a forward concrete plan on its literal selected array. -/
def PrimitiveLibraryForwardPlanSources {model : PrimitiveCertificate K}
    (L : RetestablePrimitiveLibrary model) : Prop :=
  ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
    (D : RealFlagCoordinates F n b) (A : PrimitiveFlagMap model D) (word : List (Fin a)),
    ChartFramedWithForwardPlanSource A word (L.packet m n k F b D A word).core.tree.array

theorem PrimitiveLibraryForwardPlanSources.forwardCohorts {model : PrimitiveCertificate K}
    {L : RetestablePrimitiveLibrary model} (h : PrimitiveLibraryForwardPlanSources L) :
    PrimitiveLibraryForwardCohorts L :=
  fun m n k F b D A word => (h m n k F b D A word).forwardCohort

theorem PrimitiveLibraryForwardPlanSources.concretePlans {model : PrimitiveCertificate K}
    {L : RetestablePrimitiveLibrary model} (h : PrimitiveLibraryForwardPlanSources L) :
    PrimitiveLibraryConcretePlanSources L :=
  fun m n k F b D A word => (h m n k F b D A word).concretePlan

end Hilbert16.RawPackets
