import Hilbert16.Blueprint.Elimination.AdditiveLibraries.ToAdmittedPrimitive
import Hilbert16.Blueprint.Elimination.OneRateLibraries.EveryColumnPrimitiveLibrary
import Hilbert16.Blueprint.Elimination.OneRateLibraries.ToAdmittedPrimitive
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
/-! # Primitive admissions with chart sources on their stored library

The original admitted primitive and its actual library are retained together
with the chart-source witness chosen by that library's construction.
Source: `04-calculus.tex:90–158,245–313`; `10-terminal.tex:9–49,846–946`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A source-bearing admission retains the entire original primitive and a
chart source on that same stored library. Source: `04-calculus.tex:90–158`;
`10-terminal.tex:9–49,846–946`. -/
structure ChartSourceAdmittedPrimitive (a : ℕ) extends AdmittedPrimitive a where
  chart_sources : PrimitiveLibraryChartCohortSources toAdmittedPrimitive.library

/-- Attach source evidence to the exact primitive already constructed.
Source: `04-calculus.tex:90–158`; `10-terminal.tex:9–49,846–946`. -/
def ChartSourceAdmittedPrimitive.ofPrimitive {a : ℕ} (P : AdmittedPrimitive a)
    (source : PrimitiveLibraryChartCohortSources P.library) : ChartSourceAdmittedPrimitive a :=
  ⟨P, source⟩

/-- Forgetting the source witness keeps the entire original admission.
Source: `10-terminal.tex:9–49,846–946`. -/
theorem ChartSourceAdmittedPrimitive.ofPrimitive_original {a : ℕ} (P : AdmittedPrimitive a)
    (source : PrimitiveLibraryChartCohortSources P.library) :
    (ofPrimitive P source).toAdmittedPrimitive = P := rfl

/-- The original library adapter and state tube retain source on the same
selected library. Source: `04-calculus.tex:90–158`; `10-terminal.tex:964–1036`. -/
def ChartSourceAdmittedPrimitive.ofLibrary {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} (L : RetestablePrimitiveLibrary model)
    (room : UniformKernelStateRoom K) (working : model.WorkingRoom) (source : PrimitiveLibraryChartCohortSources L) :
    ChartSourceAdmittedPrimitive a :=
  ofPrimitive (L.toAdmittedPrimitive room working) source

/-- The every-column library adapter retains its original primitive and
source on its exact underlying library. Source: `07-regular.tex:528–639`;
`04-calculus.tex:90–158`; `10-terminal.tex:964–1036`. -/
def ChartSourceAdmittedPrimitive.ofEveryColumnLibrary {a : ℕ} {K : ScalarKernel a}
    {model : PrimitiveCertificate K} (L : EveryColumnPrimitiveLibrary model)
    (room : UniformKernelStateRoom K) (working : model.WorkingRoom)
    (source : PrimitiveLibraryChartCohortSources L.library) : ChartSourceAdmittedPrimitive a :=
  ofPrimitive (L.toAdmittedPrimitive room working) source

end Hilbert16.RawPackets
