import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.InitialChartDataOf
import Hilbert16.TerminalAtlas.Pending.InitialChartData.AimedFamilyData
import Hilbert16.TerminalAtlas.Pending.InitialChartData.Availability
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CertifiedAimed
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CertifiedContinuation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CertifiedProbes
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartPlanning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.CommonContinuationFamily
import Hilbert16.TerminalAtlas.Pending.InitialChartData.FlagEvaluation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ForwardProduction
import Hilbert16.TerminalAtlas.Pending.InitialChartData.IndependentGeometry
import Hilbert16.TerminalAtlas.Pending.InitialChartData.IndependentTests
import Hilbert16.TerminalAtlas.Pending.InitialChartData.PlanFits
import Hilbert16.TerminalAtlas.Pending.InitialChartData.PlannedResponse
import Hilbert16.TerminalAtlas.Pending.InitialChartData.Planning
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeControlledGeometry
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeFamilyData
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeRequest
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeTargets
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProbeVariations
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ProfiledHistories
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RawEvaluation
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ReferenceRegime
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RequestGrowth
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RetainedGeometry
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedControlledFamily
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedFamily
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedTest
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SeedVariations
import Hilbert16.TerminalAtlas.Pending.InitialChartData.SelectedFamilyFacts
import Hilbert16.TerminalAtlas.Pending.InitialChartData.StateContinuation
/-! # Full data for the constant field on a bare flag chart -/

noncomputable section

namespace Hilbert16.TerminalAtlas

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

/- The constant raw atlas is fixed before the requests. Construct the shifted
reference regime, finite request plans on smaller ordinary rooms, compatible
chart determinations, independent anchor tests and their continuing histories.
The raw jets are constant; the nonconstant functions are the prescribed chart
backgrounds and logarithms. All packet data must use this same core. -/
/-- The constant-one core on a bare chart carries full packet data, with no
primitive packet or prior packet data as an input.
Source: 02-flags.tex:288–774; 03-separation.tex:78–112;
04-calculus.tex:90–158; 11-counting.tex:838–871. -/
theorem initialChartData_exists {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
    {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)
    (htail : ∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) :
    Nonempty (PacketData (initialChartCore C hm E V hV hVsub)) :=
  ⟨initialChartDataOf C hm E hV hVsub htail⟩

end Hilbert16.TerminalAtlas
