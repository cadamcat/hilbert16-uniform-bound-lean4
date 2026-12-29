import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTrialResidualBound
import Hilbert16.Blueprint.FlagCalculus.GraphCoordinates
import Hilbert16.Blueprint.FlagCalculus.LocalTubeSheets
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.LocalPaidTrial
/-! # The contracted sheet at an actual comparison point -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {system : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom system} {branch : RealOrdinaryBranch room.problem}
  {W : PacketRequest m n k b}

/-- A tube chart with one retained old tag is a sheet chart of that tag: on the open tube the
pointwise reading with a fixed tag gives the germ of every old band raw.
Source: `04-calculus.tex:825–855,908–925`. -/
theorem LocalTubeChart.tubeSheetChart {sign : Bool} {band : Fin m}
    {E : ComplexTubeEquation (n + k) q} (chart : LocalTubeChart P sign band E) :
    TubeSheetChart (system := system) sign band E chart.lift := by
  refine ⟨fun y x inside => ⟨chart.lift, rfl, fun _ => rfl, fun i => ?_⟩,
    chart.first_domain, chart.retained_room⟩
  obtain ⟨r, _⟩ := chart.represented y x inside i
  refine ⟨r, ?_⟩
  have placement : Continuous
      (fun w : ComplexSpace (n + k) × ComplexSpace q => ordinaryGraphInput w.1 w.2) := by
    change Continuous (ordinaryGraphEquiv n k q)
    exact (ordinaryGraphEquiv n k q).continuous
  have near : ∀ᶠ w in 𝓝 (y, x), ordinaryGraphInput w.1 w.2 ∈
      ((P.equation i).raw sign ⟨band.castSucc, 0⟩).domain r.representative :=
    placement.continuousAt.eventually
      ((((P.equation i).raw sign ⟨band.castSucc, 0⟩).domain_open _).mem_nhds r.contains)
  filter_upwards [E.tube_open.mem_nhds inside, near] with w inTube onRaw
  exact chart.toLocallyLiftedTubeEquations.representative_value i r.representative r.same_lift
    inTube onRaw

end Hilbert16.CleanRoom
