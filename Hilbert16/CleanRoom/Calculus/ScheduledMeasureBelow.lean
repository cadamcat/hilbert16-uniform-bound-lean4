import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledCommonEquations
import Hilbert16.CleanRoom.Calculus.ScheduledCommonFrame
import Hilbert16.CleanRoom.Calculus.ScheduledDirectSlot
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredGraph
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredSlots
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledScalarGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedList
import Hilbert16.CleanRoom.Calculus.ScheduledStoredBelow
import Hilbert16.CleanRoom.Calculus.ScheduledSuccessorWindows
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolPayment
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The common graph on every evaluated cut

For each finite list use a power below that of its evaluation
and at most the power used for the stored equations. This lets
the very same comparison graph serve all the lists.
Source: `04-calculus.tex:197–241,663–694,795–869,927–953,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open JointGrowth JointGrowth.LaterWordsDraft JointGrowth.ReserveDraft Series
open Hilbert16.InversePackets.DatumEstimates Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {choice : PreparedSquareSheetSelection (S := S) V.atFloor 0}
  [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
  {cut : PacketRestriction S.context (raw 0).core} {order : ℕ} {near : ℕ → Set (ComplexSpace (n + q))}
  {p : ℝ} {low : 2 < p} {high : p ≤ V.power}

set_option maxHeartbeats 2400000 in
theorem SuccessorWindows.measureBelow (W : SuccessorWindows choice)
    (fixed : ∃ U, CommonFrameRooms V U) (oldEquations : CommonEquationSelections S V.atFloor)
    (input : ScheduledSourcedOn ((V.atPower p low high).restrict cut) near order (fun e => (raw e).core))
    (close : UsesPaidContinuations (raw 0).core) (operands : DerivativeRule.PreparedOperands (raw 0).core)
    (source : DirectWindowEvolution (raw 0).core)
    (equations : CarriesEquations P raw) (carried : CarriesContext S raw)
    (symbols : SymbolKeepsEntry (contextSymbols S))
    (evolution : ∀ C : PacketCore choice.sheets.graph.Lift F n b, DirectWindowEvolution C)
    (paid : ∀ C : PacketCore choice.sheets.graph.Lift F n b, UsesPaidContinuations C)
    (prepared : ∀ C : PacketCore choice.sheets.graph.Lift F n b, DerivativeRule.PreparedOperands C) :
    MeasuredGraph choice raw := by
  classical
  obtain ⟨U, frame⟩ := fixed
  let t := min V.atFloor.power ((V.atPower p low high).restrict cut).floorPower
  have t0 : 2 < t := lt_min V.atFloor.room (ServedChart.two_lt_floorPower _)
  have short : t ≤ V.atFloor.power := min_le_left _ _
  have smaller : t < ((V.atPower p low high).restrict cut).power :=
    (min_le_right _ _).trans_lt (ServedChart.floorPower_lt _)
  obtain ⟨zone, narrowed, geometry⟩ := input.below ⟨U, (frame.atPower low high).restrict cut⟩
    close operands source t0 smaller
  let clean (i : Fin v) := decide ((raw i).core.tree.array.IsPositive)
  have positive (i) (yes : clean i = true) : (raw i).core.tree.array.IsPositive := of_decide_eq_true yes
  exact W.measuredGraph (raw := raw) (cut := cut) (p := t) (low := t0) (high := short)
    le_rfl (frame.atPower V.two_lt_floorPower V.floorPower_lt.le) oldEquations narrowed
    close operands equations carried clean positive (narrowed.childrenAt geometry) symbols evolution paid prepared

#print axioms SuccessorWindows.measureBelow

end Hilbert16.CleanRoom.Route
