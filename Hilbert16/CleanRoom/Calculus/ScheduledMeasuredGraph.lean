import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.IndexedCutGeometry
import Hilbert16.CleanRoom.Calculus.IndexedPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedSquareSelectedSolve
import Hilbert16.CleanRoom.Calculus.RoomPulledCore
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledChartSolved
import Hilbert16.CleanRoom.Calculus.ScheduledCommonEquations
import Hilbert16.CleanRoom.Calculus.ScheduledCommonPrograms
import Hilbert16.CleanRoom.Calculus.ScheduledDirectSlot
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledListReservations
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredSlots
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPricedLater
import Hilbert16.CleanRoom.Calculus.ScheduledReservedLater
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedList
import Hilbert16.CleanRoom.Calculus.ScheduledSuccessorWindows
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolPayment
import Hilbert16.CleanRoom.Calculus.ScheduledTrialCut
import Hilbert16.CleanRoom.Calculus.ScheduledTrialPrices
import Hilbert16.CleanRoom.Calculus.ScheduledTrialReceipt
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.Calculus.SeriesCore
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedBounds
import Hilbert16.CleanRoom.Calculus.SolvedLater
import Hilbert16.CleanRoom.Calculus.SolvedList
import Hilbert16.CleanRoom.Calculus.SolvedMembersOfGraph
import Hilbert16.CleanRoom.Calculus.SolvedRestricted
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.WideSlotChart
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The prepared answers on the graph of a regular square

The head has a recorded history with the order of the comparison
sheet. Keep the entering prefixes of the active items for all later
selections. The recorded list on the graph uses those same answers.
Source: `03-separation.tex:132–147,191–205`,
`04-calculus.tex:197–241,663–694,795–869,927–953,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {weight : ℝ} {K : PacketCore Tag F (n + q) (Fin.append b u)}
  {cut : PacketRestriction S.context K} {old : Fin v → FrameAtom K}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P}
  {Gx : SheetGraph Xw L weight} {D : PreparedListAnswerData (V.restrict cut) old g}
  {C' : PacketCore Gx.graph.Lift F n b} {V' : ServedChart C'} {X : SolvedMembers Gx.graph old C'}
  {growth : Fin v → PacketRequest m n k b → ℝ} {kept : KeptItems m v} {A : TrialPrices m k v b}

theorem CommonTrialBuilder.measuredList [NeZero v]
    (build : CommonTrialBuilder D Gx X V' growth kept A)
    (measured : D.UniformFloors) (preserve : kept.PreservesEntry k b) :
    let members := X.withOperandRoot true
    ∃ (lists : Fin v → ItemDomainLists m n b)
      (answers : PreparedListAnswerData V' (members.atom lists) growth),
      answers.ShortWindows ∧ answers.MeasuredFirst ∧ answers.EntryContinuations :=
  ⟨solvedLists (X.withOperandRoot true) kept, pricedAnswers D X V' growth kept A,
    build.measured measured preserve⟩

#print axioms CommonTrialBuilder.measuredList

end Hilbert16.CleanRoom.Series

namespace Hilbert16.CleanRoom.Route

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.CleanRoom.Series
open Hilbert16.InversePackets.DatumEstimates Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {weight : ℝ} {choice : PreparedSquareSheetSelection (S := S) V weight}
  [NeZero v] {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}
  {cut : PacketRestriction S.context (raw 0).core} {order : ℕ} {near : ℕ → Set (ComplexSpace (n + q))}
  {p : ℝ} {low : 2 < p} {high : p ≤ V.power}

set_option maxHeartbeats 1500000 in
theorem SuccessorWindows.measuredGraph (W : SuccessorWindows choice) (weight0 : 0 ≤ weight)
    {U : Set (ComplexSpace (n + q))} (fixed : CommonFrameRooms V U)
    (oldEquations : CommonEquationSelections S V)
    (input : ScheduledSourcedOn ((V.atPower p low high).restrict cut) near order (fun e => (raw e).core))
    (close : UsesPaidContinuations (raw 0).core) (operands : DerivativeRule.PreparedOperands (raw 0).core)
    (equations : CarriesEquations P raw) (carried : CarriesContext S raw)
    (clean : Fin v → Bool) (positive : ∀ i, clean i = true → (raw i).core.tree.array.IsPositive)
    (children : HasCommonChildren ((V.atPower p low high).restrict cut)
      (fun i => (input.listed.occurrenceGeometry.1 i).atom))
    (symbols : SymbolKeepsEntry (contextSymbols S))
    (evolution : ∀ C : PacketCore choice.sheets.graph.Lift F n b, DirectWindowEvolution C)
    (paid : ∀ C : PacketCore choice.sheets.graph.Lift F n b, UsesPaidContinuations C)
    (prepared : ∀ C : PacketCore choice.sheets.graph.Lift F n b, DerivativeRule.PreparedOperands C) :
    MeasuredGraph choice raw := by
  let geometry := input.listed.occurrenceGeometry
  obtain ⟨tag, direction, served, t, tlow, less, facts⟩ :=
    W.serveCut (raw := raw) (cut := cut) (p := p) (low := low) (high := high) weight0 fixed oldEquations input close operands equations carried clean positive children
  obtain ⟨area, rooms⟩ := facts.2.2.2.2.1
  obtain ⟨g, D, growth, kept, A, estimates⟩ := facts.2.2.2.2.2
  have build := estimates.2.2.2.2
  obtain ⟨lists, answers, short, initial, later⟩ :=
    CommonTrialBuilder.measuredList (V := V.atPower t tlow (less.le.trans high)) (cut := cut)
      (D := D) (Gx := choice.sheets) build estimates.2.1 (estimates.2.2.2.1 symbols)
  exact MeasuredGraph.of_measured (choice := choice) (raw := raw) cut geometry.1 geometry.2.1
    clean positive tag direction served (V.atPower p low high) geometry.2.2 equations carried facts.1 facts.2.1
    lists rooms estimates.2.2.1 answers short initial later (evolution _) (paid _) (prepared _) facts.2.2.1

#print axioms SuccessorWindows.measuredGraph

end Hilbert16.CleanRoom.Route
