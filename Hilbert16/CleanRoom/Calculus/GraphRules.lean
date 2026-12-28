import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.CoherentBandAtlas
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.GraphProductRoom
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.SolvedNode
import Hilbert16.CleanRoom.Calculus.TerminalImplicitAtlas
/-! # The marks of the sheets of a graph

On a graph of recorded sheets the tested sheet of a representative solves the old equations at the old determination of its mark, in
every band. The terminal sheet is the ordinary limit, which is read at every mark over the whole ordinary room.
Source: `04-calculus.tex:90–109,223–241,825–855,889–939,998–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}

/-- The sheets of a graph solve the equations at the old determinations of their marks, and the terminal sheet is read at every mark.
Source: `04-calculus.tex:90–109,223–241,825–855,889–939,998–1004`. -/
structure GraphRules (G : LiftedImplicitGraph S R B) : Prop where
  sheet : ∀ {sign : Bool} {j : Fin m} {L : G.Lift} {y : ComplexSpace (n + k)} (r : VectorRepresentativeAt (G.atDepth sign j.castSucc) L y),
    ∃ sheet : TestedSheet P sign j y, sheet.lift = G.erase L ∧
      sheet.graph =ᶠ[𝓝 y] (G.atDepth sign j.castSucc).value r.representative
  terminal : ∀ (sign : Bool) (L : G.Lift) (y : ComplexSpace (n + k)), (fun j => y (Fin.castAdd k j)) ∈ G.ordinary.complexDomain →
    Nonempty (VectorRepresentativeAt (G.atDepth sign (Fin.last m)) L y)

/-- The graph of the recorded sheets has these rules. Source: `04-calculus.tex:223–241,825–855,889–939`. -/
theorem recordedGraph_rules {X : CentreScheme F n q} {K : SheetRule Tag m n k q} {unique : RecordsUnique P X}
    {L : OrdinaryImplicitLimit P} {products : GraphProductRoom R L.realDomain} {real : RealSheetsRecorded S X K R B products} :
    GraphRules (recordedGraph X K unique R B L products real) where
  sheet r := by
    obtain ⟨sheet, selected, same⟩ := recordedGraph_selected r
    exact ⟨sheet, selected.lift, by rw [same]⟩
  terminal sign t y hy := by
    have last : (recordedGraph X K unique R B L products real).atDepth sign (Fin.last m) = terminalImplicitAtlas (PathLift Tag k) L := by
      change Fin.lastCases (motive := fun _ => LiftedVectorFunction (PathLift Tag k) (n + k) q) (terminalImplicitAtlas (PathLift Tag k) L)
        (fun band => coherentBandAtlas (fun a : RecordedIndex S X K sign band => a.sheet) RecordedIndex.mark
          (RecordedIndex.agree unique)) (Fin.last m) = _
      exact Fin.lastCases_last
    rw [last]
    exact ⟨terminalImplicitAtlas.representative L t hy⟩

namespace GraphRules

variable {G : LiftedImplicitGraph S R B} (h : GraphRules G)

include h in
/-- Near a point of a sheet the equations are read at the old determination, and vanish there.
Source: `04-calculus.tex:223–241,889–939`. -/
theorem equation {sign : Bool} {j : Fin m} {L : G.Lift} {y : ComplexSpace (n + k)} (r : VectorRepresentativeAt (G.atDepth sign j.castSucc) L y)
    (c : Fin q) : ∃ e : RepresentativeAt ((P.equation c).raw sign ⟨j.castSucc, 0⟩) (G.erase L)
      ((G.atDepth sign j.castSucc).graphInput r.representative y),
      ∀ᶠ z in 𝓝 y, ((P.equation c).raw sign ⟨j.castSucc, 0⟩).value e.representative
        ((G.atDepth sign j.castSucc).graphInput r.representative z) = 0 := by
  obtain ⟨sheet, lift, germ⟩ := h.sheet r
  have at' (z : ComplexSpace (n + k)) (inside : z ∈ sheet.domain) (same : sheet.graph z = (G.atDepth sign j.castSucc).value r.representative z) :
      ordinaryGraphInput z (sheet.graph z) = (G.atDepth sign j.castSucc).graphInput r.representative z :=
    congrArg (ordinaryGraphInput z) same
  refine ⟨⟨sheet.equationRepresentative c, ?_, (sheet.equation_lift c).trans lift⟩, ?_⟩
  · rw [← at' y sheet.contains germ.self_of_nhds]
    exact sheet.equation_room y _ (sheet.graph_room y sheet.contains) c
  · filter_upwards [sheet.domain_open.mem_nhds sheet.contains, germ] with z inside same
    rw [← at' z inside same]
    exact sheet.exact_equation z inside c

include h in
/-- The same in the reading with all representatives. Source: `04-calculus.tex:223–241,889–939`. -/
theorem solves (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) {sign : Bool} {j : Fin m}
    {L : G.Lift} {y : ComplexSpace (n + k)} (r : VectorRepresentativeAt (G.atDepth sign j.castSucc) L y) (c : Fin q) :
    ∀ᶠ z in 𝓝 y, Reading.value (At := sourceAtlas symbols A) (sign := sign) (p := j.castSucc) (.equation c) 0 (.full (G.erase L))
      ((G.atDepth sign j.castSucc).graphInput r.representative z) = 0 := by
  obtain ⟨e, zero⟩ := h.equation r c
  have near := Reading.value_packet (symbols := symbols) (A := A) (s := .equation c) (α := (0 : Space j.castSucc.val)) e
  have cont : ContinuousAt ((G.atDepth sign j.castSucc).graphInput r.representative) y :=
    ((G.atDepth sign j.castSucc).graphInput_smooth r.representative).continuousOn.continuousAt
      (((G.atDepth sign j.castSucc).domain_open _).mem_nhds r.contains)
  filter_upwards [zero, cont.eventually near] with z hz same
  exact same.trans hz

end GraphRules

#print axioms recordedGraph_rules
#print axioms GraphRules.solves

end Hilbert16.CleanRoom.Series
