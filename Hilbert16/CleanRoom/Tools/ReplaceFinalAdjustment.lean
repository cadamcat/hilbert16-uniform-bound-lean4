import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedReferenceAdjustment
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.Transport
/-! # Replacing a final reference correction in a chronological list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U I J E : Endpoint source}

private theorem move_ne_adjust {N L : ℕ} {a : Space N} {c : Space L} (M : Move a c) :
    M.instruction ≠ .adjust := by cases M <;> simp [Move.instruction]

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The last correction of the old list may be replaced by the
correction to the actual completed pullback. The selected prefix is
left intact, the same instruction is used, and the prescribed
completed points need no further selection when they are admitted. -/
theorem ActualStep.replace_final_adjustment {i : Instruction} (step : ActualStep U I i) (isAdjust : i = .adjust)
    (h : U.Earlier I) (tail : I.Earlier E) (t : ℕ → ℕ) (ht : StrictMono t)
    (sel : U.SelectedFields J (U.indexAt E (h.trans tail) ∘ t))
    (regime : RegimeAt I.field.core (I.inputAt E tail ∘ E.anchors.point ∘ t)) :
    ∃ (J' : Endpoint source) (g : J.Earlier J'),
      I.FieldsAt J' (I.inputAt E tail ∘ E.anchors.point ∘ t) (I.indexAt E tail ∘ t) ∧
      J'.instructions = J.instructions ++ [.adjust] ∧
      HEq J'.input J.input ∧ HEq J'.oldNode J.oldNode ∧
      I.instructions = U.instructions ++ [.adjust] ∧ HEq I.input U.input := by
  cases step
  case move l c M ok points => exact (move_ne_adjust M isAdjust).elim
  case absorb => cases isAdjust
  case solve => cases isAdjust
  case narrow => cases isAdjust
  case select => cases isAdjust
  case adjust offset small fixed ok =>
    let I := U.adjustCoordinates offset small fixed ok
    have maps := (Endpoint.at_last_step (D := U) (E := I) (i := .adjust) (f := id) (s := id) rfl).choose_spec
    have input : U.inputAt E (h.trans tail) = I.inputAt E tail := by
      rw [Endpoint.inputAt_trans h tail,maps.1,Function.id_comp]
    have clock : U.indexAt E (h.trans tail) = I.indexAt E tail := by
      rw [Endpoint.indexAt_trans h tail,maps.2,Function.id_comp]
    have tracks := (h.trans tail).tracks_anchors
    let x := I.inputAt E tail ∘ E.anchors.point ∘ t
    have track : Tracks U.anchors.point U.b x (U.indexAt E (h.trans tail) ∘ t) := by
      rw [input] at tracks
      exact ⟨tracks.1.comp ht.tendsto_atTop,tracks.2.1.comp ht.tendsto_atTop,
        fun ε hε => ht.tendsto_atTop.eventually (tracks.2.2 ε hε)⟩
    have fixed' (a : ℕ) (i : Fin k) : x a (Fin.natAdd U.n (U.oldFree i)) =
        U.anchors.point (U.indexAt E (h.trans tail) (t a)) (Fin.natAdd U.n (U.oldFree i)) := by
      have eq := (h.trans tail).transported_fixed (t a) i
      rw [input] at eq
      exact eq
    obtain ⟨J',g,ref,list,root,node,_,_⟩ := sel.adjust_to track fixed' regime
    obtain ⟨B',H',rfl,free,points,time⟩ := ref
    have new : I.FieldsAt H'.endpoint x (I.indexAt E tail ∘ t) := by
      refine ⟨B',H',rfl,free,points,?_⟩
      rw [time,clock]
      rfl
    exact ⟨H'.endpoint,g,new,list,root,node,U.history.adjust_instructions offset small fixed ok,HEq.rfl⟩

#print axioms ActualStep.replace_final_adjustment

end Hilbert16.CleanRoom
