import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlainSteps
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPositionNumber
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleActive
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
/-! # The initial physical chart of a visible center -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift


open ContinuousLinearMap

private def insertion (n k : ℕ) (j : Fin (n+k)) : Fin (n+1+k) :=
  Fin.addCases (fun i => Fin.castAdd k (Fin.castAdd 1 i)) (Fin.natAdd (n+1)) j

private theorem insert_old (j : Fin (n+k)) (i : Fin (n+1))
    (eq : insertion n k j = Fin.castAdd k i) : i.val + 1 < n+1 := by
  induction j using Fin.addCases <;>
    simp only [insertion, Fin.addCases_left, Fin.addCases_right,
      Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at eq <;> omega

private theorem insert_read (x : Space (n+k)) (u : Space 1) (j : Fin (n+k)) :
    realOrdinaryGraphInput x u (insertion n k j) = x j := by
  induction j using Fin.addCases <;>
    simp only [insertion, Fin.addCases_left, Fin.addCases_right, realOrdinaryGraphInput,
      Fin.append_left, Fin.append_right, packetOrdinaryInput, packetFreeInput]

variable {q : ℕ} (X : ScheduledActiveRows V.lower q)

def initialRows : Rows V q where
  pick := insertion n k ∘ X.rows
  old := fun a i eq => insert_old (X.rows a) i eq
  ordinary := by
    intro i hi
    let j : Fin n := ⟨i.val, by omega⟩
    obtain ⟨a, ha⟩ := X.ordinary j
    refine ⟨a, ?_⟩
    change insertion n k (X.rows a) = _
    rw [ha]
    erw [insertion, Fin.addCases_left]
    rfl
  extra := by
    intro i hi
    obtain ⟨a, ha⟩ := X.extra i hi
    refine ⟨a, ?_⟩
    change insertion n k (X.rows a) = _
    rw [ha]
    erw [insertion, Fin.addCases_right]

private theorem initial_charges {l : ℕ} (β : Space l) :
    ChargedSince E (E.path.length+1) β := by
  intro p hp le
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
  have lt : j < E.path.length := (List.getElem?_eq_some_iff.mp hj).choose
  have eq := ScheduledPositions.index (E := E) hj
  omega

theorem initial_square (uncut : H.endpoint.NoCut) :
    ∃ Q : V.Past V.lower, Q.clock = id ∧ (∀ β, Q.mark.Paid β) ∧
      ∀ a, (Q.square (initialRows X) X.vary X.unit X.frozen).jacobian a =
        ContinuousLinearMap.id ℝ (Space q) := by
  obtain ⟨Q, clock, read, len⟩ := V.initial_past uncut
  refine ⟨Q, clock, ?_, ?_⟩
  · intro β
    unfold Mark.Paid mark
    dsimp only
    rw [len]
    have first := PlainExtension.solve C.center.ambient _ C.center.regular C.center.step
    exact (initial_charges (E := C.center.ambient.endpoint) β).plain
      (first.trans (PlainExtension.select C.center.history V.selected V.strict))
  · have eq : Q.observe (initialRows X) = ⇑(coordinateSelector (𝕜 := ℝ) X.rows) := by
      have h : Q.mark.input = C.center.input := read
      rw [observe, h]
      funext y j
      exact insert_read y (C.center.step.branch.value y) (X.rows j)
    intro a
    rw [Q.square_jacobian, eq, ContinuousLinearMap.fderiv]
    exact ContinuousLinearMap.ext fun v => funext (X.read v)

#print axioms initialRows
#print axioms initial_square

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
