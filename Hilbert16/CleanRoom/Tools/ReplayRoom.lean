import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.ReplayKinds
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Transport
/-! # Power rooms along a replayed continuation

A store, a selection, an affine or passive move and a regular solve
keep the power balls about the anchors on the slices fixing given free
inputs, read on the index map of the operation. Hence so does a replayed
continuation made of these operations.
Source: `04-calculus.tex:223–241,998–1105`, `05-elimination.tex:96–98,495–506,645–647`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem Move.kept_of_keepsRoom {n l k : ℕ} {b : Space n} {c : Space l} (M : Move b c)
    (allowed : M.instruction.KeepsRoom) (x : ℕ → Space (n + k)) :
    ∀ a, M.input k (M.sample k x a) = x a := by
  cases M with
  | affine b c L => exact Move.input_sample_affine b c L x
  | passive b r z hz => exact Move.input_sample_passive b r z hz x
  | «section» l => exact allowed.elim

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- One actual operation keeping rooms carries the power room about the
anchors to the next chart, on its index map. -/
theorem ActualStep.room {U V : Endpoint source} {j : Instruction} (h : ActualStep U V j)
    (allowed : j.KeepsRoom) {k₀ : ℕ} (free : Fin k₀ → Fin U.k) (free' : Fin k₀ → Fin V.k)
    (hfree : ∀ i, (free' i).val = (free i).val) {ρ : ℕ → ℝ} {pw : ℕ}
    (room : RoomIn U.anchors.point ρ pw (frozenSlice free U.anchors.point) U.field.core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) (g : U.Earlier V) :
    RoomIn V.anchors.point (ρ ∘ U.indexAt V g) pw (frozenSlice free' V.anchors.point)
      V.field.core.realDomain := by
  cases h with
  | absorb U f adm ok pos can =>
    have same : free' = free := funext fun i => Fin.ext (hfree i)
    subst free'
    have e : U.indexAt (U.history.absorb f adm ok pos can).endpoint g =
        fun a => a + (Stage.store_tail U.slots U.anchors f ok U.history.ready can).choose :=
      U.history.absorb_indexAt f adm ok pos can g
    rw [e]
    exact U.history.roomIn_absorb f adm ok pos can room unit
  | move U M ok points =>
    have same : free' = free := funext fun i => Fin.ext (hfree i)
    subst free'
    have kept := Move.kept_of_keepsRoom M allowed (k := U.k) U.anchors.point
    have e : U.indexAt (U.afterMove M ok points) g = id := U.history.move_indexAt M ok points g
    rw [e,Function.comp_id]
    exact U.history.roomIn_move M ok points kept room
      (Eventually.of_forall fun i => frozen_move_into M free U.anchors.point _
        (U.history.move_anchors M ok points) kept i) unit
  | solve H idx reg ok s strict along =>
    have same : free' = free := funext fun i => Fin.ext (hfree i)
    subst free'
    have e : H.endpoint.indexAt (H.implicit idx reg ok s strict along).endpoint g = s :=
      H.implicit_indexAt idx reg ok s strict along g
    rw [e]
    exact H.roomIn_implicit idx reg ok s strict along room
      (Eventually.of_forall fun i => frozen_implicit_into free H.endpoint.anchors.point s _
        (H.implicit_anchors idx reg ok s strict along) i) unit
  | select U s grows =>
    have same : free' = free := funext fun i => Fin.ext (hfree i)
    subst free'
    have e : U.indexAt (U.selectAnchors s grows) g = s := U.history.subsequence_indexAt s grows g
    rw [e]
    exact room.reindex grows.tendsto_atTop
  | adjust => exact allowed.elim
  | narrow => exact allowed.elim

set_option maxHeartbeats 4000000 in
/-- A replayed continuation of operations keeping rooms carries the power
room of the replaying chart to its end, on the composed index map. -/
theorem Retention.Trace.room {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'}
    {is js : List Instruction} (h : p.Trace r is js) (allowed : ∀ j ∈ js, j.KeepsRoom)
    {k₀ : ℕ} (free : Fin k₀ → Fin D.k) (free' : Fin k₀ → Fin D'.k)
    (hfree : ∀ i, (free' i).val = (free i).val) {ρ : ℕ → ℝ} {pw : ℕ}
    (room : RoomIn D.anchors.point ρ pw (frozenSlice free D.anchors.point) D.field.core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 ≤ ρ i ∧ ρ i ≤ 1) (g : D.Earlier D') :
    RoomIn D'.anchors.point (ρ ∘ D.indexAt D' g) pw (frozenSlice free' D'.anchors.point)
      D'.field.core.realDomain := by
  induction h generalizing ρ with
  | @nil E D p =>
    have same : free' = free := funext fun i => Fin.ext (hfree i)
    subst free'
    have e : D.indexAt D g = id := Endpoint.indexAt_refl g
    rw [e,Function.comp_id]
    exact room
  | @cons E D E₁ D₁ E' D' p q r i j is js actual _ record rest ih =>
    have step := record.2.1
    have n₁ : D.Earlier D₁ := step.earlier
    have n₂ : D₁.Earlier D' := rest.earlier.2
    have counts := step.counts
    let free₁ : Fin k₀ → Fin D₁.k := fun i => ⟨(free i).val,by rw [counts.2]; exact (free i).isLt⟩
    have room₁ := step.room (allowed j (by simp)) free free₁ (fun _ => rfl) room unit n₁
    have unit₁ : ∀ᶠ i in atTop, 0 ≤ (ρ ∘ D.indexAt D₁ n₁) i ∧ (ρ ∘ D.indexAt D₁ n₁) i ≤ 1 :=
      (Endpoint.indexAt_strictMono n₁).tendsto_atTop.eventually unit
    have final := ih (fun j hj => allowed j (by simp [hj])) free₁ free' (fun i => hfree i) room₁ unit₁ n₂
    have e : D.indexAt D' g = D.indexAt D₁ n₁ ∘ D₁.indexAt D' n₂ := Endpoint.indexAt_trans n₁ n₂
    rw [e,← Function.comp_assoc]
    exact final
  | @selected E D D₁ E' D' p q r l is js actual _ _ _ _ _ rest ih =>
    have n₁ : D.Earlier D₁ := actual.earlier
    have n₂ : D₁.Earlier D' := rest.earlier.2
    have counts := actual.counts
    let free₁ : Fin k₀ → Fin D₁.k := fun i => ⟨(free i).val,by rw [counts.2]; exact (free i).isLt⟩
    have room₁ := actual.room (allowed .select (by simp)) free free₁ (fun _ => rfl) room unit n₁
    have unit₁ : ∀ᶠ i in atTop, 0 ≤ (ρ ∘ D.indexAt D₁ n₁) i ∧ (ρ ∘ D.indexAt D₁ n₁) i ≤ 1 :=
      (Endpoint.indexAt_strictMono n₁).tendsto_atTop.eventually unit
    have final := ih (fun j hj => allowed j (by simp [hj])) free₁ free' (fun i => hfree i) room₁ unit₁ n₂
    have e : D.indexAt D' g = D.indexAt D₁ n₁ ∘ D₁.indexAt D' n₂ := Endpoint.indexAt_trans n₁ n₂
    rw [e,← Function.comp_assoc]
    exact final

#print axioms ActualStep.room
#print axioms Retention.Trace.room

end Hilbert16.CleanRoom
