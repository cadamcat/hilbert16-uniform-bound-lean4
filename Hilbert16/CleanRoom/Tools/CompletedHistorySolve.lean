import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.CompletedHistoryIdentity
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.RegimeIndependentSolve
import Hilbert16.CleanRoom.Tools.SelectedHistoryIdentity
/-! # Replaying the actual implicit graph at completed reference points -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d q : ℕ} {G : FlagSignature M K} {c : Space N} {u : Space q}
  {Y : Fin (d+1) → RealPacketField Tag G (N+q) (Fin.append c u)}
  {B : PacketRegimeWitness (Y 0).core}

private theorem completedSolutionFields {idx : Fin q → Fin (d+1)}
    {ready : Stage.Ready Y} {reg : Stage.Regular Y idx}
    {J J' : Stage.Solution Y idx ready reg} (eq : J' = J)
    {BJ : PacketRegimeWitness (J.scalar 0).core} {BJ' : PacketRegimeWitness (J'.scalar 0).core}
    (H : StageHistory source J.scalar BJ) (H' : StageHistory source J'.scalar BJ')
    (free : H'.oldFree = H.oldFree) (x : ℕ → Space (N+K)) (t : ℕ → ℕ)
    (points : BJ'.point = x) (clock : H'.endpoint.index = H.endpoint.index ∘ t) :
    H.endpoint.FieldsAt H'.endpoint x t := by
  subst J'
  exact fieldsAt H H' rfl free x t points clock

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected graph and scalar list are literally the same. The
old solve's selection is already included in the new start clock,
so the new solve uses its identity selection. -/
theorem completed_implicit (H : StageHistory source Y B) (idx : Fin q → Fin (d+1))
    (reg : Stage.Regular Y idx) (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome)
    (s : ℕ → ℕ) (hs : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a)))) :
    Endpoint.CompletedStep H.endpoint (H.implicit idx reg ok s hs along).endpoint (.solve c u idx) := by
  intro h t W U' replay
  obtain ⟨B',H',rfl,free,pointsEq,clock⟩ := replay
  let E := H.implicit idx reg ok s hs along
  have read : Stage.solveWithRaws Y B' idx H'.ready reg = Stage.solveWithRaws Y B idx H.ready reg :=
    Stage.solveWithRaws_regime_irrel Y B' B idx H.ready reg
  have ok' : (Stage.solveWithRaws Y B' idx H'.ready reg).isSome := by rwa [read]
  let J := (Stage.solveWithRaws Y B idx H.ready reg).get ok
  let J' := (Stage.solveWithRaws Y B' idx H'.ready reg).get ok'
  have eq : J' = J := Option.some.inj ((Option.some_get ok').trans (read.trans (Option.some_get ok).symm))
  have pEq : B'.point = J.input ∘ W.point := by
    change B'.point = H.endpoint.inputAt E.endpoint h ∘ W.point at pointsEq
    rwa [H.implicit_inputAt idx reg ok s hs along h] at pointsEq
  have erase (x : Space (N+K)) : eraseGraphState (J.input x) = x := by
    funext j
    induction j using Fin.addCases with
    | left j => simp [Stage.Solution.input,realOrdinaryGraphInput,eraseGraphState,packetOrdinaryInput]
    | right j => simp [Stage.Solution.input,realOrdinaryGraphInput,eraseGraphState,packetFreeInput]
  have oldReg : RegimeAt (J.scalar 0).core (fun a => eraseGraphState (B'.point a)) := by
    refine ⟨W,?_⟩
    rw [pEq]
    funext a
    exact (erase (W.point a)).symm
  let along' : RegimeAt (J'.scalar 0).core (fun a => eraseGraphState (B'.point (id a))) := by
    rw [eq]
    exact oldReg
  let E' := H'.implicit idx reg ok' id strictMono_id along'
  let g := H'.implicit_earlier idx reg ok' id strictMono_id along'
  have gIdx := H'.implicit_indexAt idx reg ok' id strictMono_id along' g
  refine ⟨E'.endpoint,g,id,strictMono_id,?_,H'.implicit_instructions idx reg ok' id strictMono_id along',?_,gIdx⟩
  · apply completedSolutionFields (ready := H.ready) eq E E' free (W.point ∘ id) (t ∘ id)
    · change along'.choose.point = W.point ∘ id
      rw [along'.choose_spec,pEq]
      funext a
      exact erase (W.point a)
    · exact Endpoint.selected_step_clock h g t id clock gIdx
  · rw [H'.implicit_inputAt idx reg ok' id strictMono_id along' g,H.implicit_inputAt idx reg ok s hs along h]
    change HEq J'.input J.input
    rw [eq]

#print axioms completed_implicit

end Hilbert16.CleanRoom.StageHistory
