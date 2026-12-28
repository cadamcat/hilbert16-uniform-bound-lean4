import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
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
import Hilbert16.CleanRoom.Tools.RegimeIndependentSolve
import Hilbert16.CleanRoom.Tools.SelectedHistoryIdentity
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # Replaying the actual implicit graph on the selected clock -/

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

private theorem selectedSolutionFields {idx : Fin q → Fin (d+1)}
    {ready : Stage.Ready Y} {reg : Stage.Regular Y idx}
    {J J' : Stage.Solution Y idx ready reg} (eq : J' = J)
    {BJ : PacketRegimeWitness (J.scalar 0).core} {BJ' : PacketRegimeWitness (J'.scalar 0).core}
    (H : StageHistory source J.scalar BJ) (H' : StageHistory source J'.scalar BJ')
    (free : H'.oldFree = H.oldFree) (t : ℕ → ℕ)
    (points : BJ'.point = BJ.point ∘ t) (clock : H'.endpoint.index = H.endpoint.index ∘ t) :
    H.endpoint.SelectedFields H'.endpoint t := by
  subst J'
  exact selectedFields H H' rfl free t points clock

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The selected graph and scalar list are literally the same. The
old solve's selection is already included in the new start clock,
so the new solve uses its identity selection. -/
theorem selected_implicit (H : StageHistory source Y B) (idx : Fin q → Fin (d+1))
    (reg : Stage.Regular Y idx) (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome)
    (s : ℕ → ℕ) (hs : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a)))) :
    Endpoint.SelectedStep H.endpoint (H.implicit idx reg ok s hs along).endpoint (.solve c u idx) := by
  intro h t ht U' replay
  obtain ⟨B',H',rfl,free,pointsEq,clock⟩ := replay
  let E := H.implicit idx reg ok s hs along
  have pEq : B'.point = B.point ∘ (s ∘ t) := by
    change B'.point = B.point ∘ (H.endpoint.indexAt E.endpoint h ∘ t) at pointsEq
    rwa [H.implicit_indexAt idx reg ok s hs along h] at pointsEq
  have read : Stage.solveWithRaws Y B' idx H'.ready reg = Stage.solveWithRaws Y B idx H.ready reg :=
    Stage.solveWithRaws_regime_irrel Y B' B idx H.ready reg
  have ok' : (Stage.solveWithRaws Y B' idx H'.ready reg).isSome := by rwa [read]
  let J := (Stage.solveWithRaws Y B idx H.ready reg).get ok
  let J' := (Stage.solveWithRaws Y B' idx H'.ready reg).get ok'
  have eq : J' = J := Option.some.inj ((Option.some_get ok').trans (read.trans (Option.some_get ok).symm))
  have oldReg : RegimeAt (J.scalar 0).core (fun a => eraseGraphState (B'.point a)) := by
    refine ⟨reindex along.choose t ht,?_⟩
    rw [pEq]
    funext a
    exact congrFun along.choose_spec (t a)
  let along' : RegimeAt (J'.scalar 0).core (fun a => eraseGraphState (B'.point (id a))) := by
    rw [eq]
    exact oldReg
  let E' := H'.implicit idx reg ok' id strictMono_id along'
  let g := H'.implicit_earlier idx reg ok' id strictMono_id along'
  have gIdx := H'.implicit_indexAt idx reg ok' id strictMono_id along' g
  refine ⟨E'.endpoint,g,id,strictMono_id,?_,H'.implicit_instructions idx reg ok' id strictMono_id along',?_,gIdx⟩
  · refine selectedSolutionFields (ready := H.ready) (J := J) (J' := J') eq E E' free (t ∘ id) ?_ ?_
    · change along'.choose.point = along.choose.point ∘ (t ∘ id)
      rw [along'.choose_spec,along.choose_spec,pEq]
      rfl
    · exact Endpoint.selected_step_clock h g t id clock gIdx
  · have oldInput : H.endpoint.inputAt E.endpoint h = J.input :=
      H.implicit_inputAt idx reg ok s hs along h
    have newInput : H'.endpoint.inputAt E'.endpoint g = J'.input :=
      H'.implicit_inputAt idx reg ok' id strictMono_id along' g
    have sameInput : J'.input = J.input := congrArg (fun K : Stage.Solution Y idx H.ready reg => K.input) eq
    exact (heq_of_eq newInput).trans ((heq_of_eq sameInput).trans (heq_of_eq oldInput.symm))

#print axioms selected_implicit

end Hilbert16.CleanRoom.StageHistory
