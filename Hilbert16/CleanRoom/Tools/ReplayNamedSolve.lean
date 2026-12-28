import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RawSolve
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveTrackingRoom
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.EmbeddedNamedSolve
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionSolveReplay
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestRegularSquare
import Hilbert16.CleanRoom.Tools.RetestSolveOnNamedPrefix
import Hilbert16.CleanRoom.Tools.RetestSolvedNamedMaps
import Hilbert16.CleanRoom.Tools.RetestSolvedStage
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
/-! # Replaying a regular square with retained scalar names

Source: `04-calculus.tex:1018–1049,1068–1076`, `05-elimination.tex:870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T TU TW : Type} {m n k MU KU NU MW KW NW dU dW q : ℕ}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {GU : FlagSignature MU KU} {GW : FlagSignature MW KW}
  {bU : Space NU} {bW : Space NW} {u : Space q}
  {YU : Fin (dU+1) → RealPacketField TU GU (NU+q) (Fin.append bU u)}
  {YW : Fin (dW+1) → RealPacketField TW GW (NW+q) (Fin.append bW u)}
  {BU : PacketRegimeWitness (YU 0).core} {BW : PacketRegimeWitness (YW 0).core}

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected refined square needs only a further subsequence of
the given matching. Its unknown block is exactly the old last block. -/
theorem Retention.replay_named_solve [flag : Retention.StoreFlag] (calculus : Packages.FormulaPacketClosure source)
    (libraries : PureSelectedGraphArrays source) (HU : StageHistory source YU BU)
    (HW : StageHistory source YW BW) (p : Retention HU.endpoint HW.endpoint)
    (idx : Fin q → Fin (dU+1)) (reg : Stage.Regular YU idx)
    (ok : (Stage.solveWithRaws YU BU idx HU.ready reg).isSome)
    (s : ℕ → ℕ) (hs : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws YU BU idx HU.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (BU.point (s a))))
    {sub : ℕ → ℕ} (hsub : StrictMono sub) (stage : p.SameStage (s ∘ sub))
    (passive : p.Passive) (before : p.MatchesAlongFree) (bg : p.BackgroundSeries)
    (embedded : p.EmbeddedFreeSteps (s ∘ sub))
    (hit : ∀ a, p.project (HW.endpoint.anchors.point a) = HU.endpoint.anchors.point (s (sub a)))
    {J : Endpoint source} {t : ℕ → ℕ} (keep : p.KeepsAddedAt J t)
    (cuts : HW.chain.cutsAdmit (fun x : Space KW => x ∘ p.free ∈ HU.endpoint.field.core.freeDomain)) :
    Reached source fun V => V.first = HW.endpoint.first ∧
      ∃ (out : Retention (HU.implicit idx reg ok s hs along).endpoint V) (w : ℕ → ℕ),
        StrictMono w ∧ out.sameInsertion p ∧ (∃ j, p.StepRecord out (.solve bU u idx) j) ∧
        out.Passive ∧ out.SameStage (sub ∘ w) ∧
        out.MatchesAlongFree ∧ out.BackgroundSeries ∧ out.EmbeddedFreeSteps (sub ∘ w) ∧
        (∀ a, out.project (V.anchors.point a) = (HU.implicit idx reg ok s hs along).endpoint.anchors.point (sub (w a))) ∧
        out.KeepsAddedAt J (t ∘ w) ∧
        V.history.chain.cutsAdmit (fun x : Space V.k => x ∘ out.free ∈ (HU.implicit idx reg ok s hs along).endpoint.field.core.freeDomain) ∧
        p.ClosesTo out (s ∘ sub) (sub ∘ w) ∧
        ∃ g : HW.endpoint.Earlier V, HW.endpoint.indexAt V g = w := by
  have split := Retention.split_unknowns (q := q) (YU := YU) (YW := YW)
    (BU := BU) (BW := BW) (HU := HU) (HW := HW) p passive
  obtain ⟨sigma,ord,base,first⟩ := split
  have selectOrd : ∀ t : Space NW, ∀ x : Space q,
      coordinateSelector (𝕜 := ℝ) p.ordinary (Fin.append t x) = Fin.append (t ∘ sigma) x := by
    intro t x
    funext j
    induction j using Fin.addCases with
    | left i => simp [coordinateSelector_apply,ord,passiveSigma]
    | right i => simp [coordinateSelector_apply,ord,passiveSigma]
  have reg' := p.regular_of_retained (HU := HU) (HW := HW) stage idx reg sigma selectOrd
  obtain ⟨_,new,w,hw,points⟩ := calculus.2.1 HW (p.slot ∘ idx) reg'
  let E' := (HU.implicit idx reg ok s hs along).endpoint
  let D' := (HW.implicit (p.slot ∘ idx) reg' new w hw points).endpoint
  let out : Retention E' D' := ⟨p.node,p.free,sigma,p.slot,p.zero,base,p.original,p.oldFree,p.freeNode,p.dependent,p.coefficients,p.unused⟩
  have oldFreshOf (j : Fin NW) (fresh : j ∉ range sigma) : Fin.castAdd q j ∉ range p.ordinary := by
    rintro ⟨z,hz⟩
    have read := congrFun ord z
    induction z using Fin.addCases with
    | left l =>
      have eq : Fin.castAdd q (sigma l) = Fin.castAdd q j := by
        simpa only [passiveSigma,Fin.addCases_left] using read.symm.trans hz
      exact fresh ⟨l,Fin.ext (congrArg (fun z : Fin (NW+q) => z.val) eq)⟩
    | right l =>
      have eq : Fin.natAdd NW l = Fin.castAdd q j := by
        simpa only [passiveSigma,Fin.addCases_right] using read.symm.trans hz
      have val := congrArg Fin.val eq
      change NW+l.val = j.val at val
      have hj := j.isLt
      omega
  have pass : out.Passive := by
    refine ⟨first,?_⟩
    intro j fresh
    change j ∉ range sigma at fresh
    have zero := passive.2 (Fin.castAdd q j) (oldFreshOf j fresh)
    change (Fin.append bW u) (Fin.castAdd q j) = 0 at zero
    change bW j = 0
    simpa only [Fin.append_left] using zero
  have inserted : p.sameInsertion out := by
    refine ⟨HEq.rfl,HEq.rfl,pass,?_⟩
    change NW-NU = NW+q-(NU+q)
    omega
  have proj : p.project (𝕜 := ℝ) = ⇑(select (passiveSigma sigma q) p.free) := by
    rw [p.project_select]
    change ⇑(select (p.ordinary : Fin (NU+q) → Fin (NW+q)) p.free) = _
    rw [ord]
    rfl
  have action : p.step (.solve bU u idx) (.solve bW u (p.slot ∘ idx)) := by
    right; right; right; right; left
    refine ⟨NU,NW,q,bU,bW,u,idx,rfl,rfl,rfl,rfl,?_⟩
    intro j
    change p.ordinary (Fin.natAdd NU j) = Fin.natAdd NW j
    rw [show p.ordinary (Fin.natAdd NU j) = passiveSigma sigma q (Fin.natAdd NU j) from congrFun ord _]
    rw [passiveSigma,Fin.addCases_right]
  have hits (a : ℕ) : out.project (points.choose.point a) = along.choose.point (sub (w a)) := by
    rw [points.choose_spec,along.choose_spec,out.project_select]
    change select sigma p.free (eraseGraphState (BW.point (w a))) = _
    have read := hit (w a)
    change p.project (BW.point (w a)) = BU.point (s (sub (w a))) at read
    rw [select_eraseGraphState,← proj,read]
  obtain ⟨newStage,newComparison,newBackground⟩ := p.solved_stage_on_named_prefix
    (HU := HU) (HW := HW) libraries stage before passive bg idx reg reg' ok new s w hs hw along points
    out inserted rfl (hsub.comp hw) (fun _ => rfl) hits
  have path : out.EmbeddedFreeSteps (sub ∘ w) := Retention.EmbeddedFreeSteps.solved
    (HU := HU) (HW := HW) p embedded stage before passive idx reg reg' ok new s w hs hw along points
    out inserted rfl action (fun _ => rfl)
  have old := HW.implicit_earlier (p.slot ∘ idx) reg' new w hw points
  refine D'.reached _ ⟨old.first_eq.symm,out,w,hw,⟨HEq.rfl,HEq.rfl,passive,inserted.2.2.2.symm⟩,
    ⟨.solve bW u (p.slot ∘ idx),StepRecord.of_slots action
      (ActualStep.solve HW (p.slot ∘ idx) reg' new w hw points)
      ⟨HEq.rfl,HEq.rfl,passive,inserted.2.2.2.symm⟩ pass rfl (fun _ => rfl)
      (Retention.solved_adjacent_maps p before passive idx reg reg' ok new s w hs hw along points
        out inserted rfl)⟩,
    pass,newStage,newComparison,newBackground,path,hits,?_,?_,?_,?_⟩
  · intro a
    refine ⟨(keep (w a)).1,?_,?_⟩
    · intro i l eq fresh
      change i ∉ range sigma at fresh
      have oldFresh := oldFreshOf i fresh
      change points.choose.point a (Fin.castAdd KW i) = _
      have sample := congrFun points.choose_spec a
      change points.choose.point a = eraseGraphState (q := q) (BW.point (w a)) at sample
      have eraseRead : eraseGraphState (q := q) (BW.point (w a)) (Fin.castAdd KW i) =
          BW.point (w a) (Fin.castAdd KW (Fin.castAdd q i)) := Fin.append_left _ _ _
      exact (congrFun sample (Fin.castAdd KW i)).trans
        (eraseRead.trans ((keep (w a)).2.1 (Fin.castAdd q i) l eq oldFresh))
    · intro i l eq fresh
      change points.choose.point a (Fin.natAdd NW i) = _
      have sample := congrFun points.choose_spec a
      change points.choose.point a = eraseGraphState (q := q) (BW.point (w a)) at sample
      have eraseRead : eraseGraphState (q := q) (BW.point (w a)) (Fin.natAdd NW i) =
          BW.point (w a) (Fin.natAdd (NW+q) i) := Fin.append_right _ _ _
      exact (congrFun sample (Fin.natAdd NW i)).trans (eraseRead.trans ((keep (w a)).2.2 i l eq fresh))
  · change HW.chain.cutsAdmit (fun x : Space KW => x ∘ p.free ∈ E'.field.core.freeDomain)
    apply HW.chain.cutsAdmit_mono cuts
    intro x hx
    let y : Space (NU+KU) := Fin.append bU (x ∘ p.free)
    have yInside : y ∈ E'.field.core.realDomain := (E'.field.core.real_domain_product y).mpr
      ⟨by change (fun j => y (Fin.castAdd KU j)) ∈ _; rw [show (fun j => y (Fin.castAdd KU j)) = bU from funext fun _ => Fin.append_left _ _ _]; exact E'.field.core.ordinary_contains,
        by change (fun j => y (Fin.natAdd NU j)) ∈ _; rw [show (fun j => y (Fin.natAdd NU j)) = x ∘ p.free from funext fun _ => Fin.append_right _ _ _]; exact hx⟩
    have old := (((Stage.solveWithRaws YU BU idx HU.ready reg).get ok).actual 0 yInside).1
    have free := ((YU 0).core.real_domain_product _).mp old |>.2
    change (fun j => ((Stage.solveWithRaws YU BU idx HU.ready reg).get ok).input y (Fin.natAdd (NU+q) j)) ∈ _ at free
    have same : (fun j => ((Stage.solveWithRaws YU BU idx HU.ready reg).get ok).input y (Fin.natAdd (NU+q) j)) = x ∘ p.free := by
      funext j
      simp [Stage.Solution.input,realOrdinaryGraphInput,packetFreeInput,y]
    rwa [same] at free

  · refine ⟨fun _ closed => ?_, fun _ closed => ?_⟩
    · exact closed.advance (HU.implicit_earlier idx reg ok s hs along) old
        ⟨HEq.rfl,HEq.rfl,passive,inserted.2.2.2.symm⟩ newStage pass newComparison
        (fun _ => Retention.FrontRoomAt.solved out)
        (fun pairs c r nm => Retention.ClosedPairs.solved (HU := HU) (HW := HW) p pairs c r nm stage before
          passive idx reg reg' ok new s w hs hw along points out inserted rfl action (fun _ => rfl))
    · exact closed.advance (HU.implicit_earlier idx reg ok s hs along) old
        ⟨HEq.rfl,HEq.rfl,passive,inserted.2.2.2.symm⟩ newStage pass newComparison
        (fun _ => Retention.FrontRoomAt.solved out)
        (fun pairs c r nm => Retention.ClosedPairsFront.solved (HU := HU) (HW := HW) p pairs c r nm stage before
          passive idx reg reg' ok new s w hs hw along points out inserted rfl action (fun _ => rfl))
  · exact ⟨old,HW.implicit_indexAt (p.slot ∘ idx) reg' new w hw points old⟩

#print axioms Retention.replay_named_solve

end Hilbert16.CleanRoom
