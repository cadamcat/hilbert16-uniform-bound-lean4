import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestAncestorClock
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.RetestAlongHistory
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.RetestPassiveShape
import Hilbert16.CleanRoom.Tools.RetestReplaySection
import Hilbert16.CleanRoom.Tools.RetestReplaySolve
import Hilbert16.CleanRoom.Tools.RetestSolvedStage
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Transport
/-! # The structural descent of the matched ordinary recipe -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m n k M K N d q : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {G : FlagSignature M K} {c : Space N} {root : Space q}
  {Y : Fin (d+1) → RealPacketField Tag G (N+q) (Fin.append c root)}
  {B : PacketRegimeWitness (Y 0).core}

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected square is replayed on the actual refined chart whose
ordinary base is partitioned into the retained unknown block. -/
theorem replayAlong_implicit (calculus : Packages.FormulaPacketClosure source)
    (series : RetainedImplicitSeries source) (H : StageHistory source Y B)
    (replay : ReplayAlongHistory H.endpoint) (idx : Fin q → Fin (d+1)) (reg : Stage.Regular Y idx)
    (ok : (Stage.solveWithRaws Y B idx H.ready reg).isSome) (s : ℕ → ℕ) (hs : StrictMono s)
    (along : RegimeAt (((Stage.solveWithRaws Y B idx H.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (B.point (s a)))) :
    ReplayAlongHistory (H.implicit idx reg ok s hs along).endpoint := by
  intro J g t u v prim hu hv tick corrected
  let E := H.endpoint
  let E' := (H.implicit idx reg ok s hs along).endpoint
  have h : E.Earlier E' := H.implicit_earlier idx reg ok s hs along
  have clock : E.indexAt E' h = s := by
    funext a
    apply E.history.strict.injective
    exact congrFun (Endpoint.ancestor_clock h).2 a
  obtain ⟨Tag',M',K',N',d',G',c',Y',B',H',first,p,w,hw,ins,chron,hit,keep,cuts,corr⟩ :=
    replay.prefix h g t u v prim hu hv tick corrected
  rw [clock] at chron hit
  have finish (D : Endpoint source) (p : Retention E D) (first : D.first = J) (ins : p.sameInsertion g)
      (chron : p.chronological (s ∘ v ∘ w))
      (hit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (s (v (w a))))
      (keep : p.KeepsAddedAt J (u ∘ w))
      (cuts : D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain))
      (corr : p.CorrectionsKeepAdded) :
      Reached source fun V => V.first = J ∧
        ∃ (out : Retention E' V) (w' : ℕ → ℕ), StrictMono w' ∧ out.sameInsertion g ∧
          out.chronological (v ∘ w') ∧ (∀ a, out.project (V.anchors.point a) = E'.anchors.point (v (w' a))) ∧
          out.KeepsAddedAt J (u ∘ w') ∧ V.history.chain.cutsAdmit (fun x : Space V.k => x ∘ out.free ∈ E'.field.core.freeDomain) ∧
          out.CorrectionsKeepAdded := by
    obtain ⟨Tag'',M'',K'',N'',d'',G'',c'',Y'',B'',L,rfl⟩ := Retention.square_shape (YU := Y) (BU := B) H D p chron.2.1
    let g₀ : Retention E.first J := h.first_eq.symm ▸ g
    have prim₀ := g.primitive_transport_first h.first_eq.symm prim
    have ins₀ := (Retention.sameInsertion_transport_first h.first_eq.symm g p).mpr ins
    have primitive : ∃ (r : Retention E.first L.endpoint.first) (t : ℕ → ℕ), r.Primitive t ∧ p.sameInsertion r := by
      rw [first]
      exact ⟨g₀,t,prim₀,ins₀⟩
    obtain ⟨Tag₁,M₁,K₁,N₁,d₁,G₁,c₁,Y₁,B₁,L₁,base,out,z,hz,ret,whole,hit',keep',cuts',corr'⟩ :=
      Retention.replay_solve (YU := Y) (YW := Y'') (BU := B) (BW := B'') calculus series H L p idx reg ok s hs along (hv.comp hw) chron primitive hit keep cuts corr
    exact L₁.endpoint.reached _ ⟨base.trans first,out,w ∘ z,hw.comp hz,
      Retention.sameInsertion_trans ret ins,whole,hit',keep',cuts',corr'⟩
  exact finish _ p first ins chron hit keep cuts corr

variable {Y₀ : Fin (d+1) → RealPacketField Tag G (N+1) 0}
  {B₀ : PacketRegimeWitness (Y₀ 0).core}

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A zero section has a selected refined realization with the same
first block of added variables. -/
theorem replayAlong_section (calculus : Packages.FormulaPacketClosure source)
    (H : StageHistory source Y₀ B₀) (replay : ReplayAlongHistory H.endpoint)
    (ok : ((Move.section N).calculate Y₀).isSome)
    (points : RegimeAt ((Move.section N).slots Y₀ ok 0).core ((Move.section N).sample K B₀.point)) :
    ReplayAlongHistory (H.move (Move.section N) ok points).endpoint := by
  intro J g t u v prim hu hv tick corrected
  let E := H.endpoint
  let E' := (H.move (Move.section N) ok points).endpoint
  have h : E.Earlier E' := H.move_earlier (Move.section N) ok points
  have clock : E.indexAt E' h = id := by
    funext a
    apply E.history.strict.injective
    exact congrFun (Endpoint.ancestor_clock h).2 a
  obtain ⟨Tag',M',K',N',d',G',c',Y',B',H',first,p,w,hw,ins,chron,hit,keep,cuts,corr⟩ :=
    replay.prefix h g t u v prim hu hv tick corrected
  rw [clock,Function.id_comp] at chron
  rw [clock] at hit
  have finish (D : Endpoint source) (p : Retention E D) (first : D.first = J) (ins : p.sameInsertion g)
      (chron : p.chronological (v ∘ w))
      (hit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (v (w a)))
      (keep : p.KeepsAddedAt J (u ∘ w))
      (cuts : D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain))
      (corr : p.CorrectionsKeepAdded) :
      Reached source fun V => V.first = J ∧
        ∃ (out : Retention E' V) (w' : ℕ → ℕ), StrictMono w' ∧ out.sameInsertion g ∧
          out.chronological (v ∘ w') ∧ (∀ a, out.project (V.anchors.point a) = E'.anchors.point (v (w' a))) ∧
          out.KeepsAddedAt J (u ∘ w') ∧ V.history.chain.cutsAdmit (fun x : Space V.k => x ∘ out.free ∈ E'.field.core.freeDomain) ∧
          out.CorrectionsKeepAdded := by
    obtain ⟨Tag'',M'',K'',N'',d'',G'',Y'',B'',L,rfl⟩ := p.zero_section_shape H D chron.2.1
    let g₀ : Retention E.first J := h.first_eq.symm ▸ g
    have prim₀ := g.primitive_transport_first h.first_eq.symm prim
    have ins₀ := (Retention.sameInsertion_transport_first h.first_eq.symm g p).mpr ins
    have primitive : ∃ (r : Retention E.first L.endpoint.first) (t : ℕ → ℕ), r.Primitive t ∧ p.sameInsertion r := by
      rw [first]
      exact ⟨g₀,t,prim₀,ins₀⟩
    obtain ⟨Tag₁,M₁,K₁,N₁,d₁,G₁,c₁,Y₁,B₁,L₁,base,out,z,hz,ret,whole,hit',keep',cuts',corr'⟩ :=
      Retention.replay_section (YU := Y₀) (YW := Y'') (BU := B₀) (BW := B'') calculus H L p ok points chron primitive hit keep cuts corr
    exact L₁.endpoint.reached _ ⟨base.trans first,out,w ∘ z,hw.comp hz,
      Retention.sameInsertion_trans ret ins,whole,hit',keep',cuts',corr'⟩
  exact finish _ p first ins chron hit keep cuts corr

#print axioms replayAlong_implicit
#print axioms replayAlong_section

end Hilbert16.CleanRoom
