import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.ClosedStoreAdjust
import Hilbert16.CleanRoom.Tools.CoarseLeadingSelection
import Hilbert16.CleanRoom.Tools.EmbeddedFreeSteps
import Hilbert16.CleanRoom.Tools.EmbeddedQuietSelection
import Hilbert16.CleanRoom.Tools.EmbeddedQuietStore
import Hilbert16.CleanRoom.Tools.PrefixPrimitive
import Hilbert16.CleanRoom.Tools.QuietPreludeWidth
import Hilbert16.CleanRoom.Tools.QuietStoreFreeComparison
import Hilbert16.CleanRoom.Tools.ReplayNamedSection
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RetainedWidthStore
import Hilbert16.CleanRoom.Tools.RetestBackgroundSeries
import Hilbert16.CleanRoom.Tools.RetestFormulaAfterQuietStore
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.CleanRoom.Transport
/-! # The named width and the initial lower replay

Source: `05-elimination.tex:636–659,870–909,943–950`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T TE TD : Type} {m n k ME KE MD KD l l' dE dD : ℕ}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {FE : FlagSignature ME KE} {FD : FlagSignature MD KD}
  {YE : Fin (dE+1) → RealPacketField TE FE (l+1) 0}
  {YD : Fin (dD+1) → RealPacketField TD FD (l'+1) 0}
  {BE : PacketRegimeWitness (YE 0).core} {BD : PacketRegimeWitness (YD 0).core}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual width is named on the refined ambient chart. Its
immediate section inherits the retained scalar and map comparisons,
the common real room, and every added reference value on one clock. -/
theorem named_thickness_replay_start [flag : Retention.StoreFlag] (calculus : Packages.FormulaPacketClosure source)
    (HE : StageHistory source YE BE) (HD : StageHistory source YD BD)
    (p : Retention HE.endpoint HD.endpoint)
    (okE : ((Move.section l).calculate YE).isSome)
    (SE : RegimeAt ((Move.section l).slots YE okE 0).core ((Move.section l).sample KE BE.point))
    {sub track : ℕ → ℕ} {J : Endpoint source}
    (same : p.SameStage sub) (passive : p.Passive) (embedded : p.EmbeddedFreeSteps sub)
    (before : p.MatchesAlongFree) (bg : p.BackgroundSeries)
    (primitive : ∃ (g : Retention HE.endpoint.first HD.endpoint.first) (u : ℕ → ℕ),
      g.Primitive u ∧ p.sameInsertion g)
    (hit : ∀ a, p.project (HD.endpoint.anchors.point a) = HE.endpoint.anchors.point (sub a))
    (keep : p.KeepsAddedAt J track)
    (cuts : HD.chain.cutsAdmit (fun x : Space KD => x ∘ p.free ∈ HE.endpoint.field.core.freeDomain))
    (w : StageWidth HD.endpoint) (regular : w.Regular HD.endpoint) :
    let E := (HE.move (Move.section l) okE SE).endpoint
    ∃ (K U : Endpoint source) (Q : Segment HD.endpoint HD.endpoint K)
      (sec : SectionOf K U) (v : StageWidth K) (u : StageWidth U) (q : Retention E U),
      Q.Plain ∧ Q.Hits ∧ Q.changes = [.store w.unit,.select] ∧
      K.d = HD.endpoint.d+1 ∧ q.Starts (sub ∘ Q.index) ∧ q.Passive ∧
      q.sameInsertion p ∧ (∀ j, (q.slot j).val = (p.slot j).val) ∧
      q.MatchesAlongFree ∧ q.BackgroundSeries ∧ q.EmbeddedFreeSteps (sub ∘ Q.index) ∧
      (∀ a, q.project (U.anchors.point a) = E.anchors.point (sub (Q.index a))) ∧
      q.KeepsAddedAt J (track ∘ Q.index) ∧ U.history.chain.cutsAdmit
        (fun x : Space U.k => x ∘ q.free ∈ E.field.core.freeDomain) ∧
      v.Regular K ∧ v.moderateUnit K ∧ u.Regular U ∧ u.moderateUnit U ∧
      HEq v.exponent w.exponent ∧ HEq u.exponent w.exponent ∧
      EqOn (v.current K) (w.current HD.endpoint ∘ Q.atStart) K.field.core.realDomain ∧
      EqOn (u.current U) (v.current K ∘ K.inputAt U sec.2.2.2.1) U.field.core.realDomain ∧
      q.SameStage (sub ∘ Q.index) ∧ U.first = HD.endpoint.first ∧
      ((p.ClosedThrough sub false → ¬ (∀ i ∈ HE.endpoint.instructions, i.Front ∨ i = .adjust) →
        q.ClosedThrough (sub ∘ Q.index) false) ∧
       (p.ClosedThroughFront sub false → ¬ (∀ i ∈ HE.endpoint.instructions, i.Front ∨ i = .adjust) →
        q.ClosedThroughFront (sub ∘ Q.index) false)) ∧
      (∃ (adm₀ : Stage.wellFormed HD.endpoint.slots HD.endpoint.anchors w.unit) (ok : (HD.endpoint.history.packet w.unit).isSome)
        (pos : ((HD.endpoint.history.packet w.unit).get ok).Positive) (can : Stage.canStore HD.endpoint.slots HD.endpoint.anchors w.unit ok)
        (t : ℕ → ℕ) (ht : StrictMono t),
        K = (rightStored w.unit adm₀ ok pos can).selectAnchors t ht ∧ Q.index = storeClock w.unit ok can ∘ t ∧
        HEq Q.atStart (@id (Space (HD.endpoint.n + HD.endpoint.k)))) := by
  intro E
  obtain ⟨adm,bounded,c,hc,lim⟩ := regular
  obtain ⟨ok,result,pay⟩ := (calculus.1 HD.endpoint).1 w.unit adm
  have pos := result.2.2.2 bounded
  obtain ⟨can,_⟩ := pay pos
  let H := HD.absorb w.unit adm ok pos can
  let P := HD.storeSegment w.unit adm ok pos can
  let p₀ := p.storeRight w.unit adm ok pos can
  let clock := storeClock w.unit ok can
  have same₀ := p.storeRight_sameStage w.unit adm ok pos can same
  have free₀ := before.storeRight w.unit adm ok pos can
  have bg₀ := storeRight_backgroundSeries (f := w.unit) adm ok pos can bg
  have path₀ := embedded.storeRight w.unit adm ok pos can
  have hit₀ : ∀ a, p₀.project (H.endpoint.anchors.point a) = HE.endpoint.anchors.point ((sub ∘ clock) a) :=
    fun a => hit (clock a)
  have keep₀ : p₀.KeepsAddedAt J (track ∘ clock) := fun a => keep (clock a)
  have cuts₀ : H.chain.cutsAdmit (fun x : Space KD => x ∘ p₀.free ∈ HE.endpoint.field.core.freeDomain) := cuts
  apply Reached.elim (replay_named_section calculus HE H p₀ okE SE
    same₀ passive path₀ free₀ bg₀ hit₀ keep₀ cuts₀)
  intro V data
  obtain ⟨first,q,t,ht,ins,_,pass,stage,room,bg',embedded',hit',keep',cuts',closedQ,_,cut,names,okD,SD,rfl⟩ := data
  let HH := H.subsequence t ht
  let K := HH.endpoint
  let S := Segment.selectPrefix H.endpoint t ht
  let Q := P.extend S
  let v₀ : StageWidth H.endpoint := ⟨w.exponent,w.strict,.base (Fin.last (dD+1))⟩
  let v : StageWidth K := v₀
  let U := (HH.move (Move.section l') okD SD).endpoint
  obtain ⟨plain,hits,list,input,exp,_,reg,read⟩ :=
    HD.endpoint.quiet_store_width_unit_of_paid w ⟨adm,bounded,c,hc,lim⟩ adm ok pos can
  change P.changes = [.store w.unit] at list
  change P.atStart = id at input
  have index : Q.index = clock ∘ t := by
    rw [Segment.extend_index]
    change P.index ∘ H.endpoint.indexAt K S.earlier = _
    rw [H.subsequence_indexAt t ht S.earlier]
    exact congrArg (· ∘ t) (HD.storeSegment_index w.unit adm ok pos can)
  have reads : EqOn (v.current K) (w.current HD.endpoint ∘ Q.atStart) K.field.core.realDomain := by
    intro x hx
    have eq := read (S.earlier.inside x hx)
    change v.current K x = w.current HD.endpoint (Q.atStart x)
    rw [Segment.extend_atStart,Function.comp_apply,input,id_eq]
    have select : S.atStart = id := H.subsequence_inputAt t ht S.earlier
    change v₀.current H.endpoint (S.atStart x) = w.current HD.endpoint (S.atStart x) at eq
    rw [select,id_eq] at eq ⊢
    exact eq
  have qid : Q.atStart = id := by
    rw [Segment.extend_atStart,input,show S.atStart = id from H.subsequence_inputAt t ht S.earlier]
    rfl
  have regV : v.Regular K := H.width_regular_subsequence t ht v₀ reg
  have paidV := K.named_width_moderate v (Fin.last (dD+1)) rfl
  obtain ⟨u,eu,ru,pu,readU⟩ := HH.section_named_width v regV (Fin.last (dD+1)) rfl okD SD
  have insertion : q.sameInsertion p := ⟨ins.1,ins.2.1,passive,ins.2.2.2⟩
  have storedFirst : H.endpoint.first = HD.endpoint.first := rightStored_first w.unit adm ok pos can
  have newFirst : U.first = HD.endpoint.first := first.trans storedFirst
  have prim : ∃ (g : Retention E.first U.first) (a : ℕ → ℕ), g.Primitive a ∧ q.sameInsertion g := by
    have last := HE.move_earlier (Move.section l) okE SE
    have oldFirst : E.first = HE.endpoint.first := last.first_eq.symm
    rw [oldFirst,newFirst]
    obtain ⟨g,a,hg,pg⟩ := primitive
    exact ⟨g,a,hg,⟨pg.1.trans insertion.1,pg.2.1.trans insertion.2.1,pg.2.2.1,
      pg.2.2.2.trans insertion.2.2.2⟩⟩
  have order : ∀ j, (q.slot j).val = (p.slot j).val := names
  have now : q.SameStage (sub ∘ Q.index) := by rw [index]; exact stage
  have path : q.EmbeddedFreeSteps (sub ∘ Q.index) := by rw [index]; exact embedded'
  have points : ∀ a, q.project (U.anchors.point a) = E.anchors.point (sub (Q.index a)) := by
    rw [index]
    exact hit'
  have added : q.KeepsAddedAt J (track ∘ Q.index) := by rw [index]; exact keep'
  have closure : (p.ClosedThrough sub false → ¬ (∀ i ∈ HE.endpoint.instructions, i.Front ∨ i = .adjust) →
      q.ClosedThrough (sub ∘ Q.index) false) ∧
      (p.ClosedThroughFront sub false → ¬ (∀ i ∈ HE.endpoint.instructions, i.Front ∨ i = .adjust) →
      q.ClosedThroughFront (sub ∘ Q.index) false) := by
    refine ⟨fun h late => ?_,fun h late => ?_⟩
    · rw [index]
      exact closedQ.1 false (h.storeRight late w.unit adm ok pos can)
    · rw [index]
      exact closedQ.2 false (h.storeRight late w.unit adm ok pos can)
  exact ⟨K,U,Q,cut,v,u,q,plain,hits.extend (Segment.selectPrefix_hits H.endpoint t ht) ⟨rfl,rfl⟩,
    by rw [Segment.extend_changes,list]; rfl,rfl,path.starts now pass prim,pass,insertion,
    order,room,bg',path,points,added,cuts',regV,paidV,ru,pu,heq_of_eq exp,heq_of_eq (eu.trans exp),reads,readU,now,newFirst,
    closure,adm,ok,pos,can,t,ht,rfl,index,heq_of_eq qid⟩

#print axioms named_thickness_replay_start

end Hilbert16.CleanRoom.Retention
