import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.ReferenceComparisonBox
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionThrough
import Hilbert16.CleanRoom.Tools.RootInputPrefix
/-! # The retained real comparison at the completed reference start -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I I' E : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual selected correction at the completed reference has the
same retained coordinates, local comparison box, formal arrays and
formula/leading tests as the old retested start. In particular these
receipts do not require the old reference ball to contain the newly
corrected points. -/
theorem completed_reference_stage (B : Segment X I E) (hits : B.Hits)
    (chron : B.retention.chronological B.clock)
    (primitive : ∃ (g : Retention X.first I.first) (u : ℕ → ℕ), g.Primitive u ∧ B.retention.sameInsertion g)
    (root : HEq I'.input I.input) (node : HEq I'.oldNode I.oldNode)
    (t : ℕ → ℕ) (ht : StrictMono t)
    (ref : I.FieldsAt I' (B.atStart ∘ E.anchors.point ∘ t) (I.indexAt E B.earlier ∘ t)) :
    ∃ p : Retention X I', HEq p.node B.retention.node ∧ HEq p.free B.retention.free ∧
      HEq p.ordinary B.retention.ordinary ∧ p.SameStage (B.index ∘ t) ∧
      p.Passive ∧ p.Formulas ∧ p.Leading := by
  obtain ⟨g,u,prim,ins⟩ := primitive
  have cmp := chron.matchesAlongFree prim ins
  obtain ⟨W,H,rfl,free,points,time⟩ := ref
  have oldNode := eq_of_heq node
  have rootInput : H.endpoint.input = I.input := eq_of_heq root
  let p : Retention X H.endpoint :=
    { node := B.retention.node
      free := B.retention.free
      ordinary := B.retention.ordinary
      slot := B.retention.slot
      zero := B.retention.zero
      base := B.retention.base
      original := fun j => B.retention.original j |>.trans (congrArg (fun q => q j) oldNode.symm)
      oldFree := fun j => B.retention.oldFree j |>.trans (congrArg (fun q => q j) free.symm)
      freeNode := B.retention.freeNode
      dependent := B.retention.dependent
      coefficients := B.retention.coefficients
      unused := B.retention.unused }
  have exactPoints (a : ℕ) : B.retention.project (W.point a) = X.anchors.point (B.index (t a)) := by
    rw [points]
    exact hits.exact_hit (t a)
  have admitted : ∀ᶠ a in atTop, B.retention.FreeAdmitted (W.point a) := Eventually.of_forall fun a => by
    unfold Retention.FreeAdmitted
    rw [exactPoints]
    exact ((X.field.core.real_domain_product _).mp (X.anchors.admissible _)).2
  obtain ⟨r,hr,box⟩ := cmp.boxAt_ReferenceComparisonBox W admitted
  have stage : p.SameStage (B.index ∘ t) := by
    refine ⟨hits.strict.comp ht,Eventually.of_forall exactPoints,?_,⟨r,hr,?_⟩,chron.1.2.2.2.2⟩
    · have large := ((Endpoint.indexAt_strictMono B.earlier).comp ht).tendsto_atTop
      filter_upwards [large.eventually chron.1.2.2.1] with a ha
      rw [time]
      exact ha
    · filter_upwards [box] with a ha
      obtain ⟨ε,hε,shared⟩ := ha
      refine ⟨ε,hε,fun x ho hf => ?_⟩
      have eq := shared x ho hf
      refine ⟨eq.1,eq.2.1,?_,eq.2.2.2.1,eq.2.2.2.2⟩
      rw [rootInput]
      exact eq.2.2.1
  exact ⟨p,HEq.rfl,HEq.rfl,HEq.rfl,stage,chron.2.1,stage.formulas,stage.leading⟩

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual selected correction at the completed reference has the
same retained coordinates, local comparison box, formal arrays and
formula/leading tests as the old retested start. In particular these
receipts do not require the old reference ball to contain the newly
corrected points. -/
theorem completed_reference_retention (B : Segment X I E) (hits : B.Hits)
    (chron : B.retention.chronological B.clock)
    (primitive : ∃ (g : Retention X.first I.first) (u : ℕ → ℕ), g.Primitive u ∧ B.retention.sameInsertion g)
    (S : Segment I I I') (identity : HEq (I.inputAt I' S.earlier) (@id (Space (I.n+I.k))))
    (t : ℕ → ℕ) (ht : StrictMono t)
    (ref : I.FieldsAt I' (B.atStart ∘ E.anchors.point ∘ t) (I.indexAt E B.earlier ∘ t)) :
    ∃ p : Retention X I', HEq p.node B.retention.node ∧ HEq p.free B.retention.free ∧
      HEq p.ordinary B.retention.ordinary ∧ p.SameStage (B.index ∘ t) ∧
      p.Passive ∧ p.Formulas ∧ p.Leading := by
  obtain ⟨W,H,rfl,free,points,time⟩ := ref
  have root : HEq H.endpoint.input I.input := by
    rw [S.earlier.root_input,eq_of_heq identity,Function.comp_id]
  exact B.completed_reference_stage hits chron primitive root S.earlier.root_node t ht ⟨W,H,rfl,free,points,time⟩

#print axioms completed_reference_stage
#print axioms completed_reference_retention

end Hilbert16.CleanRoom.Segment
