import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PromotionPositions
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.ResidualTransfer
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.CompletedFreeStationPartial
import Hilbert16.CleanRoom.Tools.CompletedMatchedRows
import Hilbert16.CleanRoom.Tools.CompletedRealRetainedComparison
import Hilbert16.CleanRoom.Tools.CompletedStageChainTransfer
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.UnchangedSteps
/-! # The inserted free partial at the first promotion's physical hit -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

theorem Endpoint.SameInputs.ordinary_eq {I U : Endpoint source} (same : I.SameInputs U) :
    I.n = U.n := by
  obtain ⟨h,dim,_⟩ := same
  have free := congrArg (fun q : Σ (m : ℕ) (k : ℕ), FlagSignature m k => q.2.1) h.frame
  change I.k = U.k at free
  omega

namespace Retention

variable {X I U : Endpoint source}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual unchanged prefix transports the inserted free
partial to its later independent stage in the same flag. -/
theorem inserted_free_partials_sameInputs (p : Retention X I) (same : I.SameInputs U)
    (compare : p.MatchesAlongFree) (passive : p.Passive)
    (rows : ∀ i, i ∉ range p.node → i ∉ range I.F.freeNode →
      ∃ f : Space (I.n-X.n) → ℝ, AnalyticAt ℝ f 0 ∧ RowAlong I.field.core (I.n-X.n) f i)
    (W : PacketRegimeWitness U.field.core)
    (admission : ∀ a, p.FreeAdmitted (I.inputAt U same.choose (W.point a)))
    (j : Fin I.k) (fresh : j ∉ range p.free)
    (ξ : Fin (U.n+U.k)) (slot : HEq ξ (Fin.natAdd I.n j)) :
    ∀ᶠ a in atTop, ∀ i, i ∉ range U.F.freeNode →
      Target.backgroundPartial U.field.core (W.point a) (Pi.single ξ 1) i = 0 := by
  have ordinary := same.ordinary_eq
  obtain ⟨h,dim,read⟩ := same
  have frame := h.frame
  rcases I with ⟨Tag,M,K,N,d,G,c,Y,B,H⟩
  rcases U with ⟨Tag',M',K',N',d',G',c',Z,B',H'⟩
  change (⟨M,K,G⟩ : Σ (m : ℕ) (k : ℕ), FlagSignature m k) = ⟨M',K',G'⟩ at frame
  cases frame
  change N = N' at ordinary
  subst N'
  obtain rfl := eq_of_heq slot
  have map : H.endpoint.inputAt H'.endpoint h = id := by
    funext x i
    exact read x i
  exact H.inserted_free_partials_unchanged H' p h map compare passive rows W
    (fun a => by have old := admission a; change p.FreeAdmitted (H.endpoint.inputAt H'.endpoint h (W.point a)) at old
                 rwa [map] at old) j fresh

end Retention

namespace Segment

variable {X I E : Endpoint source} {l d : ℕ} {b₀ : Space l}
  {p : Promotion l I.m I.k} {v : Option (PacketFormula d (l+1) I.m I.k)}

private theorem natAdd_heq {a a' k : ℕ} (h : a = a') (i : Fin k) :
    HEq (Fin.natAdd a i) (Fin.natAdd a' i) := by subst a'; rfl

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Before the first coordinate-changing promotion, the fresh free
residual has zero partial in the dependent backgrounds at the
actual completed physical hits. The old retained free room is
admitted by the original exact physical hit, while the added rows
retain their primitive ordinary models. -/
theorem initial_free_promotion_partial (B : Segment X I E) (hits : B.Hits)
    (chron : B.retention.chronological B.clock)
    (g : Retention X.first I.first) (s : ℕ → ℕ) (primitive : g.Primitive s)
    (ins : B.retention.sameInsertion g)
    (rows : ∀ i, i ∉ range B.retention.node → i ∉ range I.F.freeNode →
      ∃ f : Space (I.n-X.n) → ℝ, AnalyticAt ℝ f 0 ∧ EndRow I.first (I.n-X.n) f i.val)
    (j : ℕ) (read : B.changes[j]? = some (.promotion d b₀ p v))
    (valid : B.validChange j (.promotion d b₀ p v))
    (first : B.structuralIndex j = 0)
    (W : PacketRegimeWitness (B.stage j).field.core) (t : ℕ → ℕ)
    (physical : W.point = (B.stage j).inputAt E (B.stage_earlier j) ∘ E.anchors.point ∘ t)
    (ξ : Fin ((B.stage j).n+(B.stage j).k)) (slot : HEq ξ p.directSlot)
    (freeCase : ∃ j, p.residual = .free j) :
    ∀ᶠ a in atTop, ∀ i, i ∉ range (B.stage j).F.freeNode →
      Target.backgroundPartial (B.stage j).field.core (W.point a) (Pi.single ξ 1) i = 0 := by
  obtain ⟨residual,free⟩ := freeCase
  obtain ⟨_,w,ξ₀,_,_,_,_,_,tests,_,_,_⟩ := valid
  obtain ⟨hm,r,nodes,_,_,_,_,_,freeRead,_,_⟩ := (tests first).1
  have fresh := (freeRead residual free).1
  have cmp := chron.real_matchesAlongFree primitive ins
  have models := B.completed_rows_along chron rows
  have same := B.sameInputs_initial (List.getElem?_eq_some_iff.mp read).choose.le first
  have dim := same.ordinary_eq.trans (B.promotion_origin read).1
  have direct : HEq ξ (Fin.natAdd I.n residual) := by
    rw [Promotion.directSlot,free] at slot
    exact slot.trans (natAdd_heq dim.symm residual)
  have admitted (a : ℕ) : B.retention.FreeAdmitted (I.inputAt (B.stage j) same.choose (W.point a)) := by
    rw [physical]
    change B.retention.FreeAdmitted
      ((I.inputAt (B.stage j) same.choose ∘ (B.stage j).inputAt E (B.stage_earlier j)) (E.anchors.point (t a)))
    rw [← Endpoint.inputAt_trans same.choose (B.stage_earlier j)]
    change X.field.freeInput (B.input (E.anchors.point (t a))) ∈ X.field.core.freeDomain
    rw [hits.exact_hit]
    exact ((X.field.core.real_domain_product _).mp (X.anchors.admissible _)).2
  exact B.retention.inserted_free_partials_sameInputs same cmp chron.2.1 models W admitted residual fresh ξ direct

#print axioms Endpoint.SameInputs.ordinary_eq
#print axioms Retention.inserted_free_partials_sameInputs
#print axioms initial_free_promotion_partial

end Segment
end Hilbert16.CleanRoom
