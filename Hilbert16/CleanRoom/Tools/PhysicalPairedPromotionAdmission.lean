import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PromotionEquationSlot
import Hilbert16.CleanRoom.PromotionPositions
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ComparedHistorySolve
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.CompletedComparedAdmission
import Hilbert16.CleanRoom.Tools.CompletedComparedValidChange
import Hilbert16.CleanRoom.Tools.CompletedReferenceValidChange
import Hilbert16.CleanRoom.Tools.CompletedStageChainTransfer
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.StageCommonAlong
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.WrittenSlot
/-! # Promotion admission at the paired physical references -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X X' I I' E E' : Endpoint source} {B : Segment X I E} {C : Segment X' I' E'}
  {l d : ℕ} {b₀ : Space l}
  {p : Promotion l I.m I.k} {v : Option (PacketFormula d (l+1) I.m I.k)}
  {p' : Promotion l I'.m I'.k} {v' : Option (PacketFormula d (l+1) I'.m I'.k)}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first promotion in the retained active list has its full
reference admission at the corresponding stage. The actual preceding
stored operands determine its dimension and width, and the original
residual-chain test transfers to the tracked completed reference.
The structural edge test is paid on the uniform common room. -/
theorem referenceAdmission_promotion_on_paired (j : ℕ)
    {q : ℕ → ℕ} (physical : X.SelectedFields X' q)
    (read : B.changes[j]? = some (.promotion d b₀ p v))
    (old : B.validChange j (.promotion d b₀ p v))
    (same : HEq p' p) (sameCorrection : HEq v' v)
    (calculus : Packages.FormulaPacketClosure source)
    {x : ℕ → Space (I.n+I.k)} {t : ℕ → ℕ} (ref : I.ComparedFieldsAt I' x t)
    (changes : HEq (C.changes.take B.changes.length) B.changes)
    (node : HEq C.retention.node B.retention.node) (free : HEq C.retention.free B.retention.free)
    {y : ℕ → Space ((B.stage j).n+(B.stage j).k)} {u : ℕ → ℕ}
    (stage : (B.stage j).ComparedFieldsAt (C.stage j) y u)
    (regime : RegimeAt (B.stage j).field.core y)
    (strict : StrictMono u) (track : Tracks (B.stage j).anchors.point (B.stage j).b y u)
    (fixed : ∀ ξ : Fin ((B.stage j).n+(B.stage j).k), HEq ξ p.directSlot →
      (∃ j, p.residual = .free j) →
      ∀ᶠ a in atTop, ∀ i, i ∉ range (B.stage j).F.freeNode →
        Target.backgroundPartial (B.stage j).field.core (y a) (Pi.single ξ 1) i = 0)
    (room : ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ a in atTop, ∀ x ∈ (C.stage j).field.core.realDomain,
      dist x ((C.stage j).anchors.point a) < ρ → cast stage.space_eq x ∈ (B.stage j).field.core.realDomain) :
    C.ReferenceAdmission j (.promotion d b₀ p' v') := by
  obtain ⟨BX,HX,rfl,_,_,_⟩ := physical
  obtain ⟨Tag,Z,W,H,rfl,_,_,_,_⟩ := ref
  obtain rfl := eq_of_heq same
  obtain rfl := eq_of_heq sameCorrection
  have bound : j ≤ B.changes.length := (List.getElem?_eq_some_iff.mp read).choose.le
  have priorList : C.changes.take j = B.changes.take j := by
    have eq := congrArg (List.take j) (eq_of_heq changes)
    rwa [List.take_take,Nat.min_eq_left bound] at eq
  have dim := (B.promotion_origin read).1
  have count : d = (B.stage j).d+1 :=
    (E.each_write _ _ (B.promotion_indices read).1 d rfl).1
  have frame := (B.earlier_stage j).frame
  have frame_of_compare {U V : Endpoint source} {x : ℕ → Space (U.n+U.k)} {t : ℕ → ℕ}
      (cmp : U.ComparedFieldsAt V x t) : U.frame = V.frame := by
    obtain ⟨Tag,Z,W,H,rfl,_,_,_,_⟩ := cmp
    rfl
  have related := frame_of_compare stage
  have frame' := (C.earlier_stage j).frame.trans related.symm
  obtain ⟨correction,w,ξ,z,width,slot,_,regular,first,_,_,_⟩ := old
  intro w' ξ' z' width' slot' _ regular' atFirst
  have oldFirst : B.structuralIndex j = 0 := by
    unfold structuralIndex at atFirst ⊢
    rwa [priorList] at atFirst
  obtain ⟨chain,sensitivity⟩ := ResidualChain.on_compared_stage B.retention B.retention frame frame HEq.rfl HEq.rfl dim count
    HEq.rfl HEq.rfl (first oldFirst).1 width slot width' slot'
    correction (correction.on_compared calculus stage regime) regular' calculus stage regime strict track (fixed ξ slot) room
  refine ⟨?_,sensitivity⟩
  unfold ResidualChain at chain ⊢
  rw [eq_of_heq node,eq_of_heq free]
  exact chain

#print axioms referenceAdmission_promotion_on_paired

end Hilbert16.CleanRoom.Segment
