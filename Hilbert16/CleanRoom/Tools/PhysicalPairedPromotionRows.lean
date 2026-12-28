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
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ResidualPartials
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.ComparedHistorySolve
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.CompletedFreePromotionPartial
import Hilbert16.CleanRoom.Tools.CompletedReferenceValidChange
import Hilbert16.CleanRoom.Tools.PhysicalPairedPromotionAdmission
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.CleanRoom.Tools.StageCommonAlong
import Hilbert16.CleanRoom.TrackedRegime
/-! # Promotion admission from primitive rows at the paired physical references -/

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
/-- The actual old primitive rows and exact original physical hits
supply the free-residual partial at the tracked completed reference.
The first promotion has its full new admission; subsequent
promotions have no initial residual test. -/
theorem referenceAdmission_paired_promotion_from_rows (j : ℕ)
    {q : ℕ → ℕ} (selectedPhysical : X.SelectedFields X' q)
    (hits : B.Hits) (chron : B.retention.chronological B.clock)
    (g : Retention X.first I.first) (s : ℕ → ℕ) (primitive : g.Primitive s)
    (ins : B.retention.sameInsertion g)
    (rows : ∀ i, i ∉ range B.retention.node → i ∉ range I.F.freeNode →
      ∃ f : Space (I.n-X.n) → ℝ, AnalyticAt ℝ f 0 ∧ EndRow I.first (I.n-X.n) f i.val)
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
    (physical : ∃ a : ℕ → ℕ, StrictMono a ∧ y = (B.stage j).inputAt E (B.stage_earlier j) ∘ E.anchors.point ∘ a)
    (room : B.structuralIndex j = 0 →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ a in atTop, ∀ x ∈ (C.stage j).field.core.realDomain,
        dist x ((C.stage j).anchors.point a) < ρ → cast stage.space_eq x ∈ (B.stage j).field.core.realDomain) :
    C.ReferenceAdmission j (.promotion d b₀ p' v') := by
  by_cases first : B.structuralIndex j = 0
  · have fixed (ξ : Fin ((B.stage j).n+(B.stage j).k)) (slot : HEq ξ p.directSlot)
      (freeCase : ∃ j, p.residual = .free j) :
      ∀ᶠ a in atTop, ∀ i, i ∉ range (B.stage j).F.freeNode →
        Target.backgroundPartial (B.stage j).field.core (y a) (Pi.single ξ 1) i = 0 := by
      obtain ⟨W,eq⟩ := regime
      obtain ⟨a,ha,physical⟩ := physical
      have actual : W.point = (B.stage j).inputAt E (B.stage_earlier j) ∘ E.anchors.point ∘ a :=
        eq.trans physical
      have zero := B.initial_free_promotion_partial hits chron g s primitive ins rows j read old first W a actual ξ slot freeCase
      rwa [eq] at zero
    exact referenceAdmission_promotion_on_paired j selectedPhysical read old same sameCorrection calculus ref changes node free
      stage regime strict track fixed (room first)
  · obtain ⟨Tag,Z,W,H,rfl,_,_,_,_⟩ := ref
    have bound : j ≤ B.changes.length := (List.getElem?_eq_some_iff.mp read).choose.le
    have list : C.changes.take j = B.changes.take j := by
      have eq := congrArg (List.take j) (eq_of_heq changes)
      rwa [List.take_take,Nat.min_eq_left bound] at eq
    intro w ξ z eqWidth eqξ eqz regular atFirst
    apply False.elim
    apply first
    unfold structuralIndex at atFirst ⊢
    rwa [list] at atFirst

#print axioms referenceAdmission_paired_promotion_from_rows

end Hilbert16.CleanRoom.Segment
