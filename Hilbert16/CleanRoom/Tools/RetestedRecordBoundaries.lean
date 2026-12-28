import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedFreeInsertionSegment
import Hilbert16.CleanRoom.Tools.FreeInsertionChanges
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionSuffixMaps
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.Retest.PrefixSupport
/-! # The recorded boundaries of a free retest

Regrouping preserves the number of literal instructions before
each change, the structural index there, and the number of
recorded promotions. Thus the original and new admission tests
are applied at paired chronological positions.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,818–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem FreeRetestedChange.prefix_lengths {M K M' K' : ℕ}
    {cs : List (Change M K)} {ds : List (Change M' K')}
    (pairs : List.Forall₂ (FreeRetestedChange source) cs ds) (i : ℕ) :
    ((cs.take i).flatMap Change.instructions).length = ((ds.take i).flatMap Change.instructions).length ∧
      ((cs.take i).filterMap Change.shape).length = ((ds.take i).filterMap Change.shape).length := by
  induction pairs generalizing i with
  | nil => simp
  | @cons c d cs ds paired pairedTail ih =>
    cases i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i =>
      obtain ⟨actual,structural⟩ := ih i
      refine ⟨?_,?_⟩
      · simp only [List.take_succ_cons,List.flatMap_cons,List.length_append,paired.1.length_eq,actual]
      · have heads := paired.2.1
        cases hc : c.shape <;> cases hd : d.shape <;>
          simp [hc,hd,structural] at heads ⊢

variable {X I E J K : Endpoint source} {p : Retention E K} {s : ℕ → ℕ}

/-- The selected grouped recipe has the same structural index and
matching literal boundary at every change. -/
theorem Segment.retested_record_boundary (B : Segment X I E) (C : Segment X J K)
    (pairs : List.Forall₂ (FreeRetestedChange source) B.changes C.changes) (i : ℕ) :
    B.boundary i + J.path.length = C.boundary i + I.path.length ∧
      B.structuralIndex i = C.structuralIndex i := by
  obtain ⟨actual,structural⟩ := FreeRetestedChange.prefix_lengths pairs i
  refine ⟨?_,structural⟩
  simp only [Segment.boundary,Endpoint.instructions,List.length_map,actual]
  omega

private def promotionTag {M K : ℕ} (c : Change M K) : Bool :=
  match c with
  | .promotion .. => true
  | _ => false

private theorem FreeRetestedChange.promotion_count {M K M' K' : ℕ}
    {cs : List (Change M K)} {ds : List (Change M' K')}
    (pairs : List.Forall₂ (FreeRetestedChange source) cs ds) :
    (cs.filter promotionTag).length = (ds.filter promotionTag).length := by
  induction pairs with
  | nil => rfl
  | @cons c d cs ds pair pairs ih =>
    have promotion : promotionTag c = promotionTag d :=
      by cases c <;> cases d <;> first | rfl | exact pair.2.2.1
    simp only [List.filter_cons,promotion]
    split <;> simp [ih]

private theorem Segment.promotionCount_filter {Y U W : Endpoint source} (B : Segment Y U W) :
    B.promotionCount = (B.changes.filter promotionTag).length := by
  unfold Segment.promotionCount
  apply congrArg List.length
  apply congrArg (fun f => B.changes.filter f)
  funext c
  cases c <;> rfl

/-- A free retest preserves the number of recorded promotions. -/
theorem Segment.retested_record_count (B : Segment X I E) (C : Segment X J K)
    (pairs : List.Forall₂ (FreeRetestedChange source) B.changes C.changes) :
    B.promotionCount = C.promotionCount := by
  rw [B.promotionCount_filter,C.promotionCount_filter]
  exact FreeRetestedChange.promotion_count pairs

set_option backward.isDefEq.respectTransparency false in
/-- On every actual boundary the retained insertion comes from the
paired original and new charts. -/
theorem Retention.chronological.retested_boundary_insertion (chron : p.chronological s)
    (B : Segment X I E) (C : Segment X J K)
    (aligned : J.path.length + E.path.length = K.path.length + I.path.length)
    (pairs : List.Forall₂ (FreeRetestedChange source) B.changes C.changes) (i : ℕ) :
    ∃ r : Retention (B.stage i) (C.stage i), p.sameInsertion r := by
  obtain ⟨skip,bound,selected,receipts⟩ := chron.stageReceipts
  have length : K.path.length = E.path.length+skip := by
    have read := receipts.length_eq
    rw [List.length_drop] at read
    by_cases small : skip ≤ K.path.length
    · omega
    · have eq : skip = 1 := by omega
      have present := (List.getElem?_eq_some_iff.mp (selected eq)).1
      simp only [Endpoint.instructions,List.length_map] at present
      omega
  have boundary := (B.retested_record_boundary C pairs i).1
  have same : B.boundary i + skip = C.boundary i := by omega
  unfold Segment.stage
  rw [← same]
  exact receipts.retention_at length chron.2.1 (B.boundary i) (B.boundary_le i)

#print axioms Segment.retested_record_boundary
#print axioms Segment.retested_record_count
#print axioms Retention.chronological.retested_boundary_insertion

end Hilbert16.CleanRoom
