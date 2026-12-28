import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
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
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundedPlainVisibleComposition
import Hilbert16.CleanRoom.Tools.ComposedSquare
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.RestrictionBlockChanges
import Hilbert16.CleanRoom.Tools.RestrictionThicknessList
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StoredRecordReads
import Hilbert16.Retest.PrefixSupport
/-! # The layout of a completed prefix followed by a response

The moving coordinates of the composed calculation are those of the prefix,
placed through the response's own order of moving coordinates. All added inputs
of the composed start are records, read at the end. Their number is the number
of promotions of the two calculations.
Source: `05-elimination.tex:84–98,627–635,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Segment

variable {X I E : Endpoint source}

/-- The readings at the last boundary are readings of the calculation. -/
theorem boundedOutput_of_last (C : Segment X I E) (i : Fin (I.n+I.k))
    (h : (C.atBoundary C.changes.length).boundedOutput i) : C.boundedOutput i := by
  have key : ∀ (Z : Endpoint source) (hZ : Z = E) (B : Segment X I Z), B.retention = C.retention →
      B.clock = C.clock → B.changes = C.changes → B.boundedOutput i → C.boundedOutput i := by
    intro Z hZ B retain clock changes read
    subst hZ
    have same : B = C := by
      obtain ⟨retention,time,initial,earlier,flag,free,cs,expands⟩ := B
      obtain ⟨retention',time',initial',earlier',flag',free',cs',expands'⟩ := C
      dsimp only at retain clock changes
      subst retain clock changes
      rfl
    rw [← same]
    exact read
  exact key _ C.stage_last _ rfl rfl List.take_length h

/-- The replayed changes have the promotions of the old ones. -/
theorem promotionCount_of_lifted {X' I' E' : Endpoint source} (B : Segment X I E) (C : Segment X' I' E')
    {e : ℕ} (pairs : List.Forall₂ (fun c d => LiftedRetestedChange source e c d) B.changes C.changes) :
    C.promotionCount = B.promotionCount := by
  have key : ∀ {M K M' K' : ℕ} (cs : List (Change M' K')) (ds : List (Change M K)),
      List.Forall₂ (fun c d => LiftedRetestedChange source e c d) cs ds →
        (ds.filter Change.isPromotion).length = (cs.filter Change.isPromotion).length := by
    intro M K M' K' cs ds lifted
    induction lifted with
    | nil => rfl
    | cons h _ ih =>
      rw [List.filter_cons,List.filter_cons,← h.2.2.1]
      split <;> simp [ih]
  have hC : C.promotionCount = (C.changes.filter Change.isPromotion).length :=
    congrArg List.length (List.filter_congr (fun c _ => by cases c <;> rfl))
  have hB : B.promotionCount = (B.changes.filter Change.isPromotion).length :=
    congrArg List.length (List.filter_congr (fun c _ => by cases c <;> rfl))
  rw [hC,hB]
  exact key _ _ pairs

end Segment

theorem Retention.addedCount_compose {X I J : Endpoint source} (p : Retention X I) (q : Retention I J) :
    (p.compose q).addedCount = p.addedCount + q.addedCount := by
  have h₁ := (p.compose q).addedCount_size
  have h₂ := p.addedCount_size
  have h₃ := q.addedCount_size
  omega

/-- The composed layout: the moving coordinates of the prefix placed through the
response's order, with every added input of the composed start as a record. -/
theorem composedLayout {X I E I' D J : Endpoint source} {C : Segment X I E} {S : Segment E I' D}
    {V : Segment X J D} {r r' : ℕ} (L : Layout C 0 r) (L' : Layout S 0 r')
    (frees : ∀ j, V.oldFree j = S.oldFree (C.oldFree j)) (reads : V.BoundaryReads) :
    ∃ M : Layout V 0 V.retention.addedCount,
      ∀ j, M.perm j = L'.perm (Fin.cast (by omega) (L.perm j)) := by
  have last : ∀ i : Fin J.n, Fin.castAdd J.k i ∉ range V.retention.position →
      V.boundedOutput (Fin.castAdd J.k i) :=
    fun i fresh => V.boundedOutput_of_last _ (reads _ le_rfl i fresh)
  let σ : Fin (E.n+E.k) ≃ Fin (E.n+0+E.k) := finCongr (by omega)
  let M : Layout V 0 V.retention.addedCount :=
    { perm := L.perm.trans (σ.trans L'.perm)
      old := fun j => by
        rw [Equiv.trans_apply,Equiv.trans_apply,L.old]
        have cast : σ (Fin.natAdd E.n (C.oldFree j)) = Fin.natAdd (E.n+0) (C.oldFree j) := Fin.ext rfl
        rw [cast,L'.old,frees]
      records := V.retention.extra
      exogenous := ⟨Fin.elim0,fun j => Fin.elim0 j⟩
      added := by
        intro j
        constructor
        · rintro (member | ⟨x,_⟩)
          · exact (V.retention.mem_extra j).mp member
          · exact Fin.elim0 x
        · intro h
          exact Or.inl ((V.retention.mem_extra j).mpr h)
      disjoint := disjoint_left.mpr fun _ _ ⟨j,_⟩ => Fin.elim0 j
      passive := fun j => Fin.elim0 j
      free_records := fun i j eq x _ => by rw [eq]; exact V.read_added_free x j
      bounded_records := fun i j eq => by
        rw [eq]
        exact last j ((V.retention.mem_extra _).mp ⟨i,eq⟩) }
  exact ⟨M,fun j => rfl⟩

/-- A layout of a valid calculation with exact hits, no restriction, one record
per promotion and an inverse Jacobian bound is regular. -/
theorem Layout.regular_of_jacobian {X I E : Endpoint source} {C : Segment X I E} {r : ℕ}
    (M : Layout C 0 r) (hits : C.Hits) (whole : C.noRestriction)
    (valid : ∀ j c, C.changes[j]? = some c → C.validChange j c) (count : r = C.promotionCount)
    {η : ℕ → ℝ} {loss : ℕ} (jac : M.JacobianBound id M.anchor η loss) : M.Regular := by
  refine ⟨hits,whole,valid,count.trans (congrArg List.length (List.filter_congr (fun c _ => by cases c <;> rfl))),?_⟩
  obtain ⟨_,_,h⟩ := jac
  exact h.mono fun _ c => c.1

#print axioms Segment.boundedOutput_of_last
#print axioms Segment.promotionCount_of_lifted
#print axioms Retention.addedCount_compose
#print axioms composedLayout
#print axioms Layout.regular_of_jacobian

end Hilbert16.CleanRoom
