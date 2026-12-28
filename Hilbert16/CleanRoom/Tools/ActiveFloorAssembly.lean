import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Calculus.RetestDeterminations
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FloorRoom
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedFloor
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RetestRelation
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! Floor insertion using a matched primitive extension and the
corrected inputs of every earlier stage.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:593–605,636–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace FloorPlan

/-- The selected primitive extension, prior to the tests at the
corrected inputs. All the added coordinates are read at the same
reference values as on the active chart. -/
def PrimitiveMatch {X : Endpoint source} (R : FloorPlan X) : Prop :=
  let S := R.extension
  ∃ (U : Type) (N d : ℕ) (c : Space N)
    (Z : Fin (d + 1) → RealPacketField U S.signature N c)
    (D : PacketRegimeWitness (Z 0).core) (H : StageHistory source Z D),
    let Y := H.endpoint
    ∃ (g : Retention X.first Y) (s : ℕ → ℕ) (size : N - X.first.n = S.ordinaryCount - X.n),
      g.Primitive s ∧ HEq g.node S.oldNode ∧ HEq g.free R.free ∧
      R.primitiveRows (Z 0).core (size ▸ Nat.sub_le N X.first.n) ∧
      ∃ (u v t : ℕ → ℕ), StrictMono u ∧ StrictMono v ∧ StrictMono t ∧
        (∀ a,
          X.index (S.subsequence (u a)) = X.index (v a) ∧
          S.subsequence (u a) = v a ∧
          Y.index (t a) = X.index (v a) ∧
          (∀ j : Fin Y.n, j ∉ range g.ordinary →
            ∀ l : Fin S.ordinaryCount, j.val = l.val →
            Y.field.ordinaryInput (Y.anchors.point (t a)) j = S.flag.ordinary (u a) l) ∧
          ∀ j : Fin S.freeCount, j ∉ range g.free →
            Y.field.freeInput (Y.anchors.point (t a)) j =
              S.flag.sequence.scale (u a) (S.signature.freeNode j)) ∧
        g.CorrectedInputsRetested (E := X) ∧ R.addedSlice (Z 0).core.freeDomain u

/-- One common thinning suffices for the finitely many correction
receipts. The same thinning keeps the primitive power room and
all reference equalities. -/
theorem PrimitiveMatch.permitted {X : Endpoint source} {R : FloorPlan X}
    (h : R.PrimitiveMatch) (δ : NumericalWidth) (realizes : R.Realizes (Segment.identity X) δ) :
    R.Permitted (Segment.identity X) [] := by
  obtain ⟨U,N,d,c,Z,D,H,g,s,size,prim,node,free,rows,u,v,t,hu,hv,ht,eq,corrected,slice⟩ := h
  have same : Matching (E := X) (J := H.endpoint) t v := by
    intro a
    refine ⟨(eq a).2.2.1, fun i => ?_⟩
    have et := H.original_free i (t a)
    have ev := X.history.original_free i (v a)
    exact et.trans ((congrArg (fun q => A.point q (Fin.natAdd n i)) (eq a).2.2.1).trans ev.symm)
  obtain ⟨w, hw, all⟩ := corrected_all corrected (X :: X.path.map Position.before) ht hv same
  refine ⟨U,N,d,c,Z,D,H,g,s,size,prim,node,free,rows,u ∘ w,v ∘ w,t ∘ w,
    hu.comp hw,hv.comp hw,ht.comp hw,(fun _ h => by cases h),?_,correctedAt_of_all all,?_⟩
  · intro a
    obtain ⟨clock, active, refined, ordinary, added⟩ := eq (w a)
    exact ⟨clock, by rw [Endpoint.indexAt_self]; exact active, refined, ordinary, added⟩
  · exact (slice.room hu realizes.1).along hw

end FloorPlan

namespace InductionCases

/-- The selected numerical plan for the unmodified active block. -/
def activeFloorPlan (X : Endpoint source) (δ : NumericalWidth) : FloorPlan X :=
  (FloorPlan.at_completed (Segment.identity X) δ id strictMono_id).choose

/-- The selection includes the exact numerical width and ordinary
row tests, independently of any choice of primitive packet. -/
theorem activeFloorPlan_specs (X : Endpoint source) (δ : NumericalWidth) :
    let R := activeFloorPlan X δ
    R.Realizes (Segment.identity X) δ ∧
      (∀ a, R.value a = δ.value ((Segment.identity X).clock (R.extension.subsequence a))) ∧
      FloorPlan.Rows R.extension (fun _ _ => True) :=
  (FloorPlan.at_completed (Segment.identity X) δ id strictMono_id).choose_spec.choose_spec.2.2.2

/-- The remaining primitive insertion at the selected numerical floor.
The reference clock and correction tests precede the retest of the
chronological recipe. Source: `04-calculus.tex:1107–1137`,
`05-elimination.tex:593–605,636–673`. -/
def ActivePrimitiveInsertion (source : RootCertificate P A) : Prop :=
  ∀ (X : Endpoint source) (δ : NumericalWidth), (activeFloorPlan X δ).PrimitiveMatch

/-- The numerical selection and a matched primitive extension give
insertion on every reached chart. -/
theorem insertFloor_of_primitive (primitive : ActivePrimitiveInsertion source) : InsertFloor source := by
  intro _ X δ
  exact ⟨activeFloorPlan X δ, (activeFloorPlan_specs X δ).1,
    (primitive X δ).permitted δ (activeFloorPlan_specs X δ).1⟩

end InductionCases

#print axioms FloorPlan.PrimitiveMatch.permitted
#print axioms InductionCases.activeFloorPlan_specs
#print axioms InductionCases.insertFloor_of_primitive

end Hilbert16.CleanRoom
