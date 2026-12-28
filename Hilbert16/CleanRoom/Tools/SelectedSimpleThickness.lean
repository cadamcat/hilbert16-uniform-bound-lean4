import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AlignedThicknessCommitment
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.FixedRegularContinuation
import Hilbert16.CleanRoom.Tools.MatchedFloorRoom
import Hilbert16.CleanRoom.Tools.MatchedThicknessFloor
import Hilbert16.CleanRoom.Tools.MatchedVisibleLeading
import Hilbert16.CleanRoom.Tools.MatchedWidthPowers
import Hilbert16.CleanRoom.Tools.PreparedThicknessData
import Hilbert16.CleanRoom.Tools.PreparedThicknessReadings
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RegularContinuationReceipt
import Hilbert16.CleanRoom.Tools.SingleThicknessAssembly
import Hilbert16.CleanRoom.Tools.SingleThicknessComplete
import Hilbert16.CleanRoom.Tools.SingleThicknessLocalMember
import Hilbert16.CleanRoom.WidthScale
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The single thickness on a selected compatible regular chart

The starting chart itself is chosen together with a compatible
completion. Its witness is chosen before the arbitrary width
unit and subsequent accuracy requests. Source:
`04-calculus.tex:1121–1133`, `05-elimination.tex:636–685,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- On every permitted numerical realization choose a compatible
initial chart before the width's regular multiplier. Its own
continuation, room and matched physical sequence then serve the
accuracy family. -/
def SelectedRegularCharts (source : RootCertificate P A) : Prop :=
  Retests source → InitialRoom source →
  ∀ (X W : Endpoint source) (i : Fin (X.d+1)) (δ : NumericalWidth)
    (B : Segment X X W) (L : Layout B 0 0), PreparedThicknessReadings i δ B L →
    ∀ R : FloorPlan X, R.Realizes B δ → R.Permitted B [] →
      R.OnChart fun J p t w => ∃ (v : ℕ → ℕ), StrictMono v ∧ t = B.index ∘ v ∧
        ∃ pw : ℕ, 1 ≤ pw ∧ RoomIn J.anchors.point (w.current J ∘ J.anchors.point) pw
          (frozenSlice p.free J.anchors.point) J.field.core.realDomain ∧
          RegularContinuationReceipt B p (w.current J ∘ J.anchors.point)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The order-one coarse member follows from the actual matched
regular continuation and the common floor insertion and room. -/
theorem simple_thickness_of_selected_charts (origin : RootCertificate P A)
    (insert : InsertFloor origin.prepared) (room : InitialRoom origin.prepared)
    (selectChart : SelectedRegularCharts origin.prepared) : SimpleThickness origin := by
  intro given X i δ act
  obtain ⟨Tag,M,K,N,d,G,c,Y,A,H,B,L,prepared⟩ := prepare_single_thickness_with_readings origin given X i δ act
  let W := H.endpoint
  have block := prepared.1.1
  obtain ⟨plain,noAdjust,regular,l,dim,nz,base,normal,tiny⟩ := block
  have consumes : L.consumes := ⟨⟨Fin.elim0,fun j => Fin.elim0 j⟩,fun j => Fin.elim0 j⟩
  have refs : References B L.records := by
    intro j
    have original : j ∈ range B.retention.position := by
      rw [plain.1]
      exact ⟨j,Retention.identity_position X j⟩
    constructor
    · rintro ⟨v,_⟩
      exact Fin.elim0 v
    · exact fun h => (h original).elim
  apply X.reached
  apply W.reached
  refine ⟨B,0,L.records,[.thickness],[],⟨0,L,regular,consumes,Or.inr rfl⟩,refs,prepared.1.1.anchorsKept,
    Or.inl ⟨rfl,heq_of_eq plain.1,plain.2⟩,match_single_thickness origin given.2.1 insert X W i δ B L prepared.1.1,?_⟩
  intro R realized allowed
  obtain ⟨U,d',Y',A',H',p,t,ht,node,free,ordinary,points,scales,added,initial,reg,width,family⟩ :=
    selectChart given.2.1 room X W i δ B L prepared R realized allowed
  let J := H'.endpoint
  refine ⟨U,d',Y',A',H',p,t,ht,node,free,ordinary,points,scales,added,initial,reg,width,?_⟩
  intro w same new moderate M order
  obtain ⟨v,hv,clock',pw,hpw,initialRoom,receipt⟩ := family w same new moderate
  have clock : R.extension.subsequence ∘ t = X.indexAt W B.earlier ∘ v := by rw [← plain.index]; exact clock'
  have matched (a : ℕ) : R.extension.subsequence (t a) = X.indexAt W B.earlier (v a) := congrFun clock a
  obtain ⟨_,_,_,_,nz',hs,visible,_,_⟩ := prepared.1
  have lower (nz₀ : ¬ (X.slots i).core.tree.array.IsZero) : ∃ K : ℕ,
      ∀ᶠ a in atTop, w.current J (J.anchors.point a) ^ K ≤ X.leadingSize i nz₀ ((R.extension.subsequence ∘ t) a) := by
    obtain ⟨K,hK,bound⟩ := realized.visible_matched_unit hs (X.leadingSize i nz' ∘ B.index) visible t v ht hv matched
      (R.widthAt d') w reg new same width
    refine ⟨K,?_⟩
    filter_upwards [bound] with a ha
    change w.current J (J.anchors.point a) ^ K ≤ |X.leadingSize i nz₀ (B.index (v a))| at ha
    have pos : 0 < X.leadingSize i nz₀ (B.index (v a)) := Real.exp_pos _
    rw [abs_of_pos pos] at ha
    rw [clock']
    exact ha
  have small (l' : ℕ) (dim' : W.n = l'+1) (M' : ℕ) : ∀ᶠ a in atTop,
      |W.anchors.point (v a) (Fin.castAdd W.k (Fin.cast dim'.symm (Fin.last l')))| ≤ w.current J (J.anchors.point a) ^ M' := by
    have eq : l' = l := Nat.succ.inj (dim'.symm.trans dim)
    subst l'
    exact realized.negligible_matched_unit regular.1
      (fun a => W.anchors.point a (Fin.castAdd W.k (Fin.cast dim.symm (Fin.last l)))) tiny t v ht hv matched (R.widthAt d') w reg new same width M'
  obtain ⟨D,each⟩ := single_thickness_local_member_of_receipt given.1 B L i δ prepared p (R.extension.subsequence ∘ t) v initial hv clock'
    w new moderate lower small pw initialRoom receipt M order
  exact ⟨D,.nil,each⟩


/-- A continuation theorem for each fixed matched chart supplies
the selected compatible chart clause. -/
theorem selected_regular_charts_of_fixed (source : RootCertificate P A)
    (replay : FixedRegularContinuation source) : SelectedRegularCharts source := by
  intro retest room X W i δ B L prepared R realized allowed
  have data := prepared.1
  obtain ⟨plain,_,regular,_,_,_,_,_,_⟩ := data.1
  obtain ⟨Tag,d,Y,A,H,p,t,ht,node,free,ordinary,points,scales,added,initial,reg,width,family⟩ :=
    R.matched_initial_room B plain δ realized allowed retest room
  refine ⟨Tag,d,Y,A,H,p,t,ht,node,free,ordinary,points,scales,added,initial,reg,width,?_⟩
  intro w same new moderate
  obtain ⟨⟨v,hv,clock⟩,pw,hpw,initialRoom⟩ := family w same new moderate
  have clock' : R.extension.subsequence ∘ t = B.index ∘ v := by rw [plain.index]; exact clock
  have unit : ∀ᶠ a in atTop, 0 < (w.current H.endpoint ∘ H.endpoint.anchors.point) a ∧
      (w.current H.endpoint ∘ H.endpoint.anchors.point) a ≤ 1 := by
    filter_upwards [new.vanishes.1,new.vanishes.2.eventually (gt_mem_nhds zero_lt_one)] with a ha hb
    exact ⟨ha,hb.le⟩
  exact ⟨v,hv,clock',pw,hpw,initialRoom,replay X W H.endpoint B plain regular.1 data.2.1 data.2.2.1 data.2.2.2.1
    p (R.extension.subsequence ∘ t) v initial.starts hv clock' (w.current H.endpoint ∘ H.endpoint.anchors.point) pw unit new.vanishes.2 initialRoom⟩

#print axioms simple_thickness_of_selected_charts
#print axioms selected_regular_charts_of_fixed

end Hilbert16.CleanRoom.InductionCases
