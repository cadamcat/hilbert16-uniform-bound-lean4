import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Calculus.RetestDeterminations
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FloorRoom
import Hilbert16.CleanRoom.FreeInputs
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PrefixIndex
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootInsertion
import Hilbert16.CleanRoom.RowGerm
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Tools.ActiveFlagRebase
import Hilbert16.CleanRoom.Tools.ActiveFloorAssembly
import Hilbert16.CleanRoom.Tools.ActivePrimitiveFromLibrary
import Hilbert16.CleanRoom.Tools.ActivePrimitiveReference
import Hilbert16.CleanRoom.Tools.CorrectedPrimitiveTests
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RelativeNearReal
import Hilbert16.CleanRoom.Tools.RelativePrimitiveLibrary
import Hilbert16.CleanRoom.Tools.RetestRelation
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Inserting a width from relative tests on a fixed ordinary room

The real comparison needed for corrected primitive inputs is local in
the ordinary variables. The numerical rebase, selected clock and
added-row tests are unchanged. Source: `04-calculus.tex:1121–1137`,
`05-elimination.tex:383–401,593–605,636–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

def RelativePrimitiveNearTest (D : Endpoint source)
    (W : FlagSaturation (packetOrdinaryFlag D.field.core D.anchors))
    (free : Fin D.k ↪o Fin W.freeCount) : Prop :=
  ∃ (U : Type) (Z : Fin (D.d+1) → RealPacketField U W.signature W.ordinaryCount W.flag.ordinaryLimit)
    (B : PacketRegimeWitness (Z 0).core) (H : StageHistory source Z B),
    let J := H.endpoint
    ∃ (g : Retention D J) (s t : ℕ → ℕ), g.Primitive s ∧ g.CommonRealNear ∧
      g.node = W.oldNode ∧ g.free = free ∧ g.ordinary = W.retainedOrdinary ∧ StrictMono t ∧
      (∀ a, J.index a = D.index (W.subsequence (t a))) ∧
      (∀ a, B.point a = Refinement.point W (t a)) ∧
      Refinement.Added W (Z 0).core ∧
      (∀ᶠ a in atTop, ∀ x : Space W.freeCount, dist x (J.field.freeInput (B.point a)) < 1 →
        (∀ j, x (J.oldFree j) = J.field.freeInput (B.point a) (J.oldFree j)) → x ∈ (Z 0).core.freeDomain)

/-- Relative retesting of each eligible extension of the actual
primitive. No previous ordinary substitution is repeated as part
of the primitive test. -/
def RelativePrimitiveNearLibrary (source : RootCertificate P A) : Prop :=
  ∀ (D : Endpoint source) (W : FlagSaturation (packetOrdinaryFlag D.field.core D.anchors))
    (free : Fin D.k ↪o Fin W.freeCount), D.path = [] → FloorPlan.eligible W free →
      RelativePrimitiveNearTest D W free

namespace FloorPlan

variable {X : Endpoint source}

def PrimitiveNearReference (R : FloorPlan X) : Prop :=
  let S := R.extension
  ∃ (U : Type) (N d : ℕ) (c : Space N)
    (Z : Fin (d + 1) → RealPacketField U S.signature N c)
    (D : PacketRegimeWitness (Z 0).core) (H : StageHistory source Z D),
    let Y := H.endpoint
    ∃ (g : Retention X.first Y) (s : ℕ → ℕ) (size : N - X.first.n = S.ordinaryCount - X.n),
      g.Primitive s ∧ g.CommonRealNear ∧ HEq g.node S.oldNode ∧ HEq g.free R.free ∧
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
        ∀ᶠ a in atTop, ∀ x : Space S.freeCount,
          dist x (Y.field.freeInput (D.point a)) < 1 →
          (∀ j, x (H.oldFree j) = Y.field.freeInput (D.point a) (H.oldFree j)) →
          x ∈ (Z 0).core.freeDomain

/-- The relative primitive test supplies both the corrected tests
and the power room required by the permitted realization. -/
theorem PrimitiveNearReference.permitted {R : FloorPlan X}
    (h : R.PrimitiveNearReference) (δ : NumericalWidth) (realizes : R.Realizes (Segment.identity X) δ) :
    R.Permitted (Segment.identity X) [] := by
  obtain ⟨U,N,d,c,Z,D,H,g,s,size,prim,common,node,free,rows,u,v,t,hu,hv,ht,eq,slice⟩ := h
  have same : Matching (E := X) (J := H.endpoint) t v := by
    intro a
    refine ⟨(eq a).2.2.1, fun i => ?_⟩
    exact (H.original_free i (t a)).trans ((congrArg (fun q => A.point q (Fin.natAdd n i))
      (eq a).2.2.1).trans (X.history.original_free i (v a)).symm)
  have corrected := g.correctedInputs_of_commonRealNear prim common slice
  have room := R.addedRoom_of_primitive_slice H g prim free hu hv ht (fun a => (eq a).2.1)
    (fun a => (eq a).2.2.1) (fun a => (eq a).2.2.2.2) slice realizes.1
  obtain ⟨w,hw,all⟩ := corrected_all corrected (X :: X.path.map Position.before) ht hv same
  refine ⟨U,N,d,c,Z,D,H,g,s,size,prim,node,free,rows,u ∘ w,v ∘ w,t ∘ w,
    hu.comp hw,hv.comp hw,ht.comp hw,(fun _ h => by cases h),?_,correctedAt_of_all all,room.along hw⟩
  intro a
  obtain ⟨time,active,primitive,ordinary,added⟩ := eq (w a)
  exact ⟨time,by rw [Endpoint.indexAt_self_RetestFreeCorrectionCase]; exact active,primitive,ordinary,added⟩


/-- The selected rebased saturation is an eligible relative test.
Matching its retained primitive to the active numerical plan uses
the row functions and the common reference clock of that very rebase. -/
theorem primitiveNearReference_of_library (R : FloorPlan X) (rows : Rows R.extension (fun _ _ => True))
    (library : RelativePrimitiveNearLibrary source) : R.PrimitiveNearReference := by
  let D := X.first
  let h := X.first_earlier_active
  obtain ⟨u,W,free,size,hu,nodes,frees,signature,node,fre,clock,eligible,ordinary,freeValues,rowEq⟩ := R.rebase_at_first rows
  have relative := library X.first W free X.first_empty eligible
  have hm : X.first.m = X.m := congrArg (fun q : Σ (m : ℕ) (k : ℕ), FlagSignature m k => q.1) X.first_frame
  have hk : X.first.k = X.k := X.first_k
  rcases W with ⟨⟨⟨M,K,N,G,flag,sub,strict,embed,scale,dependent,background,coefficient,unused⟩,sat⟩,retOrd,retValues⟩
  change M = R.extension.scaleCount at nodes
  change K = R.extension.freeCount at frees
  subst M
  subst K
  change HEq G R.extension.signature at signature
  obtain rfl := eq_of_heq signature
  obtain ⟨U,Z,B,H,g,s,t,prim,common,gnode,gfree,gord,ht,time,points,added,slice⟩ := relative
  have gnode' : HEq g.node R.extension.oldNode := (heq_of_eq gnode).trans node
  have gfree' : HEq g.free R.free := (heq_of_eq gfree).trans fre
  have addedSize : N - X.first.n = R.extension.ordinaryCount - X.n := by
    change N = R.extension.ordinaryCount - X.n + X.first.n at size
    omega
  let π := coordinateSelector (𝕜 := ℝ) (Fin.castLE (addedSize ▸ Nat.sub_le N X.first.n) : Fin (R.extension.ordinaryCount-X.n) → Fin N)
  have prefixZero : π flag.ordinaryLimit = 0 := by
    funext j
    change flag.ordinaryLimit (Fin.castLE _ j) = 0
    apply eligible.2.2.2.1
    rintro ⟨i,eq⟩
    have e := eligible.2.2.1 i
    change (retOrd i).val = (N - X.first.n) + i.val at e
    change retOrd i = Fin.castLE _ j at eq
    rw [eq,Fin.val_castLE] at e
    omega
  have row : R.primitiveRows (Z 0).core (addedSize ▸ Nat.sub_le N X.first.n) := by
    intro i fresh dep
    obtain ⟨f,an,values,read⟩ := rowEq i fresh dep
    have freshW : i ∉ range embed := by
      have ranges : range embed = range R.extension.oldNode := heq_range hm node
      exact ranges ▸ fresh
    obtain ⟨g',an',U,openU,baseU,eq,real,formal⟩ := added i freshW dep
    refine ⟨f,an,values,g',an',?_,real,formal⟩
    have anComp : AnalyticAt ℝ (f ∘ π) flag.ordinaryLimit := by
      have af : AnalyticAt ℝ f (π flag.ordinaryLimit) := by rw [prefixZero]; exact an
      exact af.comp (π.analyticAt _)
    apply germ_of_flag flag an' anComp
    filter_upwards [read i rfl, openU.mem_nhds baseU] with x hx hU z inside
    have oldOrd : packetOrdinaryInput (n := N) (k := R.extension.scaleCount) (Fin.append x z) = x :=
      funext fun l => Fin.append_left _ _ _
    have e := eq (Fin.append x z) inside (oldOrd.symm ▸ hU)
    rw [oldOrd] at e
    exact e.symm.trans (hx z inside)
  let v := R.extension.subsequence ∘ (u ∘ t)
  refine ⟨U,N, X.first.d,flag.ordinaryLimit,Z,B,H,g,s,addedSize,prim,common,gnode',gfree',row,
    u ∘ t,v,id,hu.comp ht,R.extension.strictMono.comp (hu.comp ht),strictMono_id,?_,slice⟩
  intro a
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · have eq := time a
    rw [clock] at eq
    exact eq.trans ((congrFun h.index_eq (v a)).symm)
  · intro j fresh l same
    have small : j.val < R.extension.ordinaryCount-X.n := by
      by_contra! hlarge
      have hi : j.val - (R.extension.ordinaryCount-X.n) < X.first.n := by
        have hj := j.isLt
        change j.val < N at hj
        change N = R.extension.ordinaryCount-X.n+X.first.n at size
        omega
      let i : Fin X.first.n := ⟨j.val-(R.extension.ordinaryCount-X.n),hi⟩
      apply fresh
      refine ⟨i,?_⟩
      rw [gord]
      apply Fin.ext
      have e := eligible.2.2.1 i
      change (retOrd i).val = N-X.first.n+i.val at e
      change N = R.extension.ordinaryCount-X.n+X.first.n at size
      change (retOrd i).val = N-X.first.n+(j.val-(R.extension.ordinaryCount-X.n)) at e
      change (retOrd i).val = j.val
      omega
    change B.point a (Fin.castAdd R.extension.freeCount j) = _
    rw [points a]
    exact (Fin.append_left _ _ _).trans (ordinary (t a) j l same small)
  · intro j fresh
    have freshR : j ∉ range R.free := by
      have ranges : range g.free = range R.free := heq_range hk gfree'
      exact fun belongs => fresh (ranges ▸ belongs)
    change B.point a (Fin.natAdd N j) = _
    rw [points a]
    exact (Fin.append_right _ _ _).trans (freeValues (t a) j j rfl freshR)


/-- The selected near-ordinary primitive tests suffice for insertion
on every reached chart. -/
theorem _root_.Hilbert16.CleanRoom.InductionCases.insertFloor_of_relativeNearLibrary
    (library : RelativePrimitiveNearLibrary source) : InductionCases.InsertFloor source := by
  intro _ X δ
  let R := InductionCases.activeFloorPlan X δ
  have specs := InductionCases.activeFloorPlan_specs X δ
  exact ⟨R,specs.1,(primitiveNearReference_of_library R specs.2.2 library).permitted δ specs.1⟩

/-- The original root library already supplies the fixed ordinary
room relative test. -/
theorem relativeNear_eligible_atRoot (pos : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (recorded : RecordedRetests source)
    (W : FlagSaturation (packetOrdinaryFlag (atRoot source pos record).field.core (atRoot source pos record).anchors))
    (free : Fin k ↪o Fin W.freeCount) (allowed : eligible W free) :
    RelativePrimitiveNearTest (atRoot source pos record) W free := by
  obtain ⟨U,Z,B,H,g,s,t,prim,common,node,fre,ord,strict,time,points,added,slice⟩ :=
    relative_eligible_atRoot pos record recorded W free allowed
  exact ⟨U,Z,B,H,g,s,t,prim,⟨1,one_pos,fun x hx hy _ => common x hx hy⟩,node,fre,ord,strict,time,points,added,slice⟩

#print axioms PrimitiveNearReference.permitted
#print axioms primitiveNearReference_of_library
#print axioms InductionCases.insertFloor_of_relativeNearLibrary
#print axioms relativeNear_eligible_atRoot

end FloorPlan

end Hilbert16.CleanRoom
