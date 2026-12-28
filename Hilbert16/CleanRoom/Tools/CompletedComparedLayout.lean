import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedComparedAdmission
import Hilbert16.CleanRoom.Tools.ConsumedTraceLayout
import Hilbert16.CleanRoom.Tools.FormulaCommonRoom
import Hilbert16.CleanRoom.Tools.StageCommonAlong
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The recorded layout on the common actual completed room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source} {B : Segment X I E}
  {TagI TagE : Type}
  {ZI : Fin (I.d+1) → RealPacketField TagI I.F I.n I.b} {BI : PacketRegimeWitness (ZI 0).core}
  {HI : StageHistory source ZI BI}
  {ZE : Fin (E.d+1) → RealPacketField TagE E.F E.n E.b} {BE : PacketRegimeWitness (ZE 0).core}
  {HE : StageHistory source ZE BE} {C : Segment X HI.endpoint HE.endpoint}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the common product room of the actual completed calculation,
all recorded and exogenous inputs retain their original ordering.
The old and new square maps have the same germs at the selected hits.
Neutral changes may occur at any chronological boundary, since
the active shape list governs the retained positions and promotion count. -/
theorem completed_compared_shape_of_geometry (L : Layout B e r)
    (noRestriction : B.noRestriction) (count : r = B.promotionCount)
    (inverse : ∀ᶠ a in atTop, (fderiv ℝ (L.square a) (L.anchor a)).IsInvertible)
    (calculus : Packages.FormulaPacketClosure source) (t : ℕ → ℕ) (ht : StrictMono t)
    (points : BE.point = E.anchors.point ∘ t) (hits : C.Hits) (idx : C.index = B.index ∘ t)
    (global : ∀ x ∈ HE.endpoint.field.core.realDomain, x ∈ E.field.core.realDomain ∧
      (∀ i, (E.slots i).value x = (ZE i).value x) ∧ E.field.scale x = (ZE 0).scale x)
    (input : ∀ x ∈ HE.endpoint.field.core.realDomain, C.input x = B.input x)
    (map : ∀ x ∈ HE.endpoint.field.core.realDomain, C.atStart x = B.atStart x)
    (shapes : C.shape = B.shape)
    (position : C.retention.position = B.retention.position) (oldFree : C.oldFree = B.oldFree) :
    ∃ L' : Layout C e r, HEq L'.perm L.perm ∧ HEq L'.records L.records ∧ HEq L'.exogenous L.exogenous ∧
      (∀ a, L'.anchor a = L.anchor (t a)) ∧
      (∀ a, L'.square a =ᶠ[𝓝 (L'.anchor a)] L.square (t a)) ∧
      (∀ a, L'.output a =ᶠ[𝓝 (L'.anchor a)] L.output (t a)) ∧
      ((∀ j c, C.changes[j]? = some c → C.validChange j c) → L'.Regular) := by
  have common : Stage.CommonAlong E.slots ZE := fun W => Eventually.of_forall fun a _ => (global _ (W.admissible a)).2
  have compareValue (f : PacketFormula (E.d+1) E.n E.m E.k) (x : Space (E.n+E.k))
      (hx : x ∈ HE.endpoint.field.core.realDomain) : E.history.value f x = HE.value f x := by
    have dom : ∀ᶠ y in 𝓝 x, y ∈ HE.endpoint.field.core.realDomain := HE.endpoint.field.core.realDomain_open.mem_nhds hx
    have near : ∀ᶠ y in 𝓝 x, (∀ i, (E.slots i).value y = (ZE i).value y) ∧ E.field.scale y = (ZE 0).scale y :=
      dom.mono fun y hy => (global y hy).2
    exact (PacketFormula.eval_congr_germ near f).self_of_nhds
  let L' : Layout C e r :=
    { perm := L.perm
      old := fun j => by
        change L.perm (Fin.natAdd (X.n+e) j) = Fin.natAdd E.n (C.oldFree j)
        rw [oldFree]
        exact L.old j
      records := L.records
      exogenous := L.exogenous
      added := fun l => by rw [position]; exact L.added l
      disjoint := L.disjoint
      passive := fun i => by
        change Follows Shape.keeps C.shape _ _
        rw [shapes]
        exact L.passive i
      free_records := fun i j h x hx => by
        change C.atStart x (L.records i) = E.field.freeInput x (Fin.cast C.sameFree j)
        rw [map x hx]
        exact L.free_records i j h x (global x hx).1
      bounded_records := fun i j eq => by
        obtain ⟨f,adm,positive,read⟩ := L.bounded_records i j eq
        have adm' : Stage.wellFormed ZE BE f :=
          PacketFormula.admissible_of_common_room ht points BE.ordinary_converges (common.anchor_ball E.anchors BE points) f adm
        refine ⟨f,adm',?_,?_⟩
        · rcases positive with ord | ⟨ok,pos⟩
          · exact Or.inl ord
          · obtain ⟨_,ok',pos',_,_⟩ := E.history.compared_formula HE calculus common E.anchors ht points f adm ok pos
            exact Or.inr ⟨ok',pos'⟩
        · intro x hx
          change C.atStart x (L.records i) = HE.value f x
          rw [map x hx,← compareValue f x hx]
          exact read x (global x hx).1 }
  have anchor (a : ℕ) : L'.anchor a = L.anchor (t a) := by
    funext j
    change BE.point a (L.perm (Fin.castAdd X.k j)) = E.anchors.point (t a) (L.perm (Fin.castAdd X.k j))
    rw [points]
    rfl
  have assemble (a : ℕ) : L'.assemble a = L.assemble (t a) := by
    funext z j
    change Fin.append z (X.field.freeInput (X.anchors.point (C.index a))) (L.perm.symm j) = _
    rw [idx]
    rfl
  have cont (a : ℕ) : Continuous (L'.assemble a) := by
    apply continuous_pi
    intro j
    let l := L.perm.symm j
    change Continuous (fun z : Space (X.n+e) => Fin.append z (X.field.freeInput (X.anchors.point (C.index a))) l)
    induction l using Fin.addCases with
    | left i => simpa only [Fin.append_left] using (continuous_apply i : Continuous fun z : Space (X.n+e) => z i)
    | right i => simp only [Fin.append_right]; exact continuous_const
  have admitted (a : ℕ) : ∀ᶠ z in 𝓝 (L'.anchor a), L'.assemble a z ∈ HE.endpoint.field.core.realDomain := by
    apply (cont a).continuousAt.eventually
    exact HE.endpoint.field.core.realDomain_open.mem_nhds (by rw [L'.assemble_anchor hits]; exact BE.admissible a)
  have square (a : ℕ) : L'.square a =ᶠ[𝓝 (L'.anchor a)] L.square (t a) := by
    filter_upwards [admitted a] with z hz
    have h := input _ hz
    unfold Layout.square Layout.physical
    rw [← assemble a,h]
  have output (a : ℕ) : L'.output a =ᶠ[𝓝 (L'.anchor a)] L.output (t a) := by
    filter_upwards [admitted a] with z hz
    have h := map _ hz
    funext i
    unfold Layout.output Layout.record
    rw [← assemble a,h]
    rfl
  refine ⟨L',HEq.rfl,HEq.rfl,HEq.rfl,anchor,square,output,?_⟩
  intro admission
  refine ⟨hits,?_,admission,?_,?_⟩
  · intro l mem
    have member : Shape.restrict l ∈ C.shape :=
      List.mem_filterMap.mpr ⟨Change.restrict l,mem,rfl⟩
    rw [shapes] at member
    obtain ⟨c,hc,read⟩ := List.mem_filterMap.mp member
    have eq : c = Change.restrict l := by
      cases c <;> simp_all [Change.shape]
    exact noRestriction l (eq ▸ hc)
  · have count' : r = C.promotionCount := by
      rw [← C.promotion_sum,shapes,B.promotion_sum]
      exact count
    rw [count',Segment.promotionCount]
    apply congrArg List.length
    apply congrArg (fun f => C.changes.filter f)
    funext c
    cases c <;> rfl
  · filter_upwards [ht.tendsto_atTop.eventually inverse] with a ha
    rw [(square a).fderiv_eq,anchor]
    exact ha

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the common product room of the actual completed calculation,
all recorded and exogenous inputs retain their original ordering.
The old and new square maps have the same germs at the selected hits.
Neutral changes may occur at any chronological boundary, since
the active shape list governs the retained positions and promotion count. -/
theorem completed_compared_shape (L : Layout B e r) (regular : L.Regular)
    (calculus : Packages.FormulaPacketClosure source) (t : ℕ → ℕ) (ht : StrictMono t)
    (points : BE.point = E.anchors.point ∘ t) (hits : C.Hits) (idx : C.index = B.index ∘ t)
    (global : ∀ x ∈ HE.endpoint.field.core.realDomain, x ∈ E.field.core.realDomain ∧
      (∀ i, (E.slots i).value x = (ZE i).value x) ∧ E.field.scale x = (ZE 0).scale x)
    (input : ∀ x ∈ HE.endpoint.field.core.realDomain, C.input x = B.input x)
    (map : ∀ x ∈ HE.endpoint.field.core.realDomain, C.atStart x = B.atStart x)
    (shapes : C.shape = B.shape)
    (position : C.retention.position = B.retention.position) (oldFree : C.oldFree = B.oldFree) :
    ∃ L' : Layout C e r, HEq L'.perm L.perm ∧ HEq L'.records L.records ∧ HEq L'.exogenous L.exogenous ∧
      (∀ a, L'.anchor a = L.anchor (t a)) ∧
      (∀ a, L'.square a =ᶠ[𝓝 (L'.anchor a)] L.square (t a)) ∧
      (∀ a, L'.output a =ᶠ[𝓝 (L'.anchor a)] L.output (t a)) ∧
      ((∀ j c, C.changes[j]? = some c → C.validChange j c) → L'.Regular) :=
  L.completed_compared_shape_of_geometry regular.2.1 regular.count regular.2.2.2.2
    calculus t ht points hits idx global input map shapes position oldFree

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the common product room of the actual completed calculation,
all recorded and exogenous inputs retain their original ordering.
The old and new square maps have the same germs at the selected hits.
Scalar storage, selection and narrowing at the end do not alter the
retained positions or the number of consuming promotions. -/
theorem completed_compared_replay (L : Layout B e r) (regular : L.Regular)
    (calculus : Packages.FormulaPacketClosure source) (t : ℕ → ℕ) (ht : StrictMono t)
    (points : BE.point = E.anchors.point ∘ t) (hits : C.Hits) (idx : C.index = B.index ∘ t)
    (global : ∀ x ∈ HE.endpoint.field.core.realDomain, x ∈ E.field.core.realDomain ∧
      (∀ i, (E.slots i).value x = (ZE i).value x) ∧ E.field.scale x = (ZE 0).scale x)
    (input : ∀ x ∈ HE.endpoint.field.core.realDomain, C.input x = B.input x)
    (map : ∀ x ∈ HE.endpoint.field.core.realDomain, C.atStart x = B.atStart x)
    (extra : List (Change I.m I.k)) (changes : C.changes = B.changes ++ extra)
    (bookkeeping : ∀ c ∈ extra, c.shape = none)
    (position : C.retention.position = B.retention.position) (oldFree : C.oldFree = B.oldFree) :
    ∃ L' : Layout C e r, HEq L'.perm L.perm ∧ HEq L'.records L.records ∧ HEq L'.exogenous L.exogenous ∧
      (∀ a, L'.anchor a = L.anchor (t a)) ∧
      (∀ a, L'.square a =ᶠ[𝓝 (L'.anchor a)] L.square (t a)) ∧
      (∀ a, L'.output a =ᶠ[𝓝 (L'.anchor a)] L.output (t a)) ∧
      ((∀ j c, C.changes[j]? = some c → C.validChange j c) → L'.Regular) := by
  have emptyFor (xs : List (Change I.m I.k)) (all : ∀ c ∈ xs, c.shape = none) : xs.filterMap Change.shape = [] := by
    induction xs with
    | nil => rfl
    | cons c rest ih =>
      rw [List.filterMap_cons,all c List.mem_cons_self]
      exact ih (fun d hd => all d (List.mem_cons_of_mem _ hd))
  have shapes : C.shape = B.shape := by
    unfold Segment.shape
    rw [changes,List.filterMap_append,emptyFor extra bookkeeping,List.append_nil]
  exact L.completed_compared_shape regular calculus t ht points hits idx global input map shapes position oldFree

#print axioms completed_compared_shape_of_geometry
#print axioms completed_compared_shape
#print axioms completed_compared_replay

end Hilbert16.CleanRoom.Layout
