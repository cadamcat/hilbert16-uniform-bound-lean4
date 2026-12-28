import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompositeBoundaryOrders
import Hilbert16.CleanRoom.Tools.CompositeGeneratorRoom
import Hilbert16.CleanRoom.Tools.CompositeProfileSchema
import Hilbert16.CleanRoom.Tools.FixedProfileBoundaries
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.StructuralArity
import Hilbert16.CleanRoom.WidthScale
/-! # The common controlled profile of the composite chart

The fixed regular block and the lifted family determine the
chronological equations, arguments and divisor generators of the
whole family. All added inputs are exogenous up to the end of the
active block, then the fixed lifted record and exogenous orders
apply. The same chosen terminal powers pay every forward test.
Source: `05-elimination.tex:636–673,943–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r order : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y J K E : Endpoint source} (C : Segment X J K) {S : Segment Y K E}
  {M : Layout S e r} {L : Layout (C.extend S.suffix) e r} {w : StageWidth J}

/-- The composite schema has the initial exogenous order of the
regular block through its last structural boundary, then the
retained record orders of the common lifted profile. -/
def Segment.compositeSchema (D : PrefixData J) (H : PrefixData K) (dim : J.n=K.n) : PrefixData J :=
  { D.appendSchema H C.sameFlag C.sameFree dim with
    recordOrder := C.compositeRecordOrder H dim
    exogenousOrder := C.compositeExogenousOrder H dim }

namespace Layout

variable {C}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual final measured bounds and both fixed schemas determine
all the chronological controls of the whole selected calculation. -/
theorem controlled_composite (calculus : Packages.FormulaPacketClosure source)
    (D : PrefixData J) (H : PrefixData K) (powers : Powers) (dim : J.n=K.n)
    (ordinary : X.n=Y.n) (free : X.k=Y.k) (pass : S.retention.Passive)
    (ins : S.retention.sameInsertion C.retention)
    (structural : ∀ c ∈ C.changes, c.Structural)
    (keepOrd : ∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a))
    (keep : ∀ i ∉ range C.retention.position, ∀ sh ∈ C.shape, sh.keeps (InputPlace.ofIndex i) (InputPlace.ofIndex i))
    (reg : w.Regular J) (kept : J.AnchorsKept K C.earlier)
    (first : D.agrees C) (firstGen : C.GeneratorsAt K (w.current J ∘ J.anchors.point) D)
    {η : ℕ → ℝ} (localControl : M.Controlled H η order none) (active : 0 < S.shape.length)
    (rec : ∀ j, Fin.cast (congrArg₂ Nat.add dim C.sameFree) (L.records j) = M.records j)
    (exo : ∀ j, Fin.cast (congrArg₂ Nat.add dim C.sameFree) (L.exogenous j) = M.exogenous j)
    (global : (C.extend S.suffix).Hits)
    (a b : ℕ)
    (before : ∀ᶠ i in atTop, 0 < (C.extend S.suffix).hitScale (w.current J ∘ J.anchors.point) i ∧
      ((C.extend S.suffix).hitScale (w.current J ∘ J.anchors.point) i)^a ≤
        w.current J ((C.extend S.suffix).atStart (E.anchors.point i)))
    (after : ∀ᶠ i in atTop, 0 < (C.extend S.suffix).hitScale (w.current J ∘ J.anchors.point) i ∧
      ((C.extend S.suffix).hitScale (w.current J ∘ J.anchors.point) i)^b ≤ S.hitScale η i)
    {accuracy : Option ℕ}
    (bounds : L.Bounds ((C.extend S.suffix).hitScale (w.current J ∘ J.anchors.point)) order powers accuracy) :
    L.Controlled ((C.compositeSchema D H dim).withBoundaryPowers powers)
      (w.current J ∘ J.anchors.point) order accuracy := by
  let Q := C.extend S.suffix
  let ρ := w.current J ∘ J.anchors.point
  let profile := C.compositeSchema D H dim
  obtain ⟨hit,prefixes,records,extras,localBounds⟩ := localControl
  have agree : profile.agrees Q := C.agrees_append_schema S.suffix calculus D H dim first prefixes.1
  have finalGen := (prefixes.2.2.2.1 S.changes.length le_rfl).2
  rw [S.stage_last] at finalGen
  have generators : Q.GeneratorsAt E ρ profile :=
    C.generators_append_schema S.suffix D H dim calculus reg kept firstGen finalGen a b before after
  have length : profile.shape.length = C.shape.length + H.shape.length := by
    rw [← agree.1,C.composite_shape_length S,prefixes.1.1]
  have positive : 0 < H.shape.length := by rw [← prefixes.1.1]; exact active
  have late : ¬ profile.shape.length ≤ C.shape.length := by rw [length]; omega
  have recEq (i : Fin r) : L.records i = Fin.cast (congrArg₂ Nat.add dim C.sameFree).symm (M.records i) := by
    rw [← rec i,Fin.cast_cast,Fin.cast_eq_self]
  have exoEq (i : Fin e) : L.exogenous i = Fin.cast (congrArg₂ Nat.add dim C.sameFree).symm (M.exogenous i) := by
    rw [← exo i,Fin.cast_cast,Fin.cast_eq_self]
  have last : List.ofFn L.records = profile.recordOrder profile.shape.length ∧
      List.ofFn L.exogenous = profile.exogenousOrder profile.shape.length := by
    constructor
    · change List.ofFn L.records = C.compositeRecordOrder H dim profile.shape.length
      rw [Segment.compositeRecordOrder,if_neg late,length,Nat.add_sub_cancel_left,← records,List.map_ofFn]
      exact congrArg List.ofFn (funext recEq)
    · change List.ofFn L.exogenous = C.compositeExogenousOrder H dim profile.shape.length
      rw [Segment.compositeExogenousOrder,if_neg late,length,Nat.add_sub_cancel_left,← extras,List.map_ofFn]
      exact congrArg List.ofFn (funext exoEq)
  have initial : profile.recordOrder 0=[] ∧ profile.exogenousOrder 0=List.ofFn Q.retention.extra := by
    change C.compositeRecordOrder H dim 0=[] ∧ C.compositeExogenousOrder H dim 0=List.ofFn C.retention.extra
    simp [Segment.compositeRecordOrder,Segment.compositeExogenousOrder]
  have noRest : Q.noRestriction := by
    intro j mem
    rw [C.extend_changes,List.mem_append] at mem
    rcases mem with prev | later
    · exact C.noRestriction_of_ordinaryCount dim j prev
    · obtain ⟨c,hc,eq⟩ := List.mem_map.mp later
      have H {m k m' k' : ℕ} (hm : m=m') (hk : k=k') (c : Change m k)
          (eq : Change.cast hm hk c = .restrict j) : c = .restrict j := by
        subst m' k'
        exact eq
      exact prefixes.2.1 j ((H C.sameFlag.symm C.sameFree.symm c eq) ▸ hc)
  have lim : Tendsto (Q.hitScale ρ) atTop (𝓝 0) :=
    reg.vanishes.2.comp (Endpoint.indexAt_strictMono Q.earlier).tendsto_atTop
  have unit : ∀ᶠ i in atTop, 0 < Q.hitScale ρ i ∧ Q.hitScale ρ i ≤ 1 :=
    ((Endpoint.indexAt_strictMono Q.earlier).tendsto_atTop.eventually reg.vanishes.1).and
      (lim.eventually (ge_mem_nhds one_pos))
  have positive' : 0 < Q.shape.length := by rw [C.composite_shape_length S]; omega
  exact L.controlled_of_fixed_boundary_data profile powers global calculus.2.2.2 lim unit noRest positive'
    agree generators initial last (C.composite_boundary_orders S dim ordinary free pass ins structural keepOrd keep hit prefixes) bounds

#print axioms controlled_composite

end Layout
end Hilbert16.CleanRoom
