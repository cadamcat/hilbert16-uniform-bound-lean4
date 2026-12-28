import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.BoundedCompositeChainCut
import Hilbert16.CleanRoom.Tools.BoundedCompositeMemberCut
import Hilbert16.CleanRoom.Tools.ChainCutHits
import Hilbert16.CleanRoom.Tools.ChainCutTest
import Hilbert16.CleanRoom.Tools.ChainInputAlong
import Hilbert16.CleanRoom.Tools.ChainNames
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompositeRecordSplit
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StageStart
/-! # The final cut of a composite member on which the records read along the
smaller member

The final cut of a member of the bounded composite is chosen so that, besides
the reading through the chain of the plain prefix, the lift and the cut smaller
member, the start of the smaller member reads the composite start through the
replay on the whole cut. The records of the member then split along the
smaller member on the whole cut.
Source: `05-elimination.tex:35–48,84–98,383–401,618–649,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The member followed by the selected cut of its final chart hits the original
chart, reads it through the chain of the prefix, the lift and the cut smaller
member on the whole cut, and has the clock of that chain. -/
theorem Segment.composite_member_cut_reads {X W' U' D X' J I' J₁ K E : Endpoint source}
    (C : Segment X X W') (hitsC : C.Hits) (plainC : C.retention = Retention.identity X)
    (VV : Segment W' U' D) (hitsV : VV.Hits)
    {q₁ : Retention X X'} (later₁ : X'.Earlier U')
    (mapsC : VV.retention.AlongFree fun z =>
      q₁.project (X'.inputAt U' later₁ z) = X.inputAt W' C.earlier (VV.retention.project z))
    {BD : Retention D I'} {q₂ : Retention X' J} (laterD : X'.Earlier D) (later₂ : J.Earlier I')
    (mapsB : BD.AlongFree fun z => q₂.project (J.inputAt I' later₂ z) = X'.inputAt D laterD (BD.project z))
    {p : Retention J J₁} {out : Retention I' K} (G : Segment X J₁ K)
    (retG : G.retention = ((C.retention.compose q₁).compose q₂).compose p)
    (mapsA : out.AlongFree fun z =>
      p.project (J₁.inputAt K G.earlier z) = J.inputAt I' later₂ (out.project z))
    (matchOut : out.MatchesAlongFree) (through : BD.AdmitsThrough out)
    (matchG : (BD.compose out).MatchesAlongFree)
    (C' : Segment D K E) (hitsC' : C'.Hits)
    (proj : ∀ z : Space (K.n + K.k), C'.retention.project z = (BD.compose out).project z)
    (nodeC : ∀ z, C'.retention.node z = out.node (BD.node z))
    (freeC : ∀ z, C'.retention.free z = out.free (BD.free z))
    (slotC : ∀ z, C'.retention.slot z = out.slot (BD.slot z))
    (ins₁ : VV.retention.sameInsertion q₁) (ins₂ : BD.sameInsertion q₂) (ins₃ : out.sameInsertion p)
    (slots₁ : VV.retention.SlotsAlong q₁) (slots₂ : BD.SlotsAlong q₂)
    (slots₃ : ∀ x : Fin (J.d+1), ∃ y : Fin (I'.d+1), y.val = x.val ∧ (out.slot y).val = (p.slot x).val)
    (hm₁ : X'.m = U'.m) (hm₂ : X'.m = D.m) (hm₃ : J.m = I'.m) (hm₄ : J₁.m = K.m)
    (hk₁ : X'.k = U'.k) (hk₂ : X'.k = D.k) (hk₃ : J.k = I'.k) (hk₄ : J₁.k = K.k)
    (clock : ∀ᶠ a in atTop, (G.extend C'.suffix).index a = ((C.index ∘ VV.index) ∘ C'.index) a) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (U : Set (Space E.n)) (W : Set (Space E.k))
      (cut : Stage.cuttable E.slots U W) (keeps : ∀ a, E.anchors.point (t a) ∈ productSet U W),
      (G.extend (C'.extend (E.readingSegment ht cut keeps)).suffix).Hits ∧
      (∀ x ∈ (E.selectedCut ht cut keeps).endpoint.field.core.realDomain,
        Retention.CompositeReads q₂ BD p out later₂ laterD G.earlier
          ((C'.extend (E.readingSegment ht cut keeps)).atStart x)) ∧
      (∀ x ∈ (E.selectedCut ht cut keeps).endpoint.field.core.realDomain,
        (G.extend (C'.extend (E.readingSegment ht cut keeps)).suffix).input x =
          C.input (VV.input ((C'.extend (E.readingSegment ht cut keeps)).input x))) ∧
      (G.extend (C'.extend (E.readingSegment ht cut keeps)).suffix).index =
        (C.index ∘ VV.index) ∘ (C'.extend (E.readingSegment ht cut keeps)).index ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in atTop, ∀ x ∈ E.field.core.realDomain,
        dist x (E.anchors.point (t a)) < ε → x ∈ productSet U W) ∧
      ∃ N : ℕ, ∀ a, t a = a + N := by
  have along := Segment.chain_input_along C plainC VV hitsV later₁ mapsC laterD later₂ mapsB G.earlier mapsA
    matchOut through matchG C' hitsC' proj
  have map : ∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop,
      G.input (C'.atStart (W.point a)) = (fun y => C.input (VV.input y)) (C'.input (W.point a)) := by
    intro W
    filter_upwards [along W] with a ha
    refine Eq.trans ?_ ha
    change G.retention.project (J₁.inputAt K G.earlier (C'.atStart (W.point a))) = _
    rw [retG]
    simp only [Retention.compose_project, Function.comp_apply, plainC, Retention.identity_project]
  let test : Space (E.n + E.k) → Prop := fun x =>
    G.input (C'.atStart x) = (fun y => C.input (VV.input y)) (C'.input x) ∧
      Retention.CompositeReads q₂ BD p out later₂ laterD G.earlier (C'.atStart x)
  have along' : ∀ W : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop, test (W.point a) := by
    intro W
    filter_upwards [map W, Retention.composite_points_along later₂ laterD G.earlier mapsB mapsA matchOut
      through C' hitsC' proj W] with a h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨t,ht,U,W,cut,keeps,tests,input,index,near,shift⟩ :=
    Segment.chain_cut_near_test G C' (fun y => C.input (VV.input y)) (C.index ∘ VV.index) test along'
      (fun x h => h.1) clock
  let S₂ := C'.extend (E.readingSegment ht cut keeps)
  have hitsS₂ : S₂.Hits :=
    hitsC'.extend (E.readingSegment_hits ht cut keeps) (E.readingSegment_plain ht cut keeps)
  obtain ⟨nodes,frees,names⟩ := Segment.chain_names C hitsC VV hitsV S₂ hitsS₂ (G.extend S₂.suffix) retG
    nodeC freeC slotC ins₁ ins₂ ins₃ slots₁ slots₂ slots₃ hm₁ hm₂ hm₃ hm₄ hk₁ hk₂ hk₃ hk₄
  have chain : ∀ x ∈ (E.selectedCut ht cut keeps).endpoint.field.core.realDomain,
      (G.extend S₂.suffix).input x = C.input (VV.input (S₂.input x)) := by
    intro x hx
    rw [Segment.extend_input,Function.comp_apply]
    exact input x hx
  have reads : ∀ x ∈ (E.selectedCut ht cut keeps).endpoint.field.core.realDomain,
      Retention.CompositeReads q₂ BD p out later₂ laterD G.earlier (S₂.atStart x) := by
    intro x hx
    rw [Segment.extend_atStart, Function.comp_apply]
    exact (tests x hx).2
  refine ⟨t,ht,U,W,cut,keeps,?_,reads,chain,index,near,shift⟩
  exact Segment.Hits.of_composed₃ C hitsC VV hitsV S₂ hitsS₂ (G.extend S₂.suffix) chain index nodes frees names

set_option maxHeartbeats 4000000 in
/-- The member of the bounded composite made of a replay of the continuation,
given by its admitted maps, and a member of the smaller family, followed by a
selected product cut of its final chart: it hits the original chart, reads it
through the chain of the plain prefix, the lift and the cut smaller member on
the whole cut, and has the clock of that chain. -/
theorem Segment.bounded_composite_member_reads (solved : SolvedRoomCofinal source)
    {X W' U D X' J I' V' J₁ K E : Endpoint source}
    (C : Segment X X W') (hitsC : C.Hits) (plainC : C.retention = Retention.identity X)
    (VV : Segment W' U D) (hitsV : VV.Hits)
    {q₁ : Retention X X'} (R₁ : Segment X X' U)
    (maps₁ : VV.retention.AlongFree fun z =>
      q₁.project (X'.inputAt U R₁.earlier z) = X.inputAt W' C.earlier (VV.retention.project z))
    {q₂ : Retention X' J} (R₂ : Segment X J I') (B : Segment D I' V') (closedB : B.retention.Closed B.clock)
    (maps₂ : B.retention.AlongFree fun z => q₂.project (J.inputAt I' R₂.earlier z) =
      X'.inputAt D (R₁.extend VV.suffix).earlier (B.retention.project z))
    (ret₁ : R₁.retention = C.retention.compose q₁)
    (ret₂ : R₂.retention = (R₁.extend VV.suffix).retention.compose q₂)
    (ins₁ : VV.retention.sameInsertion q₁) (ins₂ : B.retention.sameInsertion q₂)
    (slots₁ : VV.retention.SlotsAlong q₁) (slots₂ : B.retention.SlotsAlong q₂)
    {flag : Retention.StoreFlag} {p : Retention J J₁} {out : Retention I' K} {s : ℕ → ℕ} (G : Segment X J₁ K)
    (retG : G.retention = R₂.retention.compose p)
    (mapsA : out.AlongFree fun z =>
      p.project (J₁.inputAt K G.earlier z) = J.inputAt I' R₂.earlier (out.project z))
    (admOut : out.Admitted s) (closedOut : out.ClosedThroughFront s false) (same : out.sameInsertion p)
    (slots₃ : ∀ x : Fin (J.d+1), ∃ y : Fin (I'.d+1), y.val = x.val ∧ (out.slot y).val = (p.slot x).val)
    (C' : Segment D K E) (hitsC' : C'.Hits)
    (nodeC : ∀ z, C'.retention.node z = out.node (B.retention.node z))
    (freeC : ∀ z, C'.retention.free z = out.free (B.retention.free z))
    (ordC : ∀ z, C'.retention.ordinary z = out.ordinary (B.retention.ordinary z))
    (slotC : ∀ z, C'.retention.slot z = out.slot (B.retention.slot z))
    (clock : ∀ᶠ a in atTop, (G.extend C'.suffix).index a = ((C.index ∘ VV.index) ∘ C'.index) a) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t) (U : Set (Space E.n)) (W : Set (Space E.k))
      (cut : Stage.cuttable E.slots U W) (keeps : ∀ a, E.anchors.point (t a) ∈ productSet U W),
      (G.extend (C'.extend (E.readingSegment ht cut keeps)).suffix).Hits ∧
      (∀ x ∈ (E.selectedCut ht cut keeps).endpoint.field.core.realDomain,
        Retention.CompositeReads q₂ B.retention p out R₂.earlier (R₁.extend VV.suffix).earlier G.earlier
          ((C'.extend (E.readingSegment ht cut keeps)).atStart x)) ∧
      (∀ x ∈ (E.selectedCut ht cut keeps).endpoint.field.core.realDomain,
        (G.extend (C'.extend (E.readingSegment ht cut keeps)).suffix).input x =
          C.input (VV.input ((C'.extend (E.readingSegment ht cut keeps)).input x))) ∧
      (G.extend (C'.extend (E.readingSegment ht cut keeps)).suffix).index =
        (C.index ∘ VV.index) ∘ (C'.extend (E.readingSegment ht cut keeps)).index ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in atTop, ∀ x ∈ E.field.core.realDomain,
        dist x (E.anchors.point (t a)) < ε → x ∈ productSet U W) ∧
      ∃ N : ℕ, ∀ a, t a = a + N := by
  have matchOut : out.MatchesAlongFree := admOut.room
  have through : B.retention.AdmitsThrough out :=
    (Retention.Closed.admitsAll solved I'.path.length le_rfl closedOut.closedThrough.closed).admitsThrough
      B.retention
  have matchG : (B.retention.compose out).MatchesAlongFree :=
    Retention.MatchesAlongFree.compose_admits closedB.matchesAlongFree matchOut through
  have proj : ∀ z : Space (K.n + K.k), C'.retention.project z = (B.retention.compose out).project z :=
    C'.retention.project_of_parts B.retention out ordC freeC
  have retG' : G.retention = ((C.retention.compose q₁).compose q₂).compose p := by
    rw [retG, ret₂]
    change ((R₁.retention).compose q₂).compose p = _
    rw [ret₁]
  exact Segment.composite_member_cut_reads C hitsC plainC VV hitsV R₁.earlier maps₁
    (R₁.extend VV.suffix).earlier R₂.earlier maps₂ G retG' mapsA matchOut through matchG C' hitsC' proj
    nodeC freeC slotC ins₁ ins₂ same slots₁ slots₂ slots₃ R₁.sameFlag (R₁.extend VV.suffix).sameFlag
    R₂.sameFlag G.sameFlag R₁.sameFree (R₁.extend VV.suffix).sameFree R₂.sameFree G.sameFree clock

#print axioms Segment.composite_member_cut_reads
#print axioms Segment.bounded_composite_member_reads

end Hilbert16.CleanRoom
