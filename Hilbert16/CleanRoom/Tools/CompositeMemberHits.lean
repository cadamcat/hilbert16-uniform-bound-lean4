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
import Hilbert16.CleanRoom.Tools.ChainCutHits
import Hilbert16.CleanRoom.Tools.ChainInputAlong
import Hilbert16.CleanRoom.Tools.ChainNames
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StageStart
/-! # The member read through a lift and a smaller block hits after its final cut

A member of the composed family replays the continuation on a realization and
then follows a member of the smaller family. Along every regime of the final
chart of the smaller member, it reads the original chart as the prefix reads the
lift's reading of the smaller member. A selected product cut of that final chart,
on a shift of the clock, makes this an identity on the whole cut. Then the member
followed by the cut hits the original chart, because the prefix, the lift and the
cut smaller member hit their old charts and the names are read through them.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:35–48,233–269,383–400,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The member made of the replayed continuation and a member of the smaller
family, followed by a selected product cut of the final chart on a shift of the
clock, hits the original chart. The cut contains a fixed ball about the selected
anchors. -/
theorem Segment.composite_member_cut_hits {X W' U' D X' J I' J₁ K E : Endpoint source}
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
  obtain ⟨t,ht,U,W,cut,keeps,input,index,near,shift⟩ :=
    Segment.chain_cut_near G C' (fun y => C.input (VV.input y)) (C.index ∘ VV.index) map clock
  let S₂ := C'.extend (E.readingSegment ht cut keeps)
  have hitsS₂ : S₂.Hits :=
    hitsC'.extend (E.readingSegment_hits ht cut keeps) (E.readingSegment_plain ht cut keeps)
  obtain ⟨nodes,frees,names⟩ := Segment.chain_names C hitsC VV hitsV S₂ hitsS₂ (G.extend S₂.suffix) retG
    nodeC freeC slotC ins₁ ins₂ ins₃ slots₁ slots₂ slots₃ hm₁ hm₂ hm₃ hm₄ hk₁ hk₂ hk₃ hk₄
  refine ⟨t,ht,U,W,cut,keeps,?_,near,shift⟩
  refine Segment.Hits.of_composed₃ C hitsC VV hitsV S₂ hitsS₂ (G.extend S₂.suffix) ?_ index nodes frees names
  intro x hx
  rw [Segment.extend_input,Function.comp_apply]
  exact input x hx

#print axioms Segment.composite_member_cut_hits

end Hilbert16.CleanRoom
