import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ComposedSlots
import Hilbert16.CleanRoom.Tools.MatchedThicknessFloorCore
import Hilbert16.CleanRoom.Tools.PromotionFinalRoom
import Hilbert16.CleanRoom.Tools.RepeatedStartAncestor
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionRegimeMaps
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The composed calculation on one product of the final chart

The prefix replayed on the matching earlier chart of the start of a response
reads, along every admitted regime, the inputs which the prefix reads after the
start of the response. On one product of the final chart, which contains all
late anchors, this holds at every point. After the selection of that product
the composed calculation has the composed input map and the composed clock.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:35–58,254–269,383–400,803–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Along every regime of the final chart of the response, the replayed start
reads the inputs which the start of the prefix reads after the response.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:254–269`. -/
theorem replay_identity_along {X I E J I' E' : Endpoint source} (C : Segment X I E) (S : Segment E I' E')
    (pass : S.retention.Passive) {skip : ℕ} (receipt : S.retention.StageReceipts skip)
    (selected : ∀ i < skip, I'.instructions[i]? = some .select)
    (primitive : S.retention.FrontStart)
    (before : J.Earlier I') (q : Retention I J) (insertion : S.retention.sameInsertion q)
    (length : J.path.length = I.path.length + skip) (full : I'.path.length = E.path.length + skip) :
    ∀ W : PacketRegimeWitness E'.field.core, ∀ᶠ a in atTop,
      S.retention.FreeAdmitted (I'.inputAt E' S.earlier (W.point a)) →
        q.project (J.inputAt I' before (I'.inputAt E' S.earlier (W.point a))) =
          I.inputAt E C.earlier (S.retention.project (I'.inputAt E' S.earlier (W.point a))) := by
  obtain ⟨Q,g,frontQ,lenQ,matchQ,ins,_⟩ := primitive
  have base := Retention.initial_matches_after_front_of matchQ.1 ins frontQ.1 (by omega) selected
  have counts := receipt.count_after_front selected
  have oldEq : I = E.atStep I.path.length := C.earlier.atStep_length.symm
  have newEq : J = I'.atStep (I.path.length + skip) := by
    rw [← length]
    exact before.atStep_length.symm
  have along := receipt.maps_along_endpoints full pass counts base C.earlier.path_length_le oldEq newEq
    C.earlier before q insertion
  intro W
  filter_upwards [along.on_earlier S.earlier W] with a h adm
  exact (h adm).self_of_nhds

set_option backward.isDefEq.respectTransparency false in
/-- On one selected product of the final chart, the composed calculation has
the composed input map and the composed clock.
Source: `05-elimination.tex:35–58,254–269,383–400,803–816`. -/
theorem replayed_cut {X I E J I' E' : Endpoint source}
    (C : Segment X I E) (S : Segment E I' E') (hitsS : S.Hits)
    (pass : S.retention.Passive) {skip : ℕ} (receipt : S.retention.StageReceipts skip)
    (selected : ∀ i < skip, I'.instructions[i]? = some .select)
    (primitive : S.retention.FrontStart)
    (before : J.Earlier I') (q : Retention I J) (t : ℕ → ℕ) (insertion : S.retention.sameInsertion q)
    (length : J.path.length = I.path.length + skip) (full : I'.path.length = E.path.length + skip)
    (clock : ∀ᶠ a in atTop, t (J.indexAt I' before a) = I.indexAt E C.earlier (S.clock a))
    (V : Segment X J I') (ret : V.retention = C.retention.compose q) (vclock : V.clock = C.clock ∘ t) :
    ∃ (N : ℕ) (O : Set (Space E'.n)) (Wf : Set (Space E'.k)) (cut : Stage.cuttable E'.slots O Wf)
      (keep : ∀ a, E'.anchors.point (a+N) ∈ productSet O Wf),
      (∀ x ∈ (E'.selectedCut (fun _ _ h => Nat.add_lt_add_right h N) cut keep).endpoint.field.core.realDomain,
        ((V.extend S.suffix).extend (E'.readingSegment (fun _ _ h => Nat.add_lt_add_right h N) cut keep)).input x =
          C.input ((S.extend (E'.readingSegment (fun _ _ h => Nat.add_lt_add_right h N) cut keep)).input x)) ∧
      ((V.extend S.suffix).extend (E'.readingSegment (fun _ _ h => Nat.add_lt_add_right h N) cut keep)).index =
        C.index ∘ (S.extend (E'.readingSegment (fun _ _ h => Nat.add_lt_add_right h N) cut keep)).index := by
  have along := replay_identity_along C S pass receipt selected primitive before q insertion length full
  let test (x : Space (E'.n+E'.k)) : Prop :=
    S.retention.FreeAdmitted (I'.inputAt E' S.earlier x) →
      q.project (J.inputAt I' before (I'.inputAt E' S.earlier x)) =
        I.inputAt E C.earlier (S.retention.project (I'.inputAt E' S.earlier x))
  obtain ⟨N₀,O,Wf,cut,keep₀,inside,_⟩ := E'.cofinal_product_room_fixed test along
  obtain ⟨N₁,late⟩ := eventually_atTop.mp clock
  let N := N₀ + N₁
  have keep : ∀ a, E'.anchors.point (a+N) ∈ productSet O Wf := by
    intro a
    have read := keep₀ (a+N₁)
    rwa [show a+N₁+N₀ = a+N by omega] at read
  refine ⟨N,O,Wf,cut,keep,?_,?_⟩
  · intro x hx
    have room : x ∈ productSet O Wf := hx
    have real : x ∈ E'.field.core.realDomain := (cut.choose 0).2.2.2 room
    have admitted : S.retention.FreeAdmitted (I'.inputAt E' S.earlier x) := by
      have image := hitsS.inside real
      exact ((E.field.core.real_domain_product _).mp image).2
    have eq := inside x room admitted
    simp only [Segment.extend_input,Function.comp_apply,
      (E'.readingSegment_maps (fun _ _ h => Nat.add_lt_add_right h N) cut keep).1,id]
    change V.retention.project (J.inputAt I' V.earlier (I'.inputAt E' S.earlier x)) =
      C.retention.project (I.inputAt E C.earlier (S.retention.project (I'.inputAt E' S.earlier x)))
    rw [ret,Retention.compose_project,Function.comp_apply,eq]
  · funext a
    simp only [Segment.extend_index,Function.comp_apply,
      (E'.readingSegment_maps (fun _ _ h => Nat.add_lt_add_right h N) cut keep).2]
    change V.clock (J.indexAt I' V.earlier (I'.indexAt E' S.earlier (a+N))) =
      C.clock (I.indexAt E C.earlier (S.clock (I'.indexAt E' S.earlier (a+N))))
    rw [vclock,Function.comp_apply]
    congr 1
    apply late
    have grow := (Endpoint.indexAt_strictMono S.earlier).id_le (a+N)
    exact le_trans (Nat.le_add_left N₁ N₀) (le_trans (Nat.le_add_left _ a) grow)

#print axioms replay_identity_along
#print axioms replayed_cut

end Hilbert16.CleanRoom
