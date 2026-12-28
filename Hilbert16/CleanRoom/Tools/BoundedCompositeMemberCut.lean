import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedPairs
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.CompositeMemberHits
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetainedInputComposition
import Hilbert16.CleanRoom.Tools.StageStart
import Hilbert16.CleanRoom.Tools.StagedPairedReplay
import Hilbert16.CleanRoom.Tools.TraceMaps
/-! # The final cut of a member of the bounded composite

A member of the bounded composite replays the continuation of the composite
block on its realization and then follows a member of the smaller family. The
replay reads the realization through the trace of the continuation; the end of
the replay is admitted and closed in front, so it matches along its admitted
regimes and admission passes through it; the start of the smaller member reads
its chart through the smaller block and the end of the replay. Followed by a
selected product cut of its final chart on a shift of the clock, the member
hits the original chart, and the cut contains a fixed ball about the selected
anchors. Source: `05-elimination.tex:383–401,598–605,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A closed comparison matches along its admitted regimes. -/
theorem Retention.Closed.matchesAlongFree {D J : Endpoint source} {q : Retention D J} {t : ℕ → ℕ}
    {strict : Bool} (h : q.Closed t strict) : q.MatchesAlongFree := by
  cases h with
  | unchanged _ => exact Retention.identity_matchesAlongFree' _
  | stage here _ => exact here.2.2.1

/-- A retention whose positions are those of a composite projects as the composite. -/
theorem Retention.project_of_parts {D I K : Endpoint source} (g : Retention D K) (h : Retention D I)
    (out : Retention I K) (ord : ∀ i, g.ordinary i = out.ordinary (h.ordinary i))
    (fr : ∀ i, g.free i = out.free (h.free i)) (z : Space (K.n + K.k)) :
    g.project z = (h.compose out).project z := by
  rw [Retention.compose_project]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Retention.project, Function.comp_apply, Fin.append_left, ord]
  · simp only [Retention.project, Function.comp_apply, Fin.append_right, fr]

set_option maxHeartbeats 4000000 in
/-- The member of the bounded composite made of the replayed continuation and
a member of the smaller family, followed by a selected product cut of its final
chart on a shift of the clock, hits the original chart; the cut contains a
fixed ball about the selected anchors. -/
theorem Segment.bounded_composite_member_cut (solved : SolvedRoomCofinal source)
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
    {p : Retention J J₁} {out : Retention I' K} {s : ℕ → ℕ} (G : Segment X J₁ K)
    (retG : G.retention = R₂.retention.compose p)
    {Cond : Bool → Prop} {js : List Instruction}
    (trace : p.StagedTrace Cond out (I'.instructions.drop J.path.length) js)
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
      (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in atTop, ∀ x ∈ E.field.core.realDomain,
        dist x (E.anchors.point (t a)) < ε → x ∈ productSet U W) ∧
      ∃ N : ℕ, ∀ a, t a = a + N := by
  have mapsA : out.AlongFree fun z =>
      p.project (J₁.inputAt K G.earlier z) = J.inputAt I' R₂.earlier (out.project z) :=
    trace.toTrace.maps R₂.earlier G.earlier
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
  exact Segment.composite_member_cut_hits C hitsC plainC VV hitsV R₁.earlier maps₁
    (R₁.extend VV.suffix).earlier R₂.earlier maps₂ G retG' mapsA matchOut through matchG C' hitsC' proj
    nodeC freeC slotC ins₁ ins₂ same slots₁ slots₂ slots₃ R₁.sameFlag (R₁.extend VV.suffix).sameFlag
    R₂.sameFlag G.sameFlag R₁.sameFree (R₁.extend VV.suffix).sameFree R₂.sameFree G.sameFree clock

#print axioms Retention.Closed.matchesAlongFree
#print axioms Retention.project_of_parts
#print axioms Segment.bounded_composite_member_cut

end Hilbert16.CleanRoom
