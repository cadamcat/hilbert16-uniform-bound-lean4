import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedInputsKept
import Hilbert16.CleanRoom.Tools.AlignedRealizationReplay
import Hilbert16.CleanRoom.Tools.BlockSelections
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.PaddedChain
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.StageAddedInputs
import Hilbert16.CleanRoom.Tools.ZeroAfterAnchors
/-! # Exact readings through a replay on a closed start

A segment whose start reads its end exactly at the selected hits keeps this
when it is replayed on the closed start of a later block: the retained inputs
of the replayed start are read through the commuting maps of the pairing at
the hits of the block, and the inputs which the block adds pass to the end of
its start. Exact readings compose along two later charts. A correction which
leaves a set of places keeps the inputs there. After the front, a closed
pairing pairs every correction of the new path with one of the old path, so a
partner chart lies after a correction in front of the new path once the old
suffix holds fewer corrections than the new chart after its front.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,383–401,793–816`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Endpoint

/-- Still from a later instruction index on. -/
theorem StillAfter.mono {E : Endpoint source} {L L' : ℕ} {S : InputPlace → Prop}
    (h : E.StillAfter L S) (le : L ≤ L') : E.StillAfter L' S :=
  fun c hc => h c (le.trans hc)

/-- A correction from the index on keeps the inputs of the anchors on a set of
places which the anchors do not leave. -/
theorem StillAfter.keepsInputsAt {E : Endpoint source} {L e : ℕ} {fresh : Set ℕ} {S : InputPlace → Prop}
    (h : E.StillAfter L S) (ord : ∀ l < e, S (.ordinary l)) (fr : ∀ j ∈ fresh, S (.free j))
    {c : ℕ} (hc : L ≤ c) (adj : E.instructions[c]? = some .adjust) (a : ℕ) :
    (E.atStep c).KeepsInputsAt (E.atStep (c+1)) e fresh a := by
  refine ⟨fun l l' hl small => ?_, fun j j' hj mem => ?_⟩
  · have r := h c hc adj a (.ordinary l.val) (ord l.val small)
    have h1 : l.val < (E.atStep (c+1)).n := hl ▸ l'.isLt
    simp only [InputPlace.read, dif_pos h1, dif_pos l.isLt] at r
    have e1 : (⟨l.val, h1⟩ : Fin (E.atStep (c+1)).n) = l' := Fin.ext hl.symm
    rw [e1] at r
    exact r
  · have r := h c hc adj a (.free j.val) (fr j.val mem)
    have h1 : j.val < (E.atStep (c+1)).k := hj ▸ j'.isLt
    simp only [InputPlace.read, dif_pos h1, dif_pos j.isLt] at r
    have e1 : (⟨j.val, h1⟩ : Fin (E.atStep (c+1)).k) = j' := Fin.ext hj.symm
    rw [e1] at r
    exact r

/-- Exact readings compose along two later charts. -/
theorem aligned_trans {J E F : Endpoint source} (g₁ : J.Earlier E) (g₂ : E.Earlier F)
    (al₁ : ∀ᶠ a in atTop, J.inputAt E g₁ (E.anchors.point a) = J.anchors.point (J.indexAt E g₁ a))
    (al₂ : ∀ᶠ a in atTop, E.inputAt F g₂ (F.anchors.point a) = E.anchors.point (E.indexAt F g₂ a)) :
    ∀ᶠ a in atTop, J.inputAt F (g₁.trans g₂) (F.anchors.point a) =
      J.anchors.point (J.indexAt F (g₁.trans g₂) a) := by
  have late : Tendsto (E.indexAt F g₂) atTop atTop := (indexAt_strictMono g₂).tendsto_atTop
  filter_upwards [al₂, late.eventually al₁] with a h2 h1
  rw [inputAt_trans g₁ g₂, indexAt_trans g₁ g₂, Function.comp_apply, Function.comp_apply, h2, h1]

end Endpoint

/-- A segment reads its start exactly when its start reads a middle chart
exactly and the middle chart reads the end exactly. -/
theorem Segment.referenceAligned_of_trans {X J E F : Endpoint source} (R : Segment X J F)
    (g₁ : J.Earlier E) (g₂ : E.Earlier F)
    (al₁ : ∀ᶠ a in atTop, J.inputAt E g₁ (E.anchors.point a) = J.anchors.point (J.indexAt E g₁ a))
    (al₂ : ∀ᶠ a in atTop, E.inputAt F g₂ (F.anchors.point a) = E.anchors.point (E.indexAt F g₂ a)) :
    R.ReferenceAligned :=
  Endpoint.aligned_trans g₁ g₂ al₁ al₂

/-- A segment which reads its start exactly, replayed on the closed start of a
later block, reads its replayed start exactly at the end of the block's start,
when the replayed start passes the inputs which the block adds. -/
theorem Retention.aligned_on_block {X I E J K : Endpoint source} (W : Segment X I E)
    (aligned : W.ReferenceAligned) {p : Retention E K} {s : ℕ → ℕ} (starts : p.Starts s)
    (hs : Tendsto s atTop atTop) {q : Retention I J} {t : ℕ → ℕ} (qs : q.Starts t) (passive : q.Passive)
    (later : J.Earlier K)
    (clock : ∀ᶠ a in atTop, t (J.indexAt K later a) = I.indexAt E W.earlier (s a))
    (maps : p.AlongFree fun z => q.project (J.inputAt K later z) = I.inputAt E W.earlier (p.project z))
    (pass : J.PassesAdded K later (J.n - I.n) q.freshFree) (size : J.n - I.n ≤ K.n) :
    ∀ᶠ a in atTop, J.inputAt K later (K.anchors.point a) = J.anchors.point (J.indexAt K later a) := by
  have al : ∀ᶠ a in atTop, I.inputAt E W.earlier (E.anchors.point a) =
      I.anchors.point (I.indexAt E W.earlier a) := aligned
  have lateJ : Tendsto (J.indexAt K later) atTop atTop :=
    (Endpoint.indexAt_strictMono later).tendsto_atTop
  filter_upwards [maps K.anchors, starts.project_anchors, clock, hs.eventually al,
    lateJ.eventually qs.project_anchors] with a near hp hc hal hq
  have admitted : p.FreeAdmitted (K.anchors.point a) := by
    unfold Retention.FreeAdmitted
    rw [hp]
    exact ((E.field.core.real_domain_product _).mp (E.anchors.admissible _)).2
  have proj : q.project (J.inputAt K later (K.anchors.point a)) =
      q.project (J.anchors.point (J.indexAt K later a)) := by
    rw [(near admitted).self_of_nhds, hp, hal, hq, hc]
  have add := Endpoint.PassesAdded.added q pass passive size
  exact q.point_eq_of_project_added passive proj
    (fun l hl => add.1 a l ((passive.ordinary_not_range l).mpr hl)) (fun j hj => add.2 a j hj)

namespace Retention

/-- After its front run a closed pairing has no more corrections on the new
path than on the old one: paired operations are corrections together, and the
quiet ones are selections, cuts and stores. -/
theorem ClosedPairs.adjusts_le {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {front last strict : Bool} {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))}
    (h : ClosedPairs p s front last xs ys strict) (late : front = false) :
    ys.countP (fun y => y.instruction.isAdjust) ≤ xs.countP (fun x => x.instruction.isAdjust) :=
  match h with
  | .nil => le_refl _
  | .pair (x := x) (y := y) _ _ _ _ _ _ step _ rest => by
    have ih := ClosedPairs.adjusts_le rest rfl
    have kinds : x.instruction.isAdjust = y.instruction.isAdjust := by
      apply Bool.eq_iff_iff.mpr
      rw [Instruction.isAdjust_iff, Instruction.isAdjust_iff]
      exact (Retention.step_kinds step.2.2.1).1
    rw [List.countP_cons, List.countP_cons, kinds]
    omega
  | .quiet (y := y) extra _ rest => by
    have ih := ClosedPairs.adjusts_le rest late
    have notAdj : y.instruction.isAdjust = false := by
      cases hy : y.instruction.isAdjust
      · rfl
      · have q := extra.1
        rw [(Instruction.isAdjust_iff _).mp hy] at q
        exact q.elim
    rw [List.countP_cons, notAdj]
    simpa using ih
  | .frontAdjust _ _ => absurd late (by decide)
  termination_by structural h

/-- A closed pairing has at least as many corrections on the new path as on the
old one: every old operation is paired with one of the same kind. -/
theorem ClosedPairs.adjusts_ge {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {front last strict : Bool} {xs : List (Position source (X.n+X.k))} {ys : List (Position source (D.n+D.k))}
    (h : ClosedPairs p s front last xs ys strict) :
    xs.countP (fun x => x.instruction.isAdjust) ≤ ys.countP (fun y => y.instruction.isAdjust) :=
  match h with
  | .nil => le_refl _
  | .pair (x := x) (y := y) _ _ _ _ _ _ step _ rest => by
    have ih := ClosedPairs.adjusts_ge rest
    have kinds : x.instruction.isAdjust = y.instruction.isAdjust := by
      apply Bool.eq_iff_iff.mpr
      rw [Instruction.isAdjust_iff, Instruction.isAdjust_iff]
      exact (Retention.step_kinds step.2.2.1).1
    rw [List.countP_cons, List.countP_cons, kinds]
    omega
  | .quiet _ _ rest => by
    have ih := ClosedPairs.adjusts_ge rest
    rw [List.countP_cons]
    omega
  | .frontAdjust _ rest => by
    have ih := ClosedPairs.adjusts_ge rest
    rw [List.countP_cons]
    omega
  termination_by structural h

/-- The partner of an old chart under a closed pairing lies after a correction
in front of the new path, when the old path after that chart holds at most one
correction and the new path after its front holds one. -/
theorem ClosedPairs.partner_after_front {X D : Endpoint source} {p : Retention X D} {s : ℕ → ℕ}
    {last strict : Bool} {i j : ℕ}
    (suffix : ClosedPairs p s false last (X.path.drop i) (D.path.drop j) strict)
    (old : (X.path.drop i).countP (fun x => x.instruction.isAdjust) ≤ 1)
    (front : D.instructions[1]? = some .adjust)
    (later : 1 ≤ (D.path.drop 2).countP (fun y => y.instruction.isAdjust)) :
    2 ≤ j := by
  by_contra small
  push_neg at small
  have bound := suffix.adjusts_le rfl
  have lt1 : 1 < D.path.length := by
    have l := (List.getElem?_eq_some_iff.mp front).1
    simpa [Endpoint.instructions] using l
  have at1 : (D.path[1]'lt1).instruction = .adjust := by
    have e : D.instructions[1]? = some (D.path[1]'lt1).instruction := by
      simp [Endpoint.instructions, List.getElem?_map, List.getElem?_eq_getElem lt1]
    rw [e] at front
    exact Option.some.inj front
  have drop1 : (D.path.drop 1).countP (fun y => y.instruction.isAdjust) =
      (D.path.drop 2).countP (fun y => y.instruction.isAdjust) + 1 := by
    rw [List.drop_eq_getElem_cons lt1, List.countP_cons]
    simp [at1, Instruction.isAdjust]
  have drop0 : (D.path.drop 1).countP (fun y => y.instruction.isAdjust) ≤
      (D.path.drop 0).countP (fun y => y.instruction.isAdjust) := by
    rw [List.drop_zero]
    exact (List.drop_sublist 1 D.path).countP_le
  interval_cases j
  · omega
  · omega

end Retention

#print axioms Endpoint.StillAfter.mono
#print axioms Endpoint.StillAfter.keepsInputsAt
#print axioms Endpoint.aligned_trans
#print axioms Segment.referenceAligned_of_trans
#print axioms Retention.aligned_on_block
#print axioms Retention.ClosedPairs.adjusts_le
#print axioms Retention.ClosedPairs.adjusts_ge
#print axioms Retention.ClosedPairs.partner_after_front

end Hilbert16.CleanRoom
