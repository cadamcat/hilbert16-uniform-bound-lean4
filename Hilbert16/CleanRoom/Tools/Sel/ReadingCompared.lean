import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingCompared
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.ReadingSlots
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.RegionTools
import Hilbert16.CleanRoom.ReplayTrack
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.ComparisonRow
import Hilbert16.CleanRoom.Tools.Sel.InputComparison
import Hilbert16.CleanRoom.Tools.Sel.Operand
import Hilbert16.CleanRoom.Tools.Sel.PackedTrialFreeze
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.SelCovers
/-! # The common comparison after fixing the initial readings, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:233–245,319–332,383–400,425–435`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set

open scoped Topology

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r budget pw cnt : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E O : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {V : Segment X I E} {ρ : ℕ → ℝ} {time : ℕ → ℕ}
  {old : J.Earlier O} {after : O.Earlier D}
  {p : CommonInputs O E R.mode.fresh} {proj : CommonInputs J I 1}
  {γ : Fin cnt → Space O.m} {s : ℕ → ℕ} {U : Set (Space E.n)} {W : Set (Space E.k)}

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

theorem comparedSel.selected_cut (h : R.comparedSel fr V old after p proj time ρ pw budget γ)
    (hs : StrictMono s) (cut : Stage.cuttable E.slots U W)
    (points : ∀ a, E.anchors.point (s a) ∈ productSet U W)
    (room : RoomIn (E.anchors.point ∘ s) (V.hitScale ρ ∘ s) pw
      (frozenSlice (fun j => V.oldFree (fr j)) (E.anchors.point ∘ s)) (productSet U W)) :
    R.comparedSel fr (V.extend (E.readingSegment hs cut points)) old after
      ⟨p.ordinary, p.count, p.base, p.free⟩ proj (time ∘ s) ρ pw budget γ := by
  let S := E.readingSegment hs cut points
  obtain ⟨input, idx⟩ := E.readingSegment_maps hs cut points
  have clock : I.indexAt _ (V.extend S).earlier = I.indexAt E V.earlier ∘ s :=
    (Endpoint.indexAt_trans V.earlier S.earlier).trans (congrArg (I.indexAt E V.earlier ∘ ·) idx)
  have read : I.inputAt _ (V.extend S).earlier = I.inputAt E V.earlier :=
    (V.extend_atStart S).trans (by rw [show S.atStart = id from input]; rfl)
  have scale : (V.extend S).hitScale ρ = V.hitScale ρ ∘ s := by
    unfold Segment.hitScale
    rw [clock]
    rfl
  obtain ⟨retain, same, strict, onClock, keep, lower, aligned, lim, unit, slots, inputs⟩ := h
  have ht := hs.tendsto_atTop
  refine ⟨retain, same, strict.comp hs, ?_, keep, lower, ht.eventually aligned, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (congrFun clock i).trans (onClock _)
  · rw [scale]
    exact lim.comp ht
  · rw [scale]
    exact ht.eventually unit
  · rw [scale]
    exact slots.selected_cut hs cut points room
  · intro o a le j
    rw [clock, read]
    exact (inputs o a le j).reindex ht

end Hilbert16.CleanRoom.LiftRequest

#print axioms Hilbert16.CleanRoom.LiftRequest.comparedSel.selected_cut
