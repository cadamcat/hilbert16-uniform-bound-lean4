import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.AnchoredChargeCompose
import Hilbert16.CleanRoom.Tools.LocalWidthTransport
import Hilbert16.CleanRoom.Tools.SingleThicknessCharges
import Hilbert16.CleanRoom.Tools.SingleThicknessInputMap
import Hilbert16.CleanRoom.Tools.StoredThicknessCharges
import Hilbert16.CleanRoom.Tools.StoredWidthUnit
/-! # The named width on a common exact reading room

A transported regular width unit is stored and the resulting
regular width is restricted to a common product on which it is
literally the requested initial width. This keeps its positive
limiting unit, all reference hits and the available power room.
Source: `05-elimination.tex:264–281,636–659,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {J U : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected common room after the single multiplier store
retains the initial width exactly, using the new named unit. -/
theorem store_width_with_exact_reading (h : J.Earlier U) (kept : J.AnchorsKept U h)
    (calculus : Packages.FormulaPacketClosure source)
    (w : StageWidth J) (v : StageWidth U) (regular : v.Regular U) (paid : v.moderateUnit U)
    (read : ∀ R : PacketRegimeWitness U.field.core, ∀ᶠ a in atTop,
      v.current U (R.point a) = w.current J (J.inputAt U h (R.point a))) :
    ∃ (Y : Fin (U.d+2) → RealPacketField U.Tag U.F U.n U.b)
      (B : PacketRegimeWitness (Y 0).core) (H : StageHistory source Y B)
      (S : Segment U U H.endpoint) (v' : StageWidth H.endpoint),
      S.Plain ∧ S.Hits ∧ S.atStart = id ∧
      (∃ (O : Set (Space U.n)) (V : Set (Space U.k)), S.changes = [.store v.unit,.select,.narrow O V]) ∧
      v'.exponent = v.exponent ∧ v'.unit = .base (Fin.last (U.d+1)) ∧ v'.Regular H.endpoint ∧
      EqOn (v'.current H.endpoint) (w.current J ∘ J.inputAt H.endpoint (h.trans S.earlier)) H.endpoint.field.core.realDomain ∧
      S.chargesAtHits ((w.current J ∘ J.anchors.point) ∘ J.indexAt U h) ∧
      ∀ {k' : ℕ} (f : Fin k' → Fin U.k) (ρ : ℕ → ℝ) (pw : ℕ),
        (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        RoomIn U.anchors.point ρ pw (frozenSlice f U.anchors.point) U.field.core.realDomain →
        RoomIn B.point (ρ ∘ S.index) pw (frozenSlice f B.point) (Y 0).core.realDomain := by
  obtain ⟨Y,B,H,S,v',plain,hits,steps,atStart,exponent,named,reg,value,storeRoom⟩ :=
    U.store_width_unit calculus v regular
  let E := H.endpoint
  have pulled := S.eventual_width_read_after_store h w v v' read (fun x hx => by
    rw [atStart,id_eq]
    exact value hx)
  obtain ⟨N,O,V,cut,points,reg',plainT,hitsT,stepsT,exactRead,cutRoom⟩ :=
    (h.trans S.earlier).exact_transported_width_room w v' reg pulled
  let s (a : ℕ) := a+N
  let hs : StrictMono s := fun _ _ hab => Nat.add_lt_add_right hab _
  let H' := E.selectedCut hs cut points
  let T := E.readingSegment hs cut points
  let Q := S.extend T
  have quiet : Q.changes = [.store v.unit,.select,.narrow O V] := by
    rw [Segment.extend_changes,steps,stepsT]
    rfl
  have maps : T.atStart = id := (E.readingSegment_maps hs cut points).1
  have mapQ : Q.atStart = id := by rw [Segment.extend_atStart,atStart,maps,Function.id_comp]
  have exactQ : EqOn (v'.current H'.endpoint) (w.current J ∘ J.inputAt H'.endpoint (h.trans Q.earlier)) H'.endpoint.field.core.realDomain := exactRead
  let ρ : ℕ → ℝ := (w.current J ∘ J.anchors.point) ∘ J.indexAt U h
  have same : ∀ᶠ a in atTop, ρ a = v.current U (U.anchors.point a) := by
    filter_upwards [kept,read U.anchors] with a ha hv
    change w.current J (J.anchors.point (J.indexAt U h a)) = _
    rw [← ha,← hv]
  have chargeS := S.width_unit_store_charges v plain hits steps paid ρ same
  have chargeT := T.reading_cut_charges O V stepsT (ρ ∘ U.indexAt E S.earlier)
  have chargeQ := S.charges_extend_at_hits T ρ (plainT.anchorsKept_of_hits hitsT) chargeS chargeT
  refine ⟨_,_,H',Q,v',plain,hits.extend hitsT plainT,mapQ,⟨O,V,quiet⟩,exponent,named,reg',exactQ,chargeQ,?_⟩
  intro k' f σ pw unit before
  have roomE := storeRoom f σ pw unit before
  have unitE := hits.strict.tendsto_atTop.eventually unit
  have roomFinal := cutRoom f (σ ∘ S.index) pw unitE roomE
  have index : Q.index = S.index ∘ s := by
    rw [Segment.extend_index,(E.readingSegment_maps hs cut points).2]
  rw [index]
  exact roomFinal

#print axioms store_width_with_exact_reading

end Hilbert16.CleanRoom.Endpoint
