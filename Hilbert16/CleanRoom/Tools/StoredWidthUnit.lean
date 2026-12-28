import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestPositive
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomRestrict
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreExtend
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.StoreStep
import Hilbert16.CleanRoom.Tools.RegularDerivativeLimits
import Hilbert16.CleanRoom.WidthScale
/-! # A named scalar for the transported regular multiplier

Store the transported admitted multiplier as one positive slot before
the thickness. This preserves its value, its positive limit and the
power-sized room. The subsequent thickness uses this actual slot,
so the transported calculation is charged at its single store.
Source: `05-elimination.tex:48–58,264–281,636–659`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option backward.isDefEq.respectTransparency false in
/-- The selected width unit remains regular as the newly stored
scalar, with its exact former width value on the store room. -/
theorem store_width_unit (U : Endpoint source) (calculus : Packages.FormulaPacketClosure source)
    (v : StageWidth U) (regular : v.Regular U) :
    ∃ (Y : Fin (U.d+2) → RealPacketField U.Tag U.F U.n U.b)
      (B : PacketRegimeWitness (Y 0).core) (H : StageHistory source Y B)
      (S : Segment U U H.endpoint) (w : StageWidth H.endpoint),
      S.Plain ∧ S.Hits ∧ S.changes = [.store v.unit] ∧ S.atStart = id ∧
      w.exponent = v.exponent ∧ w.unit = .base (Fin.last (U.d+1)) ∧ w.Regular H.endpoint ∧
      EqOn (w.current H.endpoint) (v.current U) H.endpoint.field.core.realDomain ∧
      ∀ {k' : ℕ} (f : Fin k' → Fin U.k) (ρ : ℕ → ℝ) (pw : ℕ),
        (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        RoomIn U.anchors.point ρ pw (frozenSlice f U.anchors.point) U.field.core.realDomain →
        RoomIn B.point (ρ ∘ S.index) pw (frozenSlice f B.point) (Y 0).core.realDomain := by
  obtain ⟨adm,bounded,c,hc,lim⟩ := regular
  obtain ⟨ok,result,pay⟩ := (calculus.1 U).1 v.unit adm
  have pos := result.2.2.2 bounded
  obtain ⟨can,_⟩ := pay pos
  let H := U.history.absorb v.unit adm ok pos can
  let E := H.endpoint
  let S := U.history.storeSegment v.unit adm ok pos can
  let w : StageWidth E := ⟨v.exponent,v.strict,.base (Fin.last (U.d+1))⟩
  have plain := U.history.storeSegment_plain v.unit adm ok pos can
  have hits := U.history.storeSegment_hits v.unit adm ok pos can
  have input := U.history.storeSegment_input v.unit adm ok pos can
  have atStart : S.atStart = id := plain.input.symm.trans input
  have read (x : Space (U.n+U.k)) (hx : x ∈ E.field.core.realDomain) :
      E.history.value w.unit x = U.history.value v.unit x :=
    U.history.store_last_value v.unit adm ok pos can x hx
  have r : (H.packet w.unit).isSome := rfl
  have newPos : ((H.packet w.unit).get r).Positive := H.positive (Fin.last (U.d+1))
  have newBound := (H.packet_result w.unit (Option.some_get r).symm).boundedNear_of_positive newPos
  have values (a : ℕ) : E.anchors.point a = U.anchors.point (S.index a) := by
    have e := hits.exact_hit a
    rw [input] at e
    exact e
  have newLim : Tendsto (H.value w.unit ∘ E.anchors.point) atTop (𝓝 c) := by
    refine (lim.comp hits.strict.tendsto_atTop).congr fun a => ?_
    change U.history.value v.unit (U.anchors.point (S.index a)) = H.value w.unit (E.anchors.point a)
    rw [← values a]
    exact (read _ (E.anchors.admissible a)).symm
  have width : EqOn (w.current E) (v.current U) E.field.core.realDomain := by
    intro x hx
    rw [Width.current_product,Width.current_product,read x hx]
    have scale : E.field.scale x = U.field.scale x := by
      funext j
      have sub := hits.current x hx j
      rw [input,plain.oldNode] at sub
      exact sub
    rw [RealPacketField.monomial,RealPacketField.monomial,scale]
    rfl
  refine ⟨_,_,H,S,w,plain,hits,rfl,atStart,rfl,rfl,⟨trivial,newBound,c,hc,newLim⟩,width,?_⟩
  intro k' f ρ pw unit room
  have cut := Stage.store_restriction U.slots U.anchors v.unit ok U.history.ready can
  have kept := room.of_restriction cut U.anchors unit
  have selected := kept.reindex hits.strict.tendsto_atTop
  change RoomIn E.anchors.point (ρ ∘ S.index) pw (frozenSlice f E.anchors.point) E.field.core.realDomain
  rw [funext values]
  exact selected

#print axioms store_width_unit

end Hilbert16.CleanRoom.Endpoint
