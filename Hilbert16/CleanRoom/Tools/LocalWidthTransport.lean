import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.FormulaCoordinateRead
import Hilbert16.CleanRoom.Tools.FormulaLocalTransport
import Hilbert16.CleanRoom.Tools.MatchedProductRoom
import Hilbert16.CleanRoom.Tools.RegularWidthCut
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
import Hilbert16.CleanRoom.Tools.SingleThicknessFieldRoom
import Hilbert16.CleanRoom.WidthScale
/-! # The prescribed width in the completed ordinary coordinates

Transport the chosen regular multiplier by its actual scalar and
inverse differential readings. It retains its positive limit, its
strict exponent and its value on all selected regimes. A common
product cut then gives the full exact width identity without
reducing the available power exponent. Source: `05-elimination.tex:636–659,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace StageHistory

variable {Tag Tag' : Type} {M N N' K K' D D' : ℕ}
  {G : FlagSignature M K} {G' : FlagSignature M K'} {c : Space N} {c' : Space N'}
  {Y : Fin (D+1) → RealPacketField Tag G N c} {Z : Fin (D'+1) → RealPacketField Tag' G' N' c'}
  {B : PacketRegimeWitness (Y 0).core} {B' : PacketRegimeWitness (Z 0).core}
  (H : StageHistory source Y B) (H' : StageHistory source Z B') (h : H.endpoint.Earlier H'.endpoint)

set_option backward.isDefEq.respectTransparency false in
/-- The selected regular multiplier is transported as an admitted
formula on the completed chart. The outer strict monomial is the
same one on its retained scales. -/
theorem transport_regular_width (calculus : Packages.FormulaPacketClosure source)
    (base : Fin (D+1) → PacketFormula (D'+1) N' M K')
    (ord : Fin N → PacketFormula (D'+1) N' M K')
    (inv : Fin (N+K) → Fin (N'+K') → PacketFormula (D'+1) N' M K')
    (baseAdm : ∀ i, Stage.wellFormed Z B' (base i)) (ordAdm : ∀ j, Stage.wellFormed Z B' (ord j))
    (invAdm : ∀ i j, Stage.wellFormed Z B' (inv i j))
    (bases : ∀ i x, x ∈ (Z 0).core.realDomain → H'.value (base i) x = (Y i).value (H.endpoint.inputAt H'.endpoint h x))
    (ordinary : ∀ i x, x ∈ (Z 0).core.realDomain → H'.value (ord i) x = H.endpoint.inputAt H'.endpoint h x (Fin.castAdd K i))
    (inverse : ∀ W : PacketRegimeWitness (Z 0).core, ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (W.point a),
      ∀ i, fderiv ℝ (H.endpoint.inputAt H'.endpoint h) x (fun j => H'.value (inv i j) x) = Pi.single i 1)
    (w : StageWidth H.endpoint) (regular : w.Regular H.endpoint) :
    let v : StageWidth H'.endpoint := ⟨w.exponent,w.strict,PacketFormula.through base ord inv w.unit⟩
    v.Regular H'.endpoint ∧ ∀ W : PacketRegimeWitness (Z 0).core, ∀ᶠ a in atTop,
      v.current H'.endpoint (W.point a) = w.current H.endpoint (H.endpoint.inputAt H'.endpoint h (W.point a)) := by
  intro v
  obtain ⟨adm,bounded,c₀,hc₀,lim⟩ := regular
  have newAdm := PacketFormula.admissible_through_local_history H H' h calculus base ord inv baseAdm ordAdm invAdm
    bases ordinary inverse w.unit adm
  have read (W : PacketRegimeWitness (Z 0).core) : ∀ᶠ a in atTop,
      H'.value v.unit (W.point a) = H.value w.unit (H.endpoint.inputAt H'.endpoint h (W.point a)) :=
    (PacketFormula.eval_through_local_history H H' h calculus base ord inv bases ordinary inverse w.unit adm W).mono
      (fun _ hx => hx.self_of_nhds)
  obtain ⟨newBound,newLim⟩ := h.bounded_formula_pullback_eventual calculus w.unit adm bounded lim
    (H'.value v.unit) read
  refine ⟨⟨newAdm,newBound,c₀,hc₀,newLim⟩,fun W => ?_⟩
  filter_upwards [read W] with a ha
  have scale : (Z 0).scale (W.point a) = (Y 0).scale (H.endpoint.inputAt H'.endpoint h (W.point a)) := by
    obtain ⟨eq,values⟩ := h.current
    funext j
    have read := values _ (W.admissible a) j
    change (Y 0).scale (H.endpoint.inputAt H'.endpoint h (W.point a)) (Fin.cast eq j) = (Z 0).scale (W.point a) j at read
    have cast : Fin.cast eq j = j := by cases eq; rfl
    rw [cast] at read
    exact read.symm
  rw [Width.current_product,Width.current_product]
  change H'.value v.unit (W.point a) * Real.exp (-(∑ j, exponentCoordinates M (exponentOfCoordinates M w.exponent) j * (Z 0).scale (W.point a) j)) =
    H.value w.unit _ * Real.exp (-(∑ j, exponentCoordinates M (exponentOfCoordinates M w.exponent) j * (Y 0).scale (H.endpoint.inputAt H'.endpoint h (W.point a)) j))
  rw [ha,scale]

#print axioms transport_regular_width

end StageHistory

namespace Endpoint.Earlier

variable {J U : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- A common product restriction makes the exact transported width
identity valid at every point of the new real domain and keeps its
power-sized room. -/
theorem exact_transported_width_room (h : J.Earlier U) (w : StageWidth J) (v : StageWidth U)
    (regular : v.Regular U)
    (read : ∀ W : PacketRegimeWitness U.field.core, ∀ᶠ a in atTop,
      v.current U (W.point a) = w.current J (J.inputAt U h (W.point a))) :
    ∃ (N : ℕ) (O : Set (Space U.n)) (V : Set (Space U.k))
      (cut : Stage.cuttable U.slots O V) (points : ∀ a, U.anchors.point (a+N) ∈ productSet O V),
      let s (a : ℕ) := a+N
      let hs : StrictMono s := fun _ _ hab => Nat.add_lt_add_right hab _
      let E := (U.selectedCut hs cut points).endpoint
      let S := U.readingSegment hs cut points
      v.Regular E ∧ S.Plain ∧ S.Hits ∧ S.changes = [.select,.narrow O V] ∧
      EqOn (v.current E) (w.current J ∘ J.inputAt E (h.trans S.earlier)) E.field.core.realDomain ∧
      ∀ {k' : ℕ} (f : Fin k' → Fin U.k) (ρ : ℕ → ℝ) (pw : ℕ),
        (∀ᶠ a in atTop, 0 ≤ ρ a ∧ ρ a ≤ 1) →
        RoomIn U.anchors.point ρ pw (frozenSlice f U.anchors.point) U.field.core.realDomain →
        RoomIn E.anchors.point (ρ ∘ s) pw (frozenSlice f E.anchors.point) E.field.core.realDomain := by
  let test (x : Space (U.n+U.k)) := v.current U x = w.current J (J.inputAt U h x)
  obtain ⟨N,O,V,cut,points,all,room⟩ := U.matched_product_room test univ isOpen_univ
    (Eventually.of_forall fun _ => mem_univ _) fun W => (read W).mono fun _ hv _ => hv
  let s (a : ℕ) := a+N
  let hs : StrictMono s := fun _ _ hab => Nat.add_lt_add_right hab _
  let E := (U.selectedCut hs cut points).endpoint
  let S := U.readingSegment hs cut points
  obtain ⟨reg',exactRead⟩ := regular.selected_cut hs cut points
  refine ⟨N,O,V,cut,points,reg',⟨rfl,rfl⟩,U.readingSegment_hits hs cut points,rfl,?_,?_⟩
  · intro x hx
    rw [Function.comp_apply,Endpoint.inputAt_trans h S.earlier,show U.inputAt E S.earlier = id from (U.readingSegment_maps hs cut points).1,Function.comp_id]
    exact (exactRead hx).trans (all x hx)
  · intro k' f ρ pw unit before
    exact (room f ρ pw unit (Eventually.of_forall fun _ _ _ => mem_univ _) before).reindex hs.tendsto_atTop

#print axioms exact_transported_width_room

end Endpoint.Earlier
end Hilbert16.CleanRoom
