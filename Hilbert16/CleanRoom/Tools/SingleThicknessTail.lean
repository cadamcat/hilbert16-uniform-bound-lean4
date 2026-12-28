import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Calibration
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftStart
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.AnchoredChargeCompose
import Hilbert16.CleanRoom.Tools.ConcatenatedThickness
import Hilbert16.CleanRoom.Tools.NegligibleThicknessHits
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
import Hilbert16.CleanRoom.Tools.SingleThicknessFieldRoom
import Hilbert16.CleanRoom.Tools.SingleThicknessInputMap
import Hilbert16.CleanRoom.Tools.SingleThicknessJacobian
import Hilbert16.CleanRoom.Tools.StoredThicknessCharges
import Hilbert16.CleanRoom.WidthScale
/-! # The single thickness and its final common field room

Fix the thickness power above the requested field tolerance. The
actual exact-hit replacement retains the matched initial references,
the charged width and the earlier regular inverse. The product
cut imposes the field estimate while keeping its power room.
Source: `05-elimination.tex:636–685,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T Tag : Type} {m n k M K l d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {G : FlagSignature M K} {c : Space l}
  {Y : Fin (d+1) → RealPacketField Tag G (l+1) (Fin.append c (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core} {X J : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual one-thickness suffix followed by its common product
cut. It supplies the normal scalar, the full back-map equation and
all charges at the retained reference inputs. -/
theorem single_thickness_tail (H : StageHistory source Y B) (Q : Segment X J H.endpoint)
    (hits : Q.Hits) (kept : J.AnchorsKept H.endpoint Q.earlier)
    (valid : ∀ j q, Q.changes[j]? = some q → Q.validChange j q)
    (i : Fin (X.d+1)) (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (normal : ∀ x ∈ H.endpoint.field.core.realDomain, X.history.value (X.division i nz) (Q.input x) = x (Fin.castAdd K (Fin.last l)))
    (back : Space (J.n+J.k) → Space ((l+1)+K)) (backRead : ∀ x ∈ H.endpoint.field.core.realDomain, back (Q.atStart x) = x)
    (calculus : Packages.FormulaPacketClosure source) (w : StageWidth J) (reg : w.Regular J)
    (v : StageWidth H.endpoint) (regV : v.Regular H.endpoint) (j : Fin (d+1)) (named : v.unit = .base j)
    (width : EqOn (v.current H.endpoint) (w.current J ∘ Q.atStart) H.endpoint.field.core.realDomain)
    (small : ∀ q : ℕ, ∀ᶠ a in atTop,
      |B.point a (Fin.castAdd K (Fin.last l))| ≤ Q.hitScale (w.current J ∘ J.anchors.point) a ^ q)
    (power : ℕ) (hp : 0 < power) (tolerance : ℕ) (large : tolerance ≤ power)
    (charges : Q.chargesAtHits (w.current J ∘ J.anchors.point)) :
    ∃ (Tag' : Type) (d' : ℕ) (Z : Fin (d'+1) → RealPacketField Tag' G (l+1) (Fin.append c (0 : Space 1)))
      (D : PacketRegimeWitness (Z 0).core) (H' : StageHistory source Z D) (S : Segment H.endpoint H.endpoint H'.endpoint),
      let C := Q.extend S
      ∃ (ok : C.Hits),
      S.Plain ∧ S.Hits ∧ (∃ (O : Set (Space (l+1))) (V : Set (Space K)),
        S.changes = [.thickness c 0 ⟨v,power,hp⟩,.select,.select,.narrow O V]) ∧
      J.AnchorsKept H'.endpoint C.earlier ∧ (∀ j q, C.changes[j]? = some q → C.validChange j q) ∧
      (∀ x ∈ H'.endpoint.field.core.realDomain, ∀ j : Fin ((l+1)+K),
        back (C.atStart x) j = if j = Fin.castAdd K (Fin.last l) then
          w.current J (C.atStart x) ^ power * x (Fin.castAdd K (Fin.last l)) else x j) ∧
      (∀ x ∈ H'.endpoint.field.core.realDomain, let r := w.current J (C.atStart x)
        0 < r ∧ |(H'.endpoint.slots (C.outputSlot i ok.slots)).value x| ≤ r ^ tolerance) ∧
      (∀ {kF : ℕ} (fr : Fin kF → Fin K) (pw : ℕ),
        RoomIn B.point (Q.hitScale (w.current J ∘ J.anchors.point)) pw
          (frozenSlice fr B.point) (Y 0).core.realDomain →
        RoomIn D.point (C.hitScale (w.current J ∘ J.anchors.point)) pw
          (frozenSlice fr D.point) (Z 0).core.realDomain) ∧
      (∀ {kF : ℕ} (fr : Fin kF → Fin K),
        RoomIn B.point (fun _ => 1) 0 (frozenSlice fr B.point) (Y 0).core.realDomain →
        RoomIn D.point (fun _ => 1) 0 (frozenSlice fr D.point) (Z 0).core.realDomain) ∧
      C.chargesAtHits (w.current J ∘ J.anchors.point) ∧
      Tendsto (fun a => B.point a (Fin.castAdd K (Fin.last l)) / v.current H.endpoint (B.point a) ^ power) atTop (𝓝 0) := by
  let U := H.endpoint
  let ρ := w.current J ∘ J.anchors.point
  let r := Q.hitScale ρ
  have same : ∀ᶠ a in atTop, r a = v.current U (B.point a) := by
    filter_upwards [kept] with a ha
    have eq := width (U.anchors.admissible a)
    change v.current U (B.point a) = w.current J (Q.atStart (B.point a)) at eq
    change ρ (J.indexAt U Q.earlier a) = _
    rw [eq,show Q.atStart (B.point a) = J.anchors.point (J.indexAt U Q.earlier a) from ha]
    rfl
  have pos : ∀ᶠ a in atTop, 0 < r a := (Endpoint.indexAt_strictMono Q.earlier).tendsto_atTop.eventually reg.vanishes.1
  have lim : Tendsto r atTop (𝓝 0) := reg.vanishes.2.comp (Endpoint.indexAt_strictMono Q.earlier).tendsto_atTop
  have unit : ∀ᶠ a in atTop, 0 ≤ r a ∧ r a ≤ 1 := by
    filter_upwards [pos,lim.eventually (gt_mem_nhds zero_lt_one)] with a ha hb
    exact ⟨ha.le,hb.le⟩
  have smallV : ∀ᶠ a in atTop, |B.point a (Fin.castAdd K (Fin.last l))| ≤ v.current U (B.point a) ^ (power+1) := by
    filter_upwards [small (power+1),same] with a ha hb
    change |B.point a (Fin.castAdd K (Fin.last l))| ≤ r a ^ (power+1) at ha
    rwa [hb] at ha
  have ratio := tendsto_thickness power regV.vanishes.1 regV.vanishes.2 smallV
  obtain ⟨Tag',d',Z,D,H',S,plainS,hitsS,stepsS,validS,eq,roomS,stored⟩ :=
    H.negligible_thickness_hits calculus v regV power hp smallV
  let E := H'.endpoint
  let C := Q.extend S
  have hitC := hits.extend hitsS plainS
  have keptC := kept.trans (plainS.anchorsKept_of_hits hitsS)
  have readS := H.thickness_input_reads H' S plainS v power hp stepsS eq
  have readC (x : Space ((l+1)+K)) (hx : x ∈ E.field.core.realDomain) (j : Fin ((l+1)+K)) :
      back (C.atStart x) j = if j = Fin.castAdd K (Fin.last l) then w.current J (C.atStart x) ^ power * x (Fin.castAdd K (Fin.last l)) else x j := by
    have inside : S.atStart x ∈ U.field.core.realDomain := S.earlier.inside x hx
    have wRead := width inside
    change v.current U (S.atStart x) = w.current J (Q.atStart (S.atStart x)) at wRead
    rw [Segment.extend_atStart,Function.comp_apply,backRead _ inside,readS x hx j,wRead]
  have normalC (x : Space ((l+1)+K)) (hx : x ∈ E.field.core.realDomain) :
      X.history.value (X.division i nz) (C.input x) = w.current J (C.atStart x) ^ power * x (Fin.castAdd K (Fin.last l)) := by
    have inside : S.atStart x ∈ U.field.core.realDomain := S.earlier.inside x hx
    have wRead := width inside
    change v.current U (S.atStart x) = w.current J (Q.atStart (S.atStart x)) at wRead
    rw [Segment.extend_input,Function.comp_apply,normal _ inside,← plainS.input,eq x hx,plainS.input,wRead,Segment.extend_atStart,Function.comp_apply]
  have validC := Q.extend_valid_tail S valid (fun a q hq => by
    have mem := List.mem_of_getElem? hq
    rw [stepsS] at mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact Or.inr ⟨⟨d+1,l,c,0,⟨v,power,hp⟩,rfl⟩,validS a _ hq⟩
    · obtain rfl := List.mem_singleton.mp rest
      exact Or.inl trivial)
  have chargesS := H.stored_thickness_charges H' S plainS hitsS v regV j named power hp stepsS r same
  have chargesC := Q.charges_extend_at_hits S ρ (plainS.anchorsKept_of_hits hitsS) charges chargesS
  have rC : C.hitScale ρ = r ∘ S.index := by rw [Segment.extend_hitScale,plainS.index]
  have unitC := hitsS.strict.tendsto_atTop.eventually unit
  obtain ⟨N,O,V,cut,points,field,keepRoom⟩ := C.single_thickness_field_room hitC calculus i nz w reg
    (Fin.last l) (by change (Fin.append c (0 : Space 1)) (Fin.last l) = 0; rw [show Fin.last l = Fin.natAdd l (0 : Fin 1) from rfl,Fin.append_right]; rfl) power tolerance large normalC
  let s (a : ℕ) := a+N
  let hs : StrictMono s := fun _ _ hab => Nat.add_lt_add_right hab _
  let H₀ := E.selectedCut hs cut points
  let R := E.readingSegment hs cut points
  let E₀ := H₀.endpoint
  let S₀ := S.extend R
  let C₀ := C.extend R
  have assoc : C₀ = Q.extend S₀ := Segment.extend_assoc Q S R
  have plainR := E.readingSegment_plain hs cut points
  have hitsR := E.readingSegment_hits hs cut points
  have mapR := (E.readingSegment_maps hs cut points).1
  have stepsR : R.changes = [.select,.narrow O V] := rfl
  have wholeSteps : S₀.changes = [.thickness c 0 ⟨v,power,hp⟩,.select,.select,.narrow O V] := by
    rw [Segment.extend_changes,stepsS,stepsR]
    rfl
  have hit₀ : C₀.Hits := hitC.extend hitsR plainR
  have kept₀ := keptC.trans (plainR.anchorsKept_of_hits hitsR)
  have valid₀ := C.extend_valid R validC (fun a q hq => by
    have mem := List.mem_of_getElem? hq
    rw [stepsR] at mem
    rcases List.mem_cons.mp mem with rfl | rest
    · trivial
    · obtain rfl := List.mem_singleton.mp rest
      trivial)
  have back₀ (x : Space ((l+1)+K)) (hx : x ∈ E₀.field.core.realDomain) (j : Fin ((l+1)+K)) :
      back (C₀.atStart x) j = if j = Fin.castAdd K (Fin.last l) then w.current J (C₀.atStart x) ^ power * x (Fin.castAdd K (Fin.last l)) else x j := by
    rw [Segment.extend_atStart,mapR,Function.comp_id]
    have inside : R.atStart x ∈ E.field.core.realDomain := R.earlier.inside x hx
    rw [mapR,id_eq] at inside
    exact readC x inside j
  have field₀ (x : Space ((l+1)+K)) (hx : x ∈ E₀.field.core.realDomain) :
      let z := w.current J (C₀.atStart x)
      0 < z ∧ |(E₀.slots (C₀.outputSlot i hit₀.slots)).value x| ≤ z ^ tolerance := by
    have pay := field x hx
    rw [Segment.extend_atStart,mapR,Function.comp_id]
    exact pay
  have room₀ {kF : ℕ} (fr : Fin kF → Fin K) (pw : ℕ)
      (room : RoomIn B.point r pw (frozenSlice fr B.point) (Y 0).core.realDomain) :
      RoomIn E₀.anchors.point (C₀.hitScale ρ) pw (frozenSlice fr E₀.anchors.point) E₀.field.core.realDomain := by
    have roomC : RoomIn E.anchors.point (C.hitScale ρ) pw
        (frozenSlice fr E.anchors.point) E.field.core.realDomain := by
      rw [rC]
      exact roomS fr r pw unit room
    rw [Segment.extend_hitScale,(E.readingSegment_maps hs cut points).2]
    exact (keepRoom fr (C.hitScale ρ) pw (rC.symm ▸ unitC) roomC).reindex hs.tendsto_atTop
  have fixedRoom {kF : ℕ} (fr : Fin kF → Fin K)
      (room : RoomIn B.point (fun _ => 1) 0 (frozenSlice fr B.point) (Y 0).core.realDomain) :
      RoomIn E₀.anchors.point (fun _ => 1) 0 (frozenSlice fr E₀.anchors.point) E₀.field.core.realDomain := by
    have unit : ∀ᶠ _ : ℕ in atTop, (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 :=
      Eventually.of_forall fun _ => ⟨zero_le_one,le_rfl⟩
    exact (keepRoom fr (fun _ => 1) 0 unit (roomS fr (fun _ => 1) 0 unit room)).reindex hs.tendsto_atTop
  have charges₀ := C.charges_extend_at_hits R ρ (plainR.anchorsKept_of_hits hitsR) chargesC
    (R.reading_cut_charges O V stepsR (ρ ∘ J.indexAt E C.earlier))
  refine ⟨_,_,_,_,H₀,S₀,?_⟩
  rw [← assoc]
  exact ⟨hit₀,plainS,hitsS.extend hitsR plainR,⟨O,V,wholeSteps⟩,kept₀,valid₀,back₀,field₀,room₀,fixedRoom,charges₀,ratio⟩

#print axioms single_thickness_tail

end Hilbert16.CleanRoom.StageHistory
