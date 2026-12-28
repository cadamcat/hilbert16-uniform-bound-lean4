import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedHistoryAllMaps
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # Independent power rooms on the exact completed replay -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X X' I I' E E' U U' : Endpoint source} {B : Segment X I E} {C : Segment X' I' E'}
  {ρ ρ' : ℕ → ℝ} {t : ℕ → ℕ} {order : ℕ} {D : PrefixData I} {D' : PrefixData I'}

set_option backward.isDefEq.respectTransparency false in
/-- The power room and every derivative bound of an independent
station transfer when the original and replayed station fields and
both actual interval maps coincide. -/
theorem Independent.on_paired_fields {powers : Powers} (test : B.Independent U ρ order powers)
    {u : ℕ → ℕ} (physical : X.SelectedFields X' u)
    {x : ℕ → Space (I.n+I.k)} {s : ℕ → ℕ} (initial : I.FieldsAt I' x s)
    (sel : E.SelectedFields E' t) (ht : StrictMono t)
    {y : ℕ → Space (U.n+U.k)} {v : ℕ → ℕ} (station : U.FieldsAt U' y v)
    (free : HEq C.retention.free B.retention.free)
    (p : I.Earlier U) (p' : I'.Earlier U') (prefixMap : HEq (I'.inputAt U' p') (I.inputAt U p))
    (h : U.Earlier E) (h' : U'.Earlier E') (suffixMap : HEq (U'.inputAt E' h') (U.inputAt E h))
    (width : C.hitScale ρ' = B.hitScale ρ ∘ t) : C.Independent U' ρ' order powers := by
  obtain ⟨BX,HX,rfl,_,_,_⟩ := physical
  obtain ⟨BI,HI,rfl,_,_,_⟩ := initial
  obtain ⟨BE,HE,rfl,_,points,_⟩ := sel
  obtain ⟨BU,HU,rfl,_,_,_⟩ := station
  have pMap := eq_of_heq prefixMap
  have sMap := eq_of_heq suffixMap
  have freeze : C.freezeAt HU.endpoint = B.freezeAt U := by
    funext q z j
    unfold freezeAt
    have read := eq_of_heq free
    rw [read]
    rfl
  have boxes : C.boxAt HU.endpoint = B.boxAt U := by
    funext q r
    simp only [boxAt,freeze]
    rfl
  have hit : C.hitAt HU.endpoint h' = B.hitAt U h ∘ t := by
    funext a
    unfold hitAt
    rw [sMap]
    change U.inputAt E h (BE.point a) = U.inputAt E h (E.anchors.point (t a))
    rw [points]
    rfl
  obtain ⟨_,_,c,K,hc,hK,near⟩ := test
  refine ⟨p',h',c,K,hc,hK,?_⟩
  filter_upwards [ht.tendsto_atTop.eventually near] with a ha
  dsimp only
  rw [boxes,hit,width,pMap,freeze]
  exact ha

set_option backward.isDefEq.respectTransparency false in
/-- A fixed generator test uses the same exponents on the same
actual station field, at the selected image of the completed hit. -/
theorem GeneratorsAt.on_paired_fields (test : B.GeneratorsAt U ρ D)
    {x : ℕ → Space (I.n+I.k)} {s : ℕ → ℕ} (initial : I.FieldsAt I' x s)
    (sel : E.SelectedFields E' t) (ht : StrictMono t)
    {y : ℕ → Space (U.n+U.k)} {v : ℕ → ℕ} (station : U.FieldsAt U' y v)
    (h : U.Earlier E) (h' : U'.Earlier E') (suffixMap : HEq (U'.inputAt E' h') (U.inputAt E h))
    (generators : HEq D'.generators D.generators)
    (width : C.hitScale ρ' = B.hitScale ρ ∘ t) : C.GeneratorsAt U' ρ' D' := by
  obtain ⟨BI,HI,rfl,_,_,_⟩ := initial
  obtain ⟨BE,HE,rfl,_,points,_⟩ := sel
  obtain ⟨BU,HU,rfl,_,_,_⟩ := station
  have sMap := eq_of_heq suffixMap
  have gen := eq_of_heq generators
  obtain ⟨_,same,test⟩ := test
  refine ⟨h',same,?_⟩
  intro γ mem
  rw [gen] at mem
  have scales : (fun a i => HU.endpoint.field.scale (HU.endpoint.inputAt HE.endpoint h' (HE.endpoint.anchors.point a)) (Fin.cast same i)) =
      (fun a i => U.field.scale (U.inputAt E h (E.anchors.point (t a))) (Fin.cast same i)) := by
    funext a i
    rw [sMap]
    change U.field.scale (U.inputAt E h (BE.point a)) (Fin.cast same i) = _
    rw [points]
    rfl
  have widthEq : ρ' ∘ HI.endpoint.indexAt HE.endpoint C.earlier =
      (ρ ∘ I.indexAt E B.earlier) ∘ t := width
  have converted : Factors.moderate γ
      (fun a i => U.field.scale (U.inputAt E h (E.anchors.point (t a))) (Fin.cast same i))
      ((ρ ∘ I.indexAt E B.earlier) ∘ t) := by
    obtain ⟨N,moderate⟩ := test γ mem
    exact ⟨N,ht.tendsto_atTop.eventually moderate⟩
  exact (congrArg₂ (Factors.moderate γ) scales widthEq).mpr converted

set_option backward.isDefEq.respectTransparency false in
/-- The initial generator room is measured at exactly the same
literal augmented fields on the selected completed clock. -/
theorem generatorRoom_on_paired_fields (test : B.generatorRoom ρ order D)
    {u : ℕ → ℕ} (physical : X.SelectedFields X' u)
    {x : ℕ → Space (I.n+I.k)} {s : ℕ → ℕ} (initial : I.FieldsAt I' x s)
    (sel : E.SelectedFields E' t) (ht : StrictMono t)
    (free : HEq C.retention.free B.retention.free) (map : HEq C.atStart B.atStart)
    (generators : HEq D'.generators D.generators) (powers : D'.powers 0 = D.powers 0)
    (width : C.hitScale ρ' = B.hitScale ρ ∘ t) : C.generatorRoom ρ' order D' := by
  obtain ⟨BX,HX,rfl,_,_,_⟩ := physical
  obtain ⟨BI,HI,rfl,_,_,_⟩ := initial
  obtain ⟨BE,HE,rfl,_,points,_⟩ := sel
  have sameMap := eq_of_heq map
  have sameGen := eq_of_heq generators
  have freeze : C.freezeAt HI.endpoint = B.freezeAt I := by
    funext q z j
    unfold freezeAt
    rw [eq_of_heq free]
    rfl
  have boxes : C.boxAt HI.endpoint = B.boxAt I := by
    funext q r
    simp only [boxAt,freeze]
    rfl
  intro γ mem
  rw [sameGen] at mem
  obtain ⟨c,K,hc,hK,N,near⟩ := test γ mem
  refine ⟨c,K,hc,hK,N,?_⟩
  filter_upwards [ht.tendsto_atTop.eventually near] with a ha
  dsimp only
  have pointEq : HE.endpoint.anchors.point = E.anchors.point ∘ t := points
  rw [pointEq,powers,boxes,sameMap,width]
  exact ha

#print axioms Independent.on_paired_fields
#print axioms GeneratorsAt.on_paired_fields
#print axioms generatorRoom_on_paired_fields

end Hilbert16.CleanRoom.Segment
