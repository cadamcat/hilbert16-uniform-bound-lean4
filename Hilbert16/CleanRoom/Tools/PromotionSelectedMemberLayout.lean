import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.PromotionCorrectionFields
import Hilbert16.CleanRoom.Tools.PromotionSelectedMemberSegment
import Hilbert16.CleanRoom.Tools.RegimeIndependentCalculation
import Hilbert16.CleanRoom.Tools.RegimeIndependentStore
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.Retest.PrefixSupport
/-! # Exact layout maps of a selected measured member

The replay of the actual selected member retains its physical
square, independent coordinates, records and domain. Its quantitative
bounds are therefore the original bounds on the selected clock.
Source: `05-elimination.tex:636–673,847–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J E X' J' E' : Endpoint source}
  {C : Segment X J E} {D : Segment X' J' E'} (L : Layout C e r)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4400000 in
/-- Replay the layout on literal selected fields. The only remaining
regularity tests are those of its actual chronological changes. -/
theorem layout_on_same_fields_member {s t : ℕ → ℕ} (ht : StrictMono t)
    (physical : X.SelectedFields X' s) (start : J.SameCalculatedFields J') (final : E.SelectedFields E' t)
    (index : s ∘ D.index = C.index ∘ t)
    (hits : D.Hits) (regular : L.Regular)
    (input : HEq D.input C.input) (map : HEq D.atStart C.atStart)
    (changes : HEq D.changes C.changes) (position : HEq D.retention.position C.retention.position)
    (oldFree : HEq D.oldFree C.oldFree) :
    ∃ M : Layout D e r, HEq M.perm L.perm ∧ HEq M.records L.records ∧ HEq M.exogenous L.exogenous ∧
      HEq M.anchor (L.anchor ∘ t) ∧ HEq M.square (L.square ∘ t) ∧ HEq M.domain (L.domain ∘ t) ∧
      HEq M.output (L.output ∘ t) ∧
      ((∀ j c, D.changes[j]? = some c → D.validChange j c) → M.Regular) := by
  obtain ⟨BX,HX,rfl,_,pointsX,_⟩ := physical
  obtain ⟨BJ,HJ,rfl⟩ := start
  obtain ⟨BE,HE,rfl,_,pointsE,_⟩ := final
  have sameMap := eq_of_heq map
  have sameInput := eq_of_heq input
  have sameChanges := eq_of_heq changes
  have samePosition := eq_of_heq position
  have sameFree := eq_of_heq oldFree
  let M : Layout D e r :=
    { perm := L.perm
      old := fun j => by
        change L.perm (Fin.natAdd (X.n+e) j) = Fin.natAdd E.n (D.oldFree j)
        rw [sameFree]
        exact L.old j
      records := L.records
      exogenous := L.exogenous
      added := fun l => by rw [samePosition]; exact L.added l
      disjoint := L.disjoint
      passive := fun i => by rw [sameChanges]; exact L.passive i
      free_records := fun i j h x hx => by
        change D.atStart x (L.records i) = E.field.freeInput x (Fin.cast D.sameFree j)
        rw [sameMap]
        exact L.free_records i j h x hx
      bounded_records := fun i j h => by
        obtain ⟨f,adm,positive,read⟩ := L.bounded_records i j h
        have adm' : Stage.wellFormed E.slots BE f := by
          unfold Stage.wellFormed at adm ⊢
          rw [pointsE]
          exact PacketFormula.Admissible.comp ht.tendsto_atTop f adm
        refine ⟨f,adm',?_,?_⟩
        · rcases positive with ord | ⟨ok,pos⟩
          · exact Or.inl ord
          · have ok' : (HE.packet f).isSome := by
              change (f.interpret E.slots BE).isSome
              rw [← PacketFormula.interpret_regime_irrel E.slots E.anchors BE f]
              exact ok
            refine Or.inr ⟨ok',?_⟩
            change ((f.interpret E.slots BE).get ok').Positive
            rw [← Stage.interpreted_regime_irrel E.slots E.anchors BE f ok ok']
            exact pos
        · intro x hx
          change D.atStart x (L.records i) = E.history.value f x
          rw [sameMap]
          exact read x hx }
  have anchor (a : ℕ) : M.anchor a = L.anchor (t a) := by
    funext j
    change BE.point a (L.perm (Fin.castAdd X.k j)) = E.anchors.point (t a) (L.perm (Fin.castAdd X.k j))
    rw [pointsE]
    rfl
  have assemble (a : ℕ) : M.assemble a = L.assemble (t a) := by
    funext z j
    change Fin.append z (X.field.freeInput (BX.point (D.index a))) (L.perm.symm j) = _
    rw [pointsX]
    change Fin.append z (X.field.freeInput (X.anchors.point ((s ∘ D.index) a))) (L.perm.symm j) = _
    rw [index]
    rfl
  have square (a : ℕ) : M.square a = L.square (t a) := by
    funext z
    simp only [Layout.square,Layout.physical,assemble,sameInput]
    rfl
  have domain (a : ℕ) : M.domain a = L.domain (t a) := by
    unfold Layout.domain
    rw [assemble]
    rfl
  have output (a : ℕ) : M.output a = L.output (t a) := by
    funext z j
    simp only [Layout.output,Layout.record,assemble,sameMap]
    rfl
  refine ⟨M,HEq.rfl,HEq.rfl,HEq.rfl,heq_of_eq (funext anchor),heq_of_eq (funext square),
    heq_of_eq (funext domain),heq_of_eq (funext output),?_⟩
  intro admitted
  refine ⟨hits,?_,admitted,?_,?_⟩
  · have old := regular.2.1
    unfold Segment.noRestriction at old ⊢
    rw [sameChanges]
    exact old
  · rw [sameChanges]
    exact regular.2.2.2.1.trans (congrArg List.length (List.filter_congr (fun c _ => by cases c <;> rfl)))
  · filter_upwards [ht.tendsto_atTop.eventually regular.2.2.2.2] with a ha
    rw [square,anchor]
    exact ha


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4400000 in
/-- Replay the layout on literal selected fields. The only remaining
regularity tests are those of its actual chronological changes. -/
theorem layout_on_selected_member {s u t : ℕ → ℕ} (ht : StrictMono t)
    (physical : X.SelectedFields X' s) (start : J.SelectedFields J' u) (final : E.SelectedFields E' t)
    (index : s ∘ D.index = C.index ∘ t)
    (hits : D.Hits) (regular : L.Regular)
    (input : HEq D.input C.input) (map : HEq D.atStart C.atStart)
    (changes : HEq D.changes C.changes) (position : HEq D.retention.position C.retention.position)
    (oldFree : HEq D.oldFree C.oldFree) :
    ∃ M : Layout D e r, HEq M.perm L.perm ∧ HEq M.records L.records ∧ HEq M.exogenous L.exogenous ∧
      HEq M.anchor (L.anchor ∘ t) ∧ HEq M.square (L.square ∘ t) ∧ HEq M.domain (L.domain ∘ t) ∧
      HEq M.output (L.output ∘ t) ∧
      ((∀ j c, D.changes[j]? = some c → D.validChange j c) → M.Regular) := by
  obtain ⟨BJ,HJ,eq,_,_,_⟩ := start
  exact L.layout_on_same_fields_member ht physical ⟨BJ,HJ,eq⟩ final index hits regular input map changes position oldFree

set_option backward.isDefEq.respectTransparency false in
/-- The selected square and record maps give the same quantitative
derivative and inverse-record bounds on the selected clock. -/
theorem selected_member_bounds {s : ℕ → ℕ} (physical : X.SelectedFields X' s)
    (M : Layout D e r) (t : ℕ → ℕ) (ht : StrictMono t)
    (anchor : HEq M.anchor (L.anchor ∘ t)) (square : HEq M.square (L.square ∘ t))
    (domain : HEq M.domain (L.domain ∘ t)) (output : HEq M.output (L.output ∘ t))
    {ρ : ℕ → ℝ} {order : ℕ} {powers : Powers} {accuracy : Option ℕ}
    (bounds : L.Bounds ρ order powers accuracy) :
    M.Bounds (ρ ∘ t) order powers accuracy := by
  obtain ⟨_,H,rfl,_,_,_⟩ := physical
  have ha := congrFun (eq_of_heq anchor)
  have hs := congrFun (eq_of_heq square)
  have hd := congrFun (eq_of_heq domain)
  have ho := congrFun (eq_of_heq output)
  obtain ⟨c,a₀,a₁,K,hc,ha₀,ha₁,hK,near⟩ := bounds
  refine ⟨c,a₀,a₁,K,hc,ha₀,ha₁,hK,?_⟩
  filter_upwards [ht.tendsto_atTop.eventually near] with a old
  dsimp only [Function.comp_apply] at *
  rw [ha a,hs a,hd a,ho a]
  obtain ⟨room,room',jets,inv,norm,B,records⟩ := old
  refine ⟨room,room',jets,inv,norm,B,?_⟩
  intro p hp y hy
  have map : M.inverseRecords a B.inverse y = L.inverseRecords (t a) B.inverse y := by
    unfold Layout.inverseRecords
    rw [ho a]
  rw [map]
  exact records p hp y hy

#print axioms layout_on_selected_member
#print axioms selected_member_bounds

end Hilbert16.CleanRoom.Layout
