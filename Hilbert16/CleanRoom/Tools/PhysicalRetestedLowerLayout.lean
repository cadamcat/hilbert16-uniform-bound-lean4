import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.PhysicalRetestedLowerReplay
import Hilbert16.CleanRoom.Tools.RegimeIndependentAdmissibility
import Hilbert16.CleanRoom.Tools.RegimeIndependentCalculation
import Hilbert16.CleanRoom.Tools.RegimeIndependentStore
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.Retest.PrefixSupport
/-! # The layout on the paired physical and refined reference charts -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X X' I I' E E' : Endpoint source}
  {B : Segment X I E} {C : Segment X' I' E'}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The replayed segment carries the very same recorded and exogenous
coordinate layout. Its square and record maps on every independent
input tuple agree on the selected completed clock. In particular its
regularity test is inherited once the actual change admission tests
of the replay have been paid. -/
theorem completed_paired_replay (L : Layout B e r) (regular : L.Regular)
    (calculus : Packages.FormulaPacketClosure source) (t : ℕ → ℕ) (ht : StrictMono t)
    {u : ℕ → ℕ} (physical : X.SelectedFields X' u)
    {x : ℕ → Space (I.n+I.k)} {s : ℕ → ℕ} (ref : I.FieldsAt I' x s)
    (sel : E.SelectedFields E' t) (hits : C.Hits) (idx : u ∘ C.index = B.index ∘ t)
    (input : HEq C.input B.input) (map : HEq C.atStart B.atStart)
    (changes : HEq C.changes B.changes) (position : HEq C.retention.position B.retention.position)
    (oldFree : HEq C.oldFree B.oldFree) :
    ∃ L' : Layout C e r, HEq L'.perm L.perm ∧ HEq L'.records L.records ∧ HEq L'.exogenous L.exogenous ∧
      HEq L'.anchor (L.anchor ∘ t) ∧ HEq L'.square (L.square ∘ t) ∧
      HEq L'.output (L.output ∘ t) ∧ HEq L'.domain (L.domain ∘ t) ∧
      ((∀ j c, C.changes[j]? = some c → C.validChange j c) → L'.Regular) := by
  obtain ⟨BX,HX,rfl,_,readX,clockX⟩ := physical
  obtain ⟨BI,HI,rfl,_,readI,clockI⟩ := ref
  obtain ⟨BE,HE,rfl,_,readE,clockE⟩ := sel
  have sameMap := eq_of_heq map
  have sameInput := eq_of_heq input
  have sameChanges := eq_of_heq changes
  have samePosition := eq_of_heq position
  have sameFree := eq_of_heq oldFree
  let L' : Layout C e r :=
    { perm := L.perm
      old := fun j => by
        change L.perm (Fin.natAdd (X.n+e) j) = Fin.natAdd E.n (C.oldFree j)
        rw [sameFree]
        exact L.old j
      records := L.records
      exogenous := L.exogenous
      added := fun l => by rw [samePosition]; exact L.added l
      disjoint := L.disjoint
      passive := fun i => by rw [sameChanges]; exact L.passive i
      free_records := fun i j h x hx => by
        change C.atStart x (L.records i) = E.field.freeInput x (Fin.cast C.sameFree j)
        rw [sameMap]
        exact L.free_records i j h x hx
      bounded_records := fun i j h => by
        obtain ⟨f,adm,positive,read⟩ := L.bounded_records i j h
        have adm' := E.history.admissible_reanchor calculus BE f adm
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
          change C.atStart x (L.records i) = E.history.value f x
          rw [sameMap]
          exact read x hx }
  have anchor (a : ℕ) : L'.anchor a = L.anchor (t a) := by
    funext j
    change BE.point a (L.perm (Fin.castAdd X.k j)) = E.anchors.point (t a) (L.perm (Fin.castAdd X.k j))
    rw [readE]
    rfl
  have assemble (a : ℕ) : L'.assemble a = L.assemble (t a) := by
    funext z j
    change Fin.append z (X.field.freeInput (BX.point (C.index a))) (L.perm.symm j) = _
    rw [readX]
    have clock := congrFun idx a
    change u (C.index a) = B.index (t a) at clock
    change Fin.append z (X.field.freeInput (X.anchors.point (u (C.index a)))) (L.perm.symm j) = _
    rw [clock]
    rfl
  have square (a : ℕ) : L'.square a = L.square (t a) := by
    funext z
    simp only [Layout.square,Layout.physical,assemble,sameInput]
    rfl
  have output (a : ℕ) : L'.output a = L.output (t a) := by
    funext z j
    simp only [Layout.output,Layout.record,assemble,sameMap]
    rfl
  have domain (a : ℕ) : L'.domain a = L.domain (t a) := by
    unfold Layout.domain
    rw [assemble]
    rfl
  refine ⟨L',HEq.rfl,HEq.rfl,HEq.rfl,heq_of_eq (funext anchor),heq_of_eq (funext square),
    heq_of_eq (funext output),heq_of_eq (funext domain),?_⟩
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

#print axioms completed_paired_replay

end Hilbert16.CleanRoom.Layout
