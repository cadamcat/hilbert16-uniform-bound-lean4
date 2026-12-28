import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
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
/-! # The literal layout at a corresponding independent boundary -/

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
/-- The actual same-field replay of a prefix carries exactly its
coordinate layout even if the prefix anchors are not themselves the
final physical hits. -/
theorem paired_fields_copy (L : Layout B e r)
    (calculus : Packages.FormulaPacketClosure source)
    {u : ℕ → ℕ} (physical : X.SelectedFields X' u)
    {x : ℕ → Space (I.n+I.k)} {s : ℕ → ℕ} (ref : I.FieldsAt I' x s)
    {y : ℕ → Space (E.n+E.k)} {t : ℕ → ℕ} (last : E.FieldsAt E' y t)
    (map : HEq C.atStart B.atStart) (changes : HEq C.changes B.changes)
    (position : HEq C.retention.position B.retention.position) (oldFree : HEq C.oldFree B.oldFree) :
    ∃ L' : Layout C e r, HEq L'.perm L.perm ∧ HEq L'.records L.records ∧ HEq L'.exogenous L.exogenous := by
  obtain ⟨BX,HX,rfl,_,readX,clockX⟩ := physical
  obtain ⟨BI,HI,rfl,_,readI,clockI⟩ := ref
  obtain ⟨BE,HE,rfl,_,readE,clockE⟩ := last
  have sameMap := eq_of_heq map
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
  exact ⟨L',HEq.rfl,HEq.rfl,HEq.rfl⟩

#print axioms paired_fields_copy

end Hilbert16.CleanRoom.Layout
