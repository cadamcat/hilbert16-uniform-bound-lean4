import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.RetentionEmbedded
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.FixedRegularMatchedCut
import Hilbert16.CleanRoom.Tools.FormulaThroughCharges
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
/-! # The initial coordinate readings on a completed regular retest

Each old ordinary coordinate stored in the original active list is
read by the same matched output slot. The extra ordinary coordinates
are passive in every regular change. All initial scalar slots survive
as slots of the completed chart. Source: `05-elimination.tex:48–58,
84–98,254–269,636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W J K U : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- The actual completed chart has formula readings for every old
independent ordinary input. No monomial has to be introduced in these
readings. -/
theorem retested_ordinary_formulas (B : Segment X X W) (plain : B.Plain)
    (stored : B.earlier.StoresOrdinary) (Q : Segment X J U) (S : Segment W K U)
    (hits : S.Hits) (pass : Q.retention.Passive) (dim : J.n = U.n)
    (keep : ∀ a < J.n-X.n, ∀ sh ∈ Q.shape, sh.keeps (.ordinary a) (.ordinary a))
    (map : ∀ x ∈ U.field.core.realDomain, Q.input x = B.input (S.input x)) :
    ∃ ord : Fin J.n → U.Expression,
      (∀ j, (∃ i : Fin (U.d+1), ord j = .base i) ∨ (∃ i : Fin U.n, ord j = .ordinary i)) ∧
      ∀ j x, x ∈ U.field.core.realDomain → U.history.value (ord j) x = Q.atStart x (Fin.castAdd J.k j) := by
  classical
  have each (j : Fin J.n) : ∃ f : U.Expression,
      ((∃ i : Fin (U.d+1), f = .base i) ∨ (∃ i : Fin U.n, f = .ordinary i)) ∧
      ∀ x ∈ U.field.core.realDomain, U.history.value f x = Q.atStart x (Fin.castAdd J.k j) := by
    by_cases old : j ∈ range Q.retention.ordinary
    · obtain ⟨i,rfl⟩ := old
      obtain ⟨slot,read⟩ := stored i
      let a := S.outputSlot slot hits.slots
      refine ⟨.base a,Or.inl ⟨a,rfl⟩,fun x hx => ?_⟩
      change (U.slots a).value x = Q.atStart x (Fin.castAdd J.k (Q.retention.ordinary i))
      rw [hits.values slot x hx,read _ (hits.inside hx)]
      change B.atStart (S.input x) (Fin.castAdd X.k i) = _
      rw [← plain.input,← map x hx]
      change Q.retention.project (Q.atStart x) (Fin.castAdd X.k i) = _
      rw [Retention.project,Fin.append_left]
    · let i := Fin.cast dim j
      have early := (pass.ordinary_not_range j).mp old
      have trace : Change.preserves Q.changes (InputPlace.ofIndex (Fin.castAdd J.k j))
          (InputPlace.ofIndex (Fin.castAdd U.k i)) := by
        rw [InputPlace.ofIndex_left,InputPlace.ofIndex_left]
        change Change.preserves Q.changes (.ordinary j.val) (.ordinary j.val)
        exact Change.preserves_of_each _ _ (keep _ early)
      exact ⟨.ordinary i,Or.inr ⟨i,rfl⟩,fun x _ => (Q.read_retained trace x).symm⟩
  choose ord form values using each
  exact ⟨ord,form,values⟩

/-- All scalar inputs of the initial chart, including those introduced
by the realization, keep their exact reading on the completed chart. -/
theorem initial_slot_formulas (Q : Segment X J U) :
    ∃ base : Fin (J.d+1) → U.Expression,
      (∀ i, ∃ j : Fin (U.d+1), j.val = i.val ∧ base i = .base j) ∧
      ∀ i x, x ∈ U.field.core.realDomain → U.history.value (base i) x = (J.slots i).value (Q.atStart x) := by
  let read (i : Fin (J.d+1)) := Fin.castLE (Nat.succ_le_succ Q.earlier.d_le) i
  exact ⟨fun i => .base (read i),fun i => ⟨read i,rfl,rfl⟩,
    fun i x hx => Q.earlier.slot i (read i) rfl x hx⟩

#print axioms retested_ordinary_formulas
#print axioms initial_slot_formulas

end Hilbert16.CleanRoom.Segment
