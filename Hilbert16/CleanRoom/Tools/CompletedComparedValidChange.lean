import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.CompletedCommittedLeaf
import Hilbert16.CleanRoom.Tools.CompletedComparedAdmission
import Hilbert16.CleanRoom.Tools.CompletedReferenceValidChange
import Hilbert16.CleanRoom.Tools.StageCommonAlong
import Hilbert16.Retest.PrefixSupport
/-! # Admission of the retained changes on corresponding fields -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I I' E E' : Endpoint source} {B : Segment X I E} {C : Segment X I' E'}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Corresponding fields admit the original correction and width at
the new position. The actual residual trace depends on the earlier
coordinate changes, so neutral reference steps may have been inserted. -/
theorem validChange_on_compared_positions (j j' : ℕ) {c : Change I.m I.k} {c' : Change I'.m I'.k}
    (old : B.validChange j c) (same : HEq c' c)
    (calculus : Packages.FormulaPacketClosure source)
    {x : ℕ → Space (I.n+I.k)} {t : ℕ → ℕ} (ref : I.ComparedFieldsAt I' x t)
    (shapes : HEq ((C.changes.take j').filterMap Change.shape) ((B.changes.take j).filterMap Change.shape))
    (position : HEq C.retention.position B.retention.position)
    {y : ℕ → Space ((B.stage j).n+(B.stage j).k)} {u : ℕ → ℕ}
    (stage : (B.stage j).ComparedFieldsAt (C.stage j') y u)
    (regime : RegimeAt (B.stage j).field.core y) (additional : C.ReferenceAdmission j' c') :
    C.validChange j' c' := by
  obtain ⟨Tag,Z,W,H,rfl,_,_,_,_⟩ := ref
  obtain rfl := eq_of_heq same
  have priorShape := eq_of_heq shapes
  have pos := eq_of_heq position
  cases c' <;> try exact True.intro
  case thickness b u r =>
    obtain ⟨w,eq,reg⟩ := old
    obtain ⟨w',eq',reg'⟩ := w.regular_on_compared reg calculus stage regime
    exact ⟨w',eq'.trans eq,reg'⟩
  case scaling d b u ν strict l positive v =>
    obtain ⟨corr,w,eq,reg,_⟩ := old
    obtain ⟨w',eq',reg'⟩ := w.regular_on_compared reg calculus stage regime
    exact ⟨corr.on_compared calculus stage regime,w',eq'.trans eq,reg',additional w' (eq'.trans eq) reg'⟩
  case promotion d b p v =>
    obtain ⟨corr,w,ξ,z,eq,eqξ,eqz,reg,_,q,mem,trace⟩ := old
    obtain ⟨w',eq',reg'⟩ := w.regular_on_compared reg calculus stage regime
    have copy {U V : Endpoint source} {y : ℕ → Space (U.n+U.k)} {u : ℕ → ℕ}
        (receipt : U.ComparedFieldsAt V y u) (ξ : Fin (U.n+U.k)) :
        ∃ ξ' : Fin (V.n+V.k), HEq ξ' ξ ∧
          InputPlace.ofIndex (n := V.n) (k := V.k) ξ' = InputPlace.ofIndex (n := U.n) (k := U.k) ξ := by
      obtain ⟨Tag,Z,W,H,rfl,_,_,_,_⟩ := receipt
      exact ⟨ξ,HEq.rfl,rfl⟩
    obtain ⟨ξ',sameξ,place⟩ := copy stage ξ
    obtain ⟨z',samez,_⟩ := copy stage z
    refine ⟨corr.on_compared calculus stage regime,w',ξ',z',eq'.trans eq,sameξ.trans eqξ,samez.trans eqz,reg',
      additional w' ξ' z' (eq'.trans eq) (sameξ.trans eqξ) (samez.trans eqz) reg',q,?_,?_⟩
    · rw [pos]
      exact mem
    · unfold Change.preserves at trace ⊢
      rw [priorShape,place]
      exact trace

set_option backward.isDefEq.respectTransparency false in
/-- The identical grouped prefix supplies the same residual trace. -/
theorem validChange_on_compared_fields (j : ℕ) {c : Change I.m I.k} {c' : Change I'.m I'.k}
    (old : B.validChange j c) (same : HEq c' c) (bound : j ≤ B.changes.length)
    (calculus : Packages.FormulaPacketClosure source)
    {x : ℕ → Space (I.n+I.k)} {t : ℕ → ℕ} (ref : I.ComparedFieldsAt I' x t)
    (changes : HEq (C.changes.take B.changes.length) B.changes)
    (position : HEq C.retention.position B.retention.position)
    {y : ℕ → Space ((B.stage j).n+(B.stage j).k)} {u : ℕ → ℕ}
    (stage : (B.stage j).ComparedFieldsAt (C.stage j) y u)
    (regime : RegimeAt (B.stage j).field.core y) (additional : C.ReferenceAdmission j c') :
    C.validChange j c' := by
  obtain ⟨Tag,Z,W,H,rfl,free,points,time,common⟩ := ref
  have list := eq_of_heq changes
  have prior : C.changes.take j = B.changes.take j := by
    have eq := congrArg (List.take j) list
    rwa [List.take_take,Nat.min_eq_left bound] at eq
  have shapes := congrArg (List.filterMap Change.shape) prior
  exact validChange_on_compared_positions j j old same calculus
    ⟨Tag,Z,W,H,rfl,free,points,time,common⟩ (heq_of_eq shapes) position stage regime additional

set_option backward.isDefEq.respectTransparency false in
/-- At every other retained change the corresponding field receipt
alone is sufficient for its actual admission. -/
theorem validChange_on_compared_independent (j : ℕ) {c : Change I.m I.k} {c' : Change I'.m I'.k}
    (old : B.validChange j c) (same : HEq c' c) (bound : j ≤ B.changes.length)
    (calculus : Packages.FormulaPacketClosure source)
    {x : ℕ → Space (I.n+I.k)} {t : ℕ → ℕ} (ref : I.ComparedFieldsAt I' x t)
    (changes : HEq (C.changes.take B.changes.length) B.changes)
    (position : HEq C.retention.position B.retention.position)
    {y : ℕ → Space ((B.stage j).n+(B.stage j).k)} {u : ℕ → ℕ}
    (stage : (B.stage j).ComparedFieldsAt (C.stage j) y u)
    (regime : RegimeAt (B.stage j).field.core y) (independent : B.ReferenceIndependent j c) :
    C.validChange j c' := by
  apply validChange_on_compared_fields j old same bound calculus ref changes position stage regime
  obtain ⟨Tag,Z,W,H,rfl,_,_,_,_⟩ := ref
  obtain rfl := eq_of_heq same
  have list := eq_of_heq changes
  have priorList : C.changes.take j = B.changes.take j := by
    have eq := congrArg (List.take j) list
    rwa [List.take_take,Nat.min_eq_left bound] at eq
  cases c' <;> try exact True.intro
  case scaling => exact False.elim independent
  case promotion =>
    intro w ξ z eqWidth eqξ eqz reg atFirst
    apply False.elim
    apply independent
    unfold structuralIndex at atFirst ⊢
    rwa [priorList] at atFirst

#print axioms validChange_on_compared_positions
#print axioms validChange_on_compared_fields
#print axioms validChange_on_compared_independent

end Hilbert16.CleanRoom.Segment
