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
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedChangeStages
import Hilbert16.CleanRoom.Tools.CompletedHistoryReplay
import Hilbert16.CleanRoom.Tools.CompletedReferenceAdmission
import Hilbert16.Retest.PrefixSupport
/-! # The change admission tests on the completed reference replay -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I I' E E' : Endpoint source}
  {B : Segment X I E} {C : Segment X I' E'}

/-- The two admission clauses which concern the actual new reference
regime and its center calculation. The other clauses are determined
by the fixed fields and the retained structural list. -/
def ReferenceAdmission (C : Segment X I' E') (j : ℕ) (c : Change I'.m I'.k) : Prop :=
  let U := C.stage j
  match c with
  | .scaling (n := n) d _ _ ν strict l _ v =>
      let raw : Width d (n+1) I'.m I'.k := ⟨ν,strict,.const 1⟩
      ∀ w : StageWidth U, HEq w (raw.corrected v) → w.Regular U → CenterScale U w.exponent l
  | .promotion (n := n) d _ p v =>
      ∀ (w : StageWidth U) (ξ z : Fin (U.n+U.k)),
        HEq w (p.width.corrected (d := d) v) → HEq ξ p.directSlot →
        HEq z (Fin.castAdd I'.k (Fin.last n)) → w.Regular U → C.structuralIndex j = 0 →
        ResidualChain p C.retention U w ξ True ∧ LogSensitivity U w ξ z (if v.isSome then 1/2 else 1)
  | _ => True

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every other change admission clause transfers to an exact
same-field replay. Width and correction units retain their germ,
and a consumed residual has its old trace through the identical
ordered list from the same added reference position. -/
theorem validChange_on_completed_fields (j : ℕ) {c : Change I.m I.k} {c' : Change I'.m I'.k}
    (old : B.validChange j c) (same : HEq c' c)
    (calculus : Packages.FormulaPacketClosure source)
    {x : ℕ → Space (I.n+I.k)} {t : ℕ → ℕ} (ref : I.FieldsAt I' x t)
    (changes : HEq C.changes B.changes) (position : HEq C.retention.position B.retention.position)
    {y : ℕ → Space ((B.stage j).n+(B.stage j).k)} {u : ℕ → ℕ}
    (stage : (B.stage j).FieldsAt (C.stage j) y u)
    (additional : C.ReferenceAdmission j c') : C.validChange j c' := by
  obtain ⟨W,H,rfl,_,_,_⟩ := ref
  obtain rfl := eq_of_heq same
  have list := eq_of_heq changes
  have pos := eq_of_heq position
  cases c' <;> try exact True.intro
  case thickness b u r =>
    obtain ⟨w,eq,reg⟩ := old
    obtain ⟨w',eq',reg'⟩ := w.regular_on_fields reg calculus stage
    exact ⟨w',eq'.trans eq,reg'⟩
  case scaling d b u ν strict l positive v =>
    obtain ⟨corr,w,eq,reg,_⟩ := old
    obtain ⟨w',eq',reg'⟩ := w.regular_on_fields reg calculus stage
    exact ⟨corr.on_fields calculus stage,w',eq'.trans eq,reg',additional w' (eq'.trans eq) reg'⟩
  case promotion d b p v =>
    obtain ⟨corr,w,ξ,z,eq,eqξ,eqz,reg,_,q,mem,trace⟩ := old
    obtain ⟨w',eq',reg'⟩ := w.regular_on_fields reg calculus stage
    have copy {U V : Endpoint source} {y : ℕ → Space (U.n+U.k)} {u : ℕ → ℕ}
        (receipt : U.FieldsAt V y u) (ξ : Fin (U.n+U.k)) :
        ∃ ξ' : Fin (V.n+V.k), HEq ξ' ξ ∧
          InputPlace.ofIndex (n := V.n) (k := V.k) ξ' = InputPlace.ofIndex (n := U.n) (k := U.k) ξ := by
      obtain ⟨W,H,rfl,_,_,_⟩ := receipt
      exact ⟨ξ,HEq.rfl,rfl⟩
    obtain ⟨ξ',sameξ,place⟩ := copy stage ξ
    obtain ⟨z',samez,_⟩ := copy stage z
    refine ⟨corr.on_fields calculus stage,w',ξ',z',eq'.trans eq,sameξ.trans eqξ,samez.trans eqz,reg',
      additional w' ξ' z' (eq'.trans eq) (sameξ.trans eqξ) (samez.trans eqz) reg',q,?_,?_⟩
    · rw [pos]
      exact mem
    · rw [list,place]
      exact trace

#print axioms validChange_on_completed_fields

end Hilbert16.CleanRoom.Segment
