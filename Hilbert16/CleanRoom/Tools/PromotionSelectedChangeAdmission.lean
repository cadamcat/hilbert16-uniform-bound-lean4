import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PromotionSelectedAdmission
import Hilbert16.CleanRoom.Tools.PromotionSelectedResidualChain
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.Retest.PrefixSupport
/-! # The change admission on the literal selected member

The actual selected fields retain all unit and correction tests,
and the single residual chain keeps the same inserted coordinates.
A scaling additionally reads its stored derivative-center
construction. Source: `05-elimination.tex:295–332,636–673,750–766`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J E X' J' E' : Endpoint source}
  {C : Segment X J E} {D : Segment X' J' E'}

/-- The geometric witness required for a scaling after replaying
the selected member. It identifies the actual derivative-center
calculation on the replayed history. -/
def SelectedScalingAdmission (D : Segment X' J' E') (j : ℕ) (c : Change J'.m J'.k) : Prop :=
  match c with
  | .scaling (n := n) d _ _ ν strict l _ v =>
      let raw : Width d (n+1) J'.m J'.k := ⟨ν,strict,.const 1⟩
      ∀ w : StageWidth (D.stage j), HEq w (raw.corrected v) → CenterScale (D.stage j) w.exponent l
  | _ => True

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5500000 in
/-- Every change admission other than the actual scaling-center
witness is read directly from the selected fields and unchanged
retained structural list. -/
theorem validChange_on_selected_member (j : ℕ) {c : Change J.m J.k} {c' : Change J'.m J'.k}
    (valid : C.validChange j c) (same : HEq c' c)
    {s u t : ℕ → ℕ} (physical : X.SelectedFields X' s) (start : J.SelectedFields J' u)
    (stage : (C.stage j).SelectedFields (D.stage j) t) (ht : StrictMono t)
    (changes : HEq D.changes C.changes) (position : HEq D.retention.position C.retention.position)
    (node : HEq D.retention.node C.retention.node) (free : HEq D.retention.free C.retention.free)
    (scale : D.SelectedScalingAdmission j c') :
    D.validChange j c' := by
  have physicalCopy := physical
  have startCopy := start
  obtain ⟨_,_,rfl,_,_,_⟩ := physical
  obtain ⟨_,_,rfl,_,_,_⟩ := start
  have eq : c' = c := eq_of_heq same
  subst c'
  have list := eq_of_heq changes
  have pos := eq_of_heq position
  have index : D.structuralIndex j = C.structuralIndex j := by unfold Segment.structuralIndex; rw [list]
  cases c <;> try exact True.intro
  case thickness b u floor =>
    obtain ⟨w,eq,reg⟩ := valid
    obtain ⟨v,same,reg'⟩ := w.regular_on_selected_fields reg stage ht
    exact ⟨v,same.trans eq,reg'⟩
  case scaling d b u ν strict l positive v =>
    obtain ⟨corr,w,eq,reg,_⟩ := valid
    obtain ⟨w',same,reg'⟩ := w.regular_on_selected_fields reg stage ht
    exact ⟨corr.on_selected_fields stage ht,w',same.trans eq,reg',scale w' (same.trans eq)⟩
  case promotion d b p v =>
    obtain ⟨corr,w,ξ,z,eq,eqξ,eqz,reg,chain,q,mem,trace⟩ := valid
    obtain ⟨w',same,reg'⟩ := w.regular_on_selected_fields reg stage ht
    have copy {U V : Endpoint source} {t : ℕ → ℕ}
        (sel : U.SelectedFields V t) (ξ : Fin (U.n+U.k)) :
        ∃ ξ' : Fin (V.n+V.k), HEq ξ' ξ ∧
          InputPlace.ofIndex (n := V.n) (k := V.k) ξ' = InputPlace.ofIndex (n := U.n) (k := U.k) ξ := by
      obtain ⟨_,_,rfl,_,_,_⟩ := sel
      exact ⟨ξ,HEq.rfl,rfl⟩
    obtain ⟨ξ',sameξ,place⟩ := copy stage ξ
    obtain ⟨z',samez,_⟩ := copy stage z
    refine ⟨corr.on_selected_fields stage ht,w',ξ',z',same.trans eq,sameξ.trans eqξ,samez.trans eqz,reg',?_,q,?_,?_⟩
    · intro first
      have h := chain (index ▸ first)
      exact ⟨h.1.on_selected_fields physicalCopy startCopy stage ht node free HEq.rfl same sameξ,
        h.2.on_selected_fields stage ht same sameξ samez⟩
    · rw [pos]
      exact mem
    · rw [list,place]
      exact trace

#print axioms validChange_on_selected_member

end Hilbert16.CleanRoom.Segment
