import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionPhysicalMemberReplay
import Hilbert16.CleanRoom.Tools.PromotionSelectedChangeAdmission
import Hilbert16.CleanRoom.Tools.PromotionSelectedMemberLayout
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # The regular selected layout of the physical member

The replay receipts identify every grouped boundary with the
selected original stage. Its literal change list retains regularity
once the selected scaling-center witnesses are supplied.
Source: `05-elimination.tex:636–673,750–766,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J E X' J' E' : Endpoint source}
  {C : Segment X J E} {D : Segment X' J' E'}

set_option backward.isDefEq.respectTransparency false in
/-- The selected literal stages at the grouped change boundaries
are among the complete chronological replay receipts. -/
theorem selected_change_receipt {s : ℕ → ℕ} (start : J.SelectedFields J' s)
    (changes : HEq D.changes C.changes)
    (stages : ∀ j ≤ (E.instructions.drop J.path.length).length, ∃ t : ℕ → ℕ, StrictMono t ∧
      (E.atStep (J.path.length+j)).SelectedFields (E'.atStep (J'.path.length+j)) t)
    (j : ℕ) {c : Change J'.m J'.k} (read : D.changes[j]? = some c) :
    ∃ c₀ : Change J.m J.k, C.changes[j]? = some c₀ ∧ HEq c c₀ ∧
      ∃ t : ℕ → ℕ, StrictMono t ∧ (C.stage j).SelectedFields (D.stage j) t := by
  obtain ⟨_,HJ,rfl,_,_,_⟩ := start
  have list := eq_of_heq changes
  rw [list] at read
  let a := ((C.changes.take j).flatMap Change.instructions).length
  have bound := C.boundary_le j
  change J.instructions.length + a ≤ E.path.length at bound
  have le : a ≤ (E.instructions.drop J.path.length).length := by
    simp only [List.length_drop,Endpoint.instructions,List.length_map] at bound ⊢
    omega
  obtain ⟨t,ht,selected⟩ := stages a le
  have old : C.stage j = E.atStep (J.path.length+a) := by
    unfold Segment.stage Segment.boundary
    change E.atStep (J.instructions.length+a) = _
    rw [show J.instructions.length = J.path.length from List.length_map _]
  have new : D.stage j = E'.atStep (HJ.endpoint.path.length+a) := by
    unfold Segment.stage Segment.boundary
    rw [list]
    change E'.atStep (HJ.endpoint.instructions.length+a) = _
    rw [show HJ.endpoint.instructions.length = HJ.endpoint.path.length from List.length_map _]
  exact ⟨c,read,HEq.rfl,t,ht,by rwa [old,new]⟩

#print axioms selected_change_receipt

end Hilbert16.CleanRoom.Segment

namespace Hilbert16.CleanRoom.InductionCases
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Z J E : Endpoint source} {i : Fin (X.d+1)} {p : ℕ} {j : Fin (Z.d+1)} {l : ℕ}
  {idx : ℕ → ℕ} {w : ℕ → ℝ} {C : Segment Z J E}
  {Start : ∀ {U V : Endpoint source}, Retention U V → Prop} (R : ProjectedPhysicalMemberWith C Start i p j l idx w) (L : Layout C e r)


/-- The selected member retains the full selected layout and its
regularity, using only the actual selected derivative-center
witnesses for its scaling operations. -/
theorem ProjectedPhysicalMemberWith.selected_layout (regular : L.Regular)
    (scale : ∀ a c, R.member.changes[a]? = some c → R.member.SelectedScalingAdmission a c) :
    ∃ M : Layout R.member e r, M.Regular ∧
      HEq M.perm L.perm ∧ HEq M.records L.records ∧ HEq M.exogenous L.exogenous ∧
      HEq M.anchor (L.anchor ∘ (R.a ∘ R.t)) ∧ HEq M.square (L.square ∘ (R.a ∘ R.t)) ∧
      HEq M.domain (L.domain ∘ (R.a ∘ R.t)) ∧ HEq M.output (L.output ∘ (R.a ∘ R.t)) := by
  have idx : R.center.selection ∘ R.member.index = C.index ∘ (R.a ∘ R.t) := by
    rw [R.centerClock,R.clock]
    rfl
  obtain ⟨M,perm,records,exo,anchor,square,domain,output,admission⟩ :=
    L.layout_on_selected_member (R.strictA.comp R.strictT) R.center.fields R.lowerFields R.finalFields
      idx R.hits regular R.inputMap R.startMap R.changes R.positions R.free
  have stage (a : ℕ) (hj : a ≤ (E.instructions.drop J.path.length).length) :
      ∃ t : ℕ → ℕ, StrictMono t ∧
        (E.atStep (J.path.length+a)).SelectedFields (R.final.atStep (R.lower.path.length+a)) t := by
    obtain ⟨t,ht,sel,_⟩ := R.stages a hj
    exact ⟨t,ht,sel⟩
  have valid (a : ℕ) (c : Change R.lower.m R.lower.k) (read : R.member.changes[a]? = some c) :
      R.member.validChange a c := by
    obtain ⟨c₀,old,same,t,ht,selected⟩ := Segment.selected_change_receipt R.lowerFields R.changes stage a read
    exact Segment.validChange_on_selected_member a (regular.2.2.1 a c₀ old) same
      R.center.fields R.lowerFields selected ht R.changes R.positions R.nodes R.retainedFree (scale a c read)
  exact ⟨M,admission valid,perm,records,exo,anchor,square,domain,output⟩

/-- The selected literal member retains the full selected layout and its
regularity. -/
theorem ProjectedPhysicalMember.selected_layout (M : ProjectedPhysicalMember C i p j l idx w) (regular : L.Regular)
    (scale : ∀ a c, M.member.changes[a]? = some c → M.member.SelectedScalingAdmission a c) :
    ∃ N : Layout M.member e r, N.Regular ∧
      HEq N.perm L.perm ∧ HEq N.records L.records ∧ HEq N.exogenous L.exogenous ∧
      HEq N.anchor (L.anchor ∘ (M.a ∘ M.t)) ∧ HEq N.square (L.square ∘ (M.a ∘ M.t)) ∧
      HEq N.domain (L.domain ∘ (M.a ∘ M.t)) ∧ HEq N.output (L.output ∘ (M.a ∘ M.t)) :=
  ProjectedPhysicalMemberWith.selected_layout M L regular scale

#print axioms ProjectedPhysicalMemberWith.selected_layout
#print axioms ProjectedPhysicalMember.selected_layout

namespace PromotionCall

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  {Q : PromotionCall origin} {J E : Endpoint origin.prepared} {C : Segment Q.Z J E}
  {Start : ∀ {U V : Endpoint origin.prepared}, Retention U V → Prop} (R : Q.PhysicalMemberReplay C Start) (L : Layout C e r)

theorem PhysicalMemberReplay.selected_layout (regular : L.Regular)
    (scale : ∀ j c, R.member.changes[j]? = some c → R.member.SelectedScalingAdmission j c) :
    ∃ M : Layout R.member e r, M.Regular ∧
      HEq M.perm L.perm ∧ HEq M.records L.records ∧ HEq M.exogenous L.exogenous ∧
      HEq M.anchor (L.anchor ∘ (R.a ∘ R.t)) ∧ HEq M.square (L.square ∘ (R.a ∘ R.t)) ∧
      HEq M.domain (L.domain ∘ (R.a ∘ R.t)) ∧ HEq M.output (L.output ∘ (R.a ∘ R.t)) := ProjectedPhysicalMemberWith.selected_layout R L regular scale

#print axioms PhysicalMemberReplay.selected_layout

end PromotionCall
end Hilbert16.CleanRoom.InductionCases
