import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ProjectedPhysicalCenter
import Hilbert16.CleanRoom.Tools.PromotionCaseAssembly
import Hilbert16.CleanRoom.Tools.PromotionPhysicalMemberReplay
import Hilbert16.CleanRoom.Tools.PromotionScalingAsThickness
import Hilbert16.CleanRoom.Tools.PromotionSelectedAdmission
import Hilbert16.CleanRoom.Tools.PromotionSelectedChangeAdmission
import Hilbert16.CleanRoom.Tools.PromotionSelectedLayoutAdmission
import Hilbert16.CleanRoom.Tools.PromotionSelectedMemberLayout
import Hilbert16.CleanRoom.Tools.PromotionSelectedNonScaling
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
import Hilbert16.Retest.PrefixSupport
/-! # The selected regular layout using power-one thicknesses

In the visible lift the lower member is a completed chart. Its
numerical bounds and actual coordinate maps are unchanged when its
scalings are written as their power-one thickness equations. Source:
`05-elimination.tex:636–673,750–766,838–858`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

namespace Change
variable {m k : ℕ}

theorem asThickness_restrict (c : Change m k) (l : ℕ) : c.asThickness = .restrict l ↔ c = .restrict l := by
  cases c <;> simp [asThickness]

theorem asThickness_promotionCount (cs : List (Change m k)) :
    ((cs.map asThickness).filter (fun c => match c with | .promotion .. => true | _ => false)).length =
      (cs.filter (fun c => match c with | .promotion .. => true | _ => false)).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp_all [asThickness]

end Change

namespace Segment
variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J E X' J' E' : Endpoint source} {C : Segment X J E} (D : Segment X' J' E')

set_option backward.isDefEq.respectTransparency false in
/-- An admitted change retains its admission in the power-one
thickness representation. Promotions preserve their residual trace. -/
theorem validChange_asThickness (j : ℕ) (c : Change J'.m J'.k) (valid : D.validChange j c) :
    D.asThickness.validChange j c.asThickness := by
  unfold Segment.validChange at valid ⊢
  rw [D.asThickness_stage]
  cases c <;> try exact valid
  case scaling d b u ν strict l positive v =>
    obtain ⟨_,w,eq,reg,_⟩ := valid
    exact ⟨w,eq,reg⟩
  case promotion d b p v =>
    obtain ⟨corr,w,ξ,z,eq,eqξ,eqz,reg,chain,q,fresh,trace⟩ := valid
    refine ⟨corr,w,ξ,z,eq,eqξ,eqz,reg,fun first => chain ((D.asThickness_structuralIndex j) ▸ first),q,fresh,?_⟩
    change Change.preserves ((D.changes.map Change.asThickness).take j) _ _
    rw [← List.map_take]
    exact (Change.asThickness_preserves_list _ _ _).mpr trace

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5500000 in
/-- A literal selected change is admitted in its thickness
representation. The scaling witness is unnecessary because the
new list uses its already admitted corrected analytic width. -/
theorem validChange_grouped_on_selected_member (j : ℕ) {c : Change J.m J.k} {c' : Change J'.m J'.k}
    (valid : C.validChange j c) (same : HEq c' c)
    {s u t : ℕ → ℕ} (physical : X.SelectedFields X' s) (start : J.SelectedFields J' u)
    (stage : (C.stage j).SelectedFields (D.stage j) t) (ht : StrictMono t)
    (changes : HEq D.changes C.changes) (position : HEq D.retention.position C.retention.position)
    (node : HEq D.retention.node C.retention.node) (free : HEq D.retention.free C.retention.free) :
    D.asThickness.validChange j c'.asThickness := by
  by_cases h : c'.NotScaling
  · exact D.validChange_asThickness j c' (Segment.validChange_on_selected_member j valid same physical start stage ht
      changes position node free (D.selectedScaling_of_nonScaling j (c := c') h))
  obtain ⟨_,_,rfl,_,_,_⟩ := start
  have same' : c' = c := eq_of_heq same
  subst c'
  cases c <;> try exact (h trivial).elim
  case scaling d b u ν strict l positive v =>
    obtain ⟨_,w,eq,reg,_⟩ := valid
    obtain ⟨w',eq',reg'⟩ := w.regular_on_selected_fields reg stage ht
    unfold Segment.validChange
    rw [D.asThickness_stage]
    exact ⟨w',eq'.trans eq,reg'⟩

end Segment

namespace Layout
variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J E X' J' E' : Endpoint source} {C : Segment X J E} {D : Segment X' J' E'}
  (L : Layout C e r) (L₀ : Layout D e r)

set_option backward.isDefEq.respectTransparency false in
/-- The selected square's invertibility and promotion count are the
same in the thickness representation of any literal selected chart. -/
theorem regular_asThickness_selected {u v t : ℕ → ℕ} (ht : StrictMono t)
    (physical : X.SelectedFields X' u) (start : J.SelectedFields J' v)
    (final : E.SelectedFields E' t) (hits : D.Hits) (regular : L.Regular)
    (changes : HEq D.changes C.changes)
    (anchor : HEq L₀.anchor (L.anchor ∘ t)) (square : HEq L₀.square (L.square ∘ t))
    (valid : ∀ j c, D.asThickness.changes[j]? = some c → D.asThickness.validChange j c) :
    L₀.asThickness.Regular := by
  obtain ⟨_,HJ,rfl,_,_,_⟩ := start
  obtain ⟨_,HX,rfl,_,_,_⟩ := physical
  obtain ⟨_,HE,rfl,_,_,_⟩ := final
  have list := eq_of_heq changes
  refine ⟨D.asThickness_hits hits,?_,valid,?_,?_⟩
  · intro l h
    change Change.restrict l ∈ D.changes.map Change.asThickness at h
    obtain ⟨c,mem,eq⟩ := List.mem_map.mp h
    have read := (Change.asThickness_restrict c l).mp eq
    rw [read,list] at mem
    exact regular.2.1 l mem
  · simp only [Segment.asThickness,list]
    rw [regular.2.2.2.1]
    symm
    rw [List.filter_map, List.length_map]
    apply congrArg List.length
    apply congrArg (fun f => C.changes.filter f)
    funext c
    cases c <;> rfl
  · filter_upwards [ht.tendsto_atTop.eventually regular.2.2.2.2] with a ha
    change (fderiv ℝ (L₀.square a) (L₀.anchor a)).IsInvertible
    rw [congrFun (eq_of_heq square) a,congrFun (eq_of_heq anchor) a]
    exact ha

end Layout

namespace InductionCases.PromotionCall
variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  {Q : PromotionCall origin} {J E : Endpoint origin.prepared} {C : Segment Q.Z J E}
  {Start : ∀ {U V : Endpoint origin.prepared}, Retention U V → Prop} (M : Q.PhysicalMemberReplay C Start) (L : Layout C e r)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- On the selected completed lower member, all actual changes admit
a regular layout, using the power-one thickness representations of
scalings. The square, records, domain and output remain identical. -/
theorem PhysicalMemberReplay.grouped_layout (regular : L.Regular) :
    ∃ L' : Layout M.member e r, L'.asThickness.Regular ∧
      HEq L'.perm L.perm ∧ HEq L'.records L.records ∧ HEq L'.exogenous L.exogenous ∧
      HEq L'.anchor (L.anchor ∘ (M.a ∘ M.t)) ∧ HEq L'.square (L.square ∘ (M.a ∘ M.t)) ∧
      HEq L'.domain (L.domain ∘ (M.a ∘ M.t)) ∧ HEq L'.output (L.output ∘ (M.a ∘ M.t)) := by
  have idx : M.center.selection ∘ M.member.index = C.index ∘ (M.a ∘ M.t) := by
    rw [M.centerClock,M.clock]
    rfl
  obtain ⟨L₀,perm,records,exo,anchor,square,domain,output,_⟩ :=
    L.layout_on_selected_member (M.strictA.comp M.strictT) M.center.fields M.lowerFields M.finalFields
      idx M.hits regular M.inputMap M.startMap M.changes M.positions M.free
  have stage (j : ℕ) (hj : j ≤ (E.instructions.drop J.path.length).length) :
      ∃ s : ℕ → ℕ, StrictMono s ∧
        (E.atStep (J.path.length+j)).SelectedFields (M.final.atStep (M.lower.path.length+j)) s := by
    obtain ⟨t,ht,selected,_⟩ := M.stages j hj
    exact ⟨t,ht,selected⟩
  have valid (j : ℕ) (c : Change M.lower.m M.lower.k) (read : M.member.asThickness.changes[j]? = some c) :
      M.member.asThickness.validChange j c := by
    change (M.member.changes.map Change.asThickness)[j]? = some c at read
    rw [List.getElem?_map] at read
    cases e : M.member.changes[j]? with
    | none => rw [e] at read; cases read
    | some c' =>
      rw [e] at read
      obtain rfl : c = c'.asThickness := Option.some.inj read.symm
      obtain ⟨c₀,old,same,t,ht,selected⟩ := Segment.selected_change_receipt M.lowerFields M.changes stage j e
      exact Segment.validChange_grouped_on_selected_member M.member j (regular.2.2.1 j c₀ old) same
        M.center.fields M.lowerFields selected ht M.changes M.positions M.nodes M.retainedFree
  have ready := L.regular_asThickness_selected L₀ (M.strictA.comp M.strictT) M.center.fields M.lowerFields M.finalFields
    M.hits regular M.changes anchor square valid
  exact ⟨L₀,ready,perm,records,exo,anchor,square,domain,output⟩

#print axioms PhysicalMemberReplay.grouped_layout

end InductionCases.PromotionCall
end Hilbert16.CleanRoom
