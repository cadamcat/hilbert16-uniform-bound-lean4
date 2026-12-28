import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.ChangeInterior
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedBackgrounds
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.LiftedRetestedChanges
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionThicknessEquation
import Hilbert16.CleanRoom.Tools.RetestAlongPrefix
import Hilbert16.CleanRoom.Tools.StagedPairedReplay
import Hilbert16.Retest.PrefixSupport
/-! # The receipts of a staged replay at the boundaries of the block

The running comparison of a staged replay before a replayed store is a
comparison of the two charts at that position: it keeps its stage, it has the
insertion of the final comparison, it pairs the two stores, and, closed through
its stage, it carries the background edges. At the first store of a thickness
or a promotion of the block this gives the raised width which the admission of
the replayed change reads.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–175,233–269,295–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Retention.StagedTrace

variable {flag : StoreFlag} {Cond : Bool → Prop}

/-- The final comparison of a staged replay has the insertion of its first one. -/
theorem insertion {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'}
    {is js : List Instruction} (tr : p.StagedTrace Cond r is js) (hr : r.Passive) : r.sameInsertion p := by
  revert hr
  induction tr with
  | nil p => intro hr; exact ⟨HEq.rfl,HEq.rfl,hr,rfl⟩
  | cons _ _ record _ _ ih => intro hr; exact Retention.sameInsertion_trans (ih hr) record.2.2.1
  | selected _ _ same _ _ _ _ ih => intro hr; exact Retention.sameInsertion_trans (ih hr) same

/-- The running comparison before each staged replayed operation compares the
two charts at that position. -/
theorem at_position {E D E' D' : Endpoint source} {p : Retention E D} {r : Retention E' D'}
    {is js : List Instruction} (tr : p.StagedTrace Cond r is js) (hr : r.Passive)
    (noR : ∀ i ∈ is, ∀ l, i ≠ .restrict l) :
    ∀ (t : ℕ) (x y : Instruction), is[t]? = some x → js[t]? = some y → x.Staged →
      ∃ (U W : Endpoint source) (g : Retention U W), U = E'.atStep (E.path.length + t) ∧
        W = D'.atStep (D.path.length + t) ∧ g.StagedAt Cond ∧ r.sameInsertion g ∧ g.step x y := by
  revert hr noR
  induction tr with
  | nil p =>
    intro _ _ t x y hx
    simp at hx
  | @cons E D E₁ D₁ E' D' p q r i j is js actual passive record staged rest ih =>
    intro hr noR t x y hx hy hs
    obtain ⟨o₂,n₂⟩ := rest.toTrace.earlier
    cases t with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hx hy
      subst hx hy
      refine ⟨E,D,p,?_,?_,staged hs,Retention.sameInsertion_trans (rest.insertion hr) record.2.2.1,record.1⟩
      · exact ((actual.earlier.trans o₂).atStep_length).symm
      · exact ((record.2.1.earlier.trans n₂).atStep_length).symm
    | succ t =>
      simp only [List.getElem?_cons_succ] at hx hy
      obtain ⟨U,W,g,hU,hW,st,ins,step⟩ :=
        ih hr (fun i hi => noR i (List.mem_cons_of_mem _ hi)) t x y hx hy hs
      have lenE : E₁.path.length = E.path.length + 1 := by
        have := congrArg List.length actual.instructions
        simpa [Endpoint.instructions] using this
      have lenD : D₁.path.length = D.path.length + 1 := by
        have := congrArg List.length record.2.1.instructions
        simpa [Endpoint.instructions] using this
      refine ⟨U,W,g,?_,?_,st,ins,step⟩
      · rw [hU,lenE]
        congr 1
        omega
      · rw [hW,lenD]
        congr 1
        omega
  | selected _ _ _ _ _ _ _ _ =>
    intro _ noR
    exact absurd rfl (noR _ List.mem_cons_self _)

end Retention.StagedTrace

private theorem width_heq_of_absorb {d n m k d' n' m' k' : ℕ}
    (w : Width d n m k) (v : Width d' n' m' k')
    (eq : Instruction.absorb w.formula = .absorb v.formula) : HEq w v := by
  obtain ⟨hd,hn,hm,hk,formula⟩ := Instruction.absorb.inj eq
  subst d' n' m' k'
  obtain ⟨γ,hγ,u⟩ := w
  obtain ⟨η,hη,v⟩ := v
  have same : u = v ∧ γ = η := by
    simpa [Width.formula] using eq_of_heq formula
  obtain ⟨rfl,rfl⟩ := same
  rfl

private theorem Segment.instruction_at_boundary {X I E : Endpoint source} (B : Segment X I E) {i : ℕ}
    {c : Change I.m I.k} (read : B.changes[i]? = some c) {instr : Instruction}
    (head : c.instructions[0]? = some instr) : E.instructions[B.boundary i]? = some instr := by
  have length := (List.getElem?_eq_some_iff.mp head).1
  rw [B.instruction_inside read le_rfl (by rw [B.boundary_succ read]; omega),Nat.sub_self]
  exact head

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A staged replay of a block, closed through its stages at some strength,
gives the raised widths at the boundaries of the block and the background
edges there. -/
theorem Retention.StagedTrace.boundaryWidths {flag : Retention.StoreFlag} (solved : SolvedRoomCofinal source)
    {X I V J K : Endpoint source} (B : Segment X I V) (C : Segment X J K)
    {p : Retention I J} {out : Retention V K} {Cond : Bool → Prop} {js : List Instruction}
    (tr : p.StagedTrace Cond out (V.instructions.drop I.path.length) js) (hout : out.Passive)
    (noRestrict : ∀ c ∈ B.changes, ∀ i ∈ c.instructions, ∀ l, i ≠ .restrict l)
    (expands : K.instructions = J.instructions ++ js) {e : ℕ}
    (pairs : List.Forall₂ (LiftedRetestedChange source e) B.changes C.changes)
    (cond : ∃ strict, Cond strict) :
    out.BoundaryWidthsWith B C (fun _ g => g.EdgeBackgrounds) := by
  intro i c c' old new w d n M K' v head head'
  have drop : V.instructions.drop I.path.length = B.changes.flatMap Change.instructions := by
    rw [← B.expands,show I.path.length = I.instructions.length from (List.length_map _).symm,
      List.drop_left]
  have noR : ∀ x ∈ V.instructions.drop I.path.length, ∀ l, x ≠ .restrict l := by
    rw [drop]
    intro x hx l
    obtain ⟨c₀,hc₀,hx₀⟩ := List.mem_flatMap.mp hx
    exact noRestrict c₀ hc₀ x hx₀ l
  have oldStore := B.instruction_at_boundary old head
  have newStore := C.instruction_at_boundary new head'
  have bounds := (B.lifted_record_boundary C pairs i).1
  have lo : I.path.length ≤ B.boundary i := by
    unfold Segment.boundary
    simp only [Endpoint.instructions,List.length_map]
    omega
  let t := B.boundary i - I.path.length
  have hB : I.path.length + t = B.boundary i := by omega
  have hC : J.path.length + t = C.boundary i := by omega
  have readOld : (V.instructions.drop I.path.length)[t]? = some (.absorb w.formula) := by
    rw [List.getElem?_drop,hB]
    exact oldStore
  have readNew : js[t]? = some (.absorb v.formula) := by
    have lenJ : J.instructions.length = J.path.length := by simp [Endpoint.instructions]
    rw [← hC,expands,List.getElem?_append_right (by omega),lenJ,Nat.add_sub_cancel_left] at newStore
    exact newStore
  obtain ⟨U,W,g,hU,hW,st,ins,step⟩ := tr.at_position hout noR t _ _ readOld readNew trivial
  have hU' : U = B.stage i := by
    rw [hU,hB]
    rfl
  have hW' : W = C.stage i := by
    rw [hW,hC]
    rfl
  subst hU' hW'
  obtain ⟨⟨s,same⟩,_,closed⟩ := st
  refine ⟨g,s,same,ins,?_,?_⟩
  · rcases step with ⟨f,eq,read⟩ | ⟨_,_,_,_,bad,_⟩ | ⟨_,_,bad,_⟩ |
      ⟨_,_,_,_,bad,_⟩ | ⟨_,_,_,_,_,_,_,_,_,bad,_⟩ |
      ⟨_,_,_,_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩ <;> try cases bad
    have hf : w.formula = f := eq_of_heq (Instruction.absorb.inj eq).2.2.2.2
    subst f
    exact width_heq_of_absorb _ _ ((congrArg Instruction.absorb (g.raise_width_formula w)).symm.trans read.symm)
  · obtain ⟨strict,hc⟩ := cond
    obtain ⟨s',through⟩ := closed strict hc
    intro k dep ξ edge
    exact Closed.noBackgroundEdge solved through.closed dep ξ edge

#print axioms Retention.StagedTrace.insertion
#print axioms Retention.StagedTrace.at_position
#print axioms Retention.StagedTrace.boundaryWidths

end Hilbert16.CleanRoom
