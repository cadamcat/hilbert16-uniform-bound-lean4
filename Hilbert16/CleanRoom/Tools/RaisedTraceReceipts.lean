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
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedBackgrounds
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.LiftedRetestedAdmission
import Hilbert16.CleanRoom.Tools.RaisedRetestedAdmission
import Hilbert16.CleanRoom.Tools.RestrictionThicknessEquation
import Hilbert16.CleanRoom.Tools.StagedPairedReplay
import Hilbert16.CleanRoom.Tools.StagedTraceReceipts
import Hilbert16.Retest.PrefixSupport
/-! # The receipts of a staged replay on a realization with more scalar names

The running comparison of a staged replay before a replayed store pairs the two
stores and keeps its stage, whatever the number of names of the realization. At
the first store of a thickness or a promotion of the block this gives the raised
width which the admission of the replayed change reads.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:100–175,233–269,295–332,598–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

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
/-- A staged replay of a block on a realization with more scalar names, closed
through its stages at some strength, gives the raised widths at the boundaries of the block and the background
edges there. -/
theorem Retention.StagedTrace.boundaryWidths_raised {flag : Retention.StoreFlag} (solved : SolvedRoomCofinal source)
    {X I V J K : Endpoint source} (B : Segment X I V) (C : Segment X J K)
    {p : Retention I J} {out : Retention V K} {Cond : Bool → Prop} {js : List Instruction}
    (tr : p.StagedTrace Cond out (V.instructions.drop I.path.length) js) (hout : out.Passive)
    (noRestrict : ∀ c ∈ B.changes, ∀ i ∈ c.instructions, ∀ l, i ≠ .restrict l)
    (expands : K.instructions = J.instructions ++ js) {e : ℕ}
    {δ : ℕ} (pairs : List.Forall₂ (RaisedRetestedChange source e δ) B.changes C.changes)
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
  have bounds := (B.lifted_record_boundary_raised C pairs i).1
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

#print axioms Retention.StagedTrace.boundaryWidths_raised

end Hilbert16.CleanRoom
