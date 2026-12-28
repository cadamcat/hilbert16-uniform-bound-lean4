import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Ancestry
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Transport
/-! # The immediate section inside a selected center retest

Only the cofinal selections following a restriction are omitted in
reading the immediate section. The paired chronological instructions
identify the corresponding restriction in the refined history.
Source: `05-elimination.tex:233–252,254–269,836–861`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

private theorem StageChain.restrict_count {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
    {Y : Fin (d+1) → RealPacketField Tag G N c} {B : PacketRegimeWitness (Y 0).core}
    {free : Fin k ↪o Fin K} (H : StageChain source free Y B) (a : ℕ) :
    ∀ (ps : List (Position source (N+K))) (p : Position source (N+K)),
      H.path = ps ++ [p] → p.instruction = .restrict a → p.before.d = d := by
  induction H with
  | start _ _ => intro ps p h; simp [StageChain.path] at h
  | absorb H r f _ ok _ can _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi
  | move H M ok points _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases M with
    | affine => cases hi
    | passive => cases hi
    | «section» _ => rfl
  | implicit H idx r reg ok s _ _ _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi
  | adjust H _ _ _ _ _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi
  | narrow H U W _ _ _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi
  | subsequence H s _ _ =>
    intro ps p h hi
    obtain rfl := Position.append_last h
    cases hi

namespace SectionOf

/-- The actual history restriction determines all dimensions demanded
by the immediate-section receipt. -/
theorem of_restriction {I J : Endpoint source} (h : I.Earlier J) {a : ℕ}
    (instr : J.instructions = I.instructions ++ [.restrict a]) : SectionOf I J := by
  obtain ⟨hn,ha,hk,_,_⟩ := Endpoint.restrict_inputAt h instr
  have hd : I.d = J.d := by
    rcases h with rfl | ⟨p,hp,rfl⟩
    · rfl
    · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hp
      have ord := J.ordered i p hi
      have len := congrArg List.length instr
      simp only [Endpoint.instructions,List.length_map,List.length_append,List.length_singleton] at len
      have hlt : i < J.path.length := by omega
      have hp' : J.path[i] = p := (List.getElem?_eq_some_iff.mp hi).2
      have drop : J.path.drop i = [p] := by
        rw [List.drop_eq_getElem_cons hlt,hp',List.drop_eq_nil_of_le (by omega)]
      have last : J.path = J.path.take i ++ [p] := by rw [← drop,List.take_append_drop]
      have hinst : p.instruction = .restrict a := by
        have e : J.instructions[i]? = some p.instruction := by
          simp only [Endpoint.instructions,List.getElem?_map,hi,Option.map_some]
        rw [instr,List.getElem?_append_right (by simp only [Endpoint.instructions,List.length_map]; omega)] at e
        simp only [Endpoint.instructions,List.length_map,ord,Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at e
        exact e.symm
      exact J.history.chain.restrict_count a _ p last hinst
  exact ⟨hn.trans (congrArg (· + 1) ha).symm,hk,hd,h,by rw [ha]; exact instr⟩

end SectionOf

namespace Retention

variable {E D : Endpoint source} (p : Retention E D)

theorem step_select {j : Instruction} (h : p.step .select j) : j = .select := by
  simpa [step] using h

theorem step_restriction {a : ℕ} {j : Instruction} (h : p.step (.restrict a) j) :
    ∃ b, j = .restrict b := by
  rcases h with h | h | h | h | h | h | h | h
  · obtain ⟨_,bad,_⟩ := h; cases bad
  · obtain ⟨_,_,_,_,bad,_,_⟩ := h; cases bad
  · obtain ⟨_,_,bad,_⟩ := h; cases bad
  · obtain ⟨l,l',eq,_,_,hj,_⟩ := h; exact ⟨l',hj⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,bad,_,_⟩ := h; cases bad
  · obtain ⟨_,_,_,_,bad,_,_,_⟩ := h; cases bad
  · cases h.1
  · cases h.1

/-- The paired chronological list reads a restriction at the same
position, allowing the recorded initial extra selection. -/
theorem restriction_prefix {s : ℕ → ℕ} (h : p.chronological s) {i : ℕ} {a : ℕ}
    (atSection : E.instructions[i]? = some (.restrict a)) :
    ∃ (j b : ℕ), j < D.path.length ∧ D.instructions[j]? = some (.restrict b) ∧
      SectionOf (D.atStep j) (D.atStep (j+1)) := by
  obtain ⟨_,_,skip,_,_,steps⟩ := h
  have oldlt : i < E.path.length := by
    have e := List.getElem?_eq_some_iff.mp atSection
    simpa [Endpoint.instructions] using e.1
  have newlt : i < (D.path.drop skip).length := by rw [← steps.length_eq]; exact oldlt
  have indexlt : skip+i < D.path.length := by rw [List.length_drop] at newlt; omega
  obtain ⟨g,t,_,_,step,_,_⟩ := steps.get oldlt newlt
  have old : E.path[i].instruction = .restrict a := by
    have e := atSection
    simp only [Endpoint.instructions,List.getElem?_map,List.getElem?_eq_getElem oldlt,Option.map_some,Option.some.injEq] at e
    exact e
  change g.step E.path[i].instruction (D.path.drop skip)[i].instruction at step
  rw [old] at step
  obtain ⟨b,hb⟩ := g.step_restriction step
  have new : D.instructions[skip+i]? = some (.restrict b) := by
    simp only [Endpoint.instructions,List.getElem?_map,List.getElem?_eq_getElem indexlt,Option.map_some,Option.some.injEq]
    simpa only [List.getElem_drop] using hb
  have jle : skip+i ≤ D.path.length := le_of_lt indexlt
  have next : skip+i+1 ≤ D.path.length := by omega
  have eq : (D.atStep (skip+i+1)).instructions = (D.atStep (skip+i)).instructions ++ [.restrict b] := by
    rw [D.atStep_instructions next,D.atStep_instructions jle,List.take_succ_eq_append_getElem]
    · rw [(List.getElem?_eq_some_iff.mp new).2]
    · simpa [Endpoint.instructions] using indexlt
  exact ⟨skip+i,b,indexlt,new,SectionOf.of_restriction (D.atStep_mono (Nat.le_succ _) next) eq⟩

end Retention

#print axioms SectionOf.of_restriction
#print axioms Retention.restriction_prefix

end Hilbert16.CleanRoom
