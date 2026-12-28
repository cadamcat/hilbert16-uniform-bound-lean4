import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.UniversalCoarse
/-! # Corrections after selections in a retested block

A retest pairs every old operation with a new operation of the same kind;
in particular selections are paired with selections and corrections with
corrections. Hence when every correction of an old continuation follows a
selection, so does every correction of its retest. A re-anchoring at exact
hits selects twice and then corrects, after operations without corrections.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:41–48,383–401,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- Paired operations are both selections or neither, and both
corrections or neither. -/
theorem Retention.step_kinds {E D : Endpoint source} {g : Retention E D} {i j : Instruction}
    (st : g.step i j) : (i = .adjust ↔ j = .adjust) ∧ (i = .select ↔ j = .select) := by
  rcases st with ⟨_,rfl,rfl⟩ | ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,rfl,rfl⟩ |
    ⟨_,_,_,_,rfl,rfl,_⟩ | ⟨_,_,_,_,_,_,_,_,_,rfl,rfl,_⟩ |
    ⟨_,_,_,_,rfl,rfl,_,_⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

/-- Operations without corrections followed by two selections and a
correction have every correction after a selection. -/
theorem Instruction.selectsBeforeCorrections_reanchor (xs : List Instruction)
    (h : ∀ q ∈ xs, q ≠ .adjust) :
    Instruction.SelectsBeforeCorrections (xs ++ [.select,.select,.adjust]) := by
  intro j hj
  rcases Nat.lt_or_ge j xs.length with lt | ge
  · rw [List.getElem?_append_left lt] at hj
    exact absurd rfl (h _ (List.mem_of_getElem? hj))
  · rw [List.getElem?_append_right ge] at hj
    have small : j - xs.length < 3 := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      simpa using this
    obtain h₀ | h₁ | h₂ : j - xs.length = 0 ∨ j - xs.length = 1 ∨ j - xs.length = 2 := by omega
    · rw [h₀] at hj
      simp at hj
    · rw [h₁] at hj
      simp at hj
    · refine ⟨j - 1,by omega,?_⟩
      rw [List.getElem?_append_right (by omega),show j - 1 - xs.length = 1 by omega]
      rfl

/-- The retest of a continuation whose corrections follow selections has
the same property after the front of the retest. -/
theorem Instruction.SelectsBeforeCorrections.of_embedded {Z W : Endpoint source} (r : Retention Z W)
    {t : ℕ → ℕ} {skip : ℕ} (emb : List.Forall₂ (r.EmbeddedStepPlain t) Z.path (W.path.drop skip)) {n₀ : ℕ}
    (h : Instruction.SelectsBeforeCorrections (Z.instructions.drop n₀)) :
    Instruction.SelectsBeforeCorrections (W.instructions.drop (n₀ + skip)) := by
  have lenEq : Z.path.length = W.path.length - skip := by rw [emb.length_eq,List.length_drop]
  have kinds : ∀ c, c < Z.path.length → ∀ i : Instruction, i = .adjust ∨ i = .select →
      (Z.instructions[c]? = some i ↔ W.instructions[c+skip]? = some i) := by
    intro c hc i hi
    have hw : c < (W.path.drop skip).length := by rw [List.length_drop]; omega
    obtain ⟨g,s,_,_,st,_⟩ := emb.get hc hw
    have readZ : Z.instructions[c]? = some (Z.path.get ⟨c,hc⟩).instruction := by
      rw [Endpoint.instructions,List.getElem?_map,List.getElem?_eq_getElem hc]
      rfl
    have readW : W.instructions[c+skip]? = some ((W.path.drop skip).get ⟨c,hw⟩).instruction := by
      have h₁ : (W.path.drop skip)[c]? = some ((W.path.drop skip).get ⟨c,hw⟩) := List.getElem?_eq_getElem hw
      rw [List.getElem?_drop] at h₁
      rw [Endpoint.instructions,List.getElem?_map,Nat.add_comm c skip,h₁]
      rfl
    rw [readZ,readW,Option.some.injEq,Option.some.injEq]
    rcases hi with rfl | rfl
    · exact (Retention.step_kinds st).1
    · exact (Retention.step_kinds st).2
  have lenW : W.instructions.length = W.path.length := by simp [Endpoint.instructions]
  intro j hj
  rw [List.getElem?_drop] at hj
  have bound := (List.getElem?_eq_some_iff.mp hj).1
  have hz : n₀ + j < Z.path.length := by omega
  have zAdj : Z.instructions[n₀ + j]? = some .adjust :=
    (kinds (n₀+j) hz .adjust (Or.inl rfl)).mpr (by rw [show n₀ + j + skip = n₀ + skip + j by omega]; exact hj)
  obtain ⟨j',rfl,sel⟩ := h j (by rw [List.getElem?_drop]; exact zAdj)
  rw [List.getElem?_drop] at sel
  refine ⟨j',rfl,?_⟩
  rw [List.getElem?_drop,show n₀ + skip + j' = n₀ + j' + skip by omega]
  exact (kinds (n₀+j') (by omega) .select (Or.inr rfl)).mp sel

#print axioms Retention.step_kinds
#print axioms Instruction.selectsBeforeCorrections_reanchor
#print axioms Instruction.SelectsBeforeCorrections.of_embedded

end Hilbert16.CleanRoom
