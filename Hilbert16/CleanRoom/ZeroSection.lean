import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.PrefixInput
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Transport
/-! # The real chart on the zero section

Select the anchors used for the section and remove the last ordinary
entry. The input map reinstates that entry as zero, so it is exact
at every anchor whose last entry vanishes.
Source: `05-elimination.tex:723–747`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem Move.insert_remove {n k : ℕ} (x : Space ((n+1)+k))
    (zero : x (Fin.castAdd k (Fin.last n)) = 0) : insert n k (remove n k x) = x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · simp only [insert, Fin.append_left, Fin.snoc_last, zero]
    · simp only [insert, remove, Fin.append_left, Fin.snoc_castSucc]
  · simp only [insert, remove, Fin.append_right]

namespace StageHistory

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space (n+1)}
  {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d+1) → RealPacketField Tag F (n+1) b} {B : PacketRegimeWitness (Y 0).core}
  (H : StageHistory source Y B)

theorem section_chart (calculus : Packages.FormulaPacketClosure source) (base : b = 0) :
    ∃ (Z : Fin (d+1) → RealPacketField Tag F n 0)
      (D : PacketRegimeWitness (Z 0).core) (J : StageHistory source Z D)
      (S : Segment H.endpoint H.endpoint J.endpoint),
      S.Plain ∧ S.changes = [.select,.restrict n] ∧ S.input = Move.insert n k ∧
      ∀ a, D.point a = Move.remove n k (B.point (S.index a)) := by
  subst b
  let M := Move.section n
  obtain ⟨ok,s,strict,along⟩ := (calculus.1 H.endpoint).2.1 M
  let U := H.subsequence s strict
  let J := U.move M ok along
  have pick := H.subsequence_earlier s strict
  have step := U.move_earlier M ok along
  let S : Segment H.endpoint H.endpoint J.endpoint :=
    { retention := Retention.identity H.endpoint
      clock := id
      initial := Or.inl ⟨rfl, HEq.rfl, rfl⟩
      earlier := pick.trans step
      sameFlag := rfl
      sameFree := rfl
      changes := [.select, .restrict n]
      expands := by
        have eq := U.move_instructions M ok along
        rw [show U.endpoint.instructions = _ from H.subsequence_instructions s strict,
          List.append_assoc] at eq
        exact eq.symm }
  have plain : S.Plain := ⟨rfl,rfl⟩
  refine ⟨_,_,J,S,plain,rfl,?_,?_⟩
  · rw [plain.input]
    exact (Endpoint.inputAt_trans pick step).trans (by
      rw [H.subsequence_inputAt s strict pick,U.move_inputAt M ok along step]
      rfl)
  · have index : S.index = s := by
      rw [plain.index]
      exact (Endpoint.indexAt_trans pick step).trans (by
        rw [H.subsequence_indexAt s strict pick,U.move_indexAt M ok along step]
        rfl)
    intro a
    rw [index]
    exact congrFun along.choose_spec a

theorem zero_section (calculus : Packages.FormulaPacketClosure source) (base : b = 0)
    (zero : ∀ a, B.point a (Fin.castAdd k (Fin.last n)) = 0) :
    ∃ (Z : Fin (d+1) → RealPacketField Tag F n 0)
      (D : PacketRegimeWitness (Z 0).core) (J : StageHistory source Z D)
      (S : Segment H.endpoint H.endpoint J.endpoint),
      S.Plain ∧ S.Hits ∧ S.changes = [.select,.restrict n] ∧ S.input = Move.insert n k := by
  obtain ⟨Z,D,J,S,plain,changes,input,point⟩ := H.section_chart calculus base
  refine ⟨Z,D,J,S,plain,plain.hits ?_,changes,input⟩
  intro a
  change S.input (D.point a) = B.point (S.index a)
  rw [input, point a, Move.insert_remove _ (zero _)]

end StageHistory

#print axioms Move.insert_remove
#print axioms StageHistory.section_chart
#print axioms StageHistory.zero_section

end Hilbert16.CleanRoom
