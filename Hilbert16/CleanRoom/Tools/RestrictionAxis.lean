import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.EachStep
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixScale
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepIndex
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Transport
/-! # Exact anchors on the normalized directional chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace Endpoint

/-- Storage, affine changes and selections carry every retained
anchor to its indexed predecessor. -/
theorem each_exact_affine (E : Endpoint source) :
    E.EachStep (fun U V instruction => match instruction with
      | .absorb _ | .affine .. | .select =>
        ∀ (h : U.Earlier V) a, U.inputAt V h (V.anchors.point a) = U.anchors.point (U.indexAt V h a)
      | _ => True) := by
  rcases E with ⟨Tag, m, k, n, d, G, c, Y, B, ⟨free, H⟩⟩
  change H.endpoint.EachStep _
  induction H with
  | start O _ =>
    intro j i h
    change ([] : List Instruction)[j]? = some i at h
    simp at h
  | @absorb _ _ _ _ Y B H r f adm ok pos can ih =>
    let s (a : ℕ) := a + (Stage.store_tail Y B f ok r can).choose
    refine ih.append (.absorb f) id s rfl ?_
    intro _ h a
    let H' : StageHistory source Y B := ⟨free, H⟩
    exact (H'.absorb_inputAt f adm ok pos can h).symm ▸
      (H'.absorb_indexAt f adm ok pos can h).symm ▸ rfl
  | move H M ok points ih =>
    refine ih.append M.instruction (M.input k) id rfl ?_
    intro _
    cases M with
    | affine c c' L =>
      intro h a
      let H' := StageHistory.mk free H
      have h' : H'.endpoint.Earlier (H'.move (Move.affine _ c' L) ok points).endpoint := h
      change H'.endpoint.inputAt _ h' ((H'.move (Move.affine _ c' L) ok points).endpoint.anchors.point a) =
        H'.endpoint.anchors.point (H'.endpoint.indexAt _ h' a)
      rw [H'.move_inputAt _ ok points h', H'.move_indexAt _ ok points h',
        H'.move_anchors _ ok points]
      exact Move.input_sample_affine _ c' L _ a
    | passive => trivial
    | «section» => trivial
  | @implicit _ _ _ _ b u Y B H idx r reg ok s _ _ ih =>
    let J := (Stage.solveWithRaws Y B idx r reg).get ok
    exact ih.append (.solve b u idx) J.input s rfl (fun _ => trivial)
  | adjust H _ _ _ _ ih =>
    exact ih.append .adjust id id rfl (fun _ => trivial)
  | narrow H U W _ _ ih =>
    exact ih.append (.narrow U W) id id rfl (fun _ => trivial)
  | subsequence H s hs ih =>
    refine ih.append .select id s rfl ?_
    intro _ h a
    have read := Endpoint.at_last_step (E := (H.subsequence s hs).endpoint)
      (D := H.endpoint) (i := .select) (f := id) (s := s) rfl
    rw [read.choose_spec.1, read.choose_spec.2]
    rfl

end Endpoint

namespace InductionCases

variable {X Y : Endpoint source} {i : Fin (X.d + 1)} {z : Fin Y.n} {r : ℕ}

theorem axis_segment (h : axis X i r Y z) :
    ∃ B : Segment X X Y, B.Plain ∧ B.Hits ∧
      (∀ j c, B.changes[j]? = some c → B.validChange j c) ∧
      0 < B.shape.length ∧ (∀ c ∈ B.changes, c.Structural) := by
  obtain ⟨prior, _, _, _, nz, c, L, steps⟩ := h
  let j := X.instructions.length
  have pos₀ : Y.atStep j = X := by
    simpa only [j, Endpoint.instructions, List.length_map] using Endpoint.Earlier.atStep_length prior
  have pos₂ : Y.atStep (j + 2) = Y := by
    have len : Y.path.length = j + 2 := by
      have len := congrArg List.length steps
      simp only [List.length_append, List.length_cons, List.length_nil, Endpoint.instructions,
        List.length_map] at len
      simpa only [j, Endpoint.instructions, List.length_map] using len
    rw [← len, Endpoint.atStep_length]
  have first : Y.instructions[j]? = some (.absorb (X.division i nz)) := by
    rw [steps, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have second : Y.instructions[j+1]? = some (.affine X.b c L) := by
    rw [steps, List.getElem?_append_right (by omega : X.instructions.length ≤ j + 1)]
    rw [show j + 1 - X.instructions.length = 1 by simp [j]]
    rfl
  have h₁ := Y.each_exact_affine j _ first
  have h₂ := Y.each_exact_affine (j + 1) _ second
  have g₁ := Endpoint.EachStep.earlier Y j _ first
  have g₂ := Endpoint.EachStep.earlier Y (j + 1) _ second
  rw [pos₀] at g₁ h₁
  rw [show j + 1 + 1 = j + 2 by omega, pos₂] at g₂ h₂
  let B : Segment X X Y :=
    { retention := Retention.identity X
      clock := id
      initial := Or.inl ⟨rfl, HEq.rfl, rfl⟩
      earlier := prior
      sameFlag := (Endpoint.Earlier.current prior).choose.symm
      sameFree := (Endpoint.Earlier.oldFree prior).choose
      changes := [.store (X.division i nz), .affine X.b c L]
      expands := steps.symm }
  have plain : B.Plain := ⟨rfl, rfl⟩
  refine ⟨B, plain, plain.hits ?_, ?_, (by change 0 < 1; decide), ?_⟩
  · intro a
    rw [plain.input, plain.index]
    change X.inputAt Y (g₁.trans g₂) (Y.anchors.point a) = X.anchors.point (X.indexAt Y (g₁.trans g₂) a)
    rw [Endpoint.inputAt_trans g₁ g₂, Endpoint.indexAt_trans g₁ g₂, Function.comp_apply,
      Function.comp_apply, h₂ g₂ a, h₁ g₁ _]
  · intro a change hc
    apply Segment.validChange_of_structural
    have mem := List.mem_of_getElem? hc
    change change ∈ [Change.store (X.division i nz), Change.affine X.b c L] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> trivial
  · intro change mem
    change change ∈ [Change.store (X.division i nz), Change.affine X.b c L] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> trivial

end InductionCases

#print axioms InductionCases.axis_segment

end Hilbert16.CleanRoom
