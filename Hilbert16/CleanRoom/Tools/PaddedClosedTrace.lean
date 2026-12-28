import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.RetestLeadingSelection
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ClosedFront
import Hilbert16.CleanRoom.Tools.ClosedFrontIdentity
import Hilbert16.CleanRoom.Tools.ClosedFrontStages
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.PaddedTrace
import Hilbert16.CleanRoom.Tools.ReplayNamedSection
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.ReplayedBlockWidth
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestRightSelection
import Hilbert16.CleanRoom.Tools.StageTrace
import Hilbert16.CleanRoom.Transport
/-! # The replay read off a closed pairing with quiet cuts in front

After its front run, a strict closed pairing with quiet cuts in front and
without quiet stores pairs the operations of the old chart in order with
replayed ones, with quiet selections of the new chart between, each standing
before an old operation which opens or at the end. Read stage by stage it is
a replay with quiet selections: at a pair the running comparison is the
comparison of the pair, and the next one follows by the adjacent step with
commuting input maps; at a quiet selection the running comparison selects the
anchors of the new chart. Every stage has its comparison: at a pair the one of
the pair, before a quiet selection the next one read on the chart before the
selection, at the end the start itself.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,302–318,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A comparison into a chart with selected anchors compares with the chart
itself: the retained names and inputs do not read the anchors. -/
def deselectRight {E D : Endpoint source} {t : ℕ → ℕ} {ht : StrictMono t}
    (q : Retention E (D.selectAnchors t ht)) : Retention E D where
  node := q.node
  free := q.free
  ordinary := q.ordinary
  slot := q.slot
  zero := q.zero
  base := q.base
  original := q.original
  oldFree := q.oldFree
  freeNode := q.freeNode
  dependent := q.dependent
  coefficients := q.coefficients
  unused := q.unused

/-- A position of a chart stands at the stage before it, and the stage after it
follows by its actual operation, one position longer, with the names it stores. -/
theorem stage_of_position {E : Endpoint source} {j : ℕ} {x : Position source (E.n+E.k)}
    (hx : E.path[j]? = some x) :
    x.before = E.atStep j ∧ ActualStep (E.atStep j) (E.atStep (j+1)) x.instruction ∧
      (E.atStep (j+1)).path.length = j+1 ∧
      (E.atStep (j+1)).d = (E.atStep j).d + x.instruction.scalarStores := by
  have lt : j < E.path.length := (List.getElem?_eq_some_iff.mp hx).1
  have instr : E.instructions[j]? = some x.instruction := by
    rw [Endpoint.instructions, List.getElem?_map, hx]
    rfl
  have len : (E.atStep (j+1)).path.length = j+1 := E.atStep_path_length (by omega)
  have len₀ : (E.atStep j).path.length = j := E.atStep_path_length (by omega)
  refine ⟨by simp [Endpoint.atStep, hx], E.each_actual j x.instruction instr, len, ?_⟩
  have e₁ : (E.atStep (j+1)).instructions = E.instructions.take (j+1) := by
    rw [← (E.atStep_earlier (j+1)).instructions_eq, len]
  have e₀ : (E.atStep j).instructions = E.instructions.take j := by
    rw [← (E.atStep_earlier j).instructions_eq, len₀]
  have split : (E.atStep (j+1)).instructions = (E.atStep j).instructions ++ [x.instruction] := by
    rw [e₁, e₀, List.take_add_one, instr]
    rfl
  rw [Endpoint.d_of_instructions split]
  simp

private theorem move_not_select {a b : ℕ} {u : Space a} {v : Space b} (M : Move u v) :
    M.instruction ≠ .select := by
  cases M <;> simp [Move.instruction]

/-- An actual selection selects the anchors of the chart. -/
theorem _root_.Hilbert16.CleanRoom.ActualStep.select_anchors {U V : Endpoint source} {i : Instruction}
    (actual : ActualStep U V i) (h : i = .select) :
    ∃ (t : ℕ → ℕ) (ht : StrictMono t), V = U.selectAnchors t ht := by
  cases actual with
  | absorb D f adm ok pos can => simp at h
  | move D M ok points => exact (move_not_select M h).elim
  | solve H idx reg ok s strict along => simp at h
  | narrow D O W cut points => simp at h
  | select D s strict => exact ⟨s, strict, rfl⟩
  | adjust D offset small fixed ok => simp at h

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The late part of a strict closed pairing with quiet cuts in front and
without quiet stores, from two stages of equal names on, is a replay with quiet
selections from every comparison of those stages with the insertion of the
start to the start itself; and those stages have such a comparison. -/
theorem ClosedPairsFront.paddedTrace {E D : Endpoint source} {p : Retention E D} {s : ℕ → ℕ}
    (here : p.FrontStage s) (quietP : p.NoQuietStores) :
    ∀ {xs : List (Position source (E.n+E.k))} {ys : List (Position source (D.n+D.k))},
    ClosedPairsFront p s false true xs ys →
    ∀ (U₀ V₀ : Endpoint source), U₀.Earlier E → V₀.Earlier D →
      xs = E.path.drop U₀.path.length → ys = D.path.drop V₀.path.length →
      (∀ x ∈ xs, ¬ x.instruction.IsCut) → U₀.d = V₀.d →
      (∃ q : Retention U₀ V₀, p.sameInsertion q) ∧
      ∀ q : Retention U₀ V₀, p.sameInsertion q →
        q.PaddedTrace p (xs.map Position.instruction) (ys.map Position.instruction)
  | _, _, .nil => by
    intro U₀ V₀ hU hV hxs hys _ hd
    have lenU : E.path.length ≤ U₀.path.length := by
      have := congrArg List.length hxs
      simp only [List.length_nil, List.length_drop] at this
      omega
    have lenV : D.path.length ≤ V₀.path.length := by
      have := congrArg List.length hys
      simp only [List.length_nil, List.length_drop] at this
      omega
    obtain rfl := hU.eq_of_le lenU
    obtain rfl := hV.eq_of_le lenV
    refine ⟨⟨p, HEq.rfl, HEq.rfl, here.2.1, rfl⟩, fun q ins => ?_⟩
    have e : p = q := eq_of_sameInsertion here.2.1 ins hd
    subst e
    exact .nil p
  | _, _, .pair (x := x) (y := y) (xs := xs') (ys := ys') g t closed _ _ _ step names rest => by
    intro U₀ V₀ hU hV hxs hys nocut hd
    -- the positions of the pair stand at the two stages
    have hx : E.path[U₀.path.length]? = some x := by
      rw [← List.head?_drop, ← hxs]
      rfl
    have hy : D.path[V₀.path.length]? = some y := by
      rw [← List.head?_drop, ← hys]
      rfl
    obtain ⟨xb, xact, xlen, xd⟩ := stage_of_position hx
    obtain ⟨yb, yact, ylen, yd⟩ := stage_of_position hy
    rw [hU.atStep_length] at xb xact xd
    rw [hV.atStep_length] at yb yact yd
    have hxs' : xs' = E.path.drop (E.atStep (U₀.path.length+1)).path.length := by
      rw [xlen, ← List.drop_drop, ← hxs]
      rfl
    have hys' : ys' = D.path.drop (D.atStep (V₀.path.length+1)).path.length := by
      rw [ylen, ← List.drop_drop, ← hys]
      rfl
    have nocut' : ∀ x' ∈ xs', ¬ x'.instruction.IsCut := fun x' hx' => nocut x' (List.mem_cons_of_mem _ hx')
    have names' := names rfl
    have hd' : (E.atStep (U₀.path.length+1)).d = (D.atStep (V₀.path.length+1)).d := by
      rw [xd, yd, hd, Retention.step.scalarStores _ step.2.2.1]
    obtain ⟨⟨q', insq'⟩, traceRest⟩ := ClosedPairsFront.paddedTrace here quietP rest
      (E.atStep (U₀.path.length+1)) (D.atStep (V₀.path.length+1)) (E.atStep_earlier _) (D.atStep_earlier _)
      hxs' hys' nocut' hd'
    subst xb
    subst yb
    have insg : p.sameInsertion g := step.2.1
    refine ⟨⟨g, insg⟩, fun q ins => ?_⟩
    have e : g = q := eq_of_sameInsertion insg.2.2.1 (insg.of_common ins) names'
    subst e
    have cmpG : g.MatchesAlongFree := closed.frontStage_pairs.1.2.2.1
    have gq' : g.sameInsertion q' := insg.of_common insq'
    have maps := (adjacentComparisonAndMaps g q' insg.2.2.1 gq' names' hd' xact yact step.2.2.1 cmpG).2
    have grow : x.before.d ≤ (E.atStep (x.before.path.length+1)).d := by omega
    have record : g.StepRecord q' x.instruction y.instruction := by
      refine ⟨step.2.2.1, yact, insq'.of_common insg, insq'.2.2.1, ?_, ?_, maps⟩
      · intro z
        have := z.isLt
        refine ⟨⟨z.val, by omega⟩, rfl, ?_⟩
        rw [q'.slot_eq_cast hd', g.slot_eq_cast names']
        rfl
      · intro z hz
        rw [q'.slot_eq_cast hd']
        change z.val = _
        omega
    simpa using PaddedTrace.cons xact insg.2.2.1 record (traceRest q' insq')
  | _, _, .quiet (y := y) (xs := xs) (ys := ys') extra placed inFront rest => by
    intro U₀ V₀ hU hV hxs hys nocut hd
    have hy : D.path[V₀.path.length]? = some y := by
      rw [← List.head?_drop, ← hys]
      rfl
    obtain ⟨yb, yact, ylen, _⟩ := stage_of_position hy
    rw [hV.atStep_length] at yb yact
    have hys' : ys' = D.path.drop (D.atStep (V₀.path.length+1)).path.length := by
      rw [ylen, ← List.drop_drop, ← hys]
      rfl
    have yMem : y ∈ D.path := List.mem_of_getElem? hy
    have notCut : ¬ y.instruction.IsCut := fun cut => Bool.false_ne_true (inFront cut)
    have sel : y.instruction = .select := select_of_quiet extra (quietP y yMem extra) notCut
    have opens : Instruction.QuietBefore (xs.map Position.instruction) := by
      rcases placed rfl with h | ⟨_, rfl⟩ | ⟨x, xs'', rfl, op⟩
      · exact (Bool.false_ne_true h).elim
      · trivial
      · have nc := nocut x List.mem_cons_self
        simp only [List.map_cons]
        revert op nc
        cases x.instruction <;> simp [Instruction.Opens, Instruction.IsCut, Instruction.QuietBefore]
    obtain ⟨t, ht, hV₁⟩ := ActualStep.select_anchors yact sel
    have hd' : U₀.d = (V₀.selectAnchors t ht).d := hd
    have hV' : (V₀.selectAnchors t ht).Earlier D := hV₁ ▸ D.atStep_earlier _
    have hys'' : ys' = D.path.drop (V₀.selectAnchors t ht).path.length := by
      rw [← hV₁]
      exact hys'
    obtain ⟨⟨q₁, ins₁⟩, traceRest⟩ := ClosedPairsFront.paddedTrace here quietP rest
      U₀ (V₀.selectAnchors t ht) hU hV' hxs hys'' nocut hd'
    refine ⟨⟨q₁.deselectRight, ins₁⟩, fun q ins => ?_⟩
    have same : (q.selectRight ht).sameInsertion q := ⟨HEq.rfl, HEq.rfl, ins.2.2.1, rfl⟩
    have insS : p.sameInsertion (q.selectRight ht) := ⟨ins.1, ins.2.1, ins.2.2.1, ins.2.2.2⟩
    rw [List.map_cons, sel]
    exact PaddedTrace.quiet (ActualStep.select V₀ t ht) ins.2.2.1 same ins.2.2.1 (fun _ => rfl)
      (q.selectRight_adjacentMaps ht) opens (traceRest _ insS)

#print axioms ActualStep.select_anchors
#print axioms stage_of_position
#print axioms ClosedPairsFront.paddedTrace

end Hilbert16.CleanRoom.Retention
