import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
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
import Hilbert16.CleanRoom.HistoryCompose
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
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.FrontNormalization
import Hilbert16.CleanRoom.Tools.IncludedRetest
import Hilbert16.CleanRoom.Tools.PaddedClosedTrace
import Hilbert16.CleanRoom.Tools.ReplayNamedSection
import Hilbert16.CleanRoom.Tools.ReplayTrace
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RetestRightSelection
import Hilbert16.CleanRoom.Tools.RetestsStagesFull
import Hilbert16.CleanRoom.Tools.StageTrace
import Hilbert16.CleanRoom.Transport
/-! # The replay read off a closed pairing with quiet cuts between its pairs

A strict closed pairing without quiet stores places every quiet operation of
the new chart, a selection or a product cut, before an old operation which
opens, or at the end. Read stage by stage it is a replay with quiet
selections and cuts: at a pair the running comparison is the comparison of
the pair, and the next one follows by the adjacent step with commuting input
maps; at a quiet selection or cut the running comparison selects the anchors
of the new chart, or cuts its room, and keeps its names and inputs.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–262,302–318,383–401`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The old operations before which a quiet operation of a closed pairing may
stand: the end, or an operation which opens. -/
def Instruction.OpensBefore : List Instruction → Prop
  | [] => True
  | i :: _ => i.Opens

/-- A replay with quiet selections and cuts of the new chart, each standing
before an old operation which opens or at the end. -/
inductive Retention.CutTrace : {E D E' D' : Endpoint source} → Retention E D → Retention E' D' →
    List Instruction → List Instruction → Prop
  | nil {E D : Endpoint source} (p : Retention E D) : Retention.CutTrace p p [] []
  | cons {E D E₁ D₁ E' D' : Endpoint source} {p : Retention E D} {q : Retention E₁ D₁}
      {r : Retention E' D'} {i j : Instruction} {is js : List Instruction}
      (actual : ActualStep E E₁ i) (passive : p.Passive) (record : p.StepRecord q i j)
      (rest : Retention.CutTrace q r is js) : Retention.CutTrace p r (i :: is) (j :: js)
  | quiet {E D D₁ E' D' : Endpoint source} {p : Retention E D} {q : Retention E D₁}
      {r : Retention E' D'} {i : Instruction} {is js : List Instruction}
      (actual : ActualStep D D₁ i) (front : i.Front) (passive : p.Passive) (same : q.sameInsertion p)
      (passive' : q.Passive) (slots : ∀ x, (q.slot x).val = (p.slot x).val)
      (maps : p.AdjacentMaps q) (opens : Instruction.OpensBefore is)
      (rest : Retention.CutTrace q r is js) : Retention.CutTrace p r is (i :: js)

private theorem move_not_cut {a b : ℕ} {u : Space a} {v : Space b} (M : Move u v) :
    ¬ M.instruction.IsCut := by
  cases M <;> simp [Move.instruction, Instruction.IsCut]

/-- An actual cut is the product cut of its chart. -/
theorem ActualStep.cut_endpoint {U V : Endpoint source} {i : Instruction} (actual : ActualStep U V i)
    (h : i.IsCut) :
    ∃ (O : Set (Space U.n)) (W : Set (Space U.k)) (cut : Stage.cuttable U.slots O W)
      (points : ∀ a, U.anchors.point a ∈ productSet O W),
      i = .narrow O W ∧ V = U.narrowTo O W cut points := by
  cases actual with
  | absorb D f adm ok pos can => exact h.elim
  | move D M ok points => exact (move_not_cut M h).elim
  | solve H idx reg ok s strict along => exact h.elim
  | narrow D O W cut points => exact ⟨O, W, cut, points, rfl, rfl⟩
  | select D s strict => exact h.elim
  | adjust D offset small fixed ok => exact h.elim

/-- The input map of a product cut is the identity. -/
theorem Endpoint.narrowTo_inputAt (D : Endpoint source) {O : Set (Space D.n)} {W : Set (Space D.k)}
    (cut : Stage.cuttable D.slots O W) (points : ∀ a, D.anchors.point a ∈ productSet O W)
    (h : D.Earlier (D.narrowTo O W cut points)) : D.inputAt (D.narrowTo O W cut points) h = id :=
  (Endpoint.at_last_step (D.narrowTo_path O W cut points)).choose_spec.1

namespace Retention

/-- A comparison into a cut chart compares with the chart itself: the
retained names and inputs do not read the cut. -/
def denarrowRight {E D : Endpoint source} {O : Set (Space D.n)} {W : Set (Space D.k)}
    {cut : Stage.cuttable D.slots O W} {points : ∀ a, D.anchors.point a ∈ productSet O W}
    (q : Retention E (D.narrowTo O W cut points)) : Retention E D where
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

/-- A cut of the replaying chart alone has commuting input maps. -/
theorem narrowRight_adjacentMaps {E D : Endpoint source} (p : Retention E D) {O : Set (Space D.n)}
    {W : Set (Space D.k)} (cut : Stage.cuttable D.slots O W)
    (points : ∀ a, D.anchors.point a ∈ productSet O W) : p.AdjacentMaps (p.narrowRight cut points) := by
  intro o n
  have inE : E.inputAt E o = id := Endpoint.inputAt_refl o
  have inD : D.inputAt (D.narrowTo O W cut points) n = id := D.narrowTo_inputAt cut points n
  rw [inE, inD]
  exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun x => rfl

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The late part of a strict closed pairing without quiet stores, from two
stages of equal names on, is a replay with quiet selections and cuts from
every comparison of those stages with the insertion of the start to the start
itself; and those stages have such a comparison. -/
theorem ClosedPairs.cutTrace {E D : Endpoint source} {p : Retention E D} {s : ℕ → ℕ}
    (here : p.FrontStage s) (quietP : p.NoQuietStores) :
    ∀ {xs : List (Position source (E.n+E.k))} {ys : List (Position source (D.n+D.k))},
    ClosedPairs p s false true xs ys →
    ∀ (U₀ V₀ : Endpoint source), U₀.Earlier E → V₀.Earlier D →
      xs = E.path.drop U₀.path.length → ys = D.path.drop V₀.path.length → U₀.d = V₀.d →
      (∃ q : Retention U₀ V₀, p.sameInsertion q) ∧
      ∀ q : Retention U₀ V₀, p.sameInsertion q →
        q.CutTrace p (xs.map Position.instruction) (ys.map Position.instruction)
  | _, _, .nil => by
    intro U₀ V₀ hU hV hxs hys hd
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
    intro U₀ V₀ hU hV hxs hys hd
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
    have names' := names rfl
    have hd' : (E.atStep (U₀.path.length+1)).d = (D.atStep (V₀.path.length+1)).d := by
      rw [xd, yd, hd, Retention.step.scalarStores _ step.2.2.1]
    obtain ⟨⟨q', insq'⟩, traceRest⟩ := ClosedPairs.cutTrace here quietP rest
      (E.atStep (U₀.path.length+1)) (D.atStep (V₀.path.length+1)) (E.atStep_earlier _) (D.atStep_earlier _)
      hxs' hys' hd'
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
    simpa using CutTrace.cons xact insg.2.2.1 record (traceRest q' insq')
  | _, _, .quiet (y := y) (xs := xs) (ys := ys') extra placed rest => by
    intro U₀ V₀ hU hV hxs hys hd
    have hy : D.path[V₀.path.length]? = some y := by
      rw [← List.head?_drop, ← hys]
      rfl
    obtain ⟨yb, yact, ylen, _⟩ := stage_of_position hy
    rw [hV.atStep_length] at yb yact
    have hys' : ys' = D.path.drop (D.atStep (V₀.path.length+1)).path.length := by
      rw [ylen, ← List.drop_drop, ← hys]
      rfl
    have yMem : y ∈ D.path := List.mem_of_getElem? hy
    have front : y.instruction.Front := Retention.front_of_quiet extra (quietP y yMem extra)
    have opens : Instruction.OpensBefore (xs.map Position.instruction) := by
      rcases placed rfl with h | ⟨_, rfl⟩ | ⟨x, xs'', rfl, op⟩
      · exact (Bool.false_ne_true h).elim
      · trivial
      · exact op
    by_cases isCut : y.instruction.IsCut
    · obtain ⟨O, W, cut, points, hi, hV₁⟩ := ActualStep.cut_endpoint yact isCut
      have hd' : U₀.d = (V₀.narrowTo O W cut points).d := hd
      have hV' : (V₀.narrowTo O W cut points).Earlier D := hV₁ ▸ D.atStep_earlier _
      have hys'' : ys' = D.path.drop (V₀.narrowTo O W cut points).path.length := by
        rw [← hV₁]
        exact hys'
      obtain ⟨⟨q₁, ins₁⟩, traceRest⟩ := ClosedPairs.cutTrace here quietP rest
        U₀ (V₀.narrowTo O W cut points) hU hV' hxs hys'' hd'
      refine ⟨⟨q₁.denarrowRight, ins₁⟩, fun q ins => ?_⟩
      have same : (q.narrowRight cut points).sameInsertion q := ⟨HEq.rfl, HEq.rfl, ins.2.2.1, rfl⟩
      have insS : p.sameInsertion (q.narrowRight cut points) := ⟨ins.1, ins.2.1, ins.2.2.1, ins.2.2.2⟩
      rw [List.map_cons, hi]
      exact CutTrace.quiet (ActualStep.narrow V₀ O W cut points) trivial ins.2.2.1 same ins.2.2.1
        (fun _ => rfl) (q.narrowRight_adjacentMaps cut points) opens (traceRest _ insS)
    · have sel : y.instruction = .select := by
        revert front isCut
        cases y.instruction <;> simp [Instruction.Front, Instruction.IsCut]
      obtain ⟨t, ht, hV₁⟩ := ActualStep.select_anchors yact sel
      have hd' : U₀.d = (V₀.selectAnchors t ht).d := hd
      have hV' : (V₀.selectAnchors t ht).Earlier D := hV₁ ▸ D.atStep_earlier _
      have hys'' : ys' = D.path.drop (V₀.selectAnchors t ht).path.length := by
        rw [← hV₁]
        exact hys'
      obtain ⟨⟨q₁, ins₁⟩, traceRest⟩ := ClosedPairs.cutTrace here quietP rest
        U₀ (V₀.selectAnchors t ht) hU hV' hxs hys'' hd'
      refine ⟨⟨q₁.deselectRight, ins₁⟩, fun q ins => ?_⟩
      have same : (q.selectRight ht).sameInsertion q := ⟨HEq.rfl, HEq.rfl, ins.2.2.1, rfl⟩
      have insS : p.sameInsertion (q.selectRight ht) := ⟨ins.1, ins.2.1, ins.2.2.1, ins.2.2.2⟩
      rw [List.map_cons, sel]
      exact CutTrace.quiet (ActualStep.select V₀ t ht) trivial ins.2.2.1 same ins.2.2.1 (fun _ => rfl)
        (q.selectRight_adjacentMaps ht) opens (traceRest _ insS)

end Retention

#print axioms ActualStep.cut_endpoint
#print axioms Endpoint.narrowTo_inputAt
#print axioms Retention.narrowRight_adjacentMaps
#print axioms Retention.ClosedPairs.cutTrace

end Hilbert16.CleanRoom
