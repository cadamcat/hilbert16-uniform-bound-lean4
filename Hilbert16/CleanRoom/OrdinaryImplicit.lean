import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.BoundedOnSuffix
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphSelection
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputSolve
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OrdinaryGraphMove
import Hilbert16.CleanRoom.OrdinaryOpening
import Hilbert16.CleanRoom.OrdinaryPaired
import Hilbert16.CleanRoom.OrdinaryProjection
import Hilbert16.CleanRoom.OrdinarySteps
import Hilbert16.CleanRoom.OrdinaryTrial
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RegionRoom
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SolveTrackingRoom
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepMaps
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreCompare
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TrialBlock
/-! # The common lower arguments after an ordinary solve

Apply the ordinary comparison of the defining equations to
the new graph in the real room, before projecting out the
unknown. The old branch estimate controls the distance to the
old graph at the same independent coordinates. The free inputs
are fixed on both sides of the comparison.
Source: `04-calculus.tex:675–687,943–953,1068–1105`,
`05-elimination.tex:319–332,439–493,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r accuracy : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} {time : ℕ → ℕ}
  {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {BU : PacketRegimeWitness (YU 0).core}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW u)}
  {BW : PacketRegimeWitness (YW 0).core}

set_option maxHeartbeats 2600000 in
theorem ordinaryInputs.implicit_step (calculus : Packages.FormulaPacketClosure source)
    (HU : StageHistory source YU BU) (HW : StageHistory source YW BW)
    (old : J.Earlier HU.endpoint) (start : I.Earlier HW.endpoint)
    (proj : CommonInputs J I 1)
    (idx : Fin q → Fin (dU + 1)) (reg : Stage.Regular YU idx)
    (ok : (Stage.solveWithRaws YU BU idx HU.ready reg).isSome)
    (sc : ℕ → ℕ) (hsc : StrictMono sc)
    (along : RegimeAt (((Stage.solveWithRaws YU BU idx HU.ready reg).get ok).scalar 0).core
      (fun a => eraseGraphState (BU.point (sc a))))
    (idxW : Fin q → Fin (dW + 1)) (regW : Stage.Regular YW idxW)
    (okW : (Stage.solveWithRaws YW BW idxW HW.ready regW).isSome)
    (sw : ℕ → ℕ) (hsw : StrictMono sw)
    (alongW : RegimeAt (((Stage.solveWithRaws YW BW idxW HW.ready regW).get okW).scalar 0).core
      (fun a => eraseGraphState (BW.point (sw a))))
    (σ : Fin NU ↪ Fin NW) (count : NW = NU + R.mode.fresh)
    (base : ∀ i, bW (σ i) = bU i) (free : KW = KU)
    (equation : R.openingEquation start time) {s : ℕ → ℕ}
    (track : Tracks BU.point (Fin.append bU u)
      ((HU.selectionWithUnknown HW σ count base free).project ∘ BW.point) s)
    (inside : ∀ᶠ i in atTop, (HU.selectionWithUnknown HW σ count base free).project
      (BW.point i) ∈ (YU 0).core.realDomain)
    (prior : R.ordinaryInputs start old (HU.selectionWithUnknown HW σ count base free) proj
      (accuracy + 1))
    (fields : R.OrdinaryComparison (HU.selectionWithUnknown HW σ count base free)
      (accuracy + 1) (HU.endpoint.equations idx rfl) (HW.endpoint.equations idxW rfl)) :
    let after : CommonInputs (HU.implicit idx reg ok sc hsc along).endpoint
        (HW.implicit idxW regW okW sw hsw alongW).endpoint R.mode.fresh := ⟨σ, count, base, free⟩
    R.ordinaryInputs (start.trans (HW.implicit_earlier idxW regW okW sw hsw alongW))
      (old.trans (HU.implicit_earlier idx reg ok sc hsc along)) after proj accuracy := by
  intro after
  let JU := (Stage.solveWithRaws YU BU idx HU.ready reg).get ok
  let JW := (Stage.solveWithRaws YW BW idxW HW.ready regW).get okW
  let U' := (HU.implicit idx reg ok sc hsc along).endpoint
  let W' := (HW.implicit idxW regW okW sw hsw alongW).endpoint
  let before := HU.selectionWithUnknown HW σ count base free
  have c := HU.implicit_earlier idx reg ok sc hsc along
  have w := HW.implicit_earlier idxW regW okW sw hsw alongW
  have fixed : w.fixedFree := by
    refine Endpoint.Earlier.fixedFree.of_plain w ?_
    rw [HW.implicit_instructions idxW regW okW sw hsw alongW, List.drop_left]
    intro i hi
    rw [List.mem_singleton.mp hi]
    intro eq
    cases eq
  refine prior.approximate calculus equation track inside w c after fixed ?_
  intro Z tail kept
  let y := W'.inputAt Z tail ∘ Z.anchors.point
  let x := before.project ∘ HW.endpoint.inputAt Z (w.trans tail) ∘ Z.anchors.point
  have keep := fixed.trans kept
  obtain ⟨tr, admitted⟩ := keep.projection (p := before) track inside
  obtain ⟨lim, pos, _⟩ := equation.current calculus (w.trans tail)
  have zero : ∀ᶠ i in atTop, HW.endpoint.equations idxW rfl
      (HW.endpoint.inputAt Z (w.trans tail) (Z.anchors.point i)) = 0 := by
    refine Eventually.of_forall fun i => ?_
    erw [Endpoint.inputAt_trans w tail, HW.implicit_inputAt idxW regW okW sw hsw alongW w,
      Function.comp_apply]
    exact funext (JW.equations_zero (tail.inside _ (Z.anchors.admissible i)))
  obtain ⟨K, residual⟩ := fields.residual (h := start) keep zero
  have dom : ∀ᶠ i in atTop, eraseGraphState (x i) ∈ (JU.scalar 0).core.realDomain :=
    JU.ordinary_erased (B := BU) tr admitted
  have move := JU.ordinary_graph_move (x := x) (K := K) (accuracy := accuracy)
    lim pos tr admitted dom residual
  have erase : eraseGraphState ∘ x = after.project ∘ y := by
    have pre : before.project = ⇑(select (passiveSigma σ q) (Fin.cast free.symm)) :=
      funext before.project_eq_select
    have post : after.project = ⇑(select σ (Fin.cast free.symm)) := funext after.project_eq_select
    funext i
    unfold x y
    rw [pre, post, Endpoint.inputAt_trans w tail, HW.implicit_inputAt idxW regW okW sw hsw alongW w]
    change eraseGraphState (select (passiveSigma σ q) (Fin.cast free.symm) (JW.input _)) = _
    erw [← select_eraseGraphState, show eraseGraphState (JW.input (y i)) = y i from erase_graphInput _ _]
    rfl
  have eq : JU.input ∘ eraseGraphState ∘ x = HU.endpoint.inputAt U' c ∘ after.project ∘ y := by
    erw [erase, HU.implicit_inputAt idx reg ok sc hsc along c]
    rfl
  rw [eq] at move
  unfold x at move
  rw [Endpoint.inputAt_trans w tail] at move
  exact move

#print axioms ordinaryInputs.implicit_step

end Hilbert16.CleanRoom.LiftRequest
