import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCharged
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExecutionCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExecutionSlot
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayCompletion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayForward
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPlan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPosition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayReadout
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySpan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayState
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayTail
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleEquation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixJetBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorAlignment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorExecution
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLeaves
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLineAfter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseReplay
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseSelection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # Differentiated Taylor comparison from the marked position -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.Retest Hilbert16.FlagSequences Hilbert16.EliminationCharts

/-- A completed replay at the position of the transverse equation.
The old input map includes the center solve. All its ordinary
outputs except the replaced last variable are compared with the
actual new outputs at the same independent arguments.
Source: `05-elimination.tex:233–245,264–281,319–337,345–378`. -/
structure ScheduledComparedLift (E D : ScheduledPreparedEndpoint source)
    (p : ScheduledPreparedPosition source (E.n+E.k))
    {w : Fin (p.before.d+1)} {extra : ℕ} (X : ScheduledTransverseInput p.before D w extra)
    (ν : FlagExponent D.m) (r : Space D.n → ℝ) (s : ℕ → ℕ) (order target : ℕ) where
  result : ScheduledPreparedEndpoint source
  pair : ScheduledReplayPair E result
  complete : RealPacketMap D.field result.field
  clock : ℕ → ℕ
  strict : StrictMono clock
  indices : pair.clock = s ∘ clock
  initial : result.chain.initial = D.chain.initial
  index : result.chain.index = D.chain.index ∘ clock
  graph : result.GraphRecipe
  fixed : D.chain.FixedFreeAlong id → result.chain.FixedFreeAlong id
  size : result.n = extra + E.n
  shift : ∀ i, (pair.ordinary i).val = extra + i.val
  root : ∀ x ∈ result.field.core.realDomain,
    result.chain.rootMap.map x = D.chain.rootMap.map (complete.map x)
  sends : result.SendsBalls D complete.map clock
  forward : ∀ j, result.ForwardJets complete.map j
  prior : ∀ p ∈ D.path, (⟨p.before, p.instruction, p.input ∘ complete.map,
    p.index ∘ clock, p.strict.comp strict⟩ : ScheduledPreparedPosition source (result.n+result.k)) ∈ result.path
  charges : ∀ {start}, ChargedSince D start (exponentCoordinates D.m ν) →
    ChargedSince result start pair.width
  node : ∀ j, (complete.oldNode j).val = j.val
  free : ∀ j, (complete.oldFree j).val = j.val
  matched : E.k = p.before.k → ∀ (i : Fin E.k) (j : Fin p.before.k), i.val = j.val →
    pair.free i = complete.oldFree (X.free j)
  free_sample : ∀ a i, result.anchors.point a (Fin.natAdd result.n (complete.oldFree i)) =
    D.anchors.point (clock a) (Fin.natAdd D.n i)
  extra_coordinates : ∀ (i : Fin D.n) (j : Fin result.n), i.val = j.val → i.val < extra →
    (∀ x, complete.map x (Fin.castAdd D.k i) = x (Fin.castAdd result.k j)) ∧
    ∀ a, result.anchors.point a (Fin.castAdd result.k j) =
      D.anchors.point (clock a) (Fin.castAdd D.k i)
  width : ∀ x ∈ result.field.core.realDomain,
    monomialValue result.field pair.width x = D.field.monomial ν (complete.map x)
  equation : ∀ x ∈ result.field.core.realDomain, (D.slots (X.slot w)).value (complete.map x) =
    r (packetOrdinaryInput (complete.map x)) * monomialValue result.field pair.width x
  keeps : ∀ i : Fin (D.d+1), ∃ j : Fin (result.d+1), ∀ x ∈ result.field.core.realDomain,
    (result.slots j).value x = (D.slots i).value (complete.map x)
  jets : ∀ᶠ x in result.sourceFilter,
    ∀ (i : Fin p.before.n) (l : Fin D.n), i.val + 1 < p.before.n → l.val = extra + i.val →
    ∀ j ≤ order, ‖iteratedFDeriv ℝ j (fun y =>
        complete.map y (Fin.castAdd D.k l) - p.input (pair.input y) (Fin.castAdd p.before.k i)) x‖ ≤
      monomialValue result.field pair.width x ^ target

namespace ScheduledAfterSolve

variable {p : ScheduledPreparedPosition source (E.n+E.k)}
  {used : ∀ l : ℕ, Set (Space l)}

private theorem solve_indices {n l q d : ℕ} {a : Space n} {b : Space l}
    {x : Space q} {y : Space 1} {i : Fin q → Fin (d+1)} {j : Fin 1 → Fin (d+1)}
    (eq : Instruction.solve a x i = Instruction.solve b y j) : q = 1 ∧ HEq i j := by
  cases eq
  exact ⟨rfl, HEq.rfl⟩

/-- Specialize the chronological induction to the named scalar
equation. The requested power is paid before any Taylor depth
or receiving chart has been chosen.
Source: `05-elimination.tex:233–245,254–281,307–337`. -/
theorem lift (replay : ScheduledAfterSolve E used p) (laws : ScheduledPreparedRouteLaws source)
    {w : Fin (p.before.d+1)} (one : singleEquation p.instruction w)
    (uncut : p.before.NoCut) (finite : ∀ l, (used l).Finite)
    {extra : ℕ} (X : ScheduledTransverseInput p.before D w extra)
    {ν : FlagExponent D.m} (positive : 0 < ν)
    (moderate : ∀ γ ∈ used p.before.m, exponentOfCoordinates D.m (extendScaleCoefficient X.node γ) < 0 →
      D.SourceModerate (-(extendScaleCoefficient X.node γ)) (exponentCoordinates D.m ν))
    {r : Space D.n → ℝ} (form : ScheduledRatio r)
    (calibrated : ∀ a, (D.slots (X.slot w)).value (D.anchors.point a) =
      r (packetOrdinaryInput (D.anchors.point a)) * D.field.monomial ν (D.anchors.point a))
    {s : ℕ → ℕ} (hs : StrictMono s) (tick : X.clock = p.index ∘ s) (order target : ℕ) :
    Nonempty (ScheduledComparedLift E D p X ν r s order target) := by
  cases replay with
  | @solved Tag M K N d q G free c u Y C H idx reg step old clock strict run =>
    obtain ⟨l, b', u', eq⟩ := one
    change Instruction.solve c u idx = Instruction.solve b' u' (fun _ : Fin 1 => w) at eq
    have matching := solve_indices (d := d) eq
    obtain rfl : q = 1 := matching.1
    have same : idx = fun _ : Fin 1 => w := eq_of_heq matching.2
    let _ : Finite ↥(used (H.implicit _ H.solverReady reg step).endpoint.m) := (finite M).to_subtype
    obtain ⟨R⟩ := X.execute (used := used) step moderate uncut positive (strict.comp hs) tick
      (fun i => congrFun same i) laws form calibrated run hs rfl (order + (target+1))
    refine ⟨⟨R.result, R.final, R.complete, R.clock, R.strict, R.span.indices, R.initial, R.indices,
      R.ready.graph, R.fixed, R.ready.size, R.ready.shift, R.root, R.sends, R.forward, R.prior, R.charges, R.node, R.free,
      R.matched_free, R.free_sample, R.extra_coordinates, R.width, R.equation, R.keeps, ?_⟩⟩
    filter_upwards [R.jets (order := order) (target := target) le_rfl] with x h i l lt eq j hj
    change Fin (N+1) at i
    change i.val + 1 < N+1 at lt
    obtain ⟨z, oldIndex⟩ : ∃ z : Fin N, i = Fin.castAdd 1 z := ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
    subst i
    have newIndex : l = X.selectOrd z := Fin.ext eq
    subst l
    have oldValue (y : Space (R.result.n+R.result.k)) :
        (step.scalarMap 0).map (old (R.final.input y)) (Fin.castAdd K (Fin.castAdd 1 z)) =
          old (R.final.input y) (Fin.castAdd K z) := by
      exact (Fin.append_left (Fin.append (packetOrdinaryInput (n := N) (k := K) (old (R.final.input y)))
        (step.branch.value (old (R.final.input y)))) (packetFreeInput (old (R.final.input y)))
          (Fin.castAdd 1 z)).trans (Fin.append_left _ _ z)
    change ‖iteratedFDeriv ℝ j (fun y =>
      R.complete.map y (Fin.castAdd D.k (X.selectOrd z)) -
        (step.scalarMap 0).map (old (R.final.input y)) (Fin.castAdd K (Fin.castAdd 1 z))) x‖ ≤ _
    simp only [oldValue]
    exact h z j hj

#print axioms lift

end ScheduledAfterSolve

end Hilbert16.CleanRoom.Route
