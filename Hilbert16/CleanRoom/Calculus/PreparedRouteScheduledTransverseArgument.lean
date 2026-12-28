import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCoordinateOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExplicitCoordinate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLastCoordinate
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseRetain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The transverse argument obtained by a calibrated coordinate solve -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledCoordinateOpening

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

variable {w : Fin (D.d+1)} (U : ScheduledCoordinateOpening D w)

theorem free_order :
    StrictMono (fun i => U.solved.chart.oldFree (U.retest.paired.free i)) := by
  intro i j h
  change (U.solved.chart.oldFree (U.retest.paired.free i)).val <
    (U.solved.chart.oldFree (U.retest.paired.free j)).val
  rw [U.solved.free, U.solved.free]
  exact U.retest.paired.free.strictMono h

theorem inserted (i : Fin D.n) : (U.retest.paired.ordinary i).val = 1 + i.val := by
  have eq := U.retest.history.2.1.1 i
  have := U.size
  omega

theorem ordinary_after (σ : Equiv.Perm (Fin U.solved.result.n))
    (shift : ∀ i, i ≠ U.solved.axis → (σ i).val + 1 = i.val)
    (x : Space (U.solved.result.n+U.solved.result.k))
    (i : Fin D.n) (j : Fin U.solved.result.n)
    (lt : i.val + 1 < D.n) (eq : j.val = 0 + i.val) :
    ∃ l : Fin U.solved.result.n, σ l = j ∧
      U.solved.chart.map x (Fin.castAdd U.retest.result.k (U.retest.paired.ordinary i)) =
        x (Fin.castAdd U.solved.result.k l) := by
  let l : Fin U.solved.result.n := ⟨i.val + 1, by rw [U.dimension]; exact lt⟩
  have hl : l.val = i.val + 1 := rfl
  have zero := U.solved.axis_val.trans U.first
  have ne : l ≠ U.solved.axis := by intro e; have := congrArg Fin.val e; omega
  have next := shift l ne
  exact ⟨l, Fin.ext (by omega), U.solved.ordinary x l _ (by have := U.inserted i; omega)⟩

set_option maxHeartbeats 1300000 in
/-- Expose the transverse argument without changing the order of
the other ordinary variables. The complete independent product
has the same number of inputs as the original one. Each old slot,
scale and physical reading is preserved as a germ.
Source: `05-elimination.tex:233–245,254–269,345–378`. -/
theorem argument (uncut : D.NoCut) :
    ∃ (J : ScheduledPreparedEndpoint source) (R : ScheduledTransverseInput D J w 0),
      R.clock = U.selected ∧ J.chain.index = D.chain.index ∘ R.clock ∧
      J.chain.initial = U.solved.result.chain.initial ∧
      (D.chain.Through → J.chain.Through) ∧
      (D.chain.FixedFreeAlong id → J.chain.FixedFreeAlong id) ∧
      (∀ a, R.input (J.anchors.point a) = D.anchors.point (R.clock a)) ∧
      (∀ a, scheduledSamples J (R.slot w) a = scheduledSamples D w (R.clock a)) ∧
      J.k = D.k ∧ J.m = D.m ∧
      (∃ (f : Space (J.n+J.k) → Space (U.retest.result.n+U.retest.result.k)),
        PlainExtension U.retest.result J f U.solved.chart.subsequence U.solved.chart.strictMono ∧
        R.input = U.retest.paired.project ∘ f ∧
        Tendsto f J.sourceFilter U.retest.result.sourceFilter ∧
        (∀ᶠ x in J.sourceFilter, ContinuousAt f x) ∧
        (∀ i, (R.node i).val = (U.retest.paired.node i).val) ∧
        (∀ᶠ x in J.sourceFilter, DifferentiableAt ℝ f x) ∧
        (∀ x ∈ J.field.core.realDomain, f x (Fin.castAdd U.retest.result.k U.axis) =
          x (Fin.castAdd J.k R.axis))) ∧
      ∀ a i, J.field.scale (J.anchors.point a) (R.node i) = D.field.scale (D.anchors.point (R.clock a)) i := by
  obtain ⟨σ, Z, M, J, clock, initial, index, graph, through, fixed, good, blocks, plain, nodes, frees,
    arg, root, reads, last, shift, _, coordinate, actual⟩ := U.last_coordinate
  let p := U.retest.paired
  let V := U.solved.result
  let φ := U.solved.chart.map ∘ M.map
  let z := p.project ∘ φ
  have pair := U.retest.history.1
  rw [U.clock, Function.id_comp] at pair
  have valid := U.retest.history.noCut uncut
  have reach := (U.blocks uncut).comp (blocks uncut) strictMono_id
  have maps : J.endpoint.SendsBalls D z U.selected :=
    (projection_sends p pair).comp reach U.solved.chart.strictMono
  have hit (a : ℕ) : z (M.anchors.point a) = D.anchors.point (U.selected a) := by
    change p.project (U.solved.chart.map (M.map (M.anchors.point a))) = _
    rw [M.exact_hit, clock]
    exact U.hit _
  have center : (V.b ∘ σ.symm) (σ U.solved.axis) = 0 := by
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    exact U.solved.centered
  have free := U.retest.fixed
  rw [U.clock] at free
  let emb := p.node.trans U.solved.chart.oldNode
  have scales (x : Space (V.n+V.k)) (hx : x ∈ (Z 0).core.realDomain) (i : Fin D.m) :
      (Z 0).scale x (emb i) = U.retest.result.field.scale (φ x) (p.node i) := by
    have eq := M.current_scale x hx (emb i)
    rw [nodes] at eq
    exact eq.trans (U.solved.chart.current_scale _ (M.admissible _ hx) _)
  let τ : Fin D.k ↪o Fin V.k := OrderEmbedding.ofStrictMono _ U.free_order
  refine ⟨J.endpoint, {
    input := z
    clock := U.selected
    strict := U.strict
    maps := maps
    uncut := good uncut
    graph := graph
    size := U.dimension.trans (Nat.zero_add _).symm
    axis := σ U.solved.axis
    last := last
    center := center
    slot := U.solved.slot ∘ p.slot
    node := emb
    free := τ
    coordinate := coordinate
    smooth := ?_
    ordinary := ?_
    free_input := ?_
    reads := ?_
  }, rfl, index, initial, through, fixed ∘ U.solved.fixed ∘ free, hit, actual, U.solved.count.trans U.inputs, U.solved.scale.trans U.count, ?_, ?_⟩
  · filter_upwards [(good uncut).source_inside] with x hx
    have analytic := (U.solved.chart.analytic _ (M.admissible x hx)).comp (M.analytic x hx)
    change AnalyticAt ℝ (p.project ∘ φ) x
    rw [p.project_eq]
    exact ((coordinateSelector p.position).analyticAt _).comp analytic
  · intro x hx i j lt eq
    obtain ⟨l, same, val⟩ := U.ordinary_after σ shift (M.map x) i j lt eq
    change p.project (φ x) (Fin.castAdd D.k i) = _
    rw [ScheduledPreparedRetention.project, Fin.append_left]
    exact val.trans ((arg _ l).trans (congrArg (fun t => x (Fin.castAdd V.k t)) same))
  · intro x hx i
    change p.project (φ x) (Fin.natAdd D.n i) = _
    rw [ScheduledPreparedRetention.project, Fin.append_right]
    have eq := M.free_input x hx (τ i)
    rw [frees] at eq
    exact (U.solved.chart.free_input _ (M.admissible x hx) (p.free i)).trans eq
  · have old := (reach.tendsto_source U.solved.chart.strictMono).eventually
      (p.source_readings pair uncut valid)
    filter_upwards [(good uncut).source_inside, old] with x hx h
    have an := (U.solved.chart.analytic _ (M.admissible x hx)).comp (M.analytic x hx)
    have cont : ContinuousAt φ x := an.continuousAt
    filter_upwards [(Z 0).core.realDomain_open.mem_nhds hx, cont.eventually h] with y hy read
    refine ⟨fun i => (reads _ y hy).trans ((U.solved.reads _ _ (M.admissible _ hy)).trans
      (read.value i)), fun i => (scales y hy i).trans (read.scale i), ?_⟩
    exact (root y).trans ((U.solved.root _ (M.admissible _ hy)).trans read.map)
  · refine ⟨φ, U.solved.plain.trans plain, rfl, reach.tendsto_source U.solved.chart.strictMono,
      ?_, fun i => U.solved.node (p.node i), ?_, ?_⟩
    · filter_upwards [(good uncut).source_inside] with x hx
      have an := (U.solved.chart.analytic _ (M.admissible x hx)).comp (M.analytic x hx)
      have on : ContinuousAt φ x := an.continuousAt
      exact on
    · filter_upwards [(good uncut).source_inside] with x hx
      have an := (U.solved.chart.analytic _ (M.admissible x hx)).comp (M.analytic x hx)
      have on : DifferentiableAt ℝ φ x := an.differentiableAt
      exact on
    · intro x _
      exact (U.solved.ordinary (M.map x) U.solved.axis U.axis U.solved.axis_val).trans
        (arg x U.solved.axis)
  · intro a i
    have hit' : φ (M.anchors.point a) = U.retest.result.anchors.point (U.solved.chart.subsequence a) := by
      unfold φ
      rw [Function.comp_apply, M.exact_hit, clock]
      change U.solved.chart.map (V.anchors.point a) = _
      rw [show V.anchors = U.solved.chart.anchors from U.solved.anchors, U.solved.chart.exact_hit]
    refine (scales _ (M.anchors.admissible a) i).trans ?_
    rw [hit']
    exact ((U.samples.read _).scale i).trans (congrArg (fun x => D.field.scale x i) (U.samples.hit _))

#print axioms free_order
#print axioms inserted
#print axioms ordinary_after
#print axioms argument

end Hilbert16.CleanRoom.Route.ScheduledCoordinateOpening
