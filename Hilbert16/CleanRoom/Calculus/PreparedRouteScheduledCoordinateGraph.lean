import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCoordinateEquation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedPosition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlainSteps
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaCompare
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The transverse derivative as an independent argument -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ}
  {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {u : Space 1}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d+1) → RealPacketField Tag F (n+1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core}

/-- At the transverse graph, the old scalar equals the fresh input on
the whole room. On one further selection the graph goes through the
old points, even when the previous calculation was on a center.
Source: `05-elimination.tex:233–269,345–352,710–729`. -/
theorem scheduled_coordinate_graph (laws : ScheduledPreparedRouteLaws source)
    (H : ScheduledPreparedChain source free Y B) (recipe : H.endpoint.GraphRecipe)
    (w : Fin (d + 1)) (fresh : Fin n)
    {g : Space (n + 1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coefficient : ∀ s, ((Y w).core.tree.array s).coeff 0 = realCoefficientGerm g an)
    (zero : g (Fin.append b u) = b fresh)
    (slope : fderiv ℝ g (Fin.append b u) (Pi.single (Fin.last n) 1) ≠ 0)
    (calibrated : ∀ a, (Y w).value (B.point a) = B.point a (Fin.castAdd k fresh.castSucc)) :
    ∃ (Tag' : Type) (Z : Fin (d + 1 + 1) → RealPacketField Tag' F n b)
      (M : AnchoredPacketMap (Y 0) B (Z 0)) (J : ScheduledPreparedChain source free Z M.anchors),
      J.endpoint.GraphRecipe ∧ J.initial = H.initial ∧ J.index = H.index ∘ M.subsequence ∧
      (H.endpoint.NoCut → J.endpoint.NoCut) ∧
      (H.Through → J.Through) ∧ (H.FixedFreeAlong id → J.FixedFreeAlong id) ∧
      (∃ i, (⟨H.endpoint, i, M.map, M.subsequence, M.strictMono⟩ :
        ScheduledPreparedPosition source (n + k)) ∈ J.path) ∧
      PlainExtension H.endpoint J.endpoint M.map M.subsequence M.strictMono ∧
      (∀ i, M.oldNode i = i) ∧ (∀ i, M.oldFree i = i) ∧
      (∀ x (i : Fin n), M.map x (Fin.castAdd k (Fin.castAdd 1 i)) = x (Fin.castAdd k i)) ∧
      (∀ x ∈ (Z 0).core.realDomain, J.rootMap.map x = H.rootMap.map (M.map x)) ∧
      (∀ j : Fin (d + 1), ∀ x ∈ (Z 0).core.realDomain,
        (Z j.castSucc).value x = (Y j).value (M.map x)) ∧
      ∀ x ∈ (Z 0).core.realDomain, (Y w).value (M.map x) = x (Fin.castAdd k fresh) := by
  let f : PacketFormula (d + 1) (n + 1) m k :=
    .add (.base w) (.mul (.const (-1)) (.ordinary fresh.castSucc))
  have valid : Stage.wellFormed Y B f := ⟨trivial, trivial, trivial⟩
  obtain ⟨read, positive, regular⟩ :=
    scheduled_coordinate_equation H laws.formation w fresh an coefficient zero slope
  let K := H.absorb f valid read positive
  let idx := fun _ : Fin 1 => Fin.last (d + 1)
  obtain ⟨step⟩ := laws.solves K idx regular
  have vanish (a : ℕ) : value Y f (B.point a) = 0 := by
    change (Y w).value (B.point a) + (-1) * B.point a (Fin.castAdd k fresh.castSucc) = 0
    rw [calibrated a, neg_one_mul, add_neg_cancel]
  have atStore : ∀ᶠ a in atTop, ∀ i, (read.stored (idx i)).value (read.storedMap.anchors.point a) = 0 := by
    refine Eventually.of_forall fun a i => ?_
    have same : read.storedMap.anchors.point a = B.point (read.storedMap.subsequence a) :=
      read.storedMap.exact_hit a
    exact (read.stored_result_value (read.storedMap.anchors.admissible a)).trans
      ((congrArg (value Y f) same).trans (vanish _))
  obtain ⟨N, after⟩ := eventually_atTop.mp (step.eventually_hit atStore)
  let t (a : ℕ) := a + N
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  let solved := K.implicit idx K.solverReady regular step
  let J := solved.subsequence t ht
  let map := read.storedMap.toRealPacketMap.comp (step.scalarMap 0)
  let clock := read.storedMap.subsequence ∘ step.clock ∘ t
  have exactHit (a : ℕ) : map.map (step.regime.point (t a)) = B.point (clock a) :=
    (after (t a) (Nat.le_add_left _ _)).trans (read.storedMap.exact_hit _)
  let M : AnchoredPacketMap (Y 0) B (step.slots 0) :=
    ⟨map, reindex step.regime t ht, clock, read.storedMap.strictMono.comp (step.strict.comp ht), exactHit⟩
  have graph : solved.endpoint.GraphRecipe :=
    K.graphRecipe_implicit step (H.graphRecipe_absorb _ valid read positive recipe)
  refine ⟨step.graph.Lift, step.slots, M, J, solved.graphRecipe_subsequence t ht graph,
    rfl, rfl, ?_, ?_, ?_, ?_, ?_, fun _ => rfl, fun _ => rfl, ?_, fun _ _ => rfl, ?_, ?_⟩
  · intro noCut
    simp only [J, solved, K, ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path,
      ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path,
      ScheduledPreparedPosition.allSteps_append]
    exact ⟨⟨⟨noCut, True.intro⟩, True.intro⟩, True.intro⟩
  · intro h a
    exact (congrArg H.rootMap.map (exactHit a)).trans (h (clock a))
  · intro fixed
    exact H.fixedFreeAlong_comp (v := id) (t := clock) fixed M.strictMono
  · let before : ScheduledPreparedPosition source (n + 1 + k) :=
      ⟨H.endpoint, .absorb f, read.storedMap.map, read.storedMap.subsequence, read.storedMap.strictMono⟩
    let atSolve : ScheduledPreparedPosition source (n + k) :=
      ⟨K.endpoint, .solve b u idx, (step.scalarMap 0).map, step.clock, step.strict⟩
    let selected : ScheduledPreparedPosition source (n + k) := ⟨solved.endpoint, .select, id, t, ht⟩
    have old : before ∈ K.path := List.mem_append_right _ (List.mem_singleton_self _)
    have mid : atSolve ∈ solved.path := List.mem_append_right _ (List.mem_singleton_self _)
    have last : selected ∈ J.path := List.mem_append_right _ (List.mem_singleton_self _)
    exact ⟨.absorb f, J.beneath_mem selected last _ (solved.beneath_mem atSolve mid before old)⟩
  · have safe : ∀ γ ∈ f.Monomials, 0 ≤ exponentOfCoordinates m γ := by
      simp [f, Monomials]
    exact ((PlainExtension.store H f valid read positive safe).trans
      (PlainExtension.solve K idx regular step)).trans (PlainExtension.select solved t ht)
  · intro x i
    change realOrdinaryGraphInput x (step.branch.value x) (Fin.castAdd k (Fin.castAdd 1 i)) = _
    simp only [realOrdinaryGraphInput, Fin.append_left, packetOrdinaryInput]
  · intro j x hx
    exact (step.slot_value j.castSucc x hx).trans
      (read.stored_old_value j ((step.scalarMap 0).admissible x hx))
  · intro x hx
    have inside := (step.scalarMap 0).admissible x hx
    have equation := (read.stored_result_value inside).symm.trans (step.equation_zero 0 x hx)
    change (Y w).value (M.map x) + (-1) * M.map x (Fin.castAdd k fresh.castSucc) = 0 at equation
    rw [neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at equation
    refine equation.trans ?_
    change realOrdinaryGraphInput x (step.branch.value x) (Fin.castAdd k (Fin.castAdd 1 fresh)) = _
    simp only [realOrdinaryGraphInput, Fin.append_left, packetOrdinaryInput]

#print axioms scheduled_coordinate_graph

end Hilbert16.CleanRoom.Route
