import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSolvedInputs
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # The projected and exact hits of the derivative section -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledDerivativeSection

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d p : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} (C : ScheduledDerivativeSection H i p)

def ambient := H.absorb _ (derivative_power_wellFormed i (Fin.last n) p) C.read C.positive

def history : ScheduledPreparedChain source free C.step.slots C.step.regime :=
  C.ambient.implicit (fun _ : Fin 1 => Fin.last (d + 1)) C.ambient.solverReady C.regular C.step

def clock := C.read.storedMap.subsequence ∘ C.step.clock

def input := (C.step.scalarMap 0).map

theorem strict : StrictMono C.clock := C.read.storedMap.strictMono.comp C.step.strict

theorem index : C.history.index = H.index ∘ C.clock := rfl

theorem initial : C.history.initial = H.initial := rfl

theorem graphRecipe (graph : H.endpoint.GraphRecipe) : C.history.endpoint.GraphRecipe :=
  C.ambient.graphRecipe_implicit C.step
    (H.graphRecipe_absorb _ (derivative_power_wellFormed i (Fin.last n) p) C.read C.positive graph)

theorem projected (a : ℕ) :
    C.step.regime.point a = eraseGraphState (B.point (C.clock a)) := by
  rw [C.step.regime_point]
  exact congrArg (eraseGraphState (n := n) (k := k) (q := 1)) (C.read.storedMap.exact_hit (C.step.clock a))

theorem input_admissible (x : Space (n + k)) (hx : x ∈ (C.step.slots 0).core.realDomain) :
    C.input x ∈ (Y 0).core.realDomain :=
  C.read.storedMap.admissible _ ((C.step.scalarMap 0).admissible x hx)

theorem root_map (x : Space (n + k)) : C.history.rootMap.map x = H.rootMap.map (C.input x) := rfl

theorem read_slot (j : Fin (d + 1)) (x : Space (n + k)) (hx : x ∈ (C.step.slots 0).core.realDomain) :
    (C.step.slots j.castSucc).value x = (Y j).value (C.input x) :=
  (C.step.slot_value j.castSucc x hx).trans
    (C.read.stored_old_value j ((C.step.scalarMap 0).admissible x hx))

/-- The selected derivative vanishes throughout the graph, at the
original independent variable and with the original free inputs.
Source: `05-elimination.tex:710–748,765–781`. -/
theorem derivative_zero (x : Space (n + k)) (hx : x ∈ (C.step.slots 0).core.realDomain) :
    ambientJet (List.replicate p (Fin.castAdd k (Fin.last n))) (Y i).value (C.input x) = 0 := by
  have asJet : value Y ((PacketFormula.deriv (Fin.last n))^[p] (.base i)) =
      ambientJet (List.replicate p (Fin.castAdd k (Fin.last n))) (Y i).value :=
    eval_iterate_deriv (.base i) (Fin.last n) (fun j => (Y j).value) (Y 0).scale p
  rw [← asJet]
  exact (C.read.stored_result_value ((C.step.scalarMap 0).admissible x hx)).symm.trans
    (C.step.equation_zero 0 x hx)

/-- The corrected independent inputs tend to the original ordinary
base and have the selected old free values exactly. -/
theorem input_limits :
    (∀ a, packetFreeInput (C.input (C.step.regime.point a)) = packetFreeInput (B.point (C.clock a))) ∧
    Tendsto (fun a => packetOrdinaryInput (C.input (C.step.regime.point a))) atTop (𝓝 (Fin.append b u)) := by
  obtain ⟨fixed, converges⟩ := C.step.solved_input_anchor_limits
  refine ⟨fun a => (fixed a).trans ?_, converges⟩
  exact congrArg (packetFreeInput (n := n + 1) (k := k)) (C.read.storedMap.exact_hit (C.step.clock a))

/-- If the original transverse equation vanishes along the input
sequence, the selected branch hits all the original inputs on a tail.
The lower chain has the same initial recipe and one less ordinary input.
Source: `05-elimination.tex:618–626,710–726`. -/
theorem exact_tail (graph : H.endpoint.GraphRecipe) (through : H.Through)
    (zero : ∀ᶠ a in atTop, ambientJet (List.replicate p (Fin.castAdd k (Fin.last n))) (Y i).value
      (B.point a) = 0) :
    ∃ (s : ℕ → ℕ) (grows : StrictMono s),
      let J := C.history.subsequence s grows
      J.Through ∧ J.endpoint.GraphRecipe ∧ J.initial = H.initial ∧ J.index = H.index ∘ C.clock ∘ s ∧
      ∀ a, C.input (C.step.regime.point (s a)) = B.point (C.clock (s a)) := by
  have hit : C.ambient.Through :=
    H.through_absorb _ (derivative_power_wellFormed i (Fin.last n) p) C.read C.positive through
  have vanish : ∀ᶠ a in atTop, ∀ _ : Fin 1,
      (C.read.stored (Fin.last (d + 1))).value (C.read.storedMap.anchors.point a) = 0 := by
    filter_upwards [C.read.storedMap.strictMono.tendsto_atTop.eventually zero] with a ha
    intro _
    have same : C.read.storedMap.anchors.point a = B.point (C.read.storedMap.subsequence a) :=
      C.read.storedMap.exact_hit a
    rw [C.read.stored_result_value (C.read.storedMap.anchors.admissible a), same]
    have asJet : value Y ((PacketFormula.deriv (Fin.last n))^[p] (.base i)) =
        ambientJet (List.replicate p (Fin.castAdd k (Fin.last n))) (Y i).value :=
      eval_iterate_deriv (.base i) (Fin.last n) (fun j => (Y j).value) (Y 0).scale p
    exact (congrFun asJet _).trans ha
  obtain ⟨s, grows, reached, hits⟩ := C.ambient.through_implicit_tail C.step hit vanish
  refine ⟨s, grows, reached, C.history.graphRecipe_subsequence s grows (C.graphRecipe graph),
    rfl, rfl, fun a => ?_⟩
  exact (hits a).trans (C.read.storedMap.exact_hit _)

#print axioms graphRecipe
#print axioms projected
#print axioms read_slot
#print axioms derivative_zero
#print axioms input_limits
#print axioms exact_tail

end Hilbert16.CleanRoom.Route.ScheduledDerivativeSection
