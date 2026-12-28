import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterVisibility
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalFromReading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterInterval
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The selected lower call and its exact-mode estimates -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} (C : ScheduledEvenCenter H i p l)

/-- A single selection identifies the lower slot, the original point
and the entire Taylor interval. The numerical floor can be the
absolute transverse derivative or an inherited numerical floor.
Source: `05-elimination.tex:737–784,818–869`. -/
structure VisibleCall (C : ScheduledEvenCenter H i p l) where
  selected : ℕ → ℕ
  strict : StrictMono selected
  width : NumericalWidth
  line : PreparedCenterLine (Y i) (H.endpoint.slotRegime i) (Fin.last n) p l (C.samples ∘ selected)
  clock : line.clock = C.clock ∘ selected
  center : line.center = C.centerInput ∘ selected

def VisibleCall.TransverseFloor {C : ScheduledEvenCenter H i p l} (V : C.VisibleCall) : Prop :=
  ∀ a, V.width.value a = |V.line.transverse a|

/-- Additional numerical information forced by exact zeros.
Source: `05-elimination.tex:737–767`. -/
structure VisibleCall.ExactData {C : ScheduledEvenCenter H i p l} (V : C.VisibleCall) : Prop where
  width_eq : V.TransverseFloor
  power : ∃ K : ℝ, 0 < K ∧ ∀ a, V.width.value a ^ (2 * l) ≤ K * |C.samples (V.selected a)|
  visible : Visible V.width (C.samples ∘ V.selected)

/-- On exact zeros the next nonzero Taylor coefficient forces the
lower center to be visible on a subsequence at the transverse floor.
Source: `05-elimination.tex:737–784,818–869`. -/
theorem visible_call (high : 1 < p) (multiple : ∀ e, 1 ≤ e → e ≤ p → e ∣ l)
    (positive : 0 < l) {g : Space (n+1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (lower : iteratedFDeriv ℝ (p-1) g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) = 0)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    (zeros : ∀ a, (Y i).value (B.point a) = 0)
    (nonzero : ∀ᶠ a in atTop, ambientJet (List.replicate (p-1) (Fin.castAdd k (Fin.last n))) (Y i).value
      (B.point a) ≠ 0) : ∃ V : C.VisibleCall, V.ExactData := by
  obtain ⟨N, line, clock, center⟩ := C.physical_line an coeff top
  have limit := selected_directional_jet_tendsto_frozen (B := B) (H.rawReady.1.complex i)
    (H.rawReady.2.2.1 i) (fun _ _ => rfl) (H.solverReady.2.1 i) an coeff (Fin.last n) (p-1)
    B.point id strictMono_id B.ordinary_converges (fun _ => rfl)
  rw [lower] at limit
  have nz : ∀ᶠ a in atTop, line.transverse a ≠ 0 := line.strict.tendsto_atTop.eventually nonzero
  have small : Tendsto line.transverse atTop (𝓝 0) := limit.comp line.strict.tendsto_atTop
  obtain ⟨s, hs, width, K, hK, width_eq, bound, visible⟩ :=
    line.exact_visible_clock high multiple positive zeros nz small
  let shift (a : ℕ) := a + N
  have grows : StrictMono shift := fun _ _ hab => Nat.add_lt_add_right hab _
  refine ⟨⟨shift ∘ s, grows.comp hs, width, line.reindex s hs, ?_, ?_⟩,
    width_eq, ⟨K, hK, bound⟩, visible⟩
  · exact congrArg (fun f => f ∘ s) clock
  · exact congrArg (fun f => f ∘ s) center

namespace VisibleCall

variable {C} (V : C.VisibleCall)

def lower : ScheduledPreparedEndpoint source :=
  (C.center.history.subsequence V.selected V.strict).endpoint

def slot : Fin (V.lower.d + 1) := (Fin.last (d+1)).castSucc

theorem lower_visible (exactData : V.ExactData) : Visible V.width (fun a => (V.lower.slots V.slot).value (V.lower.anchors.point a)) :=
  exactData.visible

theorem width_at_hit (a : ℕ) :
    |V.line.transverse a| = |ambientJet (List.replicate (p-1) (Fin.castAdd k (Fin.last n))) (Y i).value
      (B.point (C.clock (V.selected a)))| := by
  exact congrArg
    (fun t => |ambientJet (List.replicate (p-1) (Fin.castAdd k (Fin.last n))) (Y i).value (B.point t)|)
    (congrFun V.clock a)

theorem lower_graph (graph : H.endpoint.GraphRecipe) : V.lower.GraphRecipe :=
  C.center.history.graphRecipe_subsequence V.selected V.strict (C.graphRecipe graph)

theorem lower_initial : V.lower.chain.initial = H.initial := rfl

theorem lower_clock : V.lower.chain.index = H.index ∘ C.clock ∘ V.selected := rfl

theorem lower_projected (a : ℕ) :
    V.lower.anchors.point a = eraseGraphState (B.point (C.clock (V.selected a))) :=
  C.projected _

end VisibleCall

#print axioms visible_call
#print axioms VisibleCall.lower_visible
#print axioms VisibleCall.width_at_hit
#print axioms VisibleCall.lower_graph
#print axioms VisibleCall.lower_projected

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter
