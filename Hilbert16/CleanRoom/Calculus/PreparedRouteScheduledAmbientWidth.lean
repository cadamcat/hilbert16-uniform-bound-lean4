import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRegularGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SolveRegular
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationBounds.TaylorAtoms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The transverse width on the ambient chart of a visible center -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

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
  {i : Fin (d + 1)} {p l : ℕ}

/-- The one-dimensional limiting square identifies a regular last
derivative for either signed germ of its scalar equation.
Source: `04-calculus.tex:197–221,675–687`, `05-elimination.tex:710–724`. -/
theorem ScheduledTransverse.of_regular (J : ScheduledPreparedChain source free Y B)
    (regular : Stage.Regular Y (fun _ : Fin 1 => i)) : ScheduledTransverse J.endpoint i := by
  obtain ⟨L, analytic, coeff, zero, jac⟩ := regular
  let g := fun t => L t 0
  have an : AnalyticAt ℝ g (Fin.append b u) :=
    ((ContinuousLinearMap.proj 0 : Space 1 →L[ℝ] ℝ).analyticAt _).comp analytic
  refine ⟨g, an, Fin.last n, rfl, fun side => (coeff 0 side).symm, congrFun zero 0, ?_⟩
  let D := fderiv ℝ (fun x => L (Fin.append b x)) u
  have nz : D (Pi.single 0 1) 0 ≠ 0 := by
    intro h
    have eq : D (Pi.single 0 1) = D 0 := by
      rw [map_zero]
      funext j
      rw [Subsingleton.elim j 0]
      exact h
    have bad : (Pi.single 0 1 : Space 1) = 0 := jac.1 eq
    simpa using congrFun bad 0
  exact (solved_jacobian_entry analytic 0 0).symm.trans_ne nz

namespace ScheduledEvenCenter.VisibleCall

variable {C : ScheduledEvenCenter H i p l} (V : C.VisibleCall)

/-- Use the very calculation before its center equation is solved.
The samples are the physical hits, with the clocks already chosen
in the lower visible call. -/
def ambient :=
  C.center.ambient.subsequence (C.center.step.clock ∘ V.selected) (C.center.step.strict.comp V.strict)

def widthSlot : Fin (V.ambient.endpoint.d + 1) := Fin.last (d + 1 + 1)

theorem transverse : ScheduledTransverse V.ambient.endpoint V.widthSlot :=
  ScheduledTransverse.of_regular V.ambient C.center.regular

theorem ambient_graph (graph : H.endpoint.GraphRecipe) : V.ambient.endpoint.GraphRecipe := by
  apply ScheduledPreparedChain.graphRecipe_subsequence
  apply ScheduledPreparedChain.graphRecipe_absorb
  exact H.graphRecipe_absorb _ (center_sum_wellFormed i (Fin.last n) p l (p-1)) C.sum C.positive graph

theorem ambient_through (hit : H.Through) : V.ambient.Through := by
  have same := H.through_absorb _ (center_sum_wellFormed i (Fin.last n) p l (p-1)) C.sum C.positive hit
  have all : C.center.ambient.Through := ScheduledPreparedChain.through_absorb _ _ _ _ _ same
  exact fun a => all (C.center.step.clock (V.selected a))

theorem ambient_index : V.ambient.index = V.lower.chain.index := rfl

theorem ambient_initial : V.ambient.initial = H.initial := rfl

/-- The transverse magnitude is the absolute value of the stored
ambient derivative at the original physical input. The comparison
is made before passing to the projected center.
Source: `05-elimination.tex:710–748,818–852`. -/
theorem ambient_width (a : ℕ) :
    |V.line.transverse a| =
      |(V.ambient.endpoint.slots V.widthSlot).value (V.ambient.endpoint.anchors.point a)| := by
  let t := C.center.step.clock (V.selected a)
  let x := C.center.read.storedMap.anchors.point t
  have room := C.center.read.storedMap.anchors.admissible t
  have old := C.center.read.storedMap.admissible x room
  have same := Hilbert16.EliminationBounds.ambientJet_congr_on
    (C.sum.stored 0).core.realDomain_open (List.replicate (p-1) (Fin.castAdd k (Fin.last n)))
    (C.sum.stored_old_value i) old
  have atHit : x = B.point (C.clock (V.selected a)) :=
    (C.center.read.storedMap.exact_hit t).trans (C.sum.storedMap.exact_hit _)
  have read : (C.center.read.stored (Fin.last (d + 1 + 1))).value x =
      ambientJet (List.replicate (p-1) (Fin.castAdd k (Fin.last n))) (Y i).value x := by
    rw [C.center.read.stored_result_value room]
    exact (congrFun (eval_iterate_deriv (.base i.castSucc) (Fin.last n)
      (fun j => (C.sum.stored j).value) (C.sum.stored 0).scale (p-1)) x).trans same
  refine (V.width_at_hit a).trans (congrArg (fun y : ℝ => |y|) ?_)
  exact ((congrArg (ambientJet (List.replicate (p-1) (Fin.castAdd k (Fin.last n)))
    (Y i).value) atHit.symm).trans read.symm)

#print axioms ScheduledTransverse.of_regular
#print axioms transverse
#print axioms ambient_graph
#print axioms ambient_through
#print axioms ambient_index
#print axioms ambient_width

end ScheduledEvenCenter.VisibleCall

end Hilbert16.CleanRoom.Route
