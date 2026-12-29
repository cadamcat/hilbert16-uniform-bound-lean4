import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveACallFamily
/-! # The one earlier call before the middle append

The first large transfer starts from the residual call. Two later graphs
each extend that call by one coordinate. Those three equations are
definitional for this family, and they determine the finite packed plan.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871;
04-calculus.tex:95–158.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

variable {a : ℕ} {S0 : StableSpec} {η : Space S0.ordinaryDimension}
  {field : StableResidualField S0 η}

def residualBase (S0 : StableSpec) : ℕ := (S0.ordinaryDimension + 1) + 1 + 1

abbrev StepFamily (a d : ℕ) := Fin 1 → PrimitiveCall ((a + (3 + 2)) + d)

abbrev FlatFamily (a d : ℕ) := Fin 1 → PrimitiveCall (a + d)

def residualStep0 (Qe : StableResidualSource field) : StepFamily a (residualBase S0) :=
  fun _ : Fin 1 => stableResidualGraphCall (a := a + (3 + 2)) Qe

/-- The graph flattens the residual call before either extension. -/
def flattenedResidualCall (Qe : StableResidualSource field) :
    FlatFamily a ((3 + 2) + residualBase S0) :=
  fun j => terminalFlattenCall (a := a) (d := 3 + 2) (r := residualBase S0) (residualStep0 Qe j)

def stateResidualCall (Qe : StableResidualSource field) :
    FlatFamily a (((3 + 2) + residualBase S0) + 1) :=
  fun j => terminalExtendCall (a := a) (d := (3 + 2) + residualBase S0) 1 (flattenedResidualCall Qe j)

def middleResidualCall (Qe : StableResidualSource field) :
    FlatFamily a ((((3 + 2) + residualBase S0) + 1) + 1) :=
  fun j => terminalExtendCall (a := a) (d := ((3 + 2) + residualBase S0) + 1) 1
    (stateResidualCall Qe j)

theorem middleResidualCall_concrete (Qe : StableResidualSource field)
    (hQe : PrimitiveLibraryConcretePlanSources Qe.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      ((middleResidualCall (a := a) Qe) j).primitive.library := by
  intro j
  simpa [middleResidualCall, stateResidualCall, flattenedResidualCall] using
    concretePlan_extendCall (a := a) (d := ((3 + 2) + residualBase S0) + 1) 1
      (stateResidualCall Qe j)
      (concretePlan_extendCall (a := a) (d := (3 + 2) + residualBase S0) 1
        (flattenedResidualCall Qe j)
        (concretePlan_renameCall (residualStep0 Qe j)
          (terminalFlattenEmbedding a (3 + 2) (residualBase S0))
          (concretePlan_stableResidualCall (a := a + (3 + 2)) Qe hQe)))

theorem middleResidualCall_of_state (Qe : StableResidualSource field)
    {P : FlatFamily a (((3 + 2) + residualBase S0) + 1)} (h : P = stateResidualCall Qe) :
    (fun j => terminalExtendCall (a := a) (d := ((3 + 2) + residualBase S0) + 1) 1 (P j)) =
      middleResidualCall Qe := by
  funext j
  unfold middleResidualCall
  rw [h]

theorem state_of_flattened (Qe : StableResidualSource field)
    {P : FlatFamily a ((3 + 2) + residualBase S0)} (h : P = flattenedResidualCall Qe) :
    (fun j => terminalExtendCall (a := a) (d := (3 + 2) + residualBase S0) 1 (P j)) =
      stateResidualCall Qe := by
  funext j
  unfold stateResidualCall
  rw [h]

end Hilbert16.RawPackets
