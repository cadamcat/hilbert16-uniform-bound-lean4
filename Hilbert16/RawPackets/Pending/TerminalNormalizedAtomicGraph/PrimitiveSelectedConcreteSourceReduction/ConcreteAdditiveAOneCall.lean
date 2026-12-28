import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GeneralGraphFlattening
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveACallFamily
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteCallSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
/-! # The one earlier call before the middle append

The first large transfer starts from the residual call. Two later graphs
each extend that call by one coordinate. Those three equations are
definitional for this family, and they determine the finite packed plan.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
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

def residualStep1 (Qe : StableResidualSource field) : StepFamily a (residualBase S0 + 1) :=
  fun j => terminalExtendCall (a := a + (3 + 2)) (d := residualBase S0) 1 (residualStep0 Qe j)

def residualStep2 (Qe : StableResidualSource field) :
    StepFamily a ((residualBase S0 + 1) + 1) :=
  fun j => terminalExtendCall (a := a + (3 + 2)) (d := residualBase S0 + 1) 1 (residualStep1 Qe j)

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

theorem flattened_of_step0 (Qe : StableResidualSource field)
    {P : StepFamily a (residualBase S0)} (h : P = residualStep0 Qe) :
    (fun j => terminalFlattenCall (a := a) (d := 3 + 2) (r := residualBase S0) (P j)) =
      flattenedResidualCall Qe := by
  funext j
  unfold flattenedResidualCall
  rw [h]

theorem state_of_flattened (Qe : StableResidualSource field)
    {P : FlatFamily a ((3 + 2) + residualBase S0)} (h : P = flattenedResidualCall Qe) :
    (fun j => terminalExtendCall (a := a) (d := (3 + 2) + residualBase S0) 1 (P j)) =
      stateResidualCall Qe := by
  funext j
  unfold stateResidualCall
  rw [h]

/-- The local-transfer, state, and middle-argument equalities are the
flattened residual call and its two extensions. -/
theorem middleResidual_from_witnesses (Qe : StableResidualSource field)
    {P0 : StepFamily a (residualBase S0)} {Pflat : FlatFamily a ((3 + 2) + residualBase S0)}
    {Pstate : FlatFamily a (((3 + 2) + residualBase S0) + 1)}
    {Pmid : FlatFamily a ((((3 + 2) + residualBase S0) + 1) + 1)}
    (h0 : P0 = residualStep0 Qe)
    (hflat : Pflat = fun j =>
      terminalFlattenCall (a := a) (d := 3 + 2) (r := residualBase S0) (P0 j))
    (hstate : Pstate = fun j =>
      terminalExtendCall (a := a) (d := (3 + 2) + residualBase S0) 1 (Pflat j))
    (hmid : Pmid = fun j =>
      terminalExtendCall (a := a) (d := ((3 + 2) + residualBase S0) + 1) 1 (Pstate j)) :
    Pmid = middleResidualCall Qe := by
  funext j
  dsimp [middleResidualCall, stateResidualCall, flattenedResidualCall, residualStep0]
  rw [hmid, hstate, hflat, h0]
  rfl

theorem middleResidual_concrete_from_witnesses (Qe : StableResidualSource field)
    (hQe : PrimitiveLibraryConcretePlanSources Qe.library)
    {P0 : StepFamily a (residualBase S0)} {Pflat : FlatFamily a ((3 + 2) + residualBase S0)}
    {Pstate : FlatFamily a (((3 + 2) + residualBase S0) + 1)}
    {Pmid : FlatFamily a ((((3 + 2) + residualBase S0) + 1) + 1)}
    (h0 : P0 = residualStep0 Qe)
    (hflat : Pflat = fun j =>
      terminalFlattenCall (a := a) (d := 3 + 2) (r := residualBase S0) (P0 j))
    (hstate : Pstate = fun j =>
      terminalExtendCall (a := a) (d := (3 + 2) + residualBase S0) 1 (Pflat j))
    (hmid : Pmid = fun j =>
      terminalExtendCall (a := a) (d := ((3 + 2) + residualBase S0) + 1) 1 (Pstate j)) :
    ∀ j, PrimitiveLibraryConcretePlanSources (Pmid j).primitive.library := by
  intro j
  rw [middleResidual_from_witnesses Qe h0 hflat hstate hmid]
  exact middleResidualCall_concrete Qe hQe j

theorem residualStep0_eq (Qe : StableResidualSource field) :
    (residualStep0 Qe) 0 = stableResidualGraphCall (a := a + (3 + 2)) Qe := rfl

theorem firstLargeTransfer_call_eq_step0 (Qe : StableResidualSource field) :
    (fun _ : Fin 1 => stableResidualGraphCall (a := a + (3 + 2)) Qe) = residualStep0 Qe := rfl

theorem extend_to_residualStep1 (Qe : StableResidualSource field)
    {P : StepFamily a (residualBase S0)} (h : P = residualStep0 Qe) :
    (fun j => terminalExtendCall (a := a + (3 + 2)) (d := residualBase S0) 1 (P j)) =
      residualStep1 Qe := by
  funext j
  unfold residualStep1
  rw [h]

theorem extend_to_residualStep2 (Qe : StableResidualSource field)
    {P : StepFamily a (residualBase S0 + 1)} (h : P = residualStep1 Qe) :
    (fun j => terminalExtendCall (a := a + (3 + 2)) (d := residualBase S0 + 1) 1 (P j)) =
      residualStep2 Qe := by
  funext j
  unfold residualStep2
  rw [h]

theorem residualStep1_eq (Qe : StableResidualSource field) :
    (residualStep1 Qe) 0 = terminalExtendCall (a := a + (3 + 2))
      (d := (S0.ordinaryDimension + 1) + 1 + 1) 1 ((residualStep0 Qe) 0) := rfl

theorem residualStep2_eq (Qe : StableResidualSource field) :
    (residualStep2 Qe) 0 = terminalExtendCall (a := a + (3 + 2))
      (d := ((S0.ordinaryDimension + 1) + 1 + 1) + 1) 1 ((residualStep1 Qe) 0) := rfl

theorem finite_branch_one_concrete (Qe : StableResidualSource field)
    (hQe : PrimitiveLibraryConcretePlanSources Qe.library)
    {b : ℕ} (source : PrimitiveCall b)
    (hnew : PrimitiveLibraryConcretePlanSources source.primitive.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (terminalExtendCall (a := a + (3 + 2))
        (d := (((residualBase S0 + 1) + 1) + b)) 1
        (terminalAppendedCallFamily (residualStep2 Qe) source j)).primitive.library :=
  finite_branch_one_from_steps (a := a + (3 + 2)) Qe hQe
    (residualStep0 Qe) (residualStep0_eq Qe)
    (residualStep1 Qe) (residualStep1_eq Qe)
    (residualStep2 Qe) (residualStep2_eq Qe)
    source hnew

theorem finite_branch_one_concrete_sources (Qe : StableResidualSource field)
    (hQe : PrimitiveLibraryConcretePlanSources Qe.library)
    {b : ℕ} (source : PrimitiveCall b)
    (hnew : PrimitiveLibraryConcretePlanSources source.primitive.library) :
    ∀ j, PrimitiveLibraryChartCohortSources
      (terminalExtendCall (a := a + (3 + 2))
        (d := (((residualBase S0 + 1) + 1) + b)) 1
        (terminalAppendedCallFamily (residualStep2 Qe) source j)).primitive.library :=
  fun j => (finite_branch_one_concrete Qe hQe source hnew j).cohortSources

theorem one_call_concrete_of_step2 (Qe : StableResidualSource field)
    (hQe : PrimitiveLibraryConcretePlanSources Qe.library)
    {b : ℕ} {P : StepFamily a ((residualBase S0 + 1) + 1)}
    (hP : P = residualStep2 Qe)
    (source : PrimitiveCall b)
    (hnew : PrimitiveLibraryConcretePlanSources source.primitive.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (terminalExtendCall (a := a + (3 + 2))
        (d := (((residualBase S0 + 1) + 1) + b)) 1
        (terminalAppendedCallFamily P source j)).primitive.library := by
  intro j
  rw [hP]
  exact finite_branch_one_concrete Qe hQe source hnew j

theorem one_call_sources_of_step2 (Qe : StableResidualSource field)
    (hQe : PrimitiveLibraryConcretePlanSources Qe.library)
    {b : ℕ} {P : StepFamily a ((residualBase S0 + 1) + 1)}
    (hP : P = residualStep2 Qe)
    (source : PrimitiveCall b)
    (hnew : PrimitiveLibraryConcretePlanSources source.primitive.library) :
    ∀ j, PrimitiveLibraryChartCohortSources
      (terminalExtendCall (a := a + (3 + 2))
        (d := (((residualBase S0 + 1) + 1) + b)) 1
        (terminalAppendedCallFamily P source j)).primitive.library := by
  intro j
  rw [hP]
  exact finite_branch_one_concrete_sources Qe hQe source hnew j

end Hilbert16.RawPackets
