import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteCallSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
/-! # Concrete plans on the selected additive calls

The first endpoint contributes no call when it is finite, and one stable
residual call when it is large. The middle call is appended next. A large
last endpoint appends its own residual call. Graph extensions keep these
plans because `terminalExtendCall` does not change the primitive.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

theorem empty_earlier_plan {a d : ℕ} (P : Fin 0 → PrimitiveCall (a + d)) :
    ∀ j, PrimitiveLibraryConcretePlanSources (P j).primitive.library :=
  fun j => nomatch j

theorem concretePlan_extendFamily {a d r calls : ℕ}
    (P : Fin calls → PrimitiveCall (a + d))
    (h : ∀ j, PrimitiveLibraryConcretePlanSources (P j).primitive.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources (terminalExtendCall r (P j)).primitive.library :=
  fun j => concretePlan_extendCall r (P j) (h j)

/-- Finite packed branch. Extend the appended family, then read each library
off the old call or the new source. -/
theorem finite_branch_packed_plan {a d b calls : ℕ}
    (P : Fin calls → PrimitiveCall (a + d)) (source : PrimitiveCall b)
    (hold : ∀ j, PrimitiveLibraryConcretePlanSources (P j).primitive.library)
    (hnew : PrimitiveLibraryConcretePlanSources source.primitive.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (terminalExtendCall 1 (terminalAppendedCallFamily P source j)).primitive.library :=
  fun j => concretePlan_extendCall 1 (terminalAppendedCallFamily P source j)
    (concretePlan_appendedCalls P source hold hnew j)

/-- Large packed branch. The appended call is either an earlier call or the
new residual source. -/
theorem large_branch_packed_plan {a d b calls : ℕ}
    (P : Fin calls → PrimitiveCall (a + d)) (source : PrimitiveCall b)
    (hold : ∀ j, PrimitiveLibraryConcretePlanSources (P j).primitive.library)
    (hnew : PrimitiveLibraryConcretePlanSources source.primitive.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (terminalAppendedCallFamily P source j).primitive.library :=
  concretePlan_appendedCalls P source hold hnew

/-- No earlier call. The packed plan is the new source extended once. -/
theorem finite_branch_zero_plan {a d b : ℕ}
    (P : Fin 0 → PrimitiveCall (a + d)) (source : PrimitiveCall b)
    (hnew : PrimitiveLibraryConcretePlanSources source.primitive.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (terminalExtendCall 1 (terminalAppendedCallFamily P source j)).primitive.library :=
  finite_branch_packed_plan P source (empty_earlier_plan P) hnew

/-- One earlier call, with a concrete plan already on that call. -/
theorem finite_branch_one_residual_plan {a d b : ℕ}
    (P : Fin 1 → PrimitiveCall (a + d)) (source : PrimitiveCall b)
    (hold0 : PrimitiveLibraryConcretePlanSources (P 0).primitive.library)
    (hnew : PrimitiveLibraryConcretePlanSources source.primitive.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (terminalExtendCall 1 (terminalAppendedCallFamily P source j)).primitive.library := by
  refine finite_branch_packed_plan P source ?_ hnew
  intro j
  fin_cases j
  exact hold0

theorem twiceExtend_residual_library {a : ℕ}
    {S0 : StableSpec} {η : Space S0.ordinaryDimension} {field : StableResidualField S0 η}
    (Qe : StableResidualSource field) :
    (terminalExtendCall 1 (terminalExtendCall 1 (stableResidualGraphCall (a := a) Qe))).primitive.library =
      (stableResidualGraphCall (a := a) Qe).primitive.library :=
  (extendCall_library 1 _).trans (extendCall_library 1 (stableResidualGraphCall (a := a) Qe))

/-- The earlier call after the two state extensions used before the middle append. -/
theorem finite_branch_one_twice_plan {a b : ℕ}
    {S0 : StableSpec} {η : Space S0.ordinaryDimension} {field : StableResidualField S0 η}
    (Qe : StableResidualSource field)
    (hQe : PrimitiveLibraryConcretePlanSources Qe.library)
    (P : Fin 1 → PrimitiveCall (a + ((((S0.ordinaryDimension + 1) + 1 + 1) + 1) + 1)))
    (source : PrimitiveCall b)
    (h : P 0 = terminalExtendCall 1 (terminalExtendCall 1 (stableResidualGraphCall (a := a) Qe)))
    (hnew : PrimitiveLibraryConcretePlanSources source.primitive.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (terminalExtendCall 1 (terminalAppendedCallFamily P source j)).primitive.library :=
  finite_branch_one_residual_plan
    (d := ((((S0.ordinaryDimension + 1) + 1 + 1) + 1) + 1)) P source
    (h.symm ▸ concretePlan_extendCall 1
      (terminalExtendCall 1 (stableResidualGraphCall (a := a) Qe))
      (concretePlan_extendCall 1 (stableResidualGraphCall (a := a) Qe)
        (concretePlan_stableResidualCall (a := a) Qe hQe))) hnew

theorem compose_two_extends {a : ℕ}
    {S0 : StableSpec} {η : Space S0.ordinaryDimension} {field : StableResidualField S0 η}
    (Qe : StableResidualSource field)
    (P0 : Fin 1 → PrimitiveCall (a + ((S0.ordinaryDimension + 1) + 1 + 1)))
    (h0 : P0 0 = stableResidualGraphCall (a := a) Qe)
    (P1 : Fin 1 → PrimitiveCall (a + (((S0.ordinaryDimension + 1) + 1 + 1) + 1)))
    (h1 : P1 0 = terminalExtendCall (a := a)
      (d := (S0.ordinaryDimension + 1) + 1 + 1) 1 (P0 0))
    (P2 : Fin 1 → PrimitiveCall (a + ((((S0.ordinaryDimension + 1) + 1 + 1) + 1) + 1)))
    (h2 : P2 0 = terminalExtendCall (a := a)
      (d := ((S0.ordinaryDimension + 1) + 1 + 1) + 1) 1 (P1 0)) :
    P2 0 = terminalExtendCall 1 (terminalExtendCall 1 (stableResidualGraphCall (a := a) Qe)) := by
  rw [h2, h1, h0]

theorem finite_branch_one_from_steps {a b : ℕ}
    {S0 : StableSpec} {η : Space S0.ordinaryDimension} {field : StableResidualField S0 η}
    (Qe : StableResidualSource field)
    (hQe : PrimitiveLibraryConcretePlanSources Qe.library)
    (P0 : Fin 1 → PrimitiveCall (a + ((S0.ordinaryDimension + 1) + 1 + 1)))
    (h0 : P0 0 = stableResidualGraphCall (a := a) Qe)
    (P1 : Fin 1 → PrimitiveCall (a + (((S0.ordinaryDimension + 1) + 1 + 1) + 1)))
    (h1 : P1 0 = terminalExtendCall (a := a)
      (d := (S0.ordinaryDimension + 1) + 1 + 1) 1 (P0 0))
    (P2 : Fin 1 → PrimitiveCall (a + ((((S0.ordinaryDimension + 1) + 1 + 1) + 1) + 1)))
    (h2 : P2 0 = terminalExtendCall (a := a)
      (d := ((S0.ordinaryDimension + 1) + 1 + 1) + 1) 1 (P1 0))
    (source : PrimitiveCall b)
    (hnew : PrimitiveLibraryConcretePlanSources source.primitive.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (terminalExtendCall 1 (terminalAppendedCallFamily P2 source j)).primitive.library :=
  finite_branch_one_twice_plan Qe hQe P2 source
    (compose_two_extends Qe P0 h0 P1 h1 P2 h2) hnew

/-- The finite last piece in the completed graph uses one extension of the
middle call appended to the earlier family. -/
theorem concrete_finite_last_calls {a d b calls : ℕ}
    (P : Fin calls → PrimitiveCall (a + d)) (source : PrimitiveCall b)
    (hold : ∀ j, PrimitiveLibraryConcretePlanSources (P j).primitive.library)
    (hnew : PrimitiveLibraryConcretePlanSources source.primitive.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (terminalExtendCall 1 (terminalAppendedCallFamily P source j)).primitive.library :=
  finite_branch_packed_plan P source hold hnew

theorem selectedAdditiveA_concrete_calls {a : ℕ} {S : AdditiveASpec}
    (Q : AdditiveAMiddleSource S) (hQ : PrimitiveLibraryConcretePlanSources Q.library)
    (first last : AdditiveAEndpointPiece S)
    (hFirst : match first with
      | .finite _ => True
      | .large _ _ _ Qe _ _ => PrimitiveLibraryConcretePlanSources Qe.library)
    (hLast : match last with
      | .finite _ => True
      | .large _ _ _ Qe _ _ => PrimitiveLibraryConcretePlanSources Qe.library) :
    ∃ (n amb : ℕ) (P : Fin n → PrimitiveCall amb),
      ∀ j, PrimitiveLibraryConcretePlanSources (P j).primitive.library := by
  cases first with
  | finite _ =>
      let P0 : Fin 1 → PrimitiveCall (a + (0 + Q.call.argumentCount)) :=
        fun _ => terminalNewArgumentCall (a := a) (d := 0) Q.call
      have h0 : ∀ j, PrimitiveLibraryConcretePlanSources (P0 j).primitive.library :=
        fun _ => concretePlan_middleCall Q hQ
      cases last with
      | finite _ => exact ⟨_, _, P0, h0⟩
      | large _ _ _ Qe _ _ =>
          exact ⟨_, _, fun j => terminalAppendedCallFamily P0 Qe.call j,
            concretePlan_appendedCalls P0 Qe.call h0 (concretePlan_stableSourceCall Qe hLast)⟩
  | large _ _ _ Qf _ _ =>
      let base : Fin 1 → _ := fun _ => stableResidualGraphCall (a := a) Qf
      have hbase : ∀ j, PrimitiveLibraryConcretePlanSources (base j).primitive.library :=
        concretePlan_oneStableCall Qf hFirst
      let P1 := fun j => terminalAppendedCallFamily base Q.call j
      have h1 : ∀ j, PrimitiveLibraryConcretePlanSources (P1 j).primitive.library :=
        concretePlan_appendedCalls base Q.call hbase (concretePlan_middleCall Q hQ)
      cases last with
      | finite _ => exact ⟨_, _, P1, h1⟩
      | large _ _ _ Qe _ _ =>
          exact ⟨_, _, fun j => terminalAppendedCallFamily P1 Qe.call j,
            concretePlan_appendedCalls P1 Qe.call h1 (concretePlan_stableSourceCall Qe hLast)⟩

/-- The calls before the middle call. A finite first endpoint has none.
A large first endpoint has its one residual call. -/
theorem earlierFamily_concrete {a : ℕ} {S : AdditiveASpec}
    (first : AdditiveAEndpointPiece S)
    (hFirst : match first with
      | .finite _ => True
      | .large _ _ _ Qe _ _ => PrimitiveLibraryConcretePlanSources Qe.library) :
    ∃ (n d : ℕ) (P : Fin n → PrimitiveCall (a + d)),
      ∀ j, PrimitiveLibraryConcretePlanSources (P j).primitive.library := by
  cases first with
  | finite _ =>
      let P0 : Fin 0 → PrimitiveCall (a + 0) := Fin.elim0
      exact ⟨0, 0, P0, empty_earlier_plan P0⟩
  | large _ _ _ Qe _ _ =>
      exact ⟨1, _, fun _ => stableResidualGraphCall (a := a) Qe,
        concretePlan_oneStableCall Qe hFirst⟩

/-- Finite last piece: extend the middle call appended to the earlier family. -/
theorem finiteLastPacked_concrete {a : ℕ} {S : AdditiveASpec}
    (Q : AdditiveAMiddleSource S) (hQ : PrimitiveLibraryConcretePlanSources Q.library)
    (first : AdditiveAEndpointPiece S)
    (hFirst : match first with
      | .finite _ => True
      | .large _ _ _ Qe _ _ => PrimitiveLibraryConcretePlanSources Qe.library) :
    ∃ (n amb : ℕ) (P : Fin n → PrimitiveCall amb),
      ∀ j, PrimitiveLibraryConcretePlanSources (P j).primitive.library := by
  cases first with
  | finite _ =>
      let P0 : Fin 0 → PrimitiveCall (a + 0) := Fin.elim0
      exact ⟨_, _, _, concrete_finite_last_calls P0 Q.call (empty_earlier_plan P0)
        (concretePlan_middleCall Q hQ)⟩
  | large _ _ _ Qe _ _ =>
      exact ⟨_, _, _, concrete_finite_last_calls (fun _ => stableResidualGraphCall (a := a) Qe) Q.call
        (concretePlan_oneStableCall Qe hFirst) (concretePlan_middleCall Q hQ)⟩

/-- Large last piece: append that residual call to the middle family. -/
theorem largeLastPacked_concrete {a : ℕ} {S : AdditiveASpec}
    (Q : AdditiveAMiddleSource S) (hQ : PrimitiveLibraryConcretePlanSources Q.library)
    (first : AdditiveAEndpointPiece S)
    (hFirst : match first with
      | .finite _ => True
      | .large _ _ _ Qe _ _ => PrimitiveLibraryConcretePlanSources Qe.library)
    {S0 : StableSpec} {η : Space S0.ordinaryDimension} {b : StableResidualField S0 η}
    (Qlast : StableResidualSource b)
    (hLast : PrimitiveLibraryConcretePlanSources Qlast.library) :
    ∃ (n amb : ℕ) (P : Fin n → PrimitiveCall amb),
      ∀ j, PrimitiveLibraryConcretePlanSources (P j).primitive.library := by
  cases first with
  | finite _ =>
      let P0 : Fin 0 → PrimitiveCall (a + 0) := Fin.elim0
      let Pmid := fun j => terminalAppendedCallFamily P0 Q.call j
      have hmid := concretePlan_appendedCalls P0 Q.call (empty_earlier_plan P0)
        (concretePlan_middleCall Q hQ)
      exact ⟨_, _, fun j => terminalAppendedCallFamily Pmid Qlast.call j,
        concretePlan_appendedCalls Pmid Qlast.call hmid (concretePlan_stableSourceCall Qlast hLast)⟩
  | large _ _ _ Qe _ _ =>
      let base : Fin 1 → _ := fun _ => stableResidualGraphCall (a := a) Qe
      let Pmid := fun j => terminalAppendedCallFamily base Q.call j
      have hmid := concretePlan_appendedCalls base Q.call (concretePlan_oneStableCall Qe hFirst)
        (concretePlan_middleCall Q hQ)
      exact ⟨_, _, fun j => terminalAppendedCallFamily Pmid Qlast.call j,
        concretePlan_appendedCalls Pmid Qlast.call hmid (concretePlan_stableSourceCall Qlast hLast)⟩

end Hilbert16.RawPackets
