import Hilbert16.PacketCalculus.SourceDemand.PolynomialSeeds
import Hilbert16.PacketCalculus.SourceDemand.PolynomialResponse
namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint

/-
Unfold the actual response and the captured plan. The polynomial bounds
use the original canonical control truncation, and restricting caps does
not alter transitions or truncations. The goal reduces to reflexivity.
Source: 04-calculus.tex:245–313.
-/
theorem polyCapturedPlannedTransition {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R : PacketRequest m n k b) (ι : Type)
    (A' : ControlledPacketTests F b (polyCapturedPreparedPlan A evalMap p D R).working ι)
    (h : A'.Covers (polyCapturedPreparedPlan A evalMap p D R).comparisons)
    (hr : polyCapturedFamilyRooms A evalMap p D R ι A')
    (E : ∀ i, PacketFlagEvaluation (polyOrdinaryTerminalCore A p) (A'.test i))
    (t : TransitionRequest m) (ht : t ∈ (polyCapturedPreparedPlan A evalMap p D R).working.transitions) :
    ((polyCapturedPlannedResponse A evalMap p D R ι A' h hr E).bounds.transition t ht).truncation =
      (polyCapturedPreparedPlan A evalMap p D R).truncation t ht := by
  rfl

end Hilbert16.PacketCalculus.SourceDemand
