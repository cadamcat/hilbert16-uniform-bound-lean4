import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArgumentGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAPackedOutput
/-! # A finite first endpoint is the composed entry

There is no residual call before the middle source. The finite operation
value is the entry that the middle arguments consume.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871.
-/

noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

theorem additiveA_finite_first_composed_entry (A : ℝ) (pieces : Bool → AdditiveAEndpointPiece S)
    (op : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1))
    (hfirst : pieces (additiveAFirstEndpoint S) = .finite op) (x : Space a) :
    (AdditiveAEndpointPiece.finite op).value C A (additiveAFirstEndpoint S) (x, K.input x) =
      additiveAComposedEntry C A pieces x := by
  unfold additiveAComposedEntry
  rw [hfirst]

theorem additiveA_empty_family_eq {d0 : ℕ} (earlier : Fin 0 → PrimitiveCall (a + d0)) :
    earlier = Fin.elim0 := by
  funext j
  exact Fin.elim0 j

theorem additiveA_finite_first_middle_plan
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (hQm : PrimitiveLibraryConcretePlanSources Qm.library) {d : ℕ}
    (earlier : Fin 0 → PrimitiveCall (a + d)) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (finitePackedCalls earlier Qm.call j).primitive.library :=
  finite_branch_packed_plan earlier Qm.call (empty_earlier_plan earlier)
    (concretePlan_middleCall Qm hQm)

theorem additiveA_finite_first_elim_plan
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (hQm : PrimitiveLibraryConcretePlanSources Qm.library) {d : ℕ} :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (finitePackedCalls (Fin.elim0 : Fin 0 → PrimitiveCall (a + d)) Qm.call j).primitive.library :=
  additiveA_finite_first_middle_plan C Qm hQm Fin.elim0

end Hilbert16.RawPackets
