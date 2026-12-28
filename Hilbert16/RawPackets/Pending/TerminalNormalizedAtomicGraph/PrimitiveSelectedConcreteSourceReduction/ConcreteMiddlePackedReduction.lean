import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GeneralGraphFlattening
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveACallFamily
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAOneCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteCallSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcretePackedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # The packed middle call and its kernel reduction

The earlier call is the flattened residual call after both extensions.
The finite packed family appends the middle call and extends once. That
plan is the one the kernel reduction reads.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871;
04-calculus.tex:95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

def middleResidualDegree (S0 : StableSpec) : ℕ :=
  (((3 + 2) + ((S0.ordinaryDimension + 1) + 1 + 1)) + 1) + 1

variable {a : ℕ} {S0 : StableSpec} {η : Space S0.ordinaryDimension}
  {field : StableResidualField S0 η}

theorem middlePacked_concrete (Qe : StableResidualSource field)
    (hQe : PrimitiveLibraryConcretePlanSources Qe.library)
    {S : AdditiveASpec} (Q : AdditiveAMiddleSource S)
    (hQ : PrimitiveLibraryConcretePlanSources Q.library) :
    ∀ j, PrimitiveLibraryConcretePlanSources
      (finitePackedCalls (middleResidualCall (a := a) Qe) Q.call j).primitive.library :=
  finite_branch_packed_plan (middleResidualCall (a := a) Qe) Q.call
    (middleResidualCall_concrete Qe hQe) (concretePlan_middleCall Q hQ)

theorem middle_residual_concrete_reduction (K : ScalarKernel a)
    (Qe : StableResidualSource field)
    (hQe : PrimitiveLibraryConcretePlanSources Qe.library)
    {S : AdditiveASpec} (Q : AdditiveAMiddleSource S)
    (hQ : PrimitiveLibraryConcretePlanSources Q.library)
    (U : Set (Space a)) (hdom : U ⊆ K.domain) (sequence : ℕ → Space a)
    (htail : ∀ᶠ n in atTop, sequence n ∈ U)
    (G : RegularGraph a ((middleResidualDegree S0 + Q.call.argumentCount) + 1))
    (E : Fin ((middleResidualDegree S0 + Q.call.argumentCount) + 1) →
      TerminalExpression (finitePackedCalls (middleResidualCall (a := a) Qe) Q.call))
    (H : Fin a → Fin ((middleResidualDegree S0 + Q.call.argumentCount) + 1) →
      TerminalExpression (finitePackedCalls (middleResidualCall (a := a) Qe) Q.call))
    (e : TerminalExpression (finitePackedCalls (middleResidualCall (a := a) Qe) Q.call))
    (jet : List (Fin a) →
      TerminalExpression (finitePackedCalls (middleResidualCall (a := a) Qe) Q.call))
    (hbase : G.base = U)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (hAdmit : ∀ z ∈ G.ambient, ∀ j,
      ((finitePackedCalls (middleResidualCall (a := a) Qe) Q.call) j).arguments z ∈
        ((finitePackedCalls (middleResidualCall (a := a) Qe) Q.call) j).primitive.kernel.domain)
    (hHreg : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (hH : ∀ x ∈ U, ∀ i j,
      (H i j).eval (Fin.append x (G.branch x)) = fderiv ℝ G.branch x (Pi.single i 1) j)
    (hreg : ∀ z ∈ G.ambient, e.RegularAt z ∧ ∀ word, (jet word).RegularAt z)
    (hvalue : ∀ x ∈ U, e.eval (Fin.append x (G.branch x)) = K.transfer x)
    (hjets : ∀ word x, x ∈ U →
      (jet word).eval (Fin.append x (G.branch x)) = independentJet word K.transfer x)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime
      (finitePackedCalls (middleResidualCall (a := a) Qe) Q.call j)
      (fun n => Fin.append (sequence n) (G.branch (sequence n)))))
    (L : Space a →L[ℝ] ℝ) (large : Tendsto (fun n => L (sequence n)) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) :=
  finite_branch_concrete_reduction K (middleResidualCall (a := a) Qe) Q.call
    (middleResidualCall_concrete Qe hQe) (concretePlan_middleCall Q hQ)
    U hdom sequence htail G E H e jet hbase hE hAdmit hHreg hH hreg hvalue hjets
    regimes L large words

theorem finitePacked_eq_middleResidual (Qe : StableResidualSource field)
    {S : AdditiveASpec} (Q : AdditiveAMiddleSource S)
    {P : Fin 1 → PrimitiveCall (a + middleResidualDegree S0)}
    (hP : P = middleResidualCall (a := a) Qe) :
    finitePackedCalls P Q.call =
      finitePackedCalls (middleResidualCall (a := a) Qe) Q.call := by
  rw [hP]
  rfl

theorem middle_residual_concrete_reduction_of_earlier (K : ScalarKernel a)
    (Qe : StableResidualSource field)
    (hQe : PrimitiveLibraryConcretePlanSources Qe.library)
    {S : AdditiveASpec} (Q : AdditiveAMiddleSource S)
    (hQ : PrimitiveLibraryConcretePlanSources Q.library)
    {P : Fin 1 → PrimitiveCall (a + middleResidualDegree S0)}
    (hP : P = middleResidualCall (a := a) Qe)
    (U : Set (Space a)) (hdom : U ⊆ K.domain) (sequence : ℕ → Space a)
    (htail : ∀ᶠ n in atTop, sequence n ∈ U)
    (G : RegularGraph a ((middleResidualDegree S0 + Q.call.argumentCount) + 1))
    (E : Fin ((middleResidualDegree S0 + Q.call.argumentCount) + 1) →
      TerminalExpression (finitePackedCalls P Q.call))
    (H : Fin a → Fin ((middleResidualDegree S0 + Q.call.argumentCount) + 1) →
      TerminalExpression (finitePackedCalls P Q.call))
    (e : TerminalExpression (finitePackedCalls P Q.call))
    (jet : List (Fin a) → TerminalExpression (finitePackedCalls P Q.call))
    (hbase : G.base = U)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (hAdmit : ∀ z ∈ G.ambient, ∀ j,
      ((finitePackedCalls P Q.call) j).arguments z ∈
        ((finitePackedCalls P Q.call) j).primitive.kernel.domain)
    (hHreg : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (hH : ∀ x ∈ U, ∀ i j,
      (H i j).eval (Fin.append x (G.branch x)) = fderiv ℝ G.branch x (Pi.single i 1) j)
    (hreg : ∀ z ∈ G.ambient, e.RegularAt z ∧ ∀ word, (jet word).RegularAt z)
    (hvalue : ∀ x ∈ U, e.eval (Fin.append x (G.branch x)) = K.transfer x)
    (hjets : ∀ word x, x ∈ U →
      (jet word).eval (Fin.append x (G.branch x)) = independentJet word K.transfer x)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (finitePackedCalls P Q.call j)
      (fun n => Fin.append (sequence n) (G.branch (sequence n)))))
    (L : Space a →L[ℝ] ℝ) (large : Tendsto (fun n => L (sequence n)) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  subst hP
  exact middle_residual_concrete_reduction K Qe hQe Q hQ U hdom sequence htail G E H e jet
    hbase hE hAdmit hHreg hH hreg hvalue hjets regimes L large words

theorem finite_branch_from_witnesses (K : ScalarKernel a)
    (Qe : StableResidualSource field)
    (hQe : PrimitiveLibraryConcretePlanSources Qe.library)
    {S : AdditiveASpec} (Q : AdditiveAMiddleSource S)
    (hQ : PrimitiveLibraryConcretePlanSources Q.library)
    {P0 : Fin 1 → _} {Pflat : Fin 1 → _} {Pstate : Fin 1 → _}
    (P : Fin 1 → PrimitiveCall (a + middleResidualDegree S0))
    (h0 : P0 = residualStep0 Qe)
    (hflat : Pflat = fun j => terminalFlattenCall (P0 j))
    (hstate : Pstate = fun j => terminalExtendCall 1 (Pflat j))
    (hmid : P = fun j => terminalExtendCall 1 (Pstate j))
    (U : Set (Space a)) (hdom : U ⊆ K.domain) (sequence : ℕ → Space a)
    (htail : ∀ᶠ n in atTop, sequence n ∈ U)
    (G : RegularGraph a ((middleResidualDegree S0 + Q.call.argumentCount) + 1))
    (E : Fin ((middleResidualDegree S0 + Q.call.argumentCount) + 1) →
      TerminalExpression (finitePackedCalls P Q.call))
    (H : Fin a → Fin ((middleResidualDegree S0 + Q.call.argumentCount) + 1) →
      TerminalExpression (finitePackedCalls P Q.call))
    (e : TerminalExpression (finitePackedCalls P Q.call))
    (jet : List (Fin a) → TerminalExpression (finitePackedCalls P Q.call))
    (hbase : G.base = U)
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (hAdmit : ∀ z ∈ G.ambient, ∀ j,
      ((finitePackedCalls P Q.call) j).arguments z ∈
        ((finitePackedCalls P Q.call) j).primitive.kernel.domain)
    (hHreg : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (hH : ∀ x ∈ U, ∀ i j,
      (H i j).eval (Fin.append x (G.branch x)) = fderiv ℝ G.branch x (Pi.single i 1) j)
    (hreg : ∀ z ∈ G.ambient, e.RegularAt z ∧ ∀ word, (jet word).RegularAt z)
    (hvalue : ∀ x ∈ U, e.eval (Fin.append x (G.branch x)) = K.transfer x)
    (hjets : ∀ word x, x ∈ U →
      (jet word).eval (Fin.append x (G.branch x)) = independentJet word K.transfer x)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime (finitePackedCalls P Q.call j)
      (fun n => Fin.append (sequence n) (G.branch (sequence n)))))
    (L : Space a →L[ℝ] ℝ) (large : Tendsto (fun n => L (sequence n)) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  have hP : P = middleResidualCall (a := a) Qe :=
    middleResidual_from_witnesses Qe h0 hflat hstate hmid
  exact middle_residual_concrete_reduction_of_earlier K Qe hQe Q hQ hP U hdom sequence htail
    G E H e jet hbase hE hAdmit hHreg hH hreg hvalue hjets regimes L large words

variable {K : ScalarKernel a} {S : AdditiveASpec}

theorem additiveA_first_graph_packed_reduction
    (C : AdditiveACertificate K S)
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (hQ : PrimitiveLibraryConcretePlanSources Q.library)
    (A : ℝ) (pieces : Bool → AdditiveAEndpointPiece S)
    (Qe : StableResidualSource field)
    (hQe : PrimitiveLibraryConcretePlanSources Qe.library)
    (sequence : ℕ → Space a)
    (htail : ∀ᶠ n in atTop, sequence n ∈ additiveACompositionDomain C Q A pieces)
    (G : RegularGraph a ((middleResidualDegree S0 + Q.call.argumentCount) + 1))
    (hbase : G.base = additiveACompositionDomain C Q A pieces)
    (E : Fin ((middleResidualDegree S0 + Q.call.argumentCount) + 1) →
      TerminalExpression (finitePackedCalls (middleResidualCall (a := a) Qe) Q.call))
    (H : Fin a → Fin ((middleResidualDegree S0 + Q.call.argumentCount) + 1) →
      TerminalExpression (finitePackedCalls (middleResidualCall (a := a) Qe) Q.call))
    (e : TerminalExpression (finitePackedCalls (middleResidualCall (a := a) Qe) Q.call))
    (jet : List (Fin a) → TerminalExpression (finitePackedCalls (middleResidualCall (a := a) Qe) Q.call))
    (hE : ∀ z ∈ G.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = G.equation z j)
    (hAdmit : ∀ z ∈ G.ambient, ∀ j,
      ((finitePackedCalls (middleResidualCall (a := a) Qe) Q.call) j).arguments z ∈
        ((finitePackedCalls (middleResidualCall (a := a) Qe) Q.call) j).primitive.kernel.domain)
    (hHreg : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (hH : ∀ x ∈ additiveACompositionDomain C Q A pieces, ∀ i j,
      (H i j).eval (Fin.append x (G.branch x)) = fderiv ℝ G.branch x (Pi.single i 1) j)
    (hreg : ∀ z ∈ G.ambient, e.RegularAt z ∧ ∀ word, (jet word).RegularAt z)
    (hvalue : ∀ x ∈ additiveACompositionDomain C Q A pieces,
      e.eval (Fin.append x (G.branch x)) = K.transfer x)
    (hjets : ∀ word x, x ∈ additiveACompositionDomain C Q A pieces →
      (jet word).eval (Fin.append x (G.branch x)) = independentJet word K.transfer x)
    (regimes : ∀ j, Nonempty (TerminalCallSequenceRegime
      (finitePackedCalls (middleResidualCall (a := a) Qe) Q.call j)
      (fun n => Fin.append (sequence n) (G.branch (sequence n)))))
    (L : Space a →L[ℝ] ℝ) (large : Tendsto (fun n => L (sequence n)) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  have hdom : additiveACompositionDomain C Q A pieces ⊆ K.domain := by
    intro x hx
    exact hx.1.1.1
  exact middle_residual_concrete_reduction K Qe hQe Q hQ
    (additiveACompositionDomain C Q A pieces) hdom sequence htail G E H e jet hbase hE hAdmit
    hHreg hH hreg hvalue hjets regimes L large words

end Hilbert16.RawPackets
