import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveACompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFiniteArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieceControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointStateExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArgumentGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRoomTransport
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GeneralGraphFlattening
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointArgumentData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalRegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OutputStateGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAFiniteFirst
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAFiniteFirstLast
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAPackedOutput
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteCallSources
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteLocalTransferCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteMiddleArgumentCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcretePackedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteTransferStateCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceCallGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceCallGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceOutputStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TransferStateGraphDefs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Finite first output supplied to the concrete reduction

The finite first endpoint has no earlier call. Its transfer, state, and
middle-argument graphs stay on `Fin.elim0`. One middle-source append and
one output coordinate are the finite packed family, and the finite last
operation reduces on that graph.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable
  (planSource : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀},
    RetestablePrimitiveLibrary model → Prop)
  (cohortSources : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀}
    {L : RetestablePrimitiveLibrary model}, planSource L → PrimitiveLibraryChartCohortSources L)
  (concretePlans : ∀ {arity : ℕ} {K₀ : ScalarKernel arity} {model : PrimitiveCertificate K₀}
    {L : RetestablePrimitiveLibrary model}, planSource L → PrimitiveLibraryConcretePlanSources L)

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

theorem additiveA_finite_first_packed_output
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (hQm : PrimitiveLibraryConcretePlanSources Qm.library)
    (A : ℝ) (hA : 1 < A) (pieces : Bool → AdditiveAEndpointPiece S) (sequence : ℕ → Space a)
    (hpieces : ∀ right, (pieces right).Realizes C A right sequence)
    (opF : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1))
    (hfirst : pieces (additiveAFirstEndpoint S) = .finite opF)
    (room : LargeTerminalCallRoom Qm.call
      (fun n => additiveAMiddleArguments C Qm A (sequence n) (additiveAMiddleInput C A (sequence n))))
    (htail : ∀ᶠ n in atTop, sequence n ∈ additiveACompositionDomain C Qm A pieces) :
    ∃ (r : ℕ) (F : RegularGraph a (((((3 + 2) + r) + 1) + 1 + (Hilbert16.BoxKernels.addDim
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension)) + 1))
      (E : Fin (((((3 + 2) + r) + 1) + 1 + (Hilbert16.BoxKernels.addDim
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension)) + 1) → TerminalExpression
        (finitePackedCalls (Fin.elim0 : Fin 0 → PrimitiveCall (a + ((((3 + 2) + r) + 1) + 1)))
          Qm.call))
      (H : Fin a → Fin (((((3 + 2) + r) + 1) + 1 + (Hilbert16.BoxKernels.addDim
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension)) + 1) → TerminalExpression
        (finitePackedCalls (Fin.elim0 : Fin 0 → PrimitiveCall (a + ((((3 + 2) + r) + 1) + 1)))
          Qm.call)),
      F.base = additiveACompositionDomain C Qm A pieces ∧
      (∀ z ∈ F.ambient, ∀ j, (E j).RegularAt z ∧ (E j).eval z = F.equation z j) ∧
      (∀ z ∈ F.ambient, ∀ j,
        ((finitePackedCalls (Fin.elim0 : Fin 0 → PrimitiveCall (a + ((((3 + 2) + r) + 1) + 1)))
          Qm.call) j).arguments z ∈
        ((finitePackedCalls (Fin.elim0 : Fin 0 → PrimitiveCall (a + ((((3 + 2) + r) + 1) + 1)))
          Qm.call) j).primitive.kernel.domain) ∧
      (∀ z ∈ F.ambient, ∀ i j, (H i j).RegularAt z) ∧
      (∀ x ∈ F.base, ∀ i j, (H i j).eval (Fin.append x (F.branch x)) =
        fderiv ℝ F.branch x (Pi.single i 1) j) ∧
      (∀ x ∈ F.base, lastBlockCLM ((((3 + 2) + r) + 1) + 1 + (Hilbert16.BoxKernels.addDim
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension)) 1
        (F.branch x) 0 = additiveAComposedMiddle C Qm A pieces x) ∧
      (∀ x, (fun j => (Fin.append x (F.branch x))
          (additiveALastOriginalEmbedding a r (Hilbert16.BoxKernels.addDim
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension) j)) =
        Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) ∧
      (∀ z ∈ F.ambient, (fun j => z (additiveALastOriginalEmbedding a r (Hilbert16.BoxKernels.addDim
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension) j)) ∈
        (additiveAExtendedEndpointGraph C A hA).ambient) ∧
      (∀ j, Nonempty (TerminalCallSequenceRegime
        (finitePackedCalls (Fin.elim0 : Fin 0 → PrimitiveCall (a + ((((3 + 2) + r) + 1) + 1)))
          Qm.call j)
        (fun n => Fin.append (sequence n) (F.branch (sequence n))))) ∧
      ∀ j, PrimitiveLibraryConcretePlanSources
        (finitePackedCalls (Fin.elim0 : Fin 0 → PrimitiveCall (a + ((((3 + 2) + r) + 1) + 1)))
          Qm.call j).primitive.library := by
  let U := additiveACompositionDomain C Qm A pieces
  let G0 := additiveAExtendedEndpointGraph C A hA
  have hGsub : U ⊆ G0.base := fun x hx => hx.1.1
  let r := S.ordinaryDimension + S.slow.count + 3 + 1
  let f := additiveAExtendedEndpointFiniteExpressions C Fin.elim0 A (additiveAFirstEndpoint S)
    (additiveAExtendedOriginalInputExpression C Fin.elim0)
  have hf (x : Space a) (hx : x ∈ U) : ∀ j, (f j).RegularAt (Fin.append x (G0.branch x)) :=
    additiveAExtendedEndpointFiniteExpressions_regular C Fin.elim0 A hA _ _ (G0.tied x (hGsub hx)).1
      (additiveAExtendedOriginalInputExpression_regular C Fin.elim0 _)
  let P0 : Fin 0 → PrimitiveCall ((a + (3 + 2)) + r) := Fin.elim0
  let e0 : TerminalExpression P0 := .analytic r opF (fun j => .coordinate (j.natAdd (a + (3 + 2))))
  let value0 := fun x => (AdditiveAEndpointPiece.finite opF).value C A (additiveAFirstEndpoint S)
    (x, K.input x)
  let V := terminalExtensionNewProjection a (3 + 2) r ⁻¹' Metric.ball opF.center opF.radius
  have hV : IsOpen V := Metric.isOpen_ball.preimage (terminalExtensionNewProjection a (3 + 2) r).continuous
  have hop (x : Space a) (hx : x ∈ U) :
      additiveAEndpointFiniteArguments C A (additiveAFirstEndpoint S) x ∈
        Metric.ball opF.center opF.radius := by
    have hd := additiveACompositionDomain_endpoint C Qm A pieces hx (additiveAFirstEndpoint S)
    rw [hfirst] at hd
    rw [← additiveAEndpointFiniteStateArguments_original C A (additiveAFirstEndpoint S) x]
    exact hd.2
  have htied (x : Space a) (hx : x ∈ U) :
      Fin.append x ((terminalLocalGraphExtension G0 f U
        (additiveACompositionDomain_open C Qm A hA pieces) hGsub hf).branch x) ∈ V := by
    change terminalExtensionNewProjection a (3 + 2) r _ ∈ Metric.ball opF.center opF.radius
    rw [terminalLocalGraphExtension_branch, terminalExtensionNewProjection_append]
    change (fun j => (f j).eval (Fin.append x (G0.branch x))) ∈ Metric.ball opF.center opF.radius
    rw [additiveAFirstEndpointFiniteExpressions_eval C Fin.elim0 A hA (hGsub hx)]
    exact hop x hx
  obtain ⟨T, P', ET, eT, jetT, _, hsrcT, hbaseT, hbranchT, hambT, hET, hPT, hregT, hidT, _, _,
      hregimesT⟩ :=
    terminal_local_transfer_graph_concrete_calls G0 (additiveAExtendedEndpointEquations C A)
      (fun z hz => additiveAExtendedEndpointEquations_finite C A hA z hz)
      (additiveAExtendedEndpointPartials C Fin.elim0 A)
      (fun z hz i j => additiveAExtendedEndpointBranchJet_regular C Fin.elim0 A hA [i] j hz)
      (fun x hx i j => additiveAExtendedEndpointPartials_derivative C Fin.elim0 A hA i j hx)
      f U (additiveACompositionDomain_open C Qm A hA pieces) hGsub hf V hV htied P0 e0
      (by
        intro z hz
        refine ⟨fun _ => trivial, ?_⟩
        change lastBlockCLM (a + (3 + 2)) r (terminalFlattenCoordinates a (3 + 2) r z) ∈
          Metric.ball opF.center opF.radius
        rw [terminalFlattenCoordinates_last]
        exact hz.2)
      (fun _ _ j => Fin.elim0 j) value0
      (by
        intro x hx
        change opF.value (fun j => (terminalGraphLift f (terminalBranchLift G0.branch x))
          (j.natAdd (a + (3 + 2)))) = _
        simp only [terminalGraphLift, Fin.append_right]
        change opF.value (fun j => (f j).eval (Fin.append x (G0.branch x))) = _
        rw [additiveAExtendedEndpointFiniteExpressions_eval C Fin.elim0 A hA _ _ (hGsub hx),
          additiveAExtendedOriginalInputExpression_eval C Fin.elim0 A hA (hGsub hx)]
        rfl)
      sequence (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
  obtain ⟨Ts, Ps, Es, Hs, _, _, hsrcS, hbaseS, hbranchS, hambS, hEs, hPdomS, hHregS, hHS, hlastS,
      _, _, _, hregS⟩ :=
    terminal_transfer_state_graph_concrete_calls G0 (additiveAExtendedEndpointPartials C Fin.elim0 A)
      (fun z hz i j => additiveAExtendedEndpointBranchJet_regular C Fin.elim0 A hA [i] j hz)
      (fun x hx i j => additiveAExtendedEndpointPartials_derivative C Fin.elim0 A hA i j hx)
      U hGsub value0 sequence f T P' ET eT hbaseT hbranchT hambT hET hPT jetT hregT hidT hsrcT
      hregimesT
  have hsource : ∀ x ∈ U, additiveAMiddleArguments C Qm A x (value0 x) ∈ Qm.room.kernel.domain := by
    intro x hx
    have hfull := additiveA_full_composition C Qm A hA pieces sequence hpieces hx
    have hcomp := additiveA_finite_first_composed_entry C A pieces opF hfirst x
    unfold value0
    rw [hcomp, hfull.1]
    exact hx.1.2
  obtain ⟨R, Pa, Ea, Ha, args, _, hPa, _, hbaseA, hbranchA, hambA, hEa, hPadom, hHregA, hHA, _, _,
      _, hargreg, hargdom, hargs, _, _, _, hregA⟩ :=
    additiveA_middle_argument_graph_concrete_calls C Qm A hA U hGsub value0 sequence hsource f Ts Ps
      Es Hs hbaseS hbranchS hambS hEs hPdomS hHregS hHS hlastS hsrcS hregS
  let valueM := fun x => additiveAComposedMiddle C Qm A pieces x
  have heq : (fun n => additiveAMiddleArguments C Qm A (sequence n)
        (additiveAMiddleInput C A (sequence n))) =ᶠ[atTop]
      (fun n j => (args j).eval (Fin.append (sequence n) (R.branch (sequence n)))) := by
    filter_upwards [htail] with n hn
    have hfull := additiveA_full_composition C Qm A hA pieces sequence hpieces hn
    have hcomp := additiveA_finite_first_composed_entry C A pieces opF hfirst (sequence n)
    rw [← hfull.1, ← hcomp]
    exact (hargs _ hn).symm
  let newRoom := additiveAMiddleRoomOfEventuallyEq Qm _ _ heq room
  have hcall := terminal_source_call_graph R Pa Qm.call Ea hEa hPadom Ha hHregA
    (fun x hx i j => hHA x (by rwa [← hbaseA]) i j) args hargreg
    (fun x hx => hargdom _ (R.tied x hx).1)
    valueM
    (by
      intro x hx
      have hxU : x ∈ U := by rwa [← hbaseA]
      have hfull := additiveA_full_composition C Qm A hA pieces sequence hpieces hxU
      have hcomp := additiveA_finite_first_composed_entry C A pieces opF hfirst x
      change Qm.room.kernel.transfer (fun j => (args j).eval (Fin.append x (R.branch x))) =
        valueM x
      unfold valueM additiveAComposedMiddle
      unfold value0 at hargs
      rw [hfull.2.1, ← hfull.1, ← hcomp]
      exact congrArg Qm.room.kernel.transfer (hargs x hxU))
    sequence (fun j => (by
      have hplan : PrimitiveLibraryConcretePlanSources (Pa j).primitive.library := by
        rw [hPa]
        exact concretePlan_extendCall 1 (Ps j) (hsrcS j)
      exact hplan.cohortSources)) hQm.cohortSources hregA ⟨.large newRoom⟩
  have hout := terminal_source_output_state_graph R Pa Qm.call args valueM sequence hcall
  obtain ⟨Tsrc, _, _, _, hbaseTsrc, hTbranch, hTamb, _, _, _, _, _, _, _, _, _, state⟩ := hout
  obtain ⟨F, E, H, _, hbaseF, hbranchF, hAmbF, hE, hAdmit, hHreg, hH, hcoord, _, _, _, hregimes⟩ :=
    state
  have hzero : Pa = Fin.elim0 := additiveA_empty_family_eq Pa
  subst hzero
  let t := ((((3 + 2) + r) + 1) + 1)
  let d := t + (Hilbert16.BoxKernels.addDim
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension)
  have hbaseU : F.base = U := hbaseF.trans (hbaseTsrc.trans hbaseA)
  have hFproject (x : Space a) :
      terminalExtensionOldProjection a d 1 (Fin.append x (F.branch x)) =
        Fin.append x (Tsrc.branch x) :=
    (congrArg (fun w : Space (d + 1) => terminalExtensionOldProjection a d 1 (Fin.append x w))
      (hbranchF x)).trans (terminalExtensionOldProjection_append x (Tsrc.branch x) _)
  have hTproject (x : Space a) :
      terminalExtensionOldProjection a t (Hilbert16.BoxKernels.addDim
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension) (Fin.append x (Tsrc.branch x)) =
        Fin.append x (R.branch x) :=
    (congrArg (fun w : Space (t + (Hilbert16.BoxKernels.addDim
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension)) =>
        terminalExtensionOldProjection a t (Hilbert16.BoxKernels.addDim
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension) (Fin.append x w)) (hTbranch x)).trans
      (terminalExtensionOldProjection_append x (R.branch x)
        (fun j : Fin (Hilbert16.BoxKernels.addDim
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension) => (args j).eval (Fin.append x (R.branch x))))
  have hproj (x : Space a) : (fun j => (Fin.append x (F.branch x))
        (additiveALastOriginalEmbedding a r (Hilbert16.BoxKernels.addDim
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension) j)) =
      Fin.append x (G0.branch x) := by
    refine (additiveALastOriginalEmbedding_projection _).trans ?_
    refine (congrArg (additiveAMiddleOriginalProjection (a := a) r)
      ((congrArg (terminalExtensionOldProjection a t (Hilbert16.BoxKernels.addDim
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension)) (hFproject x)).trans
        (hTproject x))).trans ?_
    exact additiveAMiddleOriginalProjection_branch C A hA R f hbranchA x
  have hambient (z : Space (a + (d + 1))) (hz : z ∈ F.ambient) :
      (fun j => z (additiveALastOriginalEmbedding a r (Hilbert16.BoxKernels.addDim
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension) j)) ∈ G0.ambient := by
    rw [additiveALastOriginalEmbedding_projection]
    exact (hambA _ (hTamb _ (hAmbF z hz)).1).1
  have hHF (x : Space a) (hx : x ∈ F.base) (i : Fin a) (j : Fin (d + 1)) :
      (H i j).eval (Fin.append x (F.branch x)) = fderiv ℝ F.branch x (Pi.single i 1) j :=
    hH x (hbaseF ▸ hx) i j
  have hcoordF (x : Space a) (hx : x ∈ F.base) :
      lastBlockCLM d 1 (F.branch x) 0 = valueM x := hcoord x (hbaseF ▸ hx)
  exact ⟨r, F, E, H, hbaseU, hE, hAdmit, hHreg, hHF, hcoordF, hproj, hambient, hregimes,
    additiveA_finite_first_elim_plan C Qm hQm⟩

include cohortSources concretePlans in
theorem additiveA_finite_first_finite_last_from_output_with_sources
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Qm : AdditiveAMiddleSource
      (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (hQm : planSource Qm.library)
    (A : ℝ) (hA : 1 < A) (pieces : Bool → AdditiveAEndpointPiece S) (sequence : ℕ → Space a)
    (hpieces : ∀ right, (pieces right).Realizes C A right sequence)
    (opF : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1))
    (hfirst : pieces (additiveAFirstEndpoint S) = .finite opF)
    (opL : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1))
    (hlast : pieces (!additiveAFirstEndpoint S) = .finite opL)
    (room : LargeTerminalCallRoom Qm.call
      (fun n => additiveAMiddleArguments C Qm A (sequence n) (additiveAMiddleInput C A (sequence n))))
    (htail : ∀ᶠ n in atTop, sequence n ∈ additiveACompositionDomain C Qm A pieces)
    (houter : Tendsto (fun n => additiveA_outer_linear C (sequence n)) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ R : KernelBoundaryReduction K words sequence,
      (∀ j, planSource (R.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
        (kernelBoundaryGraphSequence R)) := by
  obtain ⟨r, F, E, H, hbase, hE, hAdmit, hHreg, hH, hcoord, hproj, hambient, hregimes, _⟩ :=
    additiveA_finite_first_packed_output C Qm (concretePlans hQm) A hA pieces sequence hpieces opF hfirst room htail
  let t := ((((3 + 2) + r) + 1) + 1)
  let earlier : Fin 0 → PrimitiveCall (a + t) := Fin.elim0
  let P := finitePackedCalls earlier Qm.call
  let v : TerminalExpression P := terminalStateCoordinate P (0 : Fin 1)
  let value := fun x => additiveAComposedMiddle C Qm A pieces x
  have hcoordEval (x : Space a) (hx : x ∈ F.base) :
      v.eval (Fin.append x (F.branch x)) = value x := by
    rw [terminalStateCoordinate_eval]
    simpa only [terminalExtensionNewProjection, ContinuousLinearMap.comp_apply,
      terminal_lastBlock_append] using hcoord x hx
  have hdomPiece (x : Space a) (hx : x ∈ F.base) :
      (x, value x) ∈ (pieces (!additiveAFirstEndpoint S)).domain C A
        (!additiveAFirstEndpoint S) := by
    have hxU : x ∈ additiveACompositionDomain C Qm A pieces := by rwa [hbase] at hx
    have hstate := (additiveAEndpointActionState_ordered C A hA hxU.1.1).2.2.1
    have hmid := (additiveA_full_composition C Qm A hA pieces sequence hpieces hxU).2.2.1
    have hd := additiveACompositionDomain_endpoint C Qm A pieces hxU (!additiveAFirstEndpoint S)
    rw [hstate, ← hmid] at hd
    exact hd
  have hcut : F.base ⊆ additiveAMiddleCutDomain C A := by
    rw [hbase]
    exact fun x hx => hx.1.1
  have data := additiveA_packed_last_arguments C A hA (!additiveAFirstEndpoint S) (.finite opL) F P H
    hHreg hH (additiveALastOriginalEmbedding a r (Hilbert16.BoxKernels.addDim
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension)) hambient hproj hcut v
    (fun _ _ => trivial) value hcoordEval
    (fun x hx => by rw [← hlast]; exact hdomPiece x hx)
  exact additiveA_finite_first_reduction_with_sources planSource cohortSources C Qm hQm A hA pieces sequence hpieces opL hlast earlier F H
    hHreg hH E hE hAdmit hcoord (additiveALastOriginalEmbedding a r (Hilbert16.BoxKernels.addDim
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).slow.count
        (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀).ordinaryDimension)) hproj
    (fun x hx => by simpa [hbase] using hx) data hregimes (by simpa [hbase] using htail)
    (fun x hx => by
      have hxU : x ∈ additiveACompositionDomain C Qm A pieces := by rwa [hbase] at hx
      exact hxU.1.1.1)
    (additiveA_outer_linear C) houter words

theorem additiveA_finite_first_finite_last_from_output :
    type_of% (@additiveA_finite_first_finite_last_from_output_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources) (fun h => h)) :=
  @additiveA_finite_first_finite_last_from_output_with_sources
      (fun L => PrimitiveLibraryConcretePlanSources L) (fun h => h.cohortSources) (fun h => h)

theorem additiveA_finite_first_finite_last_forward_from_output :
    type_of% (@additiveA_finite_first_finite_last_from_output_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources) (fun h => h.concretePlans)) :=
  @additiveA_finite_first_finite_last_from_output_with_sources
      (fun L => PrimitiveLibraryForwardPlanSources L) (fun h => h.forwardCohorts.cohortSources) (fun h => h.concretePlans)

end Hilbert16.RawPackets
