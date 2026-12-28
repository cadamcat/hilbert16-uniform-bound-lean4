import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseComplexFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFixedCutOperations
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedLargeCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedReconstruction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSourceMargin
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteLayerLibrary
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteLayerMargin
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Original layer inputs construct a source chamber and matching endpoint operations -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.ComplexExtension
open scoped Topology

/-- The original large layer family constructs the source first, chooses
one cut with a quantitative profile margin, and retains that same source
and cut through both endpoint operations and an independent call chamber.
The middle identity continues to hold on its common open old domain.
Source: 07-regular.tex:68–81; 10-terminal.tex:846–945,973–1029;
11-counting.tex:724–778,838–871. -/
theorem layer_large_clock_forward_normalized_call {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (working : (PrimitiveCertificate.layer S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧
      ∃ (η : Space S.ordinaryDimension) (v A : ℝ)
        (U : Set (LayerBaseParameters S × ℝ)) (ε : ℝ)
        (Φ : (LayerBaseParameters S × ℝ) × ℝ → ℝ)
        (W : Set (ComplexSpace (S.ordinaryDimension + 3)))
        (V : ComplexSpace (S.ordinaryDimension + 3) → ℂ) (d : ℝ),
        ‖η - S.base.parameterCenter‖ < S.base.parameterRadius ∧
        IsOpen U ∧ ((η, 0), v) ∈ U ∧ 0 < ε ∧
        AnalyticOnNhd ℝ Φ (U ×ˢ Ioo (-ε) (1 + ε)) ∧
        (∀ w ∈ U, Φ (w, 0) = w.2) ∧
        (∀ w ∈ U, ∀ s ∈ Icc (0 : ℝ) 1,
          (w.1, s, Φ (w, s)) ∈ layerBaseDomain S ∧
          HasDerivAt (fun t => Φ (w, t)) (layerBaseField S (w.1, s, Φ (w, s))) s) ∧
        IsOpen W ∧
        (∀ s ∈ Icc (0 : ℝ) 1, realIntoComplex (Fin.cons s (Fin.cons 0 (Fin.cons 0 η))) ∈ W) ∧
        AnalyticOnNhd ℂ V W ∧
        (∀ x : Space (S.ordinaryDimension + 3), realIntoComplex x ∈ W →
          layerBaseFlowCoordinates S v x ∈ U ×ˢ Ioo (-ε) (1 + ε) ∧
          V (realIntoComplex x) = (Φ (layerBaseFlowCoordinates S v x) : ℂ)) ∧
        0 < d ∧ (∀ x ∈ W, ‖V x‖ < S.base.stateBound) ∧
        (∀ x ∈ W, d ≤ ‖fderiv ℂ V x (realIntoComplex (layerBaseFlowStateDirection S))‖) ∧
        ∃ (R : LayerRectifiedFieldRoom S η W V) (Q : LayerRectifiedSource R),
          PrimitiveLibraryForwardPlanSources Q.library ∧
          0 < A ∧ C.amplitude * Real.exp (-A) < Q.room.amp ∧
          (∀ x ∈ K.domain, ‖layerProfiles S.left A 1 (C.layout x).2.1‖ < Q.room.amp ∧
            ‖layerProfiles S.right A 1 (C.layout x).2.2.1‖ < Q.room.amp) ∧
          Tendsto (fun n => (C.layout (sequence (σ n))).1 - 2 * A) atTop atTop ∧
          Tendsto (fun n => layerRectifiedParameter (C.layout (sequence (σ n))).2.2.2.2
            (A / (C.layout (sequence (σ n))).1)) atTop (𝓝 (layerRectifiedParameter η 0)) ∧
          ∃ w : ℝ, |w| < Q.room.inRad ∧
            Tendsto (fun n => K.solution (sequence (σ n)) (A / (C.layout (sequence (σ n))).1) -
              S.base.stateCenter - v) atTop (𝓝 w) ∧
            Nonempty (LargeTerminalCallRoom Q.call
              (fun n => layerRectifiedArguments C R v A (sequence (σ n)))) ∧
            (∃ op : Bool → BoundedAnalyticOperation
                (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))),
              ∀ left : Bool,
                (layerEquiv S.left.count S.right.count S.ordinaryDimension (op left).center).1 = 0 ∧
                Tendsto (fun n => layerStripOrdinaryArguments C A left (sequence (σ n)))
                  atTop (𝓝 (op left).center) ∧
                (∀ x ∈ K.domain, A ≤ (C.layout x).1 →
                  layerStripOrdinaryArguments C A left x ∈ ball (op left).center (op left).radius →
                  (op left).value (layerStripOrdinaryArguments C A left x) =
                    K.solution x (layerStripTime A left (C.layout x).1⁻¹ 1)) ∧
                Tendsto (fun n => K.solution (sequence (σ n))
                  (layerStripTime A left (C.layout (sequence (σ n))).1⁻¹ 1))
                  atTop (𝓝 ((op left).value (op left).center))) ∧
            IsOpen (layerRectifiedCommonDomain C R Q v A) ∧
            AnalyticOnNhd ℝ (layerRectifiedArguments C R v A) (layerCutDomain C A) ∧
            (∀ᶠ n in atTop, sequence (σ n) ∈ layerRectifiedCommonDomain C R Q v A) ∧
            ∀ x ∈ layerRectifiedCommonDomain C R Q v A,
              EqOn (layerRectifiedReconstruction C R Q Φ v A x)
                (layerMiddleOriginalTrajectory C A x) (Icc (0 : ℝ) 1) ∧
              Φ ((((C.layout x).2.2.2.2, A / (C.layout x).1),
                v + Q.room.kernel.transfer (layerRectifiedArguments C R v A x)), 1) + S.base.stateCenter =
                  K.solution x (1 - A / (C.layout x).1) := by
  obtain ⟨σ, hσ, η, v, A, U, ε, Φ, W, V, d, hη, hU, hbase, hε, hΦ, hinit, hode,
    hW, hline, hV, hreal, hd, hVB, hVD, R, Q, hQ, hA, hmargin, hprofiles, hclock, hparam,
    w, hw, hinput, hadmit⟩ := layer_large_clock_forward_source_margin C working sequence admitted large
  obtain ⟨τ, hτ, op, hop⟩ := layer_fixed_cut_endpoint_operations C working A hA
    (sequence ∘ σ) (fun n => admitted (σ n)) (large.comp hσ.tendsto_atTop)
  obtain ⟨ρ, hρ, hroom⟩ := layer_rectified_large_call C R Q v A hA hmargin ((sequence ∘ σ) ∘ τ)
    (fun n => admitted (σ (τ n))) ((large.comp hσ.tendsto_atTop).comp hτ.tendsto_atTop)
    (hparam.comp hτ.tendsto_atTop) w hw (hinput.comp hτ.tendsto_atTop)
  have hregular (x : ComplexSpace (S.ordinaryDimension + 3)) (hx : x ∈ W) :
      fderiv ℂ V x (realIntoComplex (layerBaseFlowStateDirection S)) ≠ 0 :=
    norm_pos_iff.mp (hd.trans_le (hVD x hx))
  refine ⟨σ ∘ τ ∘ ρ, hσ.comp (hτ.comp hρ), η, v, A, U, ε, Φ, W, V, d,
    hη, hU, hbase, hε, hΦ, hinit, hode, hW, hline, hV, hreal, hd, hVB, hVD,
    R, Q, hQ, hA, hmargin, hprofiles, (hclock.comp hτ.tendsto_atTop).comp hρ.tendsto_atTop,
    (hparam.comp hτ.tendsto_atTop).comp hρ.tendsto_atTop, w, hw,
    (hinput.comp hτ.tendsto_atTop).comp hρ.tendsto_atTop, hroom, ⟨op, ?_⟩,
    layerRectifiedCommonDomain_open C R Q v A hA, layer_rectified_arguments_analytic C R v A hA, ?_, ?_⟩
  · intro left
    exact ⟨(hop left).1, (hop left).2.1.comp hρ.tendsto_atTop,
      (hop left).2.2.1, (hop left).2.2.2.comp hρ.tendsto_atTop⟩
  · filter_upwards [(hτ.comp hρ).tendsto_atTop.eventually hadmit,
      ((hclock.comp hτ.tendsto_atTop).comp hρ.tendsto_atTop).eventually (eventually_gt_atTop (0 : ℝ))]
      with n hn hq
    exact ⟨⟨admitted (σ (τ (ρ n))), sub_pos.mp hq⟩, hn⟩
  · intro x hx
    exact ⟨layer_rectified_flow_identity C R Q hΦ hinit hode hW hV hreal hregular A hA.le
      x hx.1.1 hx.1.2.le hx.2,
      layer_rectified_middle_transfer C R Q hΦ hinit hode hW hV hreal hregular A hA.le
        x hx.1.1 hx.1.2.le hx.2⟩

/-- Project the concrete plans on the same selected library. -/
theorem layer_large_clock_concrete_normalized_call {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (working : (PrimitiveCertificate.layer S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧
      ∃ (η : Space S.ordinaryDimension) (v A : ℝ)
        (U : Set (LayerBaseParameters S × ℝ)) (ε : ℝ)
        (Φ : (LayerBaseParameters S × ℝ) × ℝ → ℝ)
        (W : Set (ComplexSpace (S.ordinaryDimension + 3)))
        (V : ComplexSpace (S.ordinaryDimension + 3) → ℂ) (d : ℝ),
        ‖η - S.base.parameterCenter‖ < S.base.parameterRadius ∧
        IsOpen U ∧ ((η, 0), v) ∈ U ∧ 0 < ε ∧
        AnalyticOnNhd ℝ Φ (U ×ˢ Ioo (-ε) (1 + ε)) ∧
        (∀ w ∈ U, Φ (w, 0) = w.2) ∧
        (∀ w ∈ U, ∀ s ∈ Icc (0 : ℝ) 1,
          (w.1, s, Φ (w, s)) ∈ layerBaseDomain S ∧
          HasDerivAt (fun t => Φ (w, t)) (layerBaseField S (w.1, s, Φ (w, s))) s) ∧
        IsOpen W ∧
        (∀ s ∈ Icc (0 : ℝ) 1, realIntoComplex (Fin.cons s (Fin.cons 0 (Fin.cons 0 η))) ∈ W) ∧
        AnalyticOnNhd ℂ V W ∧
        (∀ x : Space (S.ordinaryDimension + 3), realIntoComplex x ∈ W →
          layerBaseFlowCoordinates S v x ∈ U ×ˢ Ioo (-ε) (1 + ε) ∧
          V (realIntoComplex x) = (Φ (layerBaseFlowCoordinates S v x) : ℂ)) ∧
        0 < d ∧ (∀ x ∈ W, ‖V x‖ < S.base.stateBound) ∧
        (∀ x ∈ W, d ≤ ‖fderiv ℂ V x (realIntoComplex (layerBaseFlowStateDirection S))‖) ∧
        ∃ (R : LayerRectifiedFieldRoom S η W V) (Q : LayerRectifiedSource R),
          PrimitiveLibraryConcretePlanSources Q.library ∧
          0 < A ∧ C.amplitude * Real.exp (-A) < Q.room.amp ∧
          (∀ x ∈ K.domain, ‖layerProfiles S.left A 1 (C.layout x).2.1‖ < Q.room.amp ∧
            ‖layerProfiles S.right A 1 (C.layout x).2.2.1‖ < Q.room.amp) ∧
          Tendsto (fun n => (C.layout (sequence (σ n))).1 - 2 * A) atTop atTop ∧
          Tendsto (fun n => layerRectifiedParameter (C.layout (sequence (σ n))).2.2.2.2
            (A / (C.layout (sequence (σ n))).1)) atTop (𝓝 (layerRectifiedParameter η 0)) ∧
          ∃ w : ℝ, |w| < Q.room.inRad ∧
            Tendsto (fun n => K.solution (sequence (σ n)) (A / (C.layout (sequence (σ n))).1) -
              S.base.stateCenter - v) atTop (𝓝 w) ∧
            Nonempty (LargeTerminalCallRoom Q.call
              (fun n => layerRectifiedArguments C R v A (sequence (σ n)))) ∧
            (∃ op : Bool → BoundedAnalyticOperation
                (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))),
              ∀ left : Bool,
                (layerEquiv S.left.count S.right.count S.ordinaryDimension (op left).center).1 = 0 ∧
                Tendsto (fun n => layerStripOrdinaryArguments C A left (sequence (σ n)))
                  atTop (𝓝 (op left).center) ∧
                (∀ x ∈ K.domain, A ≤ (C.layout x).1 →
                  layerStripOrdinaryArguments C A left x ∈ ball (op left).center (op left).radius →
                  (op left).value (layerStripOrdinaryArguments C A left x) =
                    K.solution x (layerStripTime A left (C.layout x).1⁻¹ 1)) ∧
                Tendsto (fun n => K.solution (sequence (σ n))
                  (layerStripTime A left (C.layout (sequence (σ n))).1⁻¹ 1))
                  atTop (𝓝 ((op left).value (op left).center))) ∧
            IsOpen (layerRectifiedCommonDomain C R Q v A) ∧
            AnalyticOnNhd ℝ (layerRectifiedArguments C R v A) (layerCutDomain C A) ∧
            (∀ᶠ n in atTop, sequence (σ n) ∈ layerRectifiedCommonDomain C R Q v A) ∧
            ∀ x ∈ layerRectifiedCommonDomain C R Q v A,
              EqOn (layerRectifiedReconstruction C R Q Φ v A x)
                (layerMiddleOriginalTrajectory C A x) (Icc (0 : ℝ) 1) ∧
              Φ ((((C.layout x).2.2.2.2, A / (C.layout x).1),
                v + Q.room.kernel.transfer (layerRectifiedArguments C R v A x)), 1) + S.base.stateCenter =
                  K.solution x (1 - A / (C.layout x).1) := by
  obtain ⟨σ, hσ, η, v, A, U, ε, Φ, W, V, d, hη, hU, hbase, hε, hΦ, hinit, hode,
    hW, hline, hV, hreal, hd, hVB, hVD, R, Q, forward, remainder⟩ :=
    layer_large_clock_forward_normalized_call C working sequence admitted large
  exact ⟨σ, hσ, η, v, A, U, ε, Φ, W, V, d, hη, hU, hbase, hε, hΦ, hinit, hode,
    hW, hline, hV, hreal, hd, hVB, hVD, R, Q, forward.concretePlans, remainder⟩

#print axioms layer_large_clock_forward_normalized_call

end Hilbert16.RawPackets
