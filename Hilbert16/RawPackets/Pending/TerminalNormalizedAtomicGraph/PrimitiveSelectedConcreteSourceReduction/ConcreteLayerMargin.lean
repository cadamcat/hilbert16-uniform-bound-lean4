import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseComplexFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseFlowReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerGrowingCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCutMargin
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteLayerLibrary
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # The original layer source retains its strict profile margin -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.ComplexExtension
open scoped Topology

/-- The original admitted family constructs its base rectification and
source-backed canonical kernel before choosing one fixed cut. The actual
reanchored middle arguments are eventually admitted to that same kernel.
Source: 07-regular.tex:68–81; 10-terminal.tex:890–945,973–1029. -/
theorem layer_large_clock_forward_source_margin {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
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
            ∀ᶠ n in atTop, layerRectifiedArguments C R v A (sequence (σ n)) ∈ Q.room.kernel.domain := by
  obtain ⟨σ, hσ, p, r, z, b, v, M, hr, hrS, hp, hclock, hright, hparams, hstate,
    hfixed, hv, hvs, hM, htail, hb₀, hbs, hbc, U, ε, Φ, W, V, d,
    hU, hU₀, hε, hΦ, hinit, hode, hmatch, hbound, hder,
    hWo, hline, hV, hreal, hd, hVB, hVD⟩ :=
    layer_large_clock_complex_base_flow C working sequence admitted large
  have hη : ‖p.2.2.2.2 - S.base.parameterCenter‖ < S.base.parameterRadius :=
    (show ‖p.2.2.2.2 - S.base.parameterCenter‖ ≤ C.parameterSlack by
      simpa only [mem_closedBall, dist_eq_norm] using hp.2.2.2.2).trans_lt C.parameterSlack_small
  have hVr (x : Space (S.ordinaryDimension + 3)) (hx : complexify x ∈ W) :
      (V (complexify x)).im = 0 := by
    change (V (realIntoComplex x)).im = 0
    rw [(hreal x hx).2]
    exact Complex.ofReal_im _
  have hreg (x : ComplexSpace (S.ordinaryDimension + 3)) (hx : x ∈ W) :
      fderiv ℂ V x (realIntoComplex (layerBaseFlowStateDirection S)) ≠ 0 :=
    norm_pos_iff.mp (hd.trans_le (hVD x hx))
  obtain ⟨R⟩ := layer_rectified_field_room_exists S p.2.2.2.2 hη hWo hV hline hVr hVB hreg
  obtain ⟨Q, hQ⟩ := layer_rectified_source_with_forwardPlanSources R
  have hηlim : Tendsto (fun n => (C.layout (sequence (σ n))).2.2.2.2) atTop (𝓝 p.2.2.2.2) := by
    have h := ((continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))).tendsto p).comp
      (hparams 1)
    simpa only [layerStripOriginalParameters, layerStripParameters, Function.comp_def] using! h
  obtain ⟨A, hA, hmargin, hinput, hprofiles, hq, hparam, hlimit, hadmit⟩ :=
    layer_rectified_source_fixed_cut_margin C (sequence ∘ σ) (fun n => admitted (σ n))
      (large.comp hσ.tendsto_atTop) z v hv hfixed hηlim R Q
  exact ⟨σ, hσ, p.2.2.2.2, v, A, U, ε, Φ, W, V, d, hη, hU, hU₀, hε, hΦ, hinit, hode,
    hWo, hline, hV, hreal, hd, hVB, hVD, R, Q, hQ, hA, hmargin, hprofiles, hq, hparam,
    z A - v, hinput, hlimit, hadmit⟩

/-- Project the concrete plans on the same selected library. -/
theorem layer_large_clock_concrete_source_margin {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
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
            ∀ᶠ n in atTop, layerRectifiedArguments C R v A (sequence (σ n)) ∈ Q.room.kernel.domain := by
  obtain ⟨σ, hσ, η, v, A, U, ε, Φ, W, V, d, hη, hU, hbase, hε, hΦ, hinit, hode,
    hW, hline, hV, hreal, hd, hVB, hVD, R, Q, forward, remainder⟩ :=
    layer_large_clock_forward_source_margin C working sequence admitted large
  exact ⟨σ, hσ, η, v, A, U, ε, Φ, W, V, d, hη, hU, hbase, hε, hΦ, hinit, hode,
    hW, hline, hV, hreal, hd, hVB, hVD, R, Q, forward.concretePlans, remainder⟩

#print axioms layer_large_clock_forward_source_margin

end Hilbert16.RawPackets
