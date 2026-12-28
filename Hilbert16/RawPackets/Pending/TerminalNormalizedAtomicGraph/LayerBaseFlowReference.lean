import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.ComplexExtension.StrongUnit
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseComplexFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerBaseReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerGrowingCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleOriginal
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOriginal
/-! # The original layer family constructs its regular complex base flow -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli Hilbert16.ComplexExtension
open scoped Topology

/-- The original working room and large clock construct the fast endpoint,
the unforced reference starting at that same endpoint, and a common regular
holomorphic base flow centered at that input. These choices precede every
fixed endpoint cut and every subsequent input or amplitude radius.
Source: 07-regular.tex:68–81; 10-terminal.tex:890–945,973–1029. -/
theorem layer_large_clock_complex_base_flow {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (working : (PrimitiveCertificate.layer S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧
      ∃ (p : LayerFiniteParameters S) (r : ℝ) (z b : ℝ → ℝ) (v M : ℝ),
        0 < r ∧ r < S.base.stateBound ∧
        p ∈ layerFiniteParameterBox S 0 C.amplitude r C.parameterSlack ∧
        p.1 = 0 ∧ p.2.2.1 = 0 ∧
        (∀ A : ℝ, Tendsto (fun n => layerStripOriginalParameters C A true (sequence (σ n)))
          atTop (𝓝 p)) ∧
        (∀ x ∈ K.domain, ∀ t ∈ Icc (0 : ℝ) 1, |K.solution x t - S.base.stateCenter| ≤ r) ∧
        (∀ A : ℝ, 0 < A → Tendsto
          (fun n => K.solution (sequence (σ n)) (A / (C.layout (sequence (σ n))).1) - S.base.stateCenter)
          atTop (𝓝 (z A))) ∧
        Tendsto z atTop (𝓝 v) ∧ |v| ≤ r ∧ 0 ≤ M ∧
        (∀ u ∈ Ici (0 : ℝ), |z u - v| ≤ M * Real.exp (-u)) ∧ b 0 = v ∧
        (∀ s ∈ Icc (0 : ℝ) 1, |b s| ≤ r) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, Tendsto
          (fun n => layerMiddleOriginalTrajectory C
            (layerGrowingCut (C.layout (sequence (σ n))).1) (sequence (σ n)) s)
          atTop (𝓝 (b s))) ∧
        ∃ (U : Set (LayerBaseParameters S × ℝ)) (ε : ℝ)
          (Φ : (LayerBaseParameters S × ℝ) × ℝ → ℝ)
          (W : Set (ComplexSpace (S.ordinaryDimension + 3)))
          (V : ComplexSpace (S.ordinaryDimension + 3) → ℂ) (d : ℝ),
          IsOpen U ∧ ((p.2.2.2.2, 0), v) ∈ U ∧ 0 < ε ∧
          AnalyticOnNhd ℝ Φ (U ×ˢ Ioo (-ε) (1 + ε)) ∧
          (∀ w ∈ U, Φ (w, 0) = w.2) ∧
          (∀ w ∈ U, ∀ s ∈ Icc (0 : ℝ) 1,
            (w.1, s, Φ (w, s)) ∈ layerBaseDomain S ∧
            HasDerivAt (fun t => Φ (w, t)) (layerBaseField S (w.1, s, Φ (w, s))) s) ∧
          (∀ s ∈ Icc (0 : ℝ) 1, Φ (((p.2.2.2.2, 0), v), s) = b s) ∧
          (∀ w ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, |Φ (w, s)| < S.base.stateBound) ∧
          (∀ w ∈ U, ∀ s ∈ Icc (0 : ℝ) 1,
            deriv (fun y : ℝ => Φ ((w.1, y), s)) w.2 ≠ 0) ∧
          IsOpen W ∧
          (∀ s ∈ Icc (0 : ℝ) 1,
            realIntoComplex (Fin.cons s (Fin.cons 0 (Fin.cons 0 p.2.2.2.2))) ∈ W) ∧
          AnalyticOnNhd ℂ V W ∧
          (∀ x : Space (S.ordinaryDimension + 3), realIntoComplex x ∈ W →
            layerBaseFlowCoordinates S v x ∈ U ×ˢ Ioo (-ε) (1 + ε) ∧
            V (realIntoComplex x) = (Φ (layerBaseFlowCoordinates S v x) : ℂ)) ∧
          0 < d ∧ (∀ x ∈ W, ‖V x‖ < S.base.stateBound) ∧
          ∀ x ∈ W, d ≤ ‖fderiv ℂ V x (realIntoComplex (layerBaseFlowStateDirection S))‖ := by
  obtain ⟨σ, hσ, p, r, z, b, v, M, hr, hrS, hp, hclock, hright, hparams, hstate,
    hfixed, hv, hvs, hM, htail, hb₀, hbd, hbs, hbc⟩ :=
    layer_large_clock_unforced_base_reference C working sequence admitted large
  have hη : ‖p.2.2.2.2 - S.base.parameterCenter‖ < S.base.parameterRadius :=
    (show ‖p.2.2.2.2 - S.base.parameterCenter‖ ≤ C.parameterSlack by
      simpa only [mem_closedBall, dist_eq_norm] using hp.2.2.2.2).trans_lt C.parameterSlack_small
  obtain ⟨U, ε, Φ, hU, hU₀, hε, hΦ, hinit, hode, hmatch, hbound, hder⟩ :=
    layer_base_regular_flow S p.2.2.2.2 hη r hrS b hbd hbs
  rw [hb₀] at hU₀ hmatch
  obtain ⟨W, V, d, hWo, hline, hV, hreal, hd, hVB, hVD⟩ :=
    layer_base_flow_complex_extension S p.2.2.2.2 v hU hε hΦ hU₀
      (fun s hs => hbound _ hU₀ s hs) (fun s hs => hder _ hU₀ s hs)
  exact ⟨σ, hσ, p, r, z, b, v, M, hr, hrS, hp, hclock, hright, hparams, hstate,
    hfixed, hv, hvs, hM, htail, hb₀, hbs, hbc,
    U, ε, Φ, W, V, d, hU, hU₀, hε, hΦ, hinit, hode, hmatch, hbound, hder,
    hWo, hline, hV, hreal, hd, hVB, hVD⟩

end Hilbert16.RawPackets
