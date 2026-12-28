import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieceControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
/-! # Open composition domains and all old independent derivatives -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
  (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))

theorem additiveACompositionDomain_open (A : ℝ) (hA : 1 < A) (P : Bool → AdditiveAEndpointPiece S) :
    IsOpen (additiveACompositionDomain C Q A P) := by
  have hopen (right : Bool) : IsOpen (additiveAMiddleCutDomain C A ∩
      (fun x => (x, additiveAEndpointActionState C A right x 0)) ⁻¹' (P right).domain C A right) := by
    have ha : AnalyticOnNhd ℝ (fun x => (x, additiveAEndpointActionState C A right x 0))
        (additiveAMiddleCutDomain C A) := fun x hx =>
      analyticAt_id.prod (additiveAEndpointInitialState_analytic C A hA right x hx)
    exact ha.continuousOn.isOpen_inter_preimage (additiveAMiddleCutDomain_open C A)
      ((P right).domain_open C A hA right)
  convert ((additiveAMiddleCommonDomain_open C Q A hA).inter (hopen false)).inter (hopen true) using 1
  ext x
  simp only [additiveACompositionDomain, additiveAMiddleCommonDomain, mem_inter_iff, mem_preimage]
  tauto

theorem additiveACompositionDomain_tail (A : ℝ) (P : Bool → AdditiveAEndpointPiece S)
    (sequence : ℕ → Space a) (hP : ∀ right, (P right).Realizes C A right sequence)
    (middle : ∀ᶠ n in atTop, sequence n ∈ additiveAMiddleCommonDomain C Q A) :
    ∀ᶠ n in atTop, sequence n ∈ additiveACompositionDomain C Q A P := by
  filter_upwards [middle, (hP false).2.2, (hP true).2.2] with n hm hl hr
  exact ⟨hm, hl, hr⟩

/-- Every stage of the actual sequential formula is analytic on one OPEN
old independent domain. Analyticity follows from the explicit operation
and source arguments at their actual admitted inputs.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem additiveA_composition_analytic (A : ℝ) (hA : 1 < A) (P : Bool → AdditiveAEndpointPiece S)
    (sequence : ℕ → Space a) (hP : ∀ right, (P right).Realizes C A right sequence) :
    AnalyticOnNhd ℝ (additiveAComposedEntry C A P) (additiveACompositionDomain C Q A P) ∧
      AnalyticOnNhd ℝ (additiveAComposedMiddleArguments C Q A P) (additiveACompositionDomain C Q A P) ∧
      AnalyticOnNhd ℝ (additiveAComposedMiddle C Q A P) (additiveACompositionDomain C Q A P) ∧
      AnalyticOnNhd ℝ (additiveAComposedTransfer C Q A P) (additiveACompositionDomain C Q A P) := by
  have hentry : AnalyticOnNhd ℝ (additiveAComposedEntry C A P) (additiveACompositionDomain C Q A P) := by
    intro x hx
    have hb := additiveAEndpointActionState_ordered C A hA hx.1.1
    have hd := additiveACompositionDomain_endpoint C Q A P hx (additiveAFirstEndpoint S)
    rw [hb.1] at hd
    exact ((P (additiveAFirstEndpoint S)).value_analytic C A hA _ _ hd).comp
      (f := fun y : Space a => (y, K.input y))
      (analyticAt_id.prod (K.input_analytic x hx.1.1.1))
  have hargs : AnalyticOnNhd ℝ (additiveAComposedMiddleArguments C Q A P) (additiveACompositionDomain C Q A P) := by
    intro x hx
    exact (Q.room.certificate.layout.symm.toContinuousLinearMap.analyticAt _).comp
      (additiveAMiddleTuple_analytic C A hA hx.1.1 (hentry x hx))
  have hmiddle : AnalyticOnNhd ℝ (additiveAComposedMiddle C Q A P) (additiveACompositionDomain C Q A P) := by
    intro x hx
    have hi := (additiveA_full_composition C Q A hA P sequence hP hx).2.1
    have hd : additiveAComposedMiddleArguments C Q A P x ∈ Q.room.kernel.domain := by
      rw [hi]
      exact hx.1.2
    exact (Q.room.kernel.transfer_analytic _ hd).comp (hargs x hx)
  refine ⟨hentry, hargs, hmiddle, ?_⟩
  intro x hx
  have hb := additiveAEndpointActionState_ordered C A hA hx.1.1
  have hi := (additiveA_full_composition C Q A hA P sequence hP hx).2.2.1
  have hd := additiveACompositionDomain_endpoint C Q A P hx (!additiveAFirstEndpoint S)
  rw [hb.2.2.1, ← hi] at hd
  exact ((P (!additiveAFirstEndpoint S)).value_analytic C A hA _ _ hd).comp
    (f := fun y : Space a => (y, additiveAComposedMiddle C Q A P y))
    (analyticAt_id.prod (hmiddle x hx))

/-- Differentiation takes place on the full old independent neighborhood,
before tying any intermediate states or normalized parameters.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem additiveA_composition_old_jets (A : ℝ) (hA : 1 < A) (P : Bool → AdditiveAEndpointPiece S)
    (sequence : ℕ → Space a) (hP : ∀ right, (P right).Realizes C A right sequence)
    (word : List (Fin a)) {x : Space a} (hx : x ∈ additiveACompositionDomain C Q A P) :
    independentJet word (additiveAComposedTransfer C Q A P) x = independentJet word K.transfer x := by
  apply Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq
  filter_upwards [(additiveACompositionDomain_open C Q A hA P).mem_nhds hx] with y hy
  exact (additiveA_full_composition C Q A hA P sequence hP hy).2.2.2

end Hilbert16.RawPackets
