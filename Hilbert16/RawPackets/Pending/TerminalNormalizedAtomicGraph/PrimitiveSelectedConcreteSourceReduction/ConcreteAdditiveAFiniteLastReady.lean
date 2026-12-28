import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveACompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieceControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSourceField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelBoundarySubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAFiniteFirstLarge
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAFiniteFirstOutput
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAFiniteLastGlue
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveALargeLastReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedConcreteSourceReduction.ConcreteAdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Additive pieces supplied to a concrete kernel reduction

A large first piece keeps the packed reduction already built for either
last piece. A finite first piece with a finite last piece uses the empty
earlier family and the finite packed output.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

abbrev AdditivePieceReductionReady (K : ScalarKernel a) (words : Finset (List (Fin a)))
    (sequence : ℕ → Space a) : Prop :=
  ∃ R : KernelBoundaryReduction K words sequence,
    (∀ j, PrimitiveLibraryConcretePlanSources (R.rewriting.call j).primitive.library) ∧
    ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
      (kernelBoundaryGraphSequence R))

theorem additiveA_remaining_finite_last_ready {limit : Space a}
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (converges : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).withoutClocks
      (sequence n)) atTop (𝓝 limit))
    (ratio : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).clock 1 (sequence n) /
      (PrimitiveCertificate.additiveA S C).clock 0 (sequence n)) atTop atTop)
    (selected : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).clock 0 (sequence n)) atTop atTop ∨
      ∃ q : ℝ, 1 < q ∧ Tendsto (fun n => (PrimitiveCertificate.additiveA S C).clock 0 (sequence n))
        atTop (𝓝 q))
    (houter : Tendsto (fun n => additiveA_outer_linear C (sequence n)) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ) (pieces : Bool → AdditiveAEndpointPiece S),
      (∀ {center₀ : Space (S.ordinaryDimension + S.slow.count + 2)}
        {b₀ : AdditiveAActionStableField S center₀}
        {B₀ : StableResidualField b₀.spec center₀} {Qr : StableResidualSource B₀} {D : ℝ}
        {op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)}
        {opLast : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1)},
        pieces (additiveAFirstEndpoint S) = .large center₀ b₀ B₀ Qr D op →
        pieces (!additiveAFirstEndpoint S) = .finite opLast →
        AdditivePieceReductionReady K words sequence) ∧
      (∀ {center₀ : Space (S.ordinaryDimension + S.slow.count + 2)}
        {b₀ : AdditiveAActionStableField S center₀}
        {B₀ : StableResidualField b₀.spec center₀} {Qr : StableResidualSource B₀} {D : ℝ}
        {op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)}
        {centerL : Space (S.ordinaryDimension + S.slow.count + 2)}
        {bL : AdditiveAActionStableField S centerL} {BL : StableResidualField bL.spec centerL}
        {QrL : StableResidualSource BL} {DL : ℝ}
        {opL : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)},
        pieces (additiveAFirstEndpoint S) = .large center₀ b₀ B₀ Qr D op →
        pieces (!additiveAFirstEndpoint S) = .large centerL bL BL QrL DL opL →
        AdditivePieceReductionReady K words sequence) ∧
      (∀ {opF opL : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1)},
        pieces (additiveAFirstEndpoint S) = .finite opF →
        pieces (!additiveAFirstEndpoint S) = .finite opL →
        AdditivePieceReductionReady K words sequence) ∧
      (∀ {opF : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1)}
        {centerL : Space (S.ordinaryDimension + S.slow.count + 2)}
        {bL : AdditiveAActionStableField S centerL} {BL : StableResidualField bL.spec centerL}
        {Qr : StableResidualSource BL} {DL : ℝ}
        {opL : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)},
        pieces (additiveAFirstEndpoint S) = .finite opF →
        pieces (!additiveAFirstEndpoint S) = .large centerL bL BL Qr DL opL →
        AdditivePieceReductionReady K words sequence) := by
  obtain ⟨η₀, hη₀, Qm, hQm, A, σ, pieces, hσ, hA, roomN, hall, hReal, hPlan, _⟩ :=
    additiveA_remaining_full_concrete C working sequence admitted limit converges ratio selected
  obtain ⟨room⟩ := roomN
  have hAone : 1 < A := by linarith only [hA]
  refine ⟨σ, hσ, pieces, ?_, ?_, ?_, ?_⟩
  · intro center₀ b₀ B₀ Qr D op opLast hfirst hlast
    have hQr := hPlan (additiveAFirstEndpoint S)
    rw [hfirst] at hQr
    have htail := additiveACompositionDomain_tail C Qm A pieces (sequence ∘ σ) hReal
      (Eventually.of_forall fun n => (hall n).1)
    obtain ⟨Rσ, hsrc, hreg⟩ := additiveA_large_first_finite_last_from_realizes C b₀ B₀ Qr
      Qm hQm hQr A hAone D op pieces hfirst opLast hlast (sequence ∘ σ) hReal
      (fun n => (hall n).1.1) room htail (houter.comp hσ.tendsto_atTop) words
    refine ⟨kernelBoundaryReductionFromSubsequence σ hσ Rσ, hsrc, ?_⟩
    intro j
    obtain ⟨ρ⟩ := hreg j
    exact ⟨ρ⟩
  · intro center₀ b₀ B₀ Qr D op centerL bL BL QrL DL opL hfirst hlast
    have hQr := hPlan (additiveAFirstEndpoint S)
    rw [hfirst] at hQr
    have hnew := hPlan (!additiveAFirstEndpoint S)
    rw [hlast] at hnew
    have htail := additiveACompositionDomain_tail C Qm A pieces (sequence ∘ σ) hReal
      (Eventually.of_forall fun n => (hall n).1)
    obtain ⟨Rσ, hsrc, hreg⟩ := additiveA_large_first_large_last_from_realizes C b₀ B₀ Qr
      Qm hQm hQr A hAone D op pieces hfirst QrL DL opL hlast hnew (sequence ∘ σ) hReal
      (fun n => (hall n).1.1) room htail (additiveA_outer_linear C) (houter.comp hσ.tendsto_atTop)
      words
    refine ⟨kernelBoundaryReductionFromSubsequence σ hσ Rσ, hsrc, ?_⟩
    intro j
    obtain ⟨ρ⟩ := hreg j
    exact ⟨ρ⟩
  · intro opF opL hfirst hlast
    have htail := additiveACompositionDomain_tail C Qm A pieces (sequence ∘ σ) hReal
      (Eventually.of_forall fun n => (hall n).1)
    obtain ⟨Rσ, hsrc, hreg⟩ := additiveA_finite_first_finite_last_from_output C Qm hQm A hAone
      pieces (sequence ∘ σ) hReal opF hfirst opL hlast room htail
      (houter.comp hσ.tendsto_atTop) words
    refine ⟨kernelBoundaryReductionFromSubsequence σ hσ Rσ, hsrc, ?_⟩
    intro j
    obtain ⟨ρ⟩ := hreg j
    exact ⟨ρ⟩
  · intro opF centerL bL BL Qr DL opL hfirst hlast
    have hnew := hPlan (!additiveAFirstEndpoint S)
    rw [hlast] at hnew
    have htail := additiveACompositionDomain_tail C Qm A pieces (sequence ∘ σ) hReal
      (Eventually.of_forall fun n => (hall n).1)
    obtain ⟨Rσ, hsrc, hreg⟩ := additiveA_finite_first_large_last_from_output C Qm hQm A hAone
      pieces (sequence ∘ σ) hReal opF hfirst Qr DL opL hlast hnew room htail
      (houter.comp hσ.tendsto_atTop) words
    refine ⟨kernelBoundaryReductionFromSubsequence σ hσ Rσ, hsrc, ?_⟩
    intro j
    obtain ⟨ρ⟩ := hreg j
    exact ⟨ρ⟩

abbrev AdditivePieceForwardReductionReady (K : ScalarKernel a) (words : Finset (List (Fin a)))
    (sequence : ℕ → Space a) : Prop :=
  ∃ R : KernelBoundaryReduction K words sequence,
    (∀ j, PrimitiveLibraryForwardPlanSources (R.rewriting.call j).primitive.library) ∧
    ∀ j, Nonempty (TerminalCallSequenceRegime (R.rewriting.call j)
      (kernelBoundaryGraphSequence R))

theorem additiveA_remaining_forward_finite_last_ready {limit : Space a}
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (converges : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).withoutClocks
      (sequence n)) atTop (𝓝 limit))
    (ratio : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).clock 1 (sequence n) /
      (PrimitiveCertificate.additiveA S C).clock 0 (sequence n)) atTop atTop)
    (selected : Tendsto (fun n => (PrimitiveCertificate.additiveA S C).clock 0 (sequence n)) atTop atTop ∨
      ∃ q : ℝ, 1 < q ∧ Tendsto (fun n => (PrimitiveCertificate.additiveA S C).clock 0 (sequence n))
        atTop (𝓝 q))
    (houter : Tendsto (fun n => additiveA_outer_linear C (sequence n)) atTop atTop)
    (words : Finset (List (Fin a))) :
    ∃ (σ : ℕ → ℕ) (hσ : StrictMono σ) (pieces : Bool → AdditiveAEndpointPiece S),
      (∀ {center₀ : Space (S.ordinaryDimension + S.slow.count + 2)}
        {b₀ : AdditiveAActionStableField S center₀}
        {B₀ : StableResidualField b₀.spec center₀} {Qr : StableResidualSource B₀} {D : ℝ}
        {op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)}
        {opLast : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1)},
        pieces (additiveAFirstEndpoint S) = .large center₀ b₀ B₀ Qr D op →
        pieces (!additiveAFirstEndpoint S) = .finite opLast →
        AdditivePieceForwardReductionReady K words sequence) ∧
      (∀ {center₀ : Space (S.ordinaryDimension + S.slow.count + 2)}
        {b₀ : AdditiveAActionStableField S center₀}
        {B₀ : StableResidualField b₀.spec center₀} {Qr : StableResidualSource B₀} {D : ℝ}
        {op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)}
        {centerL : Space (S.ordinaryDimension + S.slow.count + 2)}
        {bL : AdditiveAActionStableField S centerL} {BL : StableResidualField bL.spec centerL}
        {QrL : StableResidualSource BL} {DL : ℝ}
        {opL : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)},
        pieces (additiveAFirstEndpoint S) = .large center₀ b₀ B₀ Qr D op →
        pieces (!additiveAFirstEndpoint S) = .large centerL bL BL QrL DL opL →
        AdditivePieceForwardReductionReady K words sequence) ∧
      (∀ {opF opL : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1)},
        pieces (additiveAFirstEndpoint S) = .finite opF →
        pieces (!additiveAFirstEndpoint S) = .finite opL →
        AdditivePieceForwardReductionReady K words sequence) ∧
      (∀ {opF : BoundedAnalyticOperation (S.ordinaryDimension + S.slow.count + 3 + 1)}
        {centerL : Space (S.ordinaryDimension + S.slow.count + 2)}
        {bL : AdditiveAActionStableField S centerL} {BL : StableResidualField bL.spec centerL}
        {Qr : StableResidualSource BL} {DL : ℝ}
        {opL : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)},
        pieces (additiveAFirstEndpoint S) = .finite opF →
        pieces (!additiveAFirstEndpoint S) = .large centerL bL BL Qr DL opL →
        AdditivePieceForwardReductionReady K words sequence) := by
  obtain ⟨η₀, hη₀, Qm, hQm, A, σ, pieces, hσ, hA, roomN, hall, hReal, hPlan, _⟩ :=
    additiveA_remaining_full_forward C working sequence admitted limit converges ratio selected
  obtain ⟨room⟩ := roomN
  have hAone : 1 < A := by linarith only [hA]
  refine ⟨σ, hσ, pieces, ?_, ?_, ?_, ?_⟩
  · intro center₀ b₀ B₀ Qr D op opLast hfirst hlast
    have hQr := hPlan (additiveAFirstEndpoint S)
    rw [hfirst] at hQr
    have htail := additiveACompositionDomain_tail C Qm A pieces (sequence ∘ σ) hReal
      (Eventually.of_forall fun n => (hall n).1)
    obtain ⟨Rσ, hsrc, hreg⟩ := additiveA_large_first_finite_last_forward_from_realizes C b₀ B₀ Qr
      Qm hQm hQr A hAone D op pieces hfirst opLast hlast (sequence ∘ σ) hReal
      (fun n => (hall n).1.1) room htail (houter.comp hσ.tendsto_atTop) words
    refine ⟨kernelBoundaryReductionFromSubsequence σ hσ Rσ, hsrc, ?_⟩
    intro j
    obtain ⟨ρ⟩ := hreg j
    exact ⟨ρ⟩
  · intro center₀ b₀ B₀ Qr D op centerL bL BL QrL DL opL hfirst hlast
    have hQr := hPlan (additiveAFirstEndpoint S)
    rw [hfirst] at hQr
    have hnew := hPlan (!additiveAFirstEndpoint S)
    rw [hlast] at hnew
    have htail := additiveACompositionDomain_tail C Qm A pieces (sequence ∘ σ) hReal
      (Eventually.of_forall fun n => (hall n).1)
    obtain ⟨Rσ, hsrc, hreg⟩ := additiveA_large_first_large_last_forward_from_realizes C b₀ B₀ Qr
      Qm hQm hQr A hAone D op pieces hfirst QrL DL opL hlast hnew (sequence ∘ σ) hReal
      (fun n => (hall n).1.1) room htail (additiveA_outer_linear C) (houter.comp hσ.tendsto_atTop)
      words
    refine ⟨kernelBoundaryReductionFromSubsequence σ hσ Rσ, hsrc, ?_⟩
    intro j
    obtain ⟨ρ⟩ := hreg j
    exact ⟨ρ⟩
  · intro opF opL hfirst hlast
    have htail := additiveACompositionDomain_tail C Qm A pieces (sequence ∘ σ) hReal
      (Eventually.of_forall fun n => (hall n).1)
    obtain ⟨Rσ, hsrc, hreg⟩ := additiveA_finite_first_finite_last_forward_from_output C Qm hQm A hAone
      pieces (sequence ∘ σ) hReal opF hfirst opL hlast room htail
      (houter.comp hσ.tendsto_atTop) words
    refine ⟨kernelBoundaryReductionFromSubsequence σ hσ Rσ, hsrc, ?_⟩
    intro j
    obtain ⟨ρ⟩ := hreg j
    exact ⟨ρ⟩
  · intro opF centerL bL BL Qr DL opL hfirst hlast
    have hnew := hPlan (!additiveAFirstEndpoint S)
    rw [hlast] at hnew
    have htail := additiveACompositionDomain_tail C Qm A pieces (sequence ∘ σ) hReal
      (Eventually.of_forall fun n => (hall n).1)
    obtain ⟨Rσ, hsrc, hreg⟩ := additiveA_finite_first_large_last_forward_from_output C Qm hQm A hAone
      pieces (sequence ∘ σ) hReal opF hfirst Qr DL opL hlast hnew room htail
      (houter.comp hσ.tendsto_atTop) words
    refine ⟨kernelBoundaryReductionFromSubsequence σ hσ Rσ, hsrc, ?_⟩
    intro j
    obtain ⟨ρ⟩ := hreg j
    exact ⟨ρ⟩

#print axioms additiveA_remaining_forward_finite_last_ready

end Hilbert16.RawPackets
