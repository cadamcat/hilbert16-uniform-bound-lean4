import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.EveryColumnPrimitiveLibrary
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.OneRateLayers.Normalization
import Hilbert16.OneRateLayers.Rectification
import Hilbert16.RawPackets.OneRateLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.PrimitiveLibrarySourceRetention
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # One-rate room libraries retaining concrete chart plans

The early family bounds precede every room certificate. Each room retains
concrete plan sources on the same library selected by those bounds.
Source: `07-regular.tex:68–183,334–679`;
`04-calculus.tex:90–158`; `10-terminal.tex:76–80,159–178`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Choose the original normalization and library bounds before all compatible
kernels, retaining concrete plan sources on each selected library.
Source: `07-regular.tex:68–183,334–679`; `04-calculus.tex:90–158`. -/
theorem one_rate_layer_library_family_with_forwardPlanSources_and_sourceRetention (S : LayerSpec) :
    ∃ R : LayerRectification S, ∃ N : LayerFormalNormalization R, ∃ B : LayerLibrarySize N,
      ∀ (a : ℕ) (K : ScalarKernel a) (C : LayerCertificate K S), B.Compatible C →
        ∃ L : EveryColumnPrimitiveLibrary (.layer S C),
          PrimitiveLibraryForwardPlanSources L.library ∧ PrimitiveLibrarySourceRetention L.library := by
  obtain ⟨R⟩ := Packages.one_rate_layer_rectification_proof S
  obtain ⟨N⟩ := Packages.one_rate_layer_normalization_proof R
  obtain ⟨B, h⟩ := exists_layer_library_with_forwardPlanSources_and_sourceRetention N
  exact ⟨R, N, B, h⟩

theorem one_rate_layer_library_family_with_concretePlanSources_and_sourceRetention (S : LayerSpec) :
    ∃ R : LayerRectification S, ∃ N : LayerFormalNormalization R, ∃ B : LayerLibrarySize N,
      ∀ (a : ℕ) (K : ScalarKernel a) (C : LayerCertificate K S), B.Compatible C →
        ∃ L : EveryColumnPrimitiveLibrary (.layer S C),
          PrimitiveLibraryConcretePlanSources L.library ∧ PrimitiveLibrarySourceRetention L.library := by
  obtain ⟨R, N, B, hB⟩ := one_rate_layer_library_family_with_forwardPlanSources_and_sourceRetention S
  refine ⟨R, N, B, fun a K C compatible => ?_⟩
  obtain ⟨L, forward, retained⟩ := hB a K C compatible
  exact ⟨L, forward.concretePlans, retained⟩

/-- Project the original room bounds and chart sources from the same retained libraries. -/
theorem one_rate_layer_library_family_with_concretePlanSources (S : LayerSpec) :
    ∃ R : LayerRectification S, ∃ N : LayerFormalNormalization R, ∃ B : LayerLibrarySize N,
      ∀ (a : ℕ) (K : ScalarKernel a) (C : LayerCertificate K S), B.Compatible C →
        ∃ L : EveryColumnPrimitiveLibrary (.layer S C),
          PrimitiveLibraryConcretePlanSources L.library := by
  obtain ⟨R, N, B, h⟩ := one_rate_layer_library_family_with_concretePlanSources_and_sourceRetention S
  refine ⟨R, N, B, fun a K C hC => ?_⟩
  obtain ⟨L, hsource, _⟩ := h a K C hC
  exact ⟨L, hsource⟩

/-- The terminal layer room uses the same early bounds and selected library,
with concrete plan sources on its actual kernel and certificate.
Source: `07-regular.tex:68–183,334–679`; `10-terminal.tex:76–80,159–178`. -/
theorem layer_room_library_with_forwardPlanSources_and_sourceRetention (S : LayerSpec) :
    ∃ θ a i p : ℝ, 1 < θ ∧ 0 < a ∧ 0 < i ∧ 0 < p ∧ ∀ (M : TerminalAnnuli.LayerRoom S) (hpos : 0 < M.thr),
      θ ≤ M.thr → M.amp ≤ a → M.inRad ≤ i → M.pSlack ≤ p →
        ∃ L : RetestablePrimitiveLibrary (.layer S (M.certificate hpos)),
          PrimitiveLibraryForwardPlanSources L ∧ PrimitiveLibrarySourceRetention L := by
  obtain ⟨_, _, B, hB⟩ := one_rate_layer_library_family_with_forwardPlanSources_and_sourceRetention S
  exact ⟨B.threshold, B.amplitude, B.inputRadius, B.parameterRadius, B.threshold_large,
    B.amplitude_positive, B.input_positive, B.parameter_positive,
    fun M hpos hθ ha hi hp => by
      obtain ⟨L, hL, retained⟩ := hB _ M.kernel (M.certificate hpos) ⟨hθ, ha, hi, hp⟩
      exact ⟨L.library, hL, retained⟩⟩

theorem layer_room_library_with_concretePlanSources_and_sourceRetention (S : LayerSpec) :
    ∃ θ a i p : ℝ, 1 < θ ∧ 0 < a ∧ 0 < i ∧ 0 < p ∧ ∀ (M : TerminalAnnuli.LayerRoom S) (hpos : 0 < M.thr),
      θ ≤ M.thr → M.amp ≤ a → M.inRad ≤ i → M.pSlack ≤ p →
        ∃ L : RetestablePrimitiveLibrary (.layer S (M.certificate hpos)),
          PrimitiveLibraryConcretePlanSources L ∧ PrimitiveLibrarySourceRetention L := by
  obtain ⟨θ, a, i, p, hθ, ha, hi, hp, h⟩ :=
    layer_room_library_with_forwardPlanSources_and_sourceRetention S
  refine ⟨θ, a, i, p, hθ, ha, hi, hp, fun M hpos hθM haM hiM hpM => ?_⟩
  obtain ⟨L, forward, retained⟩ := h M hpos hθM haM hiM hpM
  exact ⟨L, forward.concretePlans, retained⟩

/-- Project the original room bounds and chart sources from the same retained libraries. -/
theorem layer_room_library_with_concretePlanSources (S : LayerSpec) :
    ∃ θ a i p : ℝ, 1 < θ ∧ 0 < a ∧ 0 < i ∧ 0 < p ∧ ∀ (M : TerminalAnnuli.LayerRoom S) (hpos : 0 < M.thr),
      θ ≤ M.thr → M.amp ≤ a → M.inRad ≤ i → M.pSlack ≤ p →
        ∃ L : RetestablePrimitiveLibrary (.layer S (M.certificate hpos)),
          PrimitiveLibraryConcretePlanSources L := by
  obtain ⟨θ, a, i, p, hθ, ha, hi, hp, h⟩ := layer_room_library_with_concretePlanSources_and_sourceRetention S
  refine ⟨θ, a, i, p, hθ, ha, hi, hp, fun M hpos hθM haM hiM hpM => ?_⟩
  obtain ⟨L, hsource, _⟩ := h M hpos hθM haM hiM hpM
  exact ⟨L, hsource⟩

end Hilbert16.RawPackets
