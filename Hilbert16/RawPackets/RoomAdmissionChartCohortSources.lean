import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveALibrarySize
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.Compatible
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.EveryColumnPrimitiveLibrary
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.BaseLayer.BaseKernel
import Hilbert16.BoxKernels.BaseLayer.BaseRoom
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.RawPackets.CanonicalLibraryAdmissionSources
import Hilbert16.RawPackets.PrimitiveAdmissionChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.MixedAdmitted
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Room admissions retaining their canonical chart-source libraries

The original kernels, model certificates and state tubes are unchanged. A
library is chosen with its source after the original early numerical bounds;
that witness is then carried by the same room's admitted primitive.
Source: `04-calculus.tex:90–158`; `06-additive.tex:28–61,129–170`;
`07-regular.tex:24–40`; `08-mixed.tex:3–65`; `10-terminal.tex:76–80,159–178`.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The original room admission retains the chart source of its same library.
Source: `04-calculus.tex:90–158`; `10-terminal.tex:9–49,846–946`. -/
def additiveRoom_chartSourceAdmission {S : AdditiveASpec} (M : BoxKernels.AddRoom S)
    (L : RetestablePrimitiveLibrary (.additiveA S M.certificate))
    (source : PrimitiveLibraryChartCohortSources L) : ChartSourceAdmittedPrimitive (BoxKernels.addDim S.slow.count S.ordinaryDimension) :=
  ChartSourceAdmittedPrimitive.ofPrimitive (M.admitted L) source

/-- The original room admission retains the chart source of its same library.
Source: `04-calculus.tex:90–158`; `10-terminal.tex:9–49,846–946`. -/
def baseRoom_chartSourceAdmission {S : LayerSpec} (M : BoxKernels.BaseRoom S)
    (hthr : 0 < M.thr) (L : RetestablePrimitiveLibrary (.layer S (M.certificate hthr)))
    (source : PrimitiveLibraryChartCohortSources L) : ChartSourceAdmittedPrimitive (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))) :=
  ChartSourceAdmittedPrimitive.ofPrimitive (M.admitted hthr L) source

/-- The original room admission retains the chart source of its same library.
Source: `04-calculus.tex:90–158`; `10-terminal.tex:9–49,846–946`. -/
def dampedRoom_chartSourceAdmission {S : MixedSpec} (M : BoxKernels.DampedRoom S)
    (hdamp : S.damped = true) (L : RetestablePrimitiveLibrary (.mixed S (M.certificate hdamp)))
    (source : PrimitiveLibraryChartCohortSources L) : ChartSourceAdmittedPrimitive (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) :=
  ChartSourceAdmittedPrimitive.ofPrimitive (M.admitted hdamp L) source

/-- The original room admission retains the chart source of its same library.
Source: `04-calculus.tex:90–158`; `10-terminal.tex:9–49,846–946`. -/
def layerRoom_chartSourceAdmission {S : LayerSpec} (M : TerminalAnnuli.LayerRoom S)
    (hthr : 0 < M.thr) (L : RetestablePrimitiveLibrary (.layer S (M.certificate hthr)))
    (source : PrimitiveLibraryChartCohortSources L) : ChartSourceAdmittedPrimitive (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))) :=
  ChartSourceAdmittedPrimitive.ofPrimitive (M.admitted hthr L) source

/-- The original room admission retains the chart source of its same library.
Source: `04-calculus.tex:90–158`; `10-terminal.tex:9–49,846–946`. -/
def mixedRoom_chartSourceAdmission {S : MixedSpec} (M : TerminalAnnuli.MixedRoom S)
    (hdamp : S.damped = false) (L : RetestablePrimitiveLibrary (.mixed S (M.certificate hdamp)))
    (source : PrimitiveLibraryChartCohortSources L) : ChartSourceAdmittedPrimitive (1 + (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) :=
  ChartSourceAdmittedPrimitive.ofPrimitive (M.admitted hdamp L) source

/-- The original early room bounds choose a library together with its
chart source before admitting the same room kernel.
Source: `04-calculus.tex:90–158`; `10-terminal.tex:76–80,159–178`. -/
theorem base_room_library_with_chartCohortSources (S : LayerSpec) :
    ∃ θ a i p : ℝ, 1 < θ ∧ 0 < a ∧ 0 < i ∧ 0 < p ∧ ∀ (M : BoxKernels.BaseRoom S) (hpos : 0 < M.thr),
      θ ≤ M.thr → M.amp ≤ a → M.inRad ≤ i → M.pSlack ≤ p →
        ∃ L : RetestablePrimitiveLibrary (.layer S (M.certificate hpos)),
          PrimitiveLibraryChartCohortSources L := by
  obtain ⟨_, _, B, hB⟩ := one_rate_layer_library_family_with_chartCohortSources S
  exact ⟨B.threshold, B.amplitude, B.inputRadius, B.parameterRadius, B.threshold_large,
    B.amplitude_positive, B.input_positive, B.parameter_positive,
    fun M hpos hθ ha hi hp => by
      obtain ⟨L, hL⟩ := hB _ M.kernel (M.certificate hpos) ⟨hθ, ha, hi, hp⟩
      exact ⟨L.library, hL⟩⟩

/-- The original early room bounds choose a library together with its
chart source before admitting the same room kernel.
Source: `04-calculus.tex:90–158`; `10-terminal.tex:76–80,159–178`. -/
theorem layer_room_library_with_chartCohortSources (S : LayerSpec) :
    ∃ θ a i p : ℝ, 1 < θ ∧ 0 < a ∧ 0 < i ∧ 0 < p ∧ ∀ (M : TerminalAnnuli.LayerRoom S) (hpos : 0 < M.thr),
      θ ≤ M.thr → M.amp ≤ a → M.inRad ≤ i → M.pSlack ≤ p →
        ∃ L : RetestablePrimitiveLibrary (.layer S (M.certificate hpos)),
          PrimitiveLibraryChartCohortSources L := by
  obtain ⟨_, _, B, hB⟩ := one_rate_layer_library_family_with_chartCohortSources S
  exact ⟨B.threshold, B.amplitude, B.inputRadius, B.parameterRadius, B.threshold_large,
    B.amplitude_positive, B.input_positive, B.parameter_positive,
    fun M hpos hθ ha hi hp => by
      obtain ⟨L, hL⟩ := hB _ M.kernel (M.certificate hpos) ⟨hθ, ha, hi, hp⟩
      exact ⟨L.library, hL⟩⟩

/-- The original early room bounds choose a library together with its
chart source before admitting the same room kernel.
Source: `04-calculus.tex:90–158`; `10-terminal.tex:76–80,159–178`. -/
theorem damped_room_library_with_chartCohortSources (S : MixedSpec) (hdamp : S.damped = true) :
    ∃ a i p : ℝ, 0 < a ∧ 0 < i ∧ 0 < p ∧ ∀ M : BoxKernels.DampedRoom S, M.amp ≤ a → M.inRad ≤ i →
      M.pSlack ≤ p → ∃ L : RetestablePrimitiveLibrary (.mixed S (M.certificate hdamp)),
        PrimitiveLibraryChartCohortSources L := by
  obtain ⟨B, hB⟩ := mixed_library_family_with_chartCohortSources S
  exact ⟨B.amplitude, B.inputRadius, B.parameterRadius, B.amplitude_positive,
    B.input_positive, B.parameter_positive,
    fun M ha hi hp => hB _ M.kernel (M.certificate hdamp) ⟨ha, hi, hp⟩⟩

/-- The original early room bounds choose a library together with its
chart source before admitting the same room kernel.
Source: `04-calculus.tex:90–158`; `10-terminal.tex:76–80,159–178`. -/
theorem mixed_room_library_with_chartCohortSources (S : MixedSpec) (hdamp : S.damped = false) :
    ∃ a i p : ℝ, 0 < a ∧ 0 < i ∧ 0 < p ∧ ∀ M : TerminalAnnuli.MixedRoom S, M.amp ≤ a → M.inRad ≤ i →
      M.pSlack ≤ p → ∃ L : RetestablePrimitiveLibrary (.mixed S (M.certificate hdamp)),
        PrimitiveLibraryChartCohortSources L := by
  obtain ⟨B, hB⟩ := mixed_library_family_with_chartCohortSources S
  exact ⟨B.amplitude, B.inputRadius, B.parameterRadius, B.amplitude_positive,
    B.input_positive, B.parameter_positive,
    fun M ha hi hp => hB _ M.kernel (M.certificate hdamp) ⟨ha, hi, hp⟩⟩

/-- The explicit additive room fraction precedes all room certificates;
the selected library retains its chart source on each admitted room kernel.
Source: `06-additive.tex:11–15,410–430`; `10-terminal.tex:76–80`. -/
theorem additive_room_library_with_chartCohortSources :
    ∃ κ : AdditiveARoomData → ℝ, (∀ D, 0 < κ D) ∧ ∀ S : AdditiveASpec,
      ∃ (L : AdditiveALateralLinearization S) (A : AdditiveASlowCoefficientLibrary L)
        (P : AdditiveACommonPrimitives A) (B : AdditiveALibrarySize P),
        κ (additiveARoomData S) * min (min 1 S.profileRadius) S.stateRadius ≤ B.amplitude ∧
        κ (additiveARoomData S) * S.parameterRadius ≤ B.parameterRadius ∧
        ∀ M : BoxKernels.AddRoom S, B.Compatible M.certificate →
          ∃ library : RetestablePrimitiveLibrary (.additiveA S M.certificate),
            PrimitiveLibraryChartCohortSources library := by
  obtain ⟨κ, hκ, h⟩ := additive_a_library_family_explicit_with_chartCohortSources
  refine ⟨κ, hκ, fun S => ?_⟩
  obtain ⟨L, A, P, B, hBa, hBp, hB⟩ := h S
  exact ⟨L, A, P, B, hBa, hBp, fun M hM => hB _ M.kernel M.certificate hM⟩

end Hilbert16.RawPackets
