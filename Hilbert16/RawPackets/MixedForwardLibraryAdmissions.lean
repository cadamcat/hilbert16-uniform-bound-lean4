import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.Blueprint.Pending.AdditiveAExplicitFamily
import Hilbert16.BoxKernels.SimpleZero.MixLetter
import Hilbert16.BoxKernels.SimpleZero.MixTerminal
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.ZeroNozero.ZLongSys
import Hilbert16.PowerAnnuli.Long.LongSystem
import Hilbert16.OneRateLayers.StableLibrary
import Hilbert16.TerminalAnnuli.MN1
import Hilbert16.RawPackets.MixedForwardCohortSources
import Hilbert16.RawPackets.ConstructiveStablePackets
import Hilbert16.RawPackets.PrimitiveLibrarySourceRetention
import Hilbert16.TerminalAnnuli.MM1
/-! # Forward cohorts of the actual mixed terminal call libraries -/

noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.MixedLayers
open Hilbert16.BoxKernels Hilbert16.TerminalAnnuli

/-- The numerical room bounds precede every compatible kernel. The selected
library retains the forward cohort of each canonical array.
Source: 08-mixed.tex:209–1225,1491–1570; 10-terminal.tex:76–80. -/
theorem mixed_library_family_with_forwardPlanSources (S : MixedSpec) :
    ∃ B : MixedLibraryBounds S, ∀ (a : ℕ) (K : ScalarKernel a) (C : MixedCertificate K S),
      B.Compatible C → ∃ L : RetestablePrimitiveLibrary (.mixed S C),
        PrimitiveLibraryForwardPlanSources L := by
  obtain ⟨_, _, tree⟩ := Packages.mixed_tree_coefficients_proof
  obtain ⟨G, _⟩ := tree S
  obtain ⟨Q⟩ := Packages.mixed_convolution_clusters_proof
  cases damped : S.damped with
  | false =>
    refine ⟨(mixedTreeSize G).toMixedLibraryBounds, fun _ _ C fit => ?_⟩
    exact mixed_undamped_library_with_forwardPlanSources damped G Q C fit
  | true =>
    obtain ⟨_, _, fast⟩ := Packages.mixed_fast_compatible_charts_proof
    obtain ⟨Φ, _⟩ := fast S damped
    refine ⟨(mixedDampedSize G Φ).toMixedTreeLibrarySize.toMixedLibraryBounds, fun _ _ C fit => ?_⟩
    exact mixed_damped_library_with_forwardPlanSources damped G Q Φ C fit

end Hilbert16.RawPackets
