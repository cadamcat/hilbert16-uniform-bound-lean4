import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedDampedLibrarySize
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixLetter
import Hilbert16.BoxKernels.SimpleZero.MixSys
import Hilbert16.BoxKernels.SimpleZero.MixTerminal
import Hilbert16.BoxKernels.SimpleZero.MixedSpec
import Hilbert16.BoxKernels.Ties.TieGraph
import Hilbert16.BoxKernels.ZeroNozero.ZLongSys
import Hilbert16.MixedLayers.Convolution
import Hilbert16.MixedLayers.FastCharts
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.Trees
import Hilbert16.PowerAnnuli.Long.LongSystem
import Hilbert16.RawPackets.MixedForwardCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.RoomAdmissionChartCohortSources
import Hilbert16.RawPackets.TerminalCallChartCohortSources
import Hilbert16.TerminalAnnuli.CompIn1
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MM1
import Hilbert16.TerminalAnnuli.MN1
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Forward cohorts of the actual mixed terminal call libraries -/

set_option autoImplicit false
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

/-- The damped room admission keeps the forward cohort on its literal stored
library. Source: 04-calculus.tex:90–158; 10-terminal.tex:76–80,159–178. -/
theorem damped_room_library_with_forwardPlanSources (S : MixedSpec) (damped : S.damped = true) :
    ∃ a i p : ℝ, 0 < a ∧ 0 < i ∧ 0 < p ∧ ∀ M : BoxKernels.DampedRoom S, M.amp ≤ a → M.inRad ≤ i →
      M.pSlack ≤ p → ∃ L : RetestablePrimitiveLibrary (.mixed S (M.certificate damped)),
        PrimitiveLibraryForwardPlanSources L := by
  obtain ⟨B, source⟩ := mixed_library_family_with_forwardPlanSources S
  exact ⟨B.amplitude, B.inputRadius, B.parameterRadius, B.amplitude_positive,
    B.input_positive, B.parameter_positive,
    fun M amp radius slack => source _ M.kernel (M.certificate damped) ⟨amp, radius, slack⟩⟩

/-- The mixed annular room admission keeps the forward cohort on its literal
stored library. Source: 04-calculus.tex:90–158; 10-terminal.tex:76–80,159–178. -/
theorem mixed_room_library_with_forwardPlanSources (S : MixedSpec) (undamped : S.damped = false) :
    ∃ a i p : ℝ, 0 < a ∧ 0 < i ∧ 0 < p ∧ ∀ M : TerminalAnnuli.MixedRoom S, M.amp ≤ a → M.inRad ≤ i →
      M.pSlack ≤ p → ∃ L : RetestablePrimitiveLibrary (.mixed S (M.certificate undamped)),
        PrimitiveLibraryForwardPlanSources L := by
  obtain ⟨B, source⟩ := mixed_library_family_with_forwardPlanSources S
  exact ⟨B.amplitude, B.inputRadius, B.parameterRadius, B.amplitude_positive,
    B.input_positive, B.parameter_positive,
    fun M amp radius slack => source _ M.kernel (M.certificate undamped) ⟨amp, radius, slack⟩⟩

/-- The numerical room bounds precede every compatible kernel. The selected
library retains the forward cohort of each canonical array.
Source: 08-mixed.tex:209–1225,1491–1570; 10-terminal.tex:76–80. -/
theorem mixed_library_family_with_forwardCohorts (S : MixedSpec) :
    ∃ B : MixedLibraryBounds S, ∀ (a : ℕ) (K : ScalarKernel a) (C : MixedCertificate K S),
      B.Compatible C → ∃ L : RetestablePrimitiveLibrary (.mixed S C),
        PrimitiveLibraryForwardCohorts L := by
  obtain ⟨B, supply⟩ := mixed_library_family_with_forwardPlanSources S
  refine ⟨B, fun a K C fit => ?_⟩
  obtain ⟨L, source⟩ := supply a K C fit
  exact ⟨L, source.forwardCohorts⟩

/-- The damped room admission keeps the forward cohort on its literal stored
library. Source: 04-calculus.tex:90–158; 10-terminal.tex:76–80,159–178. -/
theorem damped_room_library_with_forwardCohorts (S : MixedSpec) (damped : S.damped = true) :
    ∃ a i p : ℝ, 0 < a ∧ 0 < i ∧ 0 < p ∧ ∀ M : BoxKernels.DampedRoom S, M.amp ≤ a → M.inRad ≤ i →
      M.pSlack ≤ p → ∃ L : RetestablePrimitiveLibrary (.mixed S (M.certificate damped)),
        PrimitiveLibraryForwardCohorts L := by
  obtain ⟨B, source⟩ := mixed_library_family_with_forwardCohorts S
  exact ⟨B.amplitude, B.inputRadius, B.parameterRadius, B.amplitude_positive,
    B.input_positive, B.parameter_positive,
    fun M amp radius slack => source _ M.kernel (M.certificate damped) ⟨amp, radius, slack⟩⟩

/-- The mixed annular room admission keeps the forward cohort on its literal
stored library. Source: 04-calculus.tex:90–158; 10-terminal.tex:76–80,159–178. -/
theorem mixed_room_library_with_forwardCohorts (S : MixedSpec) (undamped : S.damped = false) :
    ∃ a i p : ℝ, 0 < a ∧ 0 < i ∧ 0 < p ∧ ∀ M : TerminalAnnuli.MixedRoom S, M.amp ≤ a → M.inRad ≤ i →
      M.pSlack ≤ p → ∃ L : RetestablePrimitiveLibrary (.mixed S (M.certificate undamped)),
        PrimitiveLibraryForwardCohorts L := by
  obtain ⟨B, source⟩ := mixed_library_family_with_forwardCohorts S
  exact ⟨B.amplitude, B.inputRadius, B.parameterRadius, B.amplitude_positive,
    B.input_positive, B.parameter_positive,
    fun M amp radius slack => source _ M.kernel (M.certificate undamped) ⟨amp, radius, slack⟩⟩

/-- Forward cohorts refer to the libraries of the literal terminal call list. -/
def PrimitiveCallsForwardCohorts {D c : ℕ} (Q : Fin c → PrimitiveCall D) : Prop :=
  ∀ q, PrimitiveLibraryForwardCohorts (Q q).primitive.library

/-- The old chart sources project from the same call list. -/
theorem PrimitiveCallsForwardCohorts.chartSources {D c : ℕ} {Q : Fin c → PrimitiveCall D}
    (source : PrimitiveCallsForwardCohorts Q) : PrimitiveCallsChartCohortSources Q :=
  fun q => (source q).cohortSources

/-- Damped calls use the same library at every slot of the actual call list.
Source: 10-terminal.tex:159–252,519–530. -/
theorem damped_call_forwardCohorts
    {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    {ε : ℝ} {N : TerminalBoxForm P ε} {Fm : SimpleZeroForm N}
    (G : MixData Fm)
    (lib : RetestablePrimitiveLibrary (.mixed (simpleZeroSpec Fm G.κ G.ω0 G.hω0)
      (G.M.certificate rfl))) (source : PrimitiveLibraryForwardCohorts lib) :
    PrimitiveCallsForwardCohorts (G.mxQ L0 i j lib) := fun _ => source

/-- A trimmed mixed call uses the forward cohort of its admitted annular
library at each slot. Source: 10-terminal.tex:159–252,519–530. -/
theorem trimmed_call_forwardCohorts
    {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    (L1 : Hilbert16.TerminalAnnuli.LiteralChartPresentation P) (ii jj : Fin L1.count)
    {P' : ScalarIdentityPiece A} (hu : LitWitness L1 P') {mL mR r k : ℕ}
    (D : LogSpecData mL mR r k)
    (M : MixedRoom D.spec) (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
    (source : PrimitiveLibraryForwardCohorts lib) :
    PrimitiveCallsForwardCohorts (cCall L1 hu ii jj D M lib) := fun _ => source

/-- Forward cohorts refer to the libraries of the literal terminal call list. -/
def PrimitiveCallsForwardPlanSources {D c : ℕ} (Q : Fin c → PrimitiveCall D) : Prop :=
  ∀ q, PrimitiveLibraryForwardPlanSources (Q q).primitive.library

/-- Damped calls use the same library at every slot of the actual call list.
Source: 10-terminal.tex:159–252,519–530. -/
theorem damped_call_forwardPlanSources
    {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    {ε : ℝ} {N : TerminalBoxForm P ε} {Fm : SimpleZeroForm N}
    (G : MixData Fm)
    (lib : RetestablePrimitiveLibrary (.mixed (simpleZeroSpec Fm G.κ G.ω0 G.hω0)
      (G.M.certificate rfl))) (source : PrimitiveLibraryForwardPlanSources lib) :
    PrimitiveCallsForwardPlanSources (G.mxQ L0 i j lib) := fun _ => source

/-- A trimmed mixed call uses the forward cohort of its admitted annular
library at each slot. Source: 10-terminal.tex:159–252,519–530. -/
theorem trimmed_call_forwardPlanSources
    {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
    (L1 : Hilbert16.TerminalAnnuli.LiteralChartPresentation P) (ii jj : Fin L1.count)
    {P' : ScalarIdentityPiece A} (hu : LitWitness L1 P') {mL mR r k : ℕ}
    (D : LogSpecData mL mR r k)
    (M : MixedRoom D.spec) (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
    (source : PrimitiveLibraryForwardPlanSources lib) :
    PrimitiveCallsForwardPlanSources (cCall L1 hu ii jj D M lib) := fun _ => source

#print axioms mixed_library_family_with_forwardPlanSources
#print axioms damped_room_library_with_forwardPlanSources
#print axioms mixed_room_library_with_forwardPlanSources
#print axioms damped_call_forwardPlanSources
#print axioms trimmed_call_forwardPlanSources
#print axioms mixed_library_family_with_forwardCohorts
#print axioms damped_room_library_with_forwardCohorts
#print axioms mixed_room_library_with_forwardCohorts
#print axioms damped_call_forwardCohorts
#print axioms trimmed_call_forwardCohorts

end Hilbert16.RawPackets
