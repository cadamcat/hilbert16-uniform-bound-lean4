import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedDampedLibrarySize
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedDampedRetestableLibraryStatement
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedUndampedRetestableLibraryStatement
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveControlledFamilyEstimates
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MixedLayers.Comparable
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.FastAdmissibility
import Hilbert16.MixedLayers.FastConstruction
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Pending.ComparableAdmissible
import Hilbert16.MixedLayers.Pending.ComparableChartFramed
import Hilbert16.MixedLayers.Pending.FastChartFramed
import Hilbert16.MixedLayers.Pending.MixedChartPieces
import Hilbert16.MixedLayers.Pending.RegimeFacts
import Hilbert16.MixedLayers.Pending.SeparatedAdmissible
import Hilbert16.MixedLayers.Pending.SeparatedChartFramed
import Hilbert16.MixedLayers.Pending.SmallAdmissible
import Hilbert16.MixedLayers.Pending.SmallChartFramed
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Pending.UndampedLargeFramed
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.Separated
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallConstruction
import Hilbert16.MixedLayers.TerminalDescent
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.MixedCanonicalConcretePlanSources
import Hilbert16.RawPackets.PrimitiveControlledFamilyEstimates
/-!
# Mixed primitive libraries

The terminal coefficient germs of a mixed passage along a flag substitution
are determined by the original tree weights and exact convolution identities
(comparable and small slopes) or by the compatible one-sided charts (fast
damping). The library packets realize exactly these germs on fixed input
rooms chosen before every certificate, and retests transport them by finite
Taylor extraction.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The packet hypothesis of a mixed library: one flag-independent terminal
recipe per ambient derivative and ratio regime, admissible along every flag
substitution, with an actual packet realizing its terminal array. -/
def MixedCanonicalPackets {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) : Prop :=
  ∃ ρ : List (Fin a) → MixedRegime → MixedTerminalRecipe a,
    ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n) (D : RealFlagCoordinates F n b)
      (A : PrimitiveFlagMap (.mixed S C) D) (word : List (Fin a)),
      MixedRecipeAdmissible (ρ word (mixedRegime A)) A ∧
        ChartFramed A word (mixedTerminalArray (ρ word) A) ∧
        ∃ P : PrimitivePacketConstruction A word, P.core.tree.array = mixedTerminalArray (ρ word) A

/-- Canonical packets of one ratio regime: one flag-independent recipe for the
ambient derivative, admissible along every flag substitution of that regime and
realized there by an actual packet. -/
def MixedRegimePackets {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    (word : List (Fin a)) (reg : MixedRegime) : Prop :=
  ∃ R : MixedTerminalRecipe a, ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
    (D : RealFlagCoordinates F n b) (A : PrimitiveFlagMap (.mixed S C) D), mixedRegime A = reg →
      MixedRecipeAdmissible R A ∧
        ChartFramed A word (mixedTerminalArray (fun _ => R) A) ∧
        ∃ P : PrimitivePacketConstruction A word, P.core.tree.array = mixedTerminalArray (fun _ => R) A

/-- Recipes chosen regime by regime give canonical packets: the recipe of a
substitution only depends on its ratio regime. -/
theorem mixedCanonicalPackets_of_regimes {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (h : ∀ word reg, MixedRegimePackets C word reg) :
    MixedCanonicalPackets C := by
  choose R hR using h
  refine ⟨R, fun m n k F b D A word => ?_⟩
  obtain ⟨h1, hF, P, hP⟩ := hR word (mixedRegime A) m n k F b D A rfl
  exact ⟨h1, hF, P, hP⟩

/-- Comparable slopes (equal leading nodes, leading ratio `c₀ > 0`), damped or
not: residues of the exact convolution formula, whole cluster functions of the
ordinary detuning when the clocks are proportional and separated exact shifts
`e^{-νL - BH}` with powers of `L` and `δ⁻¹` otherwise, then first-index dispersal.
Source: `08-mixed.tex:209–517,1138–1225`. -/
theorem mixed_comparable {S : MixedSpec} (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S) (hC : (mixedTreeSize G).Compatible C)
    (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .eq) : MixedRegimePackets C word reg := by
  cases hprop : reg.proportional
  · exact ⟨(MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S reg.ratio)).restrict C, fun m n k F b D A hA =>
      ⟨mixedSeparatedRecipe_admissible G C (mixedTreeSize_compatible_bounds hC) word reg hreg hprop A hA,
        mixed_separated_chartFramed G Q C hC word reg hreg hprop A hA,
        mixed_separated_construction G Q C hC word reg hreg hprop A hA⟩⟩
  · refine ⟨(MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S reg.ratio)).restrict C,
      fun m n k F b D A hA => ⟨?_, mixed_comparable_proportional_chartFramed G Q C hC word reg hreg hprop A hA,
        mixed_comparable_proportional_construction G Q C hC word reg hreg hprop A hA⟩⟩
    exact mixedComparableRecipe_admissible G C hC word reg.ratio
      (mixedRegime_ratio_pos hreg hA) (mixedRegime_rates_pos hreg hA) (mixedRegime_fast_rates hreg hA) A
      (mixedRegime_proportional hprop hA)

/-- Small slopes (`W/L → 0`, the leading node of `L` earlier), damped or not:
retained low-charge residues with meromorphic coefficients in the ratio
`C = L/W`, retirement of the moving cutoff and Gevrey series in `1/C` at the
ratio's fringe. The recipe is the separated residue recipe at slope `0`.
Source: `08-mixed.tex:519–770,1138–1225`. -/
theorem mixed_small {S : MixedSpec} (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S) (hC : (mixedTreeSize G).Compatible C)
    (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .lt) : MixedRegimePackets C word reg :=
  ⟨mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0), fun m n k F b D A hA =>
    ⟨mixedSmallRecipe_admissible G C (mixedTreeSize_compatible_bounds hC) word reg hreg A hA,
      mixed_small_chartFramed G Q C hC word reg hreg A hA,
      mixed_small_construction G Q C hC word reg hreg A hA⟩⟩

/-- Damped passages, fast damping (`W/L → ∞`): compatible one-sided input and
output charts compared at the midpoint, the balanced detuning, meromorphic chart
coefficients and their full-ring Gevrey coefficients on the transverse ratio
fringe. Source: `08-mixed.tex:771–1137,1138–1225`.
The canonical recipe is the coefficientwise inverse-slope expansion of the full normalized
endpoint formula. Frozen charge cutoffs and Gevrey orders use the smooth weighted chart dispersal. -/
theorem mixed_damped_fast {S : MixedSpec} (h : S.damped = true)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S) (hC : (mixedDampedSize G Φ).Compatible C)
    (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .gt) : MixedRegimePackets C word reg :=
  ⟨mixedRecipeJet C.layout word (mixedFastRecipe C), fun m n k F b D A hA =>
    ⟨mixedFastRecipe_admissible h G Φ C hC word reg hreg A hA,
      mixed_fast_chartFramed h G Q Φ C hC word reg hreg A hA,
      mixed_fast_construction h G Q Φ C hC word reg hreg A hA⟩⟩

/-- Undamped canonical packets for every certificate compatible with the
input room: flag-independent terminal recipes (residues of the exact
convolution formula with analytic cluster functions at a positive limiting
slope, separated exact shifts for unbounded detuning, retired meromorphic ratio
coefficients at zero slope) realized by actual packets along every flag
substitution. Source: `08-mixed.tex:209–770,1138–1423,1491–1570`. -/
theorem mixed_undamped_packets {S : MixedSpec} (h : S.damped = false)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) (hC : (mixedTreeSize G).Compatible C) : MixedCanonicalPackets C := by
  refine mixedCanonicalPackets_of_regimes C fun word reg => ?_
  rcases hreg : reg.order with _ | _ | _
  · exact mixed_small G Q C hC word reg hreg
  · exact mixed_comparable G Q C hC word reg hreg
  · exact mixed_undamped_large_framed h C word reg hreg

/-- Damped canonical packets for every certificate compatible with the input
room, on all three ratio regimes: tree/cluster functions for comparable and
small slopes, compatible one-sided charts for fast damping.
Source: `08-mixed.tex:209–517,707–1423,1491–1570`. -/
theorem mixed_damped_packets {S : MixedSpec} (h : S.damped = true)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S) (hC : (mixedDampedSize G Φ).Compatible C) :
    MixedCanonicalPackets C := by
  refine mixedCanonicalPackets_of_regimes C fun word reg => ?_
  rcases hreg : reg.order with _ | _ | _
  · exact mixed_small G Q C (mixedDampedSize_compatible hC) word reg hreg
  · exact mixed_comparable G Q C (mixedDampedSize_compatible hC) word reg hreg
  · exact mixed_damped_fast h G Q Φ C hC word reg hreg

/-- Undamped passages: on fixed rooms inside the tree-coefficient room, every
compatible certificate has flag-independent terminal recipes realized by
actual packets along every flag substitution.
Source: `08-mixed.tex:209–770,1138–1423,1491–1570`. -/
theorem exists_mixed_undamped_canonical_packets {S : MixedSpec} (h : S.damped = false)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) :
    ∃ B : MixedTreeLibrarySize G, ∀ (a : ℕ) (K : ScalarKernel a) (C : MixedCertificate K S),
      B.Compatible C → MixedCanonicalPackets C :=
  ⟨mixedTreeSize G, fun _ _ C hC => mixed_undamped_packets h G Q C hC⟩

/-- Damped passages on all three ratio regimes.
Source: `08-mixed.tex:209–517,707–1423,1491–1570`. -/
theorem exists_mixed_damped_canonical_packets : ∃ κ : MixedRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ {S : MixedSpec} (_ : S.damped = true) (G : MixedTreeCoefficients S)
      (_ : MixedClusterCalculus) (Φ : MixedFastChartLibrary S),
    ∃ B : MixedDampedLibrarySize G Φ,
      κ (mixedRoomData S) * min G.amplitude Φ.amplitude ≤ B.amplitude ∧
      κ (mixedRoomData S) * min G.inputRadius Φ.stateRadius ≤ B.inputRadius ∧
      κ (mixedRoomData S) * min G.parameterRadius Φ.parameterRadius ≤ B.parameterRadius ∧
      ∀ (a : ℕ) (K : ScalarKernel a) (C : MixedCertificate K S),
      B.Compatible C → MixedCanonicalPackets C :=
  ⟨mixedDampedFraction, mixedDampedFraction_pos, fun h G Q Φ =>
    ⟨mixedDampedSize G Φ, mixedDampedFraction_amplitude_le G Φ,
      mul_le_mul_of_nonneg_right (mixedDampedFraction_le _) (lt_min G.input_positive Φ.state_positive).le,
      mul_le_mul_of_nonneg_right (mixedDampedFraction_le _) (lt_min G.parameter_positive Φ.parameter_positive).le,
      fun _ _ C hC => mixed_damped_packets h G Q Φ C hC⟩⟩

/-- The selected mixed recipe realizes its array on the admitted chart
with controlled-family estimates and coefficient descent.
Source: `04-calculus.tex:46–77,110–127`; `08-mixed.tex:1381–1438`. -/
def MixedCanonicalEstimatedPackets {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) : Prop :=
  ∃ ρ : List (Fin a) → MixedRegime → MixedTerminalRecipe a,
    ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n) (D : RealFlagCoordinates F n b)
      (A : PrimitiveFlagMap (.mixed S C) D) (word : List (Fin a)),
      MixedRecipeAdmissible (ρ word (mixedRegime A)) A ∧
        ChartFramed A word (mixedTerminalArray (ρ word) A) ∧
        LocalElimination.PrimitiveSource.PrimitiveArrayControlledFamilyEstimates
          A word (mixedTerminalArray (ρ word) A) ∧
        ∃ P : PrimitivePacketConstruction A word, P.core.tree.array = mixedTerminalArray (ρ word) A

/-- The canonical charts pay the estimates on their original mixed arrays.
Source: `04-calculus.tex:110–122`; `08-mixed.tex:1428–1438`. -/
theorem mixedCanonicalEstimatedPackets_of_concretePlans {a : ℕ} {K : ScalarKernel a}
    {S : MixedSpec} {C : MixedCertificate K S} (source : RawPackets.MixedCanonicalConcretePlanSources C) :
    MixedCanonicalEstimatedPackets C := by
  obtain ⟨ρ, ready⟩ := source
  refine ⟨ρ, fun m n k F b D A word => ?_⟩
  obtain ⟨admitted, frame, plan, packet⟩ := ready m n k F b D A word
  exact ⟨admitted, frame, LocalElimination.PrimitiveSource.primitiveArrayControlledFamilyEstimates_of_concretePlan plan, packet⟩

/-- Canonical packets with coefficient descent form a retestable library. -/
theorem nonempty_mixed_library {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (hP : MixedCanonicalEstimatedPackets C) :
    Nonempty (RetestablePrimitiveLibrary (.mixed S C)) := by
  obtain ⟨ρ, hρ⟩ := hP
  choose hadm hF controlled P hP using hρ
  exact ⟨{ packet := P
           descent := fun m n k m' n' k' F F' b b' D D' A A' R word =>
             mixed_terminal_descent (ρ word) R word _ _
               (hadm m n k F b D A word) (hadm m' n' k' F' b' D' A' word)
               (hP m n k F b D A word) (hP m' n' k' F' b' D' A' word)
           chart_frame := fun m n k F b D A word => by
             rw [hP m n k F b D A word]
             exact hF m n k F b D A word
           controlled_family_estimates := fun m n k F b D A word => by
             rw [hP m n k F b D A word]
             exact controlled m n k F b D A word }⟩

end Hilbert16.MixedLayers

namespace Hilbert16.Blueprint.Packages

/-- The undamped mixed primitive library from the original tree weights and
exact convolution identities. Source: `08-mixed.tex:209–770,1138–1423,1491–1570`. -/
theorem mixed_undamped_retestable_library_proof :
    delta% @_root_.Hilbert16.Blueprint.Packages.mixed_undamped_retestable_library_wiredStatement := by
  intro S h G Q
  obtain ⟨B, hB⟩ := RawPackets.exists_mixed_undamped_canonical_packets_with_concretePlanSource h G Q
  exact ⟨B, fun a K C hC => MixedLayers.nonempty_mixed_library C
    (MixedLayers.mixedCanonicalEstimatedPackets_of_concretePlans (hB a K C hC))⟩

/-- The damped mixed library on all three ratio regimes.
Source: `08-mixed.tex:209–517,707–1423,1491–1570`. -/
theorem mixed_damped_retestable_library_proof :
    delta% @_root_.Hilbert16.Blueprint.Packages.mixed_damped_retestable_library_wiredStatement := by
  obtain ⟨κ, hκ, hP⟩ := RawPackets.exists_mixed_damped_canonical_packets_with_concretePlanSource
  refine ⟨κ, hκ, fun h G Q F => ?_⟩
  obtain ⟨B, hBa, hBi, hBp, hB⟩ := hP h G Q F
  exact ⟨B, hBa, hBi, hBp,
    fun a K C hC => MixedLayers.nonempty_mixed_library C
      (MixedLayers.mixedCanonicalEstimatedPackets_of_concretePlans (hB a K C hC))⟩

#print axioms Hilbert16.Blueprint.Packages.mixed_undamped_retestable_library_proof
#print axioms Hilbert16.Blueprint.Packages.mixed_damped_retestable_library_proof

end Hilbert16.Blueprint.Packages
