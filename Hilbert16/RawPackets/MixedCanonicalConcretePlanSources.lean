import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedDampedLibrarySize
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.FastAdmissibility
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Pending.ComparableAdmissible
import Hilbert16.MixedLayers.Pending.MixedChartPieces
import Hilbert16.MixedLayers.Pending.RegimeFacts
import Hilbert16.MixedLayers.Pending.SeparatedAdmissible
import Hilbert16.MixedLayers.Pending.SmallAdmissible
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.MixedChartFrameConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.UndampedMixedOrder
/-! # Canonical mixed recipes with concrete plan sources

Flag-independent recipes retain admissibility, packet construction and chart
realization together with the original concrete dispersal and plan trace
on the same terminal array.
All input fractions and the order of choices are preserved.
Source: `08-mixed.tex:209–1423,1491–1570`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.MixedLayers

/-- The packet hypothesis of a mixed library: one flag-independent terminal
recipe per ambient derivative and ratio regime, admissible along every flag
substitution, with an actual packet realizing its terminal array. -/
def MixedCanonicalConcretePlanSources {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) : Prop :=
  ∃ ρ : List (Fin a) → MixedRegime → MixedTerminalRecipe a,
    ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n) (D : RealFlagCoordinates F n b)
      (A : PrimitiveFlagMap (.mixed S C) D) (word : List (Fin a)),
      MixedRecipeAdmissible (ρ word (mixedRegime A)) A ∧
        ChartFramed A word (mixedTerminalArray (ρ word) A) ∧
        ChartFramedWithConcretePlanSource A word (mixedTerminalArray (ρ word) A) ∧
        ∃ P : PrimitivePacketConstruction A word, P.core.tree.array = mixedTerminalArray (ρ word) A

/-- Canonical packets of one ratio regime: one flag-independent recipe for the
ambient derivative, admissible along every flag substitution of that regime and
realized there by an actual packet. -/
def MixedRegimeConcretePlanSources {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    (word : List (Fin a)) (reg : MixedRegime) : Prop :=
  ∃ R : MixedTerminalRecipe a, ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
    (D : RealFlagCoordinates F n b) (A : PrimitiveFlagMap (.mixed S C) D), mixedRegime A = reg →
      MixedRecipeAdmissible R A ∧
        ChartFramed A word (mixedTerminalArray (fun _ => R) A) ∧
        ChartFramedWithConcretePlanSource A word (mixedTerminalArray (fun _ => R) A) ∧
        ∃ P : PrimitivePacketConstruction A word, P.core.tree.array = mixedTerminalArray (fun _ => R) A

/-- Recipes chosen regime by regime give canonical packets: the recipe of a
substitution only depends on its ratio regime. -/
theorem mixedCanonicalConcretePlanSources_of_regimes {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (h : ∀ word reg, MixedRegimeConcretePlanSources C word reg) :
    MixedCanonicalConcretePlanSources C := by
  choose R hR using h
  refine ⟨R, fun m n k F b D A word => ?_⟩
  obtain ⟨h1, hF, hsource, P, hP⟩ := hR word (mixedRegime A) m n k F b D A rfl
  exact ⟨h1, hF, hsource, P, hP⟩

/-- The retained chart packet also supplies the original construction on the
same array, before forgetting its response source.
Source: `04-calculus.tex:90–158`; `11-counting.tex:838–871`. -/
private theorem mixed_concretePlan_outputs
    {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
    {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
    {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
    (hsource : ChartFramedWithConcretePlanSource A word array) :
    ChartFramed A word array ∧ ChartFramedWithConcretePlanSource A word array ∧
      ∃ P : PrimitivePacketConstruction A word, P.core.tree.array = array := by
  refine ⟨hsource.cohortSource.chartFramed, hsource, ?_⟩
  obtain ⟨E, X, _, hframe⟩ := hsource
  obtain ⟨Q, harray, _, _, _, _⟩ := hframe E
    ⟨le_rfl, Set.Subset.rfl, fun _ _ => rfl⟩ X.freeDomain X.freeDomain_open
      Set.Subset.rfl X.reference_free
  exact ⟨Q.toConstruction, harray⟩

/-- Comparable slopes (equal leading nodes, leading ratio `c₀ > 0`), damped or
not: residues of the exact convolution formula, whole cluster functions of the
ordinary detuning when the clocks are proportional and separated exact shifts
`e^{-νL - BH}` with powers of `L` and `δ⁻¹` otherwise, then first-index dispersal.
Source: `08-mixed.tex:209–517,1138–1225`. -/
theorem mixed_comparable_with_concretePlanSource {S : MixedSpec} (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S) (hC : (mixedTreeSize G).Compatible C)
    (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .eq) : MixedRegimeConcretePlanSources C word reg := by
  cases hprop : reg.proportional
  · exact ⟨(MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S reg.ratio)).restrict C, fun m n k F b D A hA =>
      ⟨mixedSeparatedRecipe_admissible G C (mixedTreeSize_compatible_bounds hC) word reg hreg hprop A hA,
        mixed_concretePlan_outputs
          (mixed_separated_chartFramed_with_concretePlanSource G Q C hC word reg hreg hprop A hA)⟩⟩
  · refine ⟨(MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S reg.ratio)).restrict C,
      fun m n k F b D A hA => ⟨?_, mixed_concretePlan_outputs
        (mixed_comparable_proportional_chartFramed_with_concretePlanSource G Q C hC word reg hreg hprop A hA)⟩⟩
    exact mixedComparableRecipe_admissible G C hC word reg.ratio
      (mixedRegime_ratio_pos hreg hA) (mixedRegime_rates_pos hreg hA) (mixedRegime_fast_rates hreg hA) A
      (mixedRegime_proportional hprop hA)

/-- Small slopes (`W/L → 0`, the leading node of `L` earlier), damped or not:
retained low-charge residues with meromorphic coefficients in the ratio
`C = L/W`, retirement of the moving cutoff and Gevrey series in `1/C` at the
ratio's fringe. The recipe is the separated residue recipe at slope `0`.
Source: `08-mixed.tex:519–770,1138–1225`. -/
theorem mixed_small_with_concretePlanSource {S : MixedSpec} (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S) (hC : (mixedTreeSize G).Compatible C)
    (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .lt) : MixedRegimeConcretePlanSources C word reg :=
  ⟨mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0), fun m n k F b D A hA =>
    ⟨mixedSmallRecipe_admissible G C (mixedTreeSize_compatible_bounds hC) word reg hreg A hA,
      mixed_concretePlan_outputs (mixed_small_chartFramed_with_concretePlanSource G Q C hC word reg hreg A hA)⟩⟩

/-- Damped passages, fast damping (`W/L → ∞`): compatible one-sided input and
output charts compared at the midpoint, the balanced detuning, meromorphic chart
coefficients and their full-ring Gevrey coefficients on the transverse ratio
fringe. Source: `08-mixed.tex:771–1137,1138–1225`.
The canonical recipe is the coefficientwise inverse-slope expansion of the full normalized
endpoint formula. Frozen charge cutoffs and Gevrey orders use the smooth weighted chart dispersal. -/
theorem mixed_damped_fast_with_concretePlanSource {S : MixedSpec} (h : S.damped = true)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S) (hC : (mixedDampedSize G Φ).Compatible C)
    (word : List (Fin a)) (reg : MixedRegime) (hreg : reg.order = .gt) : MixedRegimeConcretePlanSources C word reg :=
  ⟨mixedRecipeJet C.layout word (mixedFastRecipe C), fun m n k F b D A hA =>
    ⟨mixedFastRecipe_admissible h G Φ C hC word reg hreg A hA,
      mixed_concretePlan_outputs (mixed_fast_chartFramed_with_concretePlanSource h G Q Φ C hC word reg hreg A hA)⟩⟩

/-- The undamped regime in which the second clock has a strictly earlier
leading node is empty. Its recipe therefore carries every required source.
Source: `08-mixed.tex:105–111,209–770`; `02-flags.tex:17–49`. -/
theorem mixed_undamped_large_with_concretePlanSource {S : MixedSpec} (h : S.damped = false) {a : ℕ}
    {K : ScalarKernel a} (C : MixedCertificate K S) (word : List (Fin a)) (reg : MixedRegime)
    (hreg : reg.order = .gt) : MixedRegimeConcretePlanSources C word reg := by
  refine ⟨⟨fun _ _ _ _ _ => 0, fun _ _ => ⟨0, 0, 0, 0, 0, 0⟩⟩, fun m n k F b D A hA => ?_⟩
  have hord : (mixedRegime A).order = .gt := by
    rw [hA]
    exact hreg
  exact absurd hord (undamped_mixedRegime_order_ne_gt h C A)

/-- Undamped canonical packets for every certificate compatible with the
input room: flag-independent terminal recipes (residues of the exact
convolution formula with analytic cluster functions at a positive limiting
slope, separated exact shifts for unbounded detuning, retired meromorphic ratio
coefficients at zero slope) realized by actual packets along every flag
substitution. Source: `08-mixed.tex:209–770,1138–1423,1491–1570`. -/
theorem mixed_undamped_packets_with_concretePlanSource {S : MixedSpec} (h : S.damped = false)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) {a : ℕ} {K : ScalarKernel a}
    (C : MixedCertificate K S) (hC : (mixedTreeSize G).Compatible C) : MixedCanonicalConcretePlanSources C := by
  refine mixedCanonicalConcretePlanSources_of_regimes C fun word reg => ?_
  rcases hreg : reg.order with _ | _ | _
  · exact mixed_small_with_concretePlanSource G Q C hC word reg hreg
  · exact mixed_comparable_with_concretePlanSource G Q C hC word reg hreg
  · exact mixed_undamped_large_with_concretePlanSource h C word reg hreg

/-- Damped canonical packets for every certificate compatible with the input
room, on all three ratio regimes: tree/cluster functions for comparable and
small slopes, compatible one-sided charts for fast damping.
Source: `08-mixed.tex:209–517,707–1423,1491–1570`. -/
theorem mixed_damped_packets_with_concretePlanSource {S : MixedSpec} (h : S.damped = true)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S)
    {a : ℕ} {K : ScalarKernel a} (C : MixedCertificate K S) (hC : (mixedDampedSize G Φ).Compatible C) :
    MixedCanonicalConcretePlanSources C := by
  refine mixedCanonicalConcretePlanSources_of_regimes C fun word reg => ?_
  rcases hreg : reg.order with _ | _ | _
  · exact mixed_small_with_concretePlanSource G Q C (mixedDampedSize_compatible hC) word reg hreg
  · exact mixed_comparable_with_concretePlanSource G Q C (mixedDampedSize_compatible hC) word reg hreg
  · exact mixed_damped_fast_with_concretePlanSource h G Q Φ C hC word reg hreg

/-- Undamped passages: on fixed rooms inside the tree-coefficient room, every
compatible certificate has flag-independent terminal recipes realized by
actual packets along every flag substitution.
Source: `08-mixed.tex:209–770,1138–1423,1491–1570`. -/
theorem exists_mixed_undamped_canonical_packets_with_concretePlanSource {S : MixedSpec} (h : S.damped = false)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) :
    ∃ B : MixedTreeLibrarySize G, ∀ (a : ℕ) (K : ScalarKernel a) (C : MixedCertificate K S),
      B.Compatible C → MixedCanonicalConcretePlanSources C :=
  ⟨mixedTreeSize G, fun _ _ C hC => mixed_undamped_packets_with_concretePlanSource h G Q C hC⟩

/-- Damped passages on all three ratio regimes.
Source: `08-mixed.tex:209–517,707–1423,1491–1570`. -/
theorem exists_mixed_damped_canonical_packets_with_concretePlanSource : ∃ κ : MixedRoomData → ℝ, (∀ D, 0 < κ D) ∧
    ∀ {S : MixedSpec} (_ : S.damped = true) (G : MixedTreeCoefficients S)
      (_ : MixedClusterCalculus) (Φ : MixedFastChartLibrary S),
    ∃ B : MixedDampedLibrarySize G Φ,
      κ (mixedRoomData S) * min G.amplitude Φ.amplitude ≤ B.amplitude ∧
      κ (mixedRoomData S) * min G.inputRadius Φ.stateRadius ≤ B.inputRadius ∧
      κ (mixedRoomData S) * min G.parameterRadius Φ.parameterRadius ≤ B.parameterRadius ∧
      ∀ (a : ℕ) (K : ScalarKernel a) (C : MixedCertificate K S),
      B.Compatible C → MixedCanonicalConcretePlanSources C :=
  ⟨mixedDampedFraction, mixedDampedFraction_pos, fun h G Q Φ =>
    ⟨mixedDampedSize G Φ, mixedDampedFraction_amplitude_le G Φ,
      mul_le_mul_of_nonneg_right (mixedDampedFraction_le _) (lt_min G.input_positive Φ.state_positive).le,
      mul_le_mul_of_nonneg_right (mixedDampedFraction_le _) (lt_min G.parameter_positive Φ.parameter_positive).le,
      fun _ _ C hC => mixed_damped_packets_with_concretePlanSource h G Q Φ C hC⟩⟩

end Hilbert16.RawPackets
