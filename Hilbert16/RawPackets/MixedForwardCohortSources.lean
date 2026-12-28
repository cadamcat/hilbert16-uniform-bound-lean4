import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveControlledFamilyEstimates
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.LocalElimination.Source.ForwardCohortRoom
import Hilbert16.LocalElimination.Source.ForwardConcreteCohort
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.Source.WeightedForwardCohorts
import Hilbert16.MixedLayers.ChartExistence
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparableInstance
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
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedComplexRecipe
import Hilbert16.MixedLayers.SeparatedExistence
import Hilbert16.MixedLayers.SeparatedInstance
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.TerminalDescent
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.RawPackets.ChartFrameCohortSource
import Hilbert16.RawPackets.MixedLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveControlledFamilyEstimates
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.UndampedMixedOrder
/-! # Forward free rooms on the canonical mixed library arrays -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.MixedLayers
open Hilbert16.LocalElimination

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}

/-- A regime recipe is admissible and has a common-frame cohort on its
canonical array, including the forward law of the cohort's own free room.
Source: 04-calculus.tex:90–158; 08-mixed.tex:209–1225. -/
def MixedRegimeForwardCohorts (C : MixedCertificate K S)
    (word : List (Fin a)) (reg : MixedRegime) : Prop :=
  ∃ R : MixedTerminalRecipe a, ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
    (D : RealFlagCoordinates F n b) (A : PrimitiveFlagMap (.mixed S C) D), mixedRegime A = reg →
      MixedRecipeAdmissible R A ∧ ForwardFreeRoomCohort A word (mixedTerminalArray (fun _ => R) A)

/-- One admissible recipe supplies both the concrete plan and forward law of
its canonical array. Source: 04-calculus.tex:90–158; 08-mixed.tex:209–1225. -/
def MixedRegimeForwardPlanSources (C : MixedCertificate K S)
    (word : List (Fin a)) (reg : MixedRegime) : Prop :=
  ∃ R : MixedTerminalRecipe a, ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
    (D : RealFlagCoordinates F n b) (A : PrimitiveFlagMap (.mixed S C) D), mixedRegime A = reg →
      MixedRecipeAdmissible R A ∧ ChartFramedWithForwardPlanSource A word (mixedTerminalArray (fun _ => R) A)

private theorem comparable_forwardPlanSources (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) (C : MixedCertificate K S) (hC : (mixedTreeSize G).Compatible C)
    (word : List (Fin a)) (reg : MixedRegime) (order : reg.order = .eq) :
    MixedRegimeForwardPlanSources C word reg := by
  cases proportional : reg.proportional
  · refine ⟨(MixedComplexRecipe.jet C word (mixedSeparatedComplexRecipe S reg.ratio)).restrict C,
      fun m n k F b D A regime => ⟨?_, ?_⟩⟩
    · exact mixedSeparatedRecipe_admissible G C (mixedTreeSize_compatible_bounds hC)
        word reg order proportional A regime
    obtain ⟨X⟩ := exists_mixedSeparatedChart G Q C hC word reg order proportional A regime
    exact charge_forwardPlanSource (X.toChargeChart hC) hC
  · refine ⟨(MixedComplexRecipe.jet C word (mixedComparableComplexRecipe S reg.ratio)).restrict C,
      fun m n k F b D A regime => ⟨?_, ?_⟩⟩
    · exact mixedComparableRecipe_admissible G C hC word reg.ratio
        (mixedRegime_ratio_pos order regime) (mixedRegime_rates_pos order regime)
        (mixedRegime_fast_rates order regime) A (mixedRegime_proportional proportional regime)
    obtain ⟨X⟩ := exists_mixedComparableChart G Q C hC word reg order proportional A regime
    exact charge_forwardPlanSource (X.toChargeChart hC) hC

private theorem small_forwardPlanSources (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) (C : MixedCertificate K S) (hC : (mixedTreeSize G).Compatible C)
    (word : List (Fin a)) (reg : MixedRegime) (order : reg.order = .lt) :
    MixedRegimeForwardPlanSources C word reg :=
  ⟨mixedRecipeJet C.layout word (mixedSeparatedRecipe C 0), fun _ _ _ _ _ _ A regime =>
    ⟨mixedSmallRecipe_admissible G C (mixedTreeSize_compatible_bounds hC) word reg order A regime,
      mixedSmall_forwardPlanSource G Q C hC word reg order A regime⟩⟩

private theorem fast_forwardPlanSources (damped : S.damped = true) (G : MixedTreeCoefficients S)
    (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S) (C : MixedCertificate K S)
    (hC : (mixedDampedSize G Φ).Compatible C)
    (word : List (Fin a)) (reg : MixedRegime) (order : reg.order = .gt) :
    MixedRegimeForwardPlanSources C word reg :=
  ⟨mixedRecipeJet C.layout word (mixedFastRecipe C), fun _ _ _ _ _ _ A regime =>
    ⟨mixedFastRecipe_admissible damped G Φ C hC word reg order A regime,
      mixedFast_forwardPlanSource damped G Q Φ C hC word reg order A regime⟩⟩

private theorem undamped_fast_forwardPlanSources (undamped : S.damped = false)
    (C : MixedCertificate K S) (word : List (Fin a)) (reg : MixedRegime) (order : reg.order = .gt) :
    MixedRegimeForwardPlanSources C word reg := by
  refine ⟨⟨fun _ _ _ _ _ => 0, fun _ _ => ⟨0, 0, 0, 0, 0, 0⟩⟩, fun _ _ _ _ _ _ A regime => ?_⟩
  exact (undamped_mixedRegime_order_ne_gt undamped C A (by simpa only [regime] using order)).elim

private theorem cohortConstruction {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {certificate : MixedCertificate K S} {D : RealFlagCoordinates F n b}
    {A : PrimitiveFlagMap (.mixed S certificate) D}
    {word : List (Fin a)} {array : PairedArray m n b}
    (cohort : ForwardFreeRoomCohort A word array) :
    ∃ P : PrimitivePacketConstruction A word, P.core.tree.array = array := by
  obtain ⟨E, V, openV, reference, _, supply⟩ := cohort
  obtain ⟨Q, arrayQ, _, _, _, _⟩ :=
    supply E ⟨le_rfl, Set.Subset.rfl, fun _ _ => rfl⟩ V openV Set.Subset.rfl reference
  exact ⟨Q.toConstruction, arrayQ⟩

private theorem mixed_library_with_recipeArrays (C : MixedCertificate K S)
    (recipe : List (Fin a) → MixedRegime → MixedTerminalRecipe a)
    (ready : ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
      (D : RealFlagCoordinates F n b) (A : PrimitiveFlagMap (.mixed S C) D) (word : List (Fin a)),
      MixedRecipeAdmissible (recipe word (mixedRegime A)) A ∧
        ForwardFreeRoomCohort A word (mixedTerminalArray (recipe word) A) ∧
        LocalElimination.PrimitiveSource.PrimitiveArrayControlledFamilyEstimates
          A word (mixedTerminalArray (recipe word) A)) :
    ∃ L : RetestablePrimitiveLibrary (.mixed S C),
      ∀ (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
        (D : RealFlagCoordinates F n b) (A : PrimitiveFlagMap (.mixed S C) D) (word : List (Fin a)),
        (L.packet m n k F b D A word).core.tree.array = mixedTerminalArray (recipe word) A := by
  classical
  choose packet array using fun m n k F b D A word =>
    cohortConstruction (ready m n k F b D A word).2.1
  let L : RetestablePrimitiveLibrary (.mixed S C) := {
    packet := packet
    descent := fun m n k m' n' k' F F' b b' D D' A A' rel word =>
      mixed_terminal_descent (recipe word) rel word _ _
        (ready m n k F b D A word).1
        (ready m' n' k' F' b' D' A' word).1
        (array m n k F b D A word) (array m' n' k' F' b' D' A' word)
    chart_frame := fun m n k F b D A word => by
      rw [array m n k F b D A word]
      exact (ready m n k F b D A word).2.1.cohortSource.chartFramed
    controlled_family_estimates := fun m n k F b D A word => by
      rw [array m n k F b D A word]
      exact (ready m n k F b D A word).2.2 }
  exact ⟨L, array⟩

/-- Assemble the mixed library from canonical arrays realized by one
concrete forward dispersal per input. Source: 08-mixed.tex:1138–1570. -/
theorem mixed_library_of_regimeForwardPlanSources (C : MixedCertificate K S)
    (regimes : ∀ word reg, MixedRegimeForwardPlanSources C word reg) :
    ∃ L : RetestablePrimitiveLibrary (.mixed S C), PrimitiveLibraryForwardPlanSources L := by
  classical
  choose recipe ready using regimes
  obtain ⟨L, array⟩ := mixed_library_with_recipeArrays C recipe (fun m n k F b D A word => by
    have h := ready word (mixedRegime A) m n k F b D A rfl
    exact ⟨h.1, h.2.forwardCohort, LocalElimination.PrimitiveSource.primitiveArrayControlledFamilyEstimates_of_concretePlan h.2.concretePlan⟩)
  exact ⟨L, fun m n k F b D A word => (array m n k F b D A word).symm ▸
    (ready word (mixedRegime A) m n k F b D A rfl).2⟩

/-- The undamped tree library has forward coverage over its actual array
cohorts. Source: 08-mixed.tex:209–770,1138–1423,1491–1570. -/
theorem mixed_undamped_library_with_forwardPlanSources (undamped : S.damped = false)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus)
    (C : MixedCertificate K S) (hC : (mixedTreeSize G).Compatible C) :
    ∃ L : RetestablePrimitiveLibrary (.mixed S C), PrimitiveLibraryForwardPlanSources L := by
  apply mixed_library_of_regimeForwardPlanSources C
  intro word reg
  rcases order : reg.order with _ | _ | _
  · exact small_forwardPlanSources G Q C hC word reg order
  · exact comparable_forwardPlanSources G Q C hC word reg order
  · exact undamped_fast_forwardPlanSources undamped C word reg order

/-- The damped library has forward coverage over its actual array cohorts
in each regime. The original tree and damped size bounds apply.
Source: 08-mixed.tex:209–1225,1491–1570. -/
theorem mixed_damped_library_with_forwardPlanSources (damped : S.damped = true)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S)
    (C : MixedCertificate K S) (hC : (mixedDampedSize G Φ).Compatible C) :
    ∃ L : RetestablePrimitiveLibrary (.mixed S C), PrimitiveLibraryForwardPlanSources L := by
  apply mixed_library_of_regimeForwardPlanSources C
  intro word reg
  rcases order : reg.order with _ | _ | _
  · exact small_forwardPlanSources G Q C (mixedDampedSize_compatible hC) word reg order
  · exact comparable_forwardPlanSources G Q C (mixedDampedSize_compatible hC) word reg order
  · exact fast_forwardPlanSources damped G Q Φ C hC word reg order

/-- Project the forward cohort of the selected undamped library. -/
theorem mixed_undamped_library_with_forwardCohorts (undamped : S.damped = false)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus)
    (C : MixedCertificate K S) (hC : (mixedTreeSize G).Compatible C) :
    ∃ L : RetestablePrimitiveLibrary (.mixed S C), PrimitiveLibraryForwardCohorts L := by
  obtain ⟨L, source⟩ := mixed_undamped_library_with_forwardPlanSources undamped G Q C hC
  exact ⟨L, source.forwardCohorts⟩

/-- Project the forward cohort of the selected damped library. -/
theorem mixed_damped_library_with_forwardCohorts (damped : S.damped = true)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) (Φ : MixedFastChartLibrary S)
    (C : MixedCertificate K S) (hC : (mixedDampedSize G Φ).Compatible C) :
    ∃ L : RetestablePrimitiveLibrary (.mixed S C), PrimitiveLibraryForwardCohorts L := by
  obtain ⟨L, source⟩ := mixed_damped_library_with_forwardPlanSources damped G Q Φ C hC
  exact ⟨L, source.forwardCohorts⟩

#print axioms mixed_undamped_library_with_forwardPlanSources
#print axioms mixed_damped_library_with_forwardPlanSources
#print axioms mixed_undamped_library_with_forwardCohorts
#print axioms mixed_damped_library_with_forwardCohorts

end Hilbert16.RawPackets
