import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.MixedLayers.Charge.Dispersal
import Hilbert16.MixedLayers.ChartExistence
import Hilbert16.MixedLayers.SeparatedInstance
import Hilbert16.MixedLayers.Weighted.Pending.FastTerminalLeaf
import Hilbert16.MixedLayers.Weighted.Dispersal
import Hilbert16.MixedLayers.FastPreChartLeaves
import Hilbert16.MixedLayers.Weighted.Pending.SmallPrefixPoleBall
import Hilbert16.MixedLayers.ComparableInstance
import Hilbert16.MixedLayers.RetainedMeromorphic
import Hilbert16.MixedLayers.SmallChargeFunctions
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleCrossing
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.MixedLayers.Weighted.Pending.SmallNeighbourClose
import Hilbert16.MixedLayers.SeparatedExistence
import Hilbert16.MixedLayers.Weighted.CostControl
import Hilbert16.MixedLayers.Weighted.Pending.SmallTerminalLeaf
import Hilbert16.MixedLayers.Weighted.Pending.SmallConstantsExist
import Hilbert16.MixedLayers.Weighted.Pending.FastBinChildBall
import Hilbert16.MixedLayers.Weighted.Pending.FastLeadChild
import Hilbert16.MixedLayers.Pending.SmallAdmissible
import Hilbert16.MixedLayers.Weighted.Pending.SmallBinChildBall
import Hilbert16.MixedLayers.Weighted.Pending.SmallPoleCollar
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedDampedRetestableLibraryStatement
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedUndampedRetestableLibraryStatement
import Hilbert16.MixedLayers.Pending.SeparatedAdmissible
import Hilbert16.MixedLayers.Weighted.Pending.FastArrayBefore
import Hilbert16.MixedLayers.Weighted.Pending.FastBinIndependent
import Hilbert16.MixedLayers.Weighted.Pending.FastChargeSlot
import Hilbert16.MixedLayers.Weighted.Pending.FastClockLead
import Hilbert16.MixedLayers.Weighted.Pending.FastFinalBinSnoc
import Hilbert16.MixedLayers.Weighted.Pending.FastFinalZeroSectionBound
import Hilbert16.MixedLayers.Weighted.Pending.FastMonoidFinite
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleCoefficients
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleCoefficientsReal
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleFactorsReal
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleInverseValue
import Hilbert16.MixedLayers.Weighted.Pending.FastValueZero
import Hilbert16.MixedLayers.Weighted.Pending.SourceCosineClock
import Hilbert16.MixedLayers.Weighted.Pending.SmallArrayBefore
import Hilbert16.MixedLayers.Weighted.Pending.SmallCentralData
import Hilbert16.MixedLayers.Weighted.Pending.SmallFinalAgree
import Hilbert16.MixedLayers.Weighted.Pending.SmallBinIndependent
import Hilbert16.MixedLayers.Weighted.Pending.SmallChargeSlot
import Hilbert16.MixedLayers.Weighted.Pending.SmallClockLead
import Hilbert16.MixedLayers.Weighted.Pending.SmallExponentBefore
import Hilbert16.MixedLayers.Weighted.Pending.SmallFinalBall
import Hilbert16.MixedLayers.Weighted.Pending.SmallFinalBinSnoc
import Hilbert16.MixedLayers.Weighted.Pending.SmallFinalLaterBound
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.PrimitiveControlledFamilyEstimates
import Hilbert16.RawPackets.MixedCanonicalConcretePlanSources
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

end Hilbert16.Blueprint.Packages
