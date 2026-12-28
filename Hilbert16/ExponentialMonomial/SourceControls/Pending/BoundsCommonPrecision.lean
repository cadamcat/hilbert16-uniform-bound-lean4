import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialSkeleton
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputConstants
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputOrigins
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # The chosen common precision of the displayed bounds -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- The output stores min B.sourcePrecision H.rawSourcePrecision.
Rewrite H.raw_precision_eq. The retained fraction (B.joinReserve+1)/2
is at least one half, while one half <= 1. Apply le_min using
B.sourcePrecision_positive. This reads the selected metadata itself.
Source: 03-separation.tex:174–204; 04-calculus.tex:407–452. -/
theorem displayedBounds_common_precision {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    (ι : Type) (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (N : ℕ) (H : DisplayedBaseRawInputWithConstants C gamma scaleCoeff scaleRep h_src ι A E B) :
    (1 / 2 : ℝ) * B.sourcePrecision ≤
      (displayedDifferentiatedBoundsOfBase F C gamma scaleCoeff scaleRep h_src ι A E B N
        H.toDisplayedBaseRawInput).sourcePrecision := by
  have hprec :
      (displayedDifferentiatedBoundsOfBase F C gamma scaleCoeff scaleRep h_src ι A E B N
        H.toDisplayedBaseRawInput).sourcePrecision =
        min B.sourcePrecision H.toDisplayedBaseRawInput.rawSourcePrecision := by
    unfold displayedDifferentiatedBoundsOfBase
    dsimp only [displayedUniformBoundsOfBase]
  have hraw : H.toDisplayedBaseRawInput.rawSourcePrecision = H.rawSourcePrecision := rfl
  rw [hprec, hraw, H.raw_precision_eq]
  refine le_min ?_ ?_
  · exact mul_le_of_le_one_left B.sourcePrecision_positive.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
  · have hhalf : (1 / 2 : ℝ) ≤ (B.joinReserve + 1) / 2 :=
      div_le_div_of_nonneg_right (by linarith [B.joinReserve_positive]) (by norm_num)
    exact mul_le_mul_of_nonneg_right hhalf B.sourcePrecision_positive.le

end Hilbert16.ExponentialMonomial
