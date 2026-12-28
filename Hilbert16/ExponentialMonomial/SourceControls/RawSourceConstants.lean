import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedRawSourceData
import Hilbert16.ExponentialMonomial.DisplayedSourceCount
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.MonomialSkeleton
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.SourceControls.CanonicalRawSourceOrigins
import Hilbert16.ExponentialMonomial.SourceControls.Pending.RequestedRawSourceOrigins
import Hilbert16.ExponentialMonomial.SourceControls.RawSourceInputOrigins
import Hilbert16.ExponentialMonomial.SourceControls.RawSourceOrigins
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Displayed raw sources with the chosen common precision -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

section

variable (F) (C : PacketCore Tag F n b) (gamma : Space m)
  (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
  (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
  {R Q : PacketRequest m n k b}
  (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
  (ι : Type) (A : ControlledPacketTests F b Q ι)
  (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
  (K : ℝ)

/-- Store the chosen common precision with the same actual source input. -/
structure DisplayedRawSourceInputWithConstants (kappa kappa' : ℝ)
    (hL : DisplayedRawLoss F C gamma scaleCoeff scaleRep h_src A E B kappa kappa')
    extends DisplayedRawSourceInputWithOrigins F C gamma scaleCoeff scaleRep h_src ι A E B
      kappa kappa' hL where
  precision_eq : precision = (B.joinReserve + 1) / 2 * B.sourcePrecision
  numerical_tail : NumericalSourceLossesOn E B → PaidByNumericalTail A B.threshold threshold

/-- Choose one common retained fraction and the canonical decompositions
with their original-source identities, then assemble the input from these
same stronger witnesses. No source factor is inferred from a common floor.
Source: 03-separation.tex:174–204; 04-calculus.tex:407–452. -/
theorem displayedRawSourceInput_with_constants {kappa kappa' : ℝ}
    (hL : DisplayedRawLoss F C gamma scaleCoeff scaleRep h_src A E B kappa kappa')
    (hLJ : DisplayedRawJoinLoss F C gamma scaleCoeff scaleRep h_src A E B kappa kappa')
    (_hG : PacketLabelGrowth A E
      (displayedSourceRequest F C gamma scaleCoeff scaleRep R) K)
    (_hside : displayedSideNeed F C gamma scaleCoeff R K ≤ Q.minimumSideWeight) :
    Nonempty (DisplayedRawSourceInputWithConstants F C gamma scaleCoeff scaleRep h_src ι A E B
      kappa kappa' hL) := by
  classical
  -- The retained precision fraction, strictly between the original reserve and one.
  have hBr : 0 < B.joinReserve := B.joinReserve_positive
  have hBr1 : B.joinReserve < 1 := B.joinReserve_lt_one
  have hlambda : 0 < (B.joinReserve + 1) / 2 := by
    refine div_pos ?_ (by norm_num)
    linarith
  have hlambda1 : (B.joinReserve + 1) / 2 < 1 := by
    refine (div_lt_iff₀ (by norm_num)).mpr ?_
    linarith
  have hBrLambda : B.joinReserve < (B.joinReserve + 1) / 2 := by
    refine (lt_div_iff₀ (c := (2 : ℝ)) (by norm_num)).mpr ?_
    linarith
  obtain ⟨Kc, hKc1, H, hcomparisons, hready, numerical, hcanonical⟩ :=
    displayedCanonicalRawSourceData_with_numerical_tail C gamma scaleCoeff scaleRep h_src A E B hL hLJ
      ((B.joinReserve + 1) / 2) hlambda hlambda1
  have hdata : ∀ (i : ι) (sign : Bool) (j : Fin m) (s : Bool) (α : PacketLabel m),
      RequestedSourceObject (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q) sign j
        (PacketAtom.raw s α : PacketAtom (displayedCore F C gamma scaleCoeff scaleRep)) →
      ∀ word ∈ (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q).derivatives,
      ∀ direction : DefectDirection (n + k),
        Nonempty (DisplayedRawSourceDataWithOrigins C gamma scaleCoeff scaleRep h_src A E B hL
          i sign j s α word direction H ((B.joinReserve + 1) / 2) Kc) := by
    refine displayedRequestedRawSourceData_with_origins C gamma scaleCoeff scaleRep h_src A E B hL
      H ((B.joinReserve + 1) / 2) Kc hcanonical
  refine ⟨{
    threshold := H
    threshold_expressions := hcomparisons
    rawSources := fun i sign j s α ha word hw direction =>
      (Classical.choice (hdata i sign j s α ha word hw direction)).decomposition
    sourceCount := displayedSourceExpansionCount C gamma
      (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q) * B.sourceCount
    source_count := fun i sign j s α ha word hw direction =>
      (Classical.choice (hdata i sign j s α ha word hw direction)).count_le
    precision := (B.joinReserve + 1) / 2 * B.sourcePrecision
    precision_positive := mul_pos hlambda B.sourcePrecision_positive
    source_precision := fun i sign j s α ha word hw direction q =>
      (Classical.choice (hdata i sign j s α ha word hw direction)).precision_le q
    source_cost_lower := fun i sign j s α ha word hw direction q =>
      (Classical.choice (hdata i sign j s α ha word hw direction)).costLower_le q
    prefactor := B.constant * Real.exp Kc
    source_prefactor := fun i sign j s α ha word hw direction q =>
      (Classical.choice (hdata i sign j s α ha word hw direction)).prefactor_le q
    joinReserve := B.joinReserve / ((B.joinReserve + 1) / 2)
    joinReserve_base := by
      rw [le_div_iff₀ hlambda]
      calc B.joinReserve * ((B.joinReserve + 1) / 2) ≤ B.joinReserve * 1 :=
        mul_le_mul_of_nonneg_left hlambda1.le hBr.le
      _ = B.joinReserve := by ring
    joinReserve_lt_one := by
      rw [div_lt_iff₀ hlambda]
      simpa using hBrLambda
    source_losses := fun eta c heta hc cut hB i sign j s α ha word hw direction q =>
      (Classical.choice (hdata i sign j s α ha word hw direction)).losses eta c heta hc cut hB q
    source_base := fun i sign j s α ha word hw direction q =>
      (Classical.choice (hdata i sign j s α ha word hw direction)).base q
    source_join_base := fun i sign j s α ha word hw direction q =>
      (Classical.choice (hdata i sign j s α ha word hw direction)).join_base q
    origin := fun i sign j s alpha ha word hw direction q =>
      (Classical.choice (hdata i sign j s alpha ha word hw direction)).origin q
    precision_eq := rfl
    numerical_tail := numerical }⟩

#print axioms displayedRawSourceInput_with_constants

end

end Hilbert16.ExponentialMonomial
