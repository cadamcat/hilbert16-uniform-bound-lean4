import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphListNumerical
import Hilbert16.CleanRoom.Calculus.GraphSeedBounds
import Hilbert16.CleanRoom.Calculus.GraphSeedEvaluation
import Hilbert16.CleanRoom.Calculus.GraphSeedFormula
import Hilbert16.CleanRoom.Calculus.GraphSeedLoss
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
/-! # Joint graph responses at the admitted seed marks -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

section Packet

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {W : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b W ι} {old seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- A response on the comparison family carries its target coverage and numerical source
losses to the seed marks when the local germs and cutoff overlaps agree.
Source: `04-calculus.tex:46–77,95–122,223–241`. -/
theorem flagResponseOnSeed (O : FlagPacketResponse A old)
    (out : ∀ i, PacketEvaluation C (O.family.test i))
    (agree : ∀ i, SeedEvaluationAgreement (O.evaluation i) (out i))
    (marks : ∀ i sign j, (out i).lift sign j = (seed i).lift sign j)
    (cutoffs : ∀ i c word z, z ∈ (out i).cutoffDomain c → z ∈ (seed i).cutoffDomain c →
      ((out i).cutoff c).jet word z = ((seed i).cutoff c).jet word z)
    {far : RateThreshold m} (ready : ResponseAtTargets O far) (losses : ResponseSourceLosses O) :
    ∃ answer : FlagPacketResponse A seed,
      answer.family = O.family ∧ HEq answer.evaluation out ∧
        HEq answer.bounds (differentiatedBoundsOnSeed O.bounds agree) ∧
        ResponseAtTargets answer far ∧ ResponseSourceLosses answer := by
  have domains (i : ι) : (out i).domain = (O.evaluation i).domain ∧
      (out i).backgroundRawDomain = (O.evaluation i).backgroundRawDomain :=
    ⟨funext fun sign => funext fun label => (agree i).domain (.raw sign label),
      funext fun l => funext fun sign => funext fun label => (agree i).domain (.backgroundRaw l sign label)⟩
  let answer := FlagPacketResponse.at_seed_evaluation O out
    (differentiatedBoundsOnSeed O.bounds agree) domains marks cutoffs
  exact ⟨answer, rfl, HEq.rfl, HEq.rfl, ready, numericalSourceLossesOnSeed O.bounds agree losses⟩

end Packet

namespace JointGrowth

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}
  {A T : ControlledPacketTests F b W ι} {Y : Fin s → FrameAtom C}
  {start : ∀ e i, PacketEvaluation (Y e).core (T.test i)}

/-- At the admitted seed marks the estimates retain the same family, growth and source
precisions, payable join reserve, and simultaneous safe columns.
Source: `04-calculus.tex:95–127,223–241,407–429,1077–1087`. -/
def frameEstimatesOnSeed (J : FrameEstimates T s Y start (fun _ _ _ _ => True))
    (out : ∀ e i, PacketEvaluation (Y e).core (T.test i))
    (agree : ∀ e i, SeedEvaluationAgreement (J.evaluation e i) (out e i)) :
    FrameEstimates T s Y out (fun _ _ _ _ => True) where
  evaluation := out
  same_lifts := fun _ _ _ _ => rfl
  good_evaluation := fun _ _ => trivial
  growthBound := J.growthBound
  growth e L fits := packetLabelGrowthOnSeed (agree e) (J.growth e L fits)
  bounds e := differentiatedBoundsOnSeed (J.bounds e) (agree e)
  commonThreshold := J.commonThreshold
  common_threshold_expressions := J.common_threshold_expressions
  common_comparisons_diverge := J.common_comparisons_diverge
  bounds_ready := J.bounds_ready
  crossJoinWeight := J.crossJoinWeight
  crossJoinWeight_nonnegative := J.crossJoinWeight_nonnegative
  cross_loss := by
    intro e e' ε positive
    obtain ⟨K, H, named, bound⟩ := J.cross_loss e e' ε positive
    refine ⟨K, H, named, fun c cut large contains => ?_⟩
    obtain ⟨nonnegative, events⟩ := bound c cut large contains
    refine ⟨nonnegative, fun left right src => ?_⟩
    exact crossLossOnSeed (J.bounds e) (J.bounds e') (agree e) (agree e') src
      (events left right (sourceIndexBeforeSeed (J.bounds e').toUniformPacketBounds (agree e') src))
  cross_join_room := fun e e' src j join =>
    J.cross_join_room e e' (sourceIndexBeforeSeed (J.bounds e').toUniformPacketBounds (agree e') src) j join
  common_join_room := by
    obtain ⟨w, hw, dominates, fits⟩ := J.common_join_room
    exact ⟨w, hw, dominates, fun e src j join =>
      fits e (sourceIndexBeforeSeed (J.bounds e).toUniformPacketBounds (agree e) src) j join⟩
  common_safe_columns := by
    intro i a start ready
    obtain ⟨u, member, safe⟩ := J.common_safe_columns i a start ready
    exact ⟨u, member, fun e => safeColumn_on_seed (agree e i) (safe e)⟩

/-- Assemble the joint response at the caller's seeds once their responses have been
identified with the evaluations and bounds on the selected working family.
Source: `04-calculus.tex:46–77,95–127,223–241,1077–1087`. -/
theorem jointResponseOnSeeds (J : FrameEstimates T s Y start (fun _ _ _ _ => True))
    (out : ∀ e i, PacketEvaluation (Y e).core (T.test i))
    (agree : ∀ e i, SeedEvaluationAgreement (J.evaluation e i) (out e i))
    {seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i)} {far : RateThreshold m}
    {G : Fin s → PacketRequest m n k b → ℝ} (O : ∀ e, FlagPacketResponse A (seed e))
    (identifies : ∀ e, (O e).family = T ∧ HEq (O e).evaluation (out e) ∧
      HEq (O e).bounds (differentiatedBoundsOnSeed (J.bounds e) (agree e)) ∧
      ResponseAtTargets (O e) far ∧ ResponseSourceLosses (O e))
    (ready : ∀ i u, (A.test i).workingAnchor - W.backstep ≤ u →
      RateReady A.threshold (A.test i).path u → far.Ready (A.test i).path u →
      J.commonThreshold.Ready (T.test i).path u)
    (numerical : ∀ ε : ℝ, 0 < ε → ∃ (c : ℝ) (H : RateThreshold m), 0 ≤ c ∧ CommonFar A H ∧
      ∀ e e' (src : PacketSourceIndex (J.bounds e').toUniformPacketBounds),
        NumericalCrossLossAt (J.bounds e).toUniformPacketBounds (J.bounds e).fixedSourceLossData src
          ⟨(J.bounds e).threshold.comparisons ++ (J.bounds e').threshold.comparisons ++ H.comparisons⟩
          ε c (J.crossJoinWeight e e'))
    (growth : GrowthOn R G J.evaluation) :
    JointResponse A Y seed far R G := by
  refine ⟨T, out, frameEstimatesOnSeed J out agree, O, identifies, ready, ?_, ?_⟩
  · intro ε positive
    obtain ⟨c, H, nonnegative, common, loss⟩ := numerical ε positive
    refine ⟨c, H, nonnegative, common, fun e e' src => ?_⟩
    exact crossLossOnSeed (J.bounds e) (J.bounds e') (agree e) (agree e') src
      (loss e e' (sourceIndexBeforeSeed (J.bounds e').toUniformPacketBounds (agree e') src))
  · exact fun e L supported => packetLabelGrowthOnSeed (agree e) (growth e L supported)

#print axioms frameEstimatesOnSeed
#print axioms jointResponseOnSeeds

end JointGrowth

#print axioms flagResponseOnSeed

end Hilbert16.CleanRoom
