import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.GraphListSampleEstimates
import Hilbert16.CleanRoom.Calculus.GraphSeedFormula
import Hilbert16.CleanRoom.Calculus.GraphSeedLoss
import Hilbert16.CleanRoom.Calculus.GraphSeedResponse
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
/-! # The joint response of a graph frame at the caller's marks -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}
  {A T : ControlledPacketTests F b W ι} {Y : Fin s → FrameAtom C}
  {start : ∀ e i, PacketEvaluation (Y e).core (T.test i)}

/-- The selected graph family has the input, angular and forward-room data of a response
on the context. The members of the frame can then use that same geometry.
Source: `04-calculus.tex:46–77,223–241,795–811,839–855`. -/
def HasGraphResponseGeometry {oldSource : Set (Space (n + k))} {oldFree : Set (Space k)}
    {far : RateThreshold m} (family : GraphEvaluationFamily oldSource oldFree A far)
    (context : PacketCore Tag F n b) : Prop :=
  ∃ (seed : ∀ i, PacketFlagEvaluation context (A.test i)) (O : FlagPacketResponse A seed),
    O.family = family.actual ∧ ResponseAtTargets O far

/-- One comparison response for the context fixes the input and angular geometry for all
members of the frame. A member supplies its own evaluations, bounds, seed marks and coverage.
Source: `04-calculus.tex:46–77,95–109,223–241,1068–1087`. -/
def graphMemberResponse {K : PacketCore Tag F n b}
    {contextSeed : ∀ i, PacketFlagEvaluation C (A.test i)}
    {seed : ∀ i, PacketFlagEvaluation K (A.test i)} (O : FlagPacketResponse A contextSeed)
    (E : ∀ i, PacketEvaluation K (O.family.test i)) (B : DifferentiatedPacketBounds O.family E)
    (marks : ∀ i sign j, (E i).lift sign j = (seed i).lift sign j)
    (cutoffs : ∀ i c word z, z ∈ (E i).cutoffDomain c → z ∈ (seed i).cutoffDomain c →
      ((E i).cutoff c).jet word z = ((seed i).cutoff c).jet word z)
    (cover : ∀ i z, (A.test i).InWindow O.threshold z.re →
      (O.family.test i).CoverAt (E i).domain (E i).backgroundRawDomain z) :
    FlagPacketResponse A seed where
  evaluation := E
  bounds := B
  cutoff_overlap := cutoffs
  seed_coverage := cover
  full_forward_ray := by
    intro i u after ready sign
    rw [show K.firstBand = C.firstBand from Fin.ext (K.firstBand_zero.trans C.firstBand_zero.symm)]
    exact O.full_forward_ray i u after ready sign
  lifts := marks
  __ := O

private theorem flagResponseOnIdentifiedFrame {K : PacketCore Tag F n b}
    {old seed : ∀ i, PacketFlagEvaluation K (A.test i)} (O : FlagPacketResponse A old)
    {E : ∀ i, PacketEvaluation K (T.test i)} {B : DifferentiatedPacketBounds T E}
    (family : O.family = T) (evaluation : HEq O.evaluation E) (bounds : HEq O.bounds B)
    (out : ∀ i, PacketEvaluation K (T.test i))
    (agree : ∀ i, SeedEvaluationAgreement (E i) (out i))
    (marks : ∀ i sign j, (out i).lift sign j = (seed i).lift sign j)
    (cutoffs : ∀ i c word z, z ∈ (out i).cutoffDomain c → z ∈ (seed i).cutoffDomain c →
      ((out i).cutoff c).jet word z = ((seed i).cutoff c).jet word z)
    {far : RateThreshold m} (ready : ResponseAtTargets O far) (losses : ResponseSourceLosses O) :
    ∃ answer : FlagPacketResponse A seed,
      answer.family = T ∧ HEq answer.evaluation out ∧
        HEq answer.bounds (differentiatedBoundsOnSeed B agree) ∧
        ResponseAtTargets answer far ∧ ResponseSourceLosses answer := by
  subst T
  have evaluation := eq_of_heq evaluation
  subst E
  have bounds := eq_of_heq bounds
  subst B
  exact flagResponseOnSeed O out agree marks cutoffs ready losses

/-- Serve new admitted seed marks on the same working family as the graph's marked
responses. The retagging preserves numerical source comparisons, the simultaneous safe
column and the chosen datum growth functions. Source: `04-calculus.tex:46–77,95–127,
223–241,407–429,1077–1087`. -/
theorem jointResponseOfRateGraphFrame
    (J : FrameEstimates T s Y start (fun _ _ _ _ => True))
    {old seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i)}
    {far : RateThreshold m} {G : Fin s → PacketRequest m n k b → ℝ}
    (O : ∀ e, FlagPacketResponse A (old e))
    (identifies : ∀ e, (O e).family = T ∧ HEq (O e).evaluation (J.evaluation e) ∧
      HEq (O e).bounds (J.bounds e) ∧ ResponseAtTargets (O e) far ∧ ResponseSourceLosses (O e))
    (out : ∀ e i, PacketEvaluation (Y e).core (T.test i))
    (agree : ∀ e i, SeedEvaluationAgreement (J.evaluation e i) (out e i))
    (marks : ∀ e i sign j, (out e i).lift sign j = (seed e i).lift sign j)
    (cutoffs : ∀ e i c word z, z ∈ (out e i).cutoffDomain c → z ∈ (seed e i).cutoffDomain c →
      ((out e i).cutoff c).jet word z = ((seed e i).cutoff c).jet word z)
    (ready : ∀ i u, (A.test i).workingAnchor - W.backstep ≤ u →
      RateReady A.threshold (A.test i).path u → far.Ready (A.test i).path u →
      J.commonThreshold.Ready (T.test i).path u)
    (rates : CommonFar T T.threshold) (growth : GrowthOn R G J.evaluation) :
    JointResponse A Y seed far R G := by
  have answered (e : Fin s) :
      ∃ response : FlagPacketResponse A (seed e),
        response.family = T ∧ HEq response.evaluation (out e) ∧
          HEq response.bounds (differentiatedBoundsOnSeed (J.bounds e) (agree e)) ∧
          ResponseAtTargets response far ∧ ResponseSourceLosses response := by
    obtain ⟨family, evaluation, bounds, atTargets, losses⟩ := identifies e
    exact flagResponseOnIdentifiedFrame (O e) family evaluation bounds
      (out e) (agree e) (marks e) (cutoffs e) atTargets losses
  choose answers receipts using answered
  exact jointResponseOnSeeds J out agree answers receipts ready
    (graph_numerical_cross_losses (A := A) J rates) growth

#print axioms HasGraphResponseGeometry
#print axioms graphMemberResponse
#print axioms jointResponseOfRateGraphFrame

end Hilbert16.CleanRoom.JointGrowth
