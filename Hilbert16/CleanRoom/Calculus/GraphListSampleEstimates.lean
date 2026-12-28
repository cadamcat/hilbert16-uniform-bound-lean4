import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.GraphCrossLoss
import Hilbert16.CleanRoom.Calculus.GraphEnteringLoss
import Hilbert16.CleanRoom.Calculus.GraphListNumerical
import Hilbert16.CleanRoom.Calculus.GraphPacketSamples
import Hilbert16.CleanRoom.Calculus.Targets
/-! # The common frame of a finite list on the selected graph -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {W : PacketRequest m n k b} {ι : Type}
  {T : ControlledPacketTests F b W ι} {Y : Fin s → FrameAtom C}
  {far : RateThreshold m} {oldFree : Set (Space k)}
  {mark : ι → Bool → Fin m → Tag} {terminal : ι → Bool → Tag}

/-- Retain all the baseline comparisons of the exact list of samples.
Source: `04-calculus.tex:59–77,1068–1087`. -/
def graphSampleThreshold (samples : ∀ e, PacketSampleBounds (Y e).core T far oldFree mark terminal) :
    RateThreshold m :=
  ⟨(List.ofFn fun e => (samples e).bounds.threshold.comparisons).flatten⟩

private theorem mem_graphSampleThreshold
    (samples : ∀ e, PacketSampleBounds (Y e).core T far oldFree mark terminal)
    (e : Fin s) {v : RateExpression m × ℝ} (mem : v ∈ (samples e).bounds.threshold.comparisons) :
    v ∈ (graphSampleThreshold samples).comparisons := by
  exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨e, rfl⟩, mem⟩

/-- At every served target the common baseline is ready on the actual graph family.
Source: `04-calculus.tex:59–77,839–855,1068–1087`. -/
theorem graphSampleThreshold_ready
    (samples : ∀ e, PacketSampleBounds (Y e).core T far oldFree mark terminal)
    {i : ι} {z : ℂ} (target : ChartTarget oldFree T far i z) :
    (graphSampleThreshold samples).Ready (T.test i).path z.re := by
  intro v hv
  obtain ⟨_, hs, mem⟩ := List.mem_flatten.mp hv
  obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hs
  exact (samples e).ready i z target v mem

/-- Readiness at the prescribed backstep includes its real ordinary target in the larger
working box. Strictly later columns obtain this inclusion from the ordinary test range.
Source: `04-calculus.tex:46–77,795–811,839–855`. -/
def ReadyCutInBox (A : ControlledPacketTests F b W ι) (far : RateThreshold m) : Prop :=
  ∀ i, let u := (A.test i).workingAnchor - W.backstep
    RateReady A.threshold (A.test i).path u → far.Ready (A.test i).path u →
    (fun l => ((A.test i).ordinary.real_reference u l : ℂ)) ∈ W.ordinary.larger

/-- The reference family supplies the common ready columns of the comparison frame.
The full angular room supplies every strict forward column. Source: `04-calculus.tex:46–77,
795–811,839–855,1068–1087`. -/
theorem graphSampleThreshold_ready_of_reference {A : ControlledPacketTests F b W ι}
    {oldSource : Set (Space (n + k))}
    (family : GraphEvaluationFamily oldSource oldFree A far)
    (samples : ∀ e, PacketSampleBounds (Y e).core family.actual far oldFree mark terminal)
    (first : Fin m) (first_zero : first.val = 0)
    (realFree : ∀ i u, (A.test i).workingAnchor - W.backstep ≤ u →
      packetFreeInput (packetRealSourcePath (A.test i) u) ∈ oldFree)
    (cutInside : ReadyCutInBox A far) :
    ∀ i u, (A.test i).workingAnchor - W.backstep ≤ u →
      RateReady A.threshold (A.test i).path u → far.Ready (A.test i).path u →
      (graphSampleThreshold samples).Ready (family.actual.test i).path u := by
  intro i u after ready farReady
  have ordinary : (fun l => ((A.test i).ordinary.real_reference u l : ℂ)) ∈ W.ordinary.larger := by
    rcases lt_or_eq_of_le after with past | eq
    · have range := (A.test i).room_ordinary_range ((A.test i).root_ray_of_cut_lt first first_zero true past)
      rw [← (A.test i).ordinary.real_agreement u range.1]
      exact range.2
    · subst u
      exact cutInside i ready farReady
  have target : ChartTarget oldFree A far i (u : ℂ) := by
    simpa only [ChartTarget, ForwardTarget, Complex.ofReal_re] using
      And.intro (And.intro after (And.intro ready farReady)) (And.intro ordinary (realFree i u after))
  simpa only [Complex.ofReal_re] using graphSampleThreshold_ready samples (family.target target)

/-- The selected samples give a joint frame with an additional common threshold for its
simultaneous safe columns. Source: `04-calculus.tex:59–77,110–127,407–429,1068–1087`. -/
def frameEstimatesOfGraphSamplesAt
    (samples : ∀ e, PacketSampleBounds (Y e).core T far oldFree mark terminal)
    (logs : ∀ e e', (Y e).core.logarithm = (Y e').core.logarithm)
    (scale : ∀ e, GraphBandScaleDomination T (samples e).bounds)
    (joinRoom : ∃ w : ℝ, 0 ≤ w ∧ (∀ e, (samples e).bounds.joinWeight ≤ w) ∧
      ∀ e (src : PacketSourceIndex (samples e).bounds.toUniformPacketBounds) j,
        src.term.mechanism.joinIndex = some j →
        w * (T.test src.member).geometry.constant * (T.test src.member).geometry.epsilon j ≤
          (samples e).bounds.joinReserve * (src.term.precision * src.term.costLower))
    (threshold : RateThreshold m)
    (named : ∀ v ∈ threshold.comparisons, ∃ t ∈ T.threshold.comparisons, v.1 = t.1)
    (readies : ∀ i u, threshold.Ready (T.test i).path u → (graphSampleThreshold samples).Ready (T.test i).path u)
    (safe : ∀ i a, (T.test i).geometry.commonStart < a →
      (∀ u ∈ Set.Icc a (a + W.safeIntervalLength), threshold.Ready (T.test i).path u) →
      ∃ u ∈ Set.Icc a (a + W.safeIntervalLength),
        ∀ e, SafeColumn ((samples e).evaluation i) (samples e).bounds.threshold (samples e).bounds.constant u) :
    FrameEstimates T s Y (fun e => (samples e).evaluation) (fun _ _ _ _ => True) where
  evaluation e := (samples e).evaluation
  same_lifts := fun _ _ _ _ => rfl
  good_evaluation := fun _ _ => trivial
  growthBound := fun e _ => (samples e).bounds.constant
  growth e _ fits := PacketLabelGrowth.of_uniformBounds (samples e).bounds.toUniformPacketBounds fits
  bounds e := (samples e).bounds
  commonThreshold := threshold
  common_threshold_expressions := named
  common_comparisons_diverge := by
    intro i v hv
    obtain ⟨t, ht, same⟩ := named v hv
    rw [same]
    exact T.comparisons_diverge i t ht
  bounds_ready := fun e i u ready v hv => readies i u ready v (mem_graphSampleThreshold samples e hv)
  crossJoinWeight := fun _ e => (samples e).bounds.joinWeight
  crossJoinWeight_nonnegative := fun _ e => (samples e).bounds.joinWeight_nonnegative
  cross_loss e e' := graph_cross_loss_of_band T (samples e).bounds (samples e').bounds (logs e e')
    (fun i sign j => ((samples e).band_mark i sign j).trans ((samples e').band_mark i sign j).symm)
    (scale e) (graphRateEnteringCosts_of_source (samples e').bounds (samples e').loss).frame
  cross_join_room := fun _ e src j join => (samples e).bounds.join_precision_room src j join
  common_join_room := by
    obtain ⟨w, nonnegative, dominates, room⟩ := joinRoom
    exact ⟨w, nonnegative, fun _ e => dominates e, room⟩
  common_safe_columns := safe

/-- When simultaneous safety is available at the sample thresholds, use their union
to give a common frame on the exact differentiated witnesses.
Source: `04-calculus.tex:59–77,110–127,407–429,1068–1087`. -/
def frameEstimatesOfGraphSamples
    (samples : ∀ e, PacketSampleBounds (Y e).core T far oldFree mark terminal)
    (logs : ∀ e e', (Y e).core.logarithm = (Y e').core.logarithm)
    (scale : ∀ e, GraphBandScaleDomination T (samples e).bounds)
    (joinRoom : ∃ w : ℝ, 0 ≤ w ∧ (∀ e, (samples e).bounds.joinWeight ≤ w) ∧
      ∀ e (src : PacketSourceIndex (samples e).bounds.toUniformPacketBounds) j,
        src.term.mechanism.joinIndex = some j →
        w * (T.test src.member).geometry.constant * (T.test src.member).geometry.epsilon j ≤
          (samples e).bounds.joinReserve * (src.term.precision * src.term.costLower))
    (safe : ∀ i a, (T.test i).geometry.commonStart < a →
      (∀ u ∈ Set.Icc a (a + W.safeIntervalLength), (graphSampleThreshold samples).Ready (T.test i).path u) →
      ∃ u ∈ Set.Icc a (a + W.safeIntervalLength),
        ∀ e, SafeColumn ((samples e).evaluation i) (samples e).bounds.threshold (samples e).bounds.constant u) :
    FrameEstimates T s Y (fun e => (samples e).evaluation) (fun _ _ _ _ => True) := by
  refine frameEstimatesOfGraphSamplesAt samples logs scale joinRoom
    (graphSampleThreshold samples) ?_ (fun _ _ ready => ready) safe
  intro v hv
  obtain ⟨_, members, uses⟩ := List.mem_flatten.mp hv
  obtain ⟨e, rfl⟩ := List.mem_ofFn.mp members
  exact (samples e).bounds.threshold_expressions v uses

/-- If the working family's comparisons are rates and gaps, the frame's fixed
cross-source events give the exact numerical events required by a joint response.
Source: `04-calculus.tex:59–77,407–429`. -/
theorem graph_numerical_cross_losses {A : ControlledPacketTests F b W ι}
    {start : ∀ e i, PacketEvaluation (Y e).core (T.test i)}
    (J : FrameEstimates T s Y start (fun _ _ _ _ => True))
    (rates : CommonFar T T.threshold) :
    ∀ ε : ℝ, 0 < ε → ∃ (c : ℝ) (H : RateThreshold m), 0 ≤ c ∧ CommonFar A H ∧
      ∀ e e' (src : PacketSourceIndex (J.bounds e').toUniformPacketBounds),
        NumericalCrossLossAt (J.bounds e).toUniformPacketBounds (J.bounds e).fixedSourceLossData
          src ⟨(J.bounds e).threshold.comparisons ++ (J.bounds e').threshold.comparisons ++ H.comparisons⟩
          ε c (J.crossJoinWeight e e') := by
  apply common_cross_losses J
  intro e e' ε positive
  obtain ⟨K, H, named, event⟩ := J.cross_loss e e' ε positive
  refine ⟨K, H, ?_, fun c G large contains left right src => (event c G large contains).2 left right src⟩
  intro v hv
  obtain ⟨u, hu, same⟩ := named v hv
  rw [same]
  exact rates u hu

/-- The sole extra comparisons in the cross-source tail are the rates and gaps
chosen for the actual self-source and entering estimates. The response retains both
sample baselines. Source: `04-calculus.tex:59–77,115–122,407–429`. -/
theorem graph_numerical_cross_losses_of_sample_events {A : ControlledPacketTests F b W ι}
    {start : ∀ e i, PacketEvaluation (Y e).core (T.test i)}
    (J : FrameEstimates T s Y start (fun _ _ _ _ => True))
    (logs : ∀ e e', (Y e).core.logarithm = (Y e').core.logarithm)
    (marks : ∀ e e' i sign j, (J.evaluation e i).lift sign j = (J.evaluation e' i).lift sign j)
    (weights : ∀ e e', J.crossJoinWeight e e' = (J.bounds e').joinWeight)
    (scale : ∀ e, GraphBandScaleDomination T (J.bounds e))
    (own : ∀ e, NumericalSourceLossesOn (J.evaluation e) (J.bounds e)) :
    ∀ ε : ℝ, 0 < ε → ∃ (c : ℝ) (H : RateThreshold m), 0 ≤ c ∧ CommonFar A H ∧
      ∀ e e' (src : PacketSourceIndex (J.bounds e').toUniformPacketBounds),
        NumericalCrossLossAt (J.bounds e).toUniformPacketBounds (J.bounds e).fixedSourceLossData
          src ⟨(J.bounds e).threshold.comparisons ++ (J.bounds e').threshold.comparisons ++ H.comparisons⟩
          ε c (J.crossJoinWeight e e') := by
  apply common_cross_losses J
  intro e e' ε positive
  obtain ⟨K, H, far, event⟩ := graph_cross_loss_at_rates T (J.bounds e) (J.bounds e')
    (logs e e') (marks e e') (scale e) (own e')
    (graphRateEnteringCosts_of_source (J.bounds e') (own e')) ε positive
  refine ⟨K, H, far, fun c G larger extra left right src => ?_⟩
  rw [weights e e']
  exact (event c G larger extra).2 left right src

#print axioms graphSampleThreshold_ready
#print axioms ReadyCutInBox
#print axioms graphSampleThreshold_ready_of_reference
#print axioms frameEstimatesOfGraphSamplesAt
#print axioms frameEstimatesOfGraphSamples
#print axioms graph_numerical_cross_losses
#print axioms graph_numerical_cross_losses_of_sample_events

end Hilbert16.CleanRoom.JointGrowth
