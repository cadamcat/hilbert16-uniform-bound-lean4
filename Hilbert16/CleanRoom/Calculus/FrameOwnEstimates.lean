import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CutoffFactorControl
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
/-! # Joint estimates of a list from frame estimates

Frame estimates of finitely many members at the same demands, on a family whose threshold reads rates and gaps only and
with only cutoff sources, are the joint estimates of the list of these members at these demands: the common threshold
readies all members, the join weight is zero since no source is a join source, the own losses come from the source loss
event of each member, the cross losses of all pairs are read past one common numerical threshold at one constant, and
the common safe columns are those of the frame. One evaluation with its bounds estimates every list of repetitions of
one packet: the cross losses of the copies are the losses of the bounds at their own sources.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {ι : Type}

/-- Frame estimates of members at common demands with only cutoff sources and the cutoff control, on a family whose
threshold reads rates and gaps only, are the joint estimates of the list at these demands.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,407–429`. -/
def OwnEstimates.ofFrame {controls X : PacketRequest m n k b} {u : ℕ} {B : ControlledPacketTests F b controls ι}
    {L : Fin u → FrameAtom C} {seed : ∀ e i, PacketEvaluation (L e).core ((B.withItems X).test i)}
    {Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin u), PacketEvaluation (L e).core T → Prop}
    (J : FrameEstimates (B.withItems X) u L seed Good)
    (rates : CommonFar (B.withItems X) (B.withItems X).threshold)
    (cutoffs : ∀ e (src : PacketSourceIndex (J.bounds e).toUniformPacketBounds), src.term.mechanism.joinIndex = none)
    (control : ∀ e, CutoffFactorControl (B.withItems X) (J.bounds e) J.commonThreshold) :
    OwnEstimates ⟨controls, fun _ => X⟩ B L where
  evaluation := J.evaluation
  bounds := J.bounds
  threshold := J.commonThreshold
  threshold_expressions := J.common_threshold_expressions
  bounds_ready := J.bounds_ready
  bounds_rates e := commonFar_of_names rates (J.bounds e).threshold_expressions
  joinWeight := 0
  joinWeight_nonnegative := le_rfl
  join_room := fun e src j joined => by
    rw [cutoffs e src] at joined
    cases joined
  own_losses := fun e => numericalSourceLosses_of_rate_family _ (J.bounds e) rates
  cross_losses := fun ε positive => by
    choose K H named event using fun p : Fin u × Fin u => J.cross_loss p.1 p.2 ε positive
    let c : ℝ := ∑ p, |K p|
    have c0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have Kle (p : Fin u × Fin u) : K p ≤ c :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun p => |K p|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ p))
    let all : RateThreshold m :=
      ⟨(List.finRange u).flatMap fun e => (List.finRange u).flatMap fun e' => (H (e, e')).comparisons⟩
    have inAll (e e' : Fin u) {d : RateExpression m × ℝ} (held : d ∈ (H (e, e')).comparisons) :
        d ∈ all.comparisons :=
      List.mem_flatMap.mpr ⟨e, List.mem_finRange e, List.mem_flatMap.mpr ⟨e', List.mem_finRange e', held⟩⟩
    have common : CommonFar B all := by
      intro d held
      obtain ⟨e, -, held⟩ := List.mem_flatMap.mp held
      obtain ⟨e', -, held⟩ := List.mem_flatMap.mp held
      obtain ⟨t, heldT, same⟩ := named (e, e') d held
      rw [same]
      exact rates t heldT
    refine ⟨c, all, c0, common, fun e e' src => ?_⟩
    obtain ⟨-, losses⟩ := event (e, e') c
      ⟨(J.bounds e).threshold.comparisons ++ (J.bounds e').threshold.comparisons ++ all.comparisons⟩ (Kle (e, e'))
      fun d held => List.mem_append_right _ (inAll e e' held)
    refine ⟨(losses (fun d held => List.mem_append_left _ (List.mem_append_left _ held))
      (fun d held => List.mem_append_left _ (List.mem_append_right _ held)) src).1, fun j joined => ?_⟩
    rw [cutoffs e' src] at joined
    cases joined
  safe_columns := J.common_safe_columns
  cutoff_sources := cutoffs
  cutoff_control := control

/-- One evaluation with its bounds with only cutoff sources and the cutoff control, on a family whose threshold reads
rates and gaps only, estimates every list of repetitions of one packet at common demands: the cross losses of two copies are the losses of the bounds at their own
sources. Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,407–429`. -/
def OwnEstimates.ofBounds {controls X : PacketRequest m n k b} {u : ℕ} {B : ControlledPacketTests F b controls ι}
    {Y : FrameAtom C} {E : ∀ i, PacketEvaluation Y.core ((B.withItems X).test i)}
    (D : DifferentiatedPacketBounds (B.withItems X) E)
    (rates : CommonFar (B.withItems X) (B.withItems X).threshold)
    (cutoffs : ∀ src : PacketSourceIndex D.toUniformPacketBounds, src.term.mechanism.joinIndex = none)
    (control : CutoffFactorControl (B.withItems X) D D.threshold) :
    OwnEstimates (⟨controls, fun _ => X⟩ : ListRequest m n k u b) B (fun _ => Y) where
  evaluation _ := E
  bounds _ := D
  threshold := D.threshold
  threshold_expressions := D.threshold_expressions
  bounds_ready _ _ _ ready := ready
  bounds_rates _ := commonFar_of_names rates D.threshold_expressions
  joinWeight := D.joinWeight
  joinWeight_nonnegative := D.joinWeight_nonnegative
  join_room _ src j joined := D.fixedSourceLossData.join_precision_room src j joined
  own_losses _ := numericalSourceLosses_of_rate_family E D rates
  cross_losses ε positive := by
    obtain ⟨c, H, named, event⟩ := D.sourceLossEvent ε positive
    have common : CommonFar B H := fun d held => by
      obtain ⟨t, heldT, same⟩ := named d held
      rw [same]
      exact rates t heldT
    obtain ⟨nonnegative, loss⟩ := event (max 0 c)
      ⟨D.threshold.comparisons ++ D.threshold.comparisons ++ H.comparisons⟩ (le_max_right _ _)
      fun d held => List.mem_append_right _ held
    exact ⟨max 0 c, H, nonnegative, common, fun _ _ src =>
      self_cross D (loss fun d held => List.mem_append_left _ (List.mem_append_left _ held)) src⟩
  safe_columns i a start ready := by
    obtain ⟨u, within, safe⟩ := D.safe_columns i a start ready
    exact ⟨u, within, fun _ => safe⟩
  cutoff_sources _ := cutoffs
  cutoff_control _ := control

#print axioms OwnEstimates.ofFrame
#print axioms OwnEstimates.ofBounds

end Hilbert16.CleanRoom.JointGrowth
