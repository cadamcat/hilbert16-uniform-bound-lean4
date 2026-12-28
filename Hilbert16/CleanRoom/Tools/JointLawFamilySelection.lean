import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossReindexData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawCofinalTransportCertificate
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
/-! # Selecting test rows of a joint packet reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι κ : Type}
  {A T : ControlledPacketTests F b W ι} {Y : Fin s → FrameAtom C}

/-- Select rows of an actual reply and the fixed bounds on those rows.
Source: 03-separation.tex:91–112,149–204; 04-calculus.tex:46–77. -/
def FlagPacketResponse.selectRows {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (O : FlagPacketResponse A seed) (index : κ → ι) :
    FlagPacketResponse (A.reindex index) (fun j => seed (index j)) where
  family := O.family.reindex index
  evaluation := fun j => O.evaluation (index j)
  bounds := O.bounds.reindex index
  same_inputs := fun j => O.same_inputs (index j)
  domain_subset := fun j => O.domain_subset (index j)
  side_weight := fun j => O.side_weight (index j)
  side_power := fun j => O.side_power (index j)
  epsilon := fun j => O.epsilon (index j)
  contours := fun j => O.contours (index j)
  side_defining := fun j => O.side_defining (index j)
  cutoff_overlap := fun j => O.cutoff_overlap (index j)
  threshold := O.threshold
  threshold_expressions := O.threshold_expressions
  seed_coverage := fun j => O.seed_coverage (index j)
  retained_threshold_expressions := O.retained_threshold_expressions
  family_threshold_expressions := O.family_threshold_expressions
  family_ready := fun j => O.family_ready (index j)
  family_logarithm := fun j => O.family_logarithm (index j)
  full_forward_ray := fun j => O.full_forward_ray (index j)
  lifts := fun j => O.lifts (index j)

/-- The same source indices provide the ordered-pair bounds after
selecting test rows. Source: 03-separation.tex:174–204; 04-calculus.tex:407–429. -/
theorem numericalCrossLoss_selectRows {C' : PacketCore Tag F n b}
    {E : ∀ i, PacketEvaluation C (T.test i)} {E' : ∀ i, PacketEvaluation C' (T.test i)}
    (B : DifferentiatedPacketBounds T E) (B' : UniformPacketBounds T E')
    (index : κ → ι) (src : PacketSourceIndex (B'.reindex index))
    (H : RateThreshold m) (ε c w : ℝ)
    (h : NumericalCrossLossAt B.toUniformPacketBounds B.fixedSourceLossData
      (src.unindex index) H ε c w) :
    NumericalCrossLossAt (B.reindex index).toUniformPacketBounds
      (B.reindex index).fixedSourceLossData src H ε c w :=
  h

/-- A selection of test rows preserves the common safe columns and both
fixed numerical loss events on those rows.
Source: 03-separation.tex:91–112,149–204; 04-calculus.tex:46–77,407–429. -/
def FrameEstimates.selectRows
    {start : ∀ e i, PacketEvaluation (Y e).core (T.test i)}
    (J : FrameEstimates T s Y start (fun _ _ _ _ => True)) (index : κ → ι) :
    FrameEstimates (T.reindex index) s Y (fun e j => start e (index j)) (fun _ _ _ _ => True) where
  evaluation := fun e j => J.evaluation e (index j)
  same_lifts := fun e j => J.same_lifts e (index j)
  good_evaluation := fun _ _ => trivial
  growthBound := J.growthBound
  growth := fun e L fit => framePolyLabelGrowth_reindex T (J.evaluation e) index L
    (J.growthBound e L) (J.growth e L fit)
  bounds := fun e => (J.bounds e).reindex index
  commonThreshold := J.commonThreshold
  common_threshold_expressions := J.common_threshold_expressions
  common_comparisons_diverge := fun j => J.common_comparisons_diverge (index j)
  bounds_ready := fun e j => J.bounds_ready e (index j)
  crossJoinWeight := J.crossJoinWeight
  crossJoinWeight_nonnegative := J.crossJoinWeight_nonnegative
  cross_loss := by
    intro e e' ε positive
    obtain ⟨K, H, names, eventual⟩ := J.cross_loss e e' ε positive
    refine ⟨K, H, names, fun K' H' hK hH => ?_⟩
    obtain ⟨nonnegative, cross⟩ := eventual K' H' hK hH
    exact ⟨nonnegative, fun h₁ h₂ src =>
      numericalCrossLoss_selectRows (J.bounds e) (J.bounds e').toUniformPacketBounds index src
        H' ε K' (J.crossJoinWeight e e') (cross h₁ h₂ (src.unindex index))⟩
  cross_join_room := fun e e' src j =>
    J.cross_join_room e e' (src.unindex index) j
  common_join_room := by
    obtain ⟨w, nonnegative, upper, room⟩ := J.common_join_room
    exact ⟨w, nonnegative, upper, fun e src j => room e (src.unindex index) j⟩
  common_safe_columns := fun j => J.common_safe_columns (index j)

private theorem selectRows_heq {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
    (O : FlagPacketResponse A seed) (index : κ → ι)
    {E : ∀ i, PacketEvaluation C (T.test i)} {B : DifferentiatedPacketBounds T E}
    (family : O.family = T) (evaluation : HEq O.evaluation E) (bounds : HEq O.bounds B) :
    (FlagPacketResponse.selectRows O index).family = T.reindex index ∧
      HEq (FlagPacketResponse.selectRows O index).evaluation (fun j => E (index j)) ∧
      HEq (FlagPacketResponse.selectRows O index).bounds (B.reindex index) := by
  cases family
  cases eq_of_heq evaluation
  cases eq_of_heq bounds
  exact ⟨rfl, HEq.rfl, HEq.rfl⟩

/-- Retaining one row of each repeated test gives a joint reply on
the original indexed family, with the original numerical far cut.
Source: 03-separation.tex:91–112,149–204; 04-calculus.tex:46–77,407–429. -/
theorem JointResponse.selectRows
    {seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i)} {far : RateThreshold m}
    {G : Fin s → PacketRequest m n k b → ℝ} (reply : JointResponse A Y seed far R G)
    (index : κ → ι) :
    JointResponse (A.reindex index) Y (fun e j => seed e (index j)) far R G := by
  obtain ⟨T, start, J, O, member, cut, pairs, growth⟩ := reply
  refine ⟨T.reindex index, fun e j => start e (index j), FrameEstimates.selectRows J index,
    fun e => FlagPacketResponse.selectRows (O e) index, ?_, fun j => cut (index j), ?_, ?_⟩
  · intro e
    obtain ⟨family, evaluation, bounds, targets, losses⟩ := member e
    obtain ⟨family', evaluation', bounds'⟩ := selectRows_heq (O e) index family evaluation bounds
    refine ⟨family', evaluation', bounds', fun j => targets (index j), ?_⟩
    intro ε positive
    obtain ⟨c, H, nonnegative, numerical, losses⟩ := losses ε positive
    exact ⟨c, H, nonnegative, numerical, losses.reindex index⟩
  · intro ε positive
    obtain ⟨c, H, nonnegative, numerical, cross⟩ := pairs ε positive
    exact ⟨c, H, nonnegative, numerical, fun e e' src =>
      numericalCrossLoss_selectRows (J.bounds e) (J.bounds e').toUniformPacketBounds index src
        _ ε c (J.crossJoinWeight e e') (cross e e' (src.unindex index))⟩
  · intro e L fit
    exact framePolyLabelGrowth_reindex T (J.evaluation e) index L (G e L) (growth e L fit)

#print axioms FrameEstimates.selectRows
#print axioms JointResponse.selectRows

end Hilbert16.CleanRoom.JointGrowth
