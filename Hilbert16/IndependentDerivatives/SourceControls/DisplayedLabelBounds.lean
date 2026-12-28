import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedRawInput
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.ExponentialMonomial.MonomialAnchorTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedMergeRefinesRight
import Hilbert16.ExponentialMonomial.SourceControls.BaseRawInputOrigins
import Hilbert16.IndependentDerivatives.SourceControls.DisplayedTailSources
import Hilbert16.IndependentDerivatives.SourceControls.Pending.DisplayedTailSourceFactors
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Displayed label bounds with their original packet sources

Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols
  Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Assemble the analytic label bounds and the entire displayed source list
from one raw input. Each source keeps its original whole mechanism and cost,
including the original cutoff rule and the reserved join product.
Source: 03-separation.tex:174–204; 04-calculus.tex:288–354,407–452. -/
def displayedTailLabelBoundsOfBase (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scaleCoeff sign j l))
    {R W : PacketRequest m n k b}
    (hsrc : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines W)
    {ι : Type} (A : ControlledPacketTests F b W ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (H : DisplayedBaseRawInputWithOrigins C gamma scaleCoeff scaleRep hsrc ι A E B) :
    TailLabelBoundsOn (displayedMergeRequest F C gamma scaleCoeff scaleRep R W)
      (displayedCore F C gamma scaleCoeff scaleRep).toPacketAtlas A E B
      (fun i => displayedTailEvaluationOfBase C gamma scaleCoeff scaleRep hsrc (E i)) := by
  let cut : RateThreshold m := ⟨B.threshold.comparisons ++ H.rawThreshold.comparisons⟩
  let K := max B.constant H.C_raw
  have hB : ∀ {i : ι} {u : ℝ}, cut.Ready (A.test i).path u →
      B.threshold.Ready (A.test i).path u := fun hr e he =>
    hr e (List.mem_append_left _ he)
  have hH : ∀ {i : ι} {u : ℝ}, cut.Ready (A.test i).path u →
      H.rawThreshold.Ready (A.test i).path u := fun hr e he =>
    hr e (List.mem_append_right _ he)
  have hK : H.C_raw ≤ K := le_max_right _ _
  let hWQ := displayedMergeRequest_refines_right F C gamma scaleCoeff scaleRep R W hsrc
  have keep (i : ι) (s : Bool) (j : Fin m) (r : PacketRegion) :
      (A.test i).ownerRegion s j r ⊆ ((A.test i).weaken hWQ).ownerRegion s j r := by
    cases r <;> simp only [PacketTest.ownerRegion,
      (A.test i).weaken_room_of_backstep hWQ rfl] <;> exact Set.Subset.rfl
  have orig (i : ι) := (A.test i).ownerRegion_onTail_subset
    (displayedTailEvaluationOfBase C gamma scaleCoeff scaleRep hsrc (E i)).room
  have hf := (
    displayedTailSourcesOfBase_source_factors C gamma scaleCoeff scaleRep hsrc A E B H).2.2.2
  refine {
    constant := K
    constant_positive := B.constant_positive.trans_le (le_max_left _ _)
    threshold := cut
    threshold_expressions := fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact B.threshold_expressions e he
      · exact H.rawThreshold_expressions e he
    threshold_base := fun e he => List.mem_append_left _ he
    cap_control := A.cap_control
    coverage := fun i sign α z ht used =>
      (displayedEvaluationOfBase_coverAt F C gamma scaleCoeff scaleRep hsrc (E i)
        (B.coverage i z ⟨ht.1, hB (i := i) ht.2⟩)).1 sign α
          (PacketTest.mainDemandAt_mono (keep i) used)
    growth := fun i sign j alpha word hw z hz => by
      have demand := PacketTest.mainDemandAt_mono (orig i) hz.2
      exact (H.raw_growth i sign j alpha word hw z (orig i sign j .band hz.1.1) demand
        ⟨hz.1.2.1, hB (i := i) hz.1.2.2⟩ (hH (i := i) hz.1.2.2)).trans
        (add_le_add (mul_le_mul_of_nonneg_right hK
          ((A.test i).geometry.scale_re_positive le_rfl (orig i sign j .band hz.1.1).1).le)
          (mul_le_mul_of_nonneg_right hK ((A.test i).path.enteringExceptional_nonnegative j)))
    side_growth := fun i sign j alpha word hw z hz used => by
      exact (H.raw_side_growth i sign j alpha word hw z (orig i sign j .fringe hz.1) used
        ⟨hz.2.1, hB (i := i) hz.2.2⟩ (hH (i := i) hz.2.2)).trans
        (mul_le_mul_of_nonneg_right hK
          ((A.test i).geometry.scale_re_positive le_rfl (orig i sign j .fringe hz.1).1).le)
    safe_columns := by
      intro i u col sign j alpha word hw z hz point
      have demand := PacketTest.mainDemandAt_mono (orig i) hz.2
      have time : (A.test i).InWindow B.threshold z.re := ⟨hz.1.2.1, hB (i := i) hz.1.2.2⟩
      have hr := hH (i := i) hz.1.2.2
      have sc := mul_le_mul_of_nonneg_right hK
        ((A.test i).geometry.scale_re_positive le_rfl (orig i sign j .band hz.1.1).1).le
      rcases point with hu | ⟨hj, exc, collar, win⟩
      · exact ((H.raw_column_growth i u col).1 sign j alpha word hw z
          (orig i sign j .band hz.1.1) hu demand time hr).trans sc
      · exact ((H.raw_column_growth i u col).2 sign j hj alpha exc word hw z collar
          (orig i sign j .band hz.1.1).1 demand time hr win).trans sc
    sourceCount := H.rawSourceCount
    sourcePrecision := min B.sourcePrecision H.rawSourcePrecision
    sourcePrecision_positive := lt_min B.sourcePrecision_positive H.rawSourcePrecision_positive
    sources := displayedTailSourcesOfBase C gamma scaleCoeff scaleRep hsrc A E B H
    source_count := fun i sign j alpha ha word hw direction =>
      (hf i sign j alpha ha word hw direction).1
    source_precision := ?_
    source_prefactor := ?_
    source_cost := ?_
    lossFactor := H.lossFactor
    lossFactor_nonnegative := H.raw_loss.factor_nonneg
    lossOffset := H.lossShift
    lossOffset_nonnegative := H.raw_loss.shift_nonneg
    losses := fun eta c heta hc i sign j z cost hz hnum hscale sign' alpha ha word hw hd =>
      H.raw_loss.raw_loss eta c heta hc i sign j z cost hz ⟨hnum, hscale⟩
        sign' alpha ha word hw (by
          unfold TailEvalOn.lossDomain at hd
          unfold PacketEvaluation.lossDomain
          split <;> rename_i hα <;> simp only [hα, ↓reduceDIte] at hd
          · exact ⟨keep i sign' _ .band hd.1, hd.2⟩
          · exact hd)
    join_losses := fun eta c heta hc i j z hjoin sign l alpha hjl ha word hw hz hd => by
      have h := (H.raw_join_loss.join_loss eta c heta hc i j z hjoin).1
        sign l alpha hjl (PacketTest.mainDemandAt_mono (keep i) ha) word hw
          ((A.test i).mem_weaken_domain_of_backstep hWQ rfl hz) hd
      calc
        _ ≤ (H.lossFactor * eta) * (A.test i).path.joinCost j z.re +
            (H.lossFactor * c + H.lossShift) := h
        _ = _ := by ring }
  · intro i sign j alpha ha word hw direction q
    obtain ⟨s, _, _, _, _, _, _, _, _, _, hfloor, _⟩ :=
      (hf i sign j alpha ha word hw direction).2 q
    exact (min_le_right _ _).trans hfloor
  · intro i sign j alpha ha word hw direction q
    obtain ⟨s, _, _, _, _, _, _, _, _, _, _, _, hpf, _⟩ :=
      (hf i sign j alpha ha word hw direction).2 q
    exact hpf.trans hK
  · intro i sign j alpha ha word hw direction q
    obtain ⟨s, _, _, _, _, _, _, _, _, _, _, hfloor, _⟩ :=
      (hf i sign j alpha ha word hw direction).2 q
    exact (min_le_left _ _).trans hfloor

#print axioms displayedTailLabelBoundsOfBase

end Hilbert16.IndependentDerivatives
