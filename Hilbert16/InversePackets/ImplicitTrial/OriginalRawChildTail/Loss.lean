import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.RequestBoundsRestriction
import Hilbert16.InversePackets.ImplicitTrial.OriginalRawChildTail.Bounds
/-! # Source losses on a smaller finite request -/

noncomputable section

namespace Hilbert16.InversePackets

open Hilbert16.Blueprint
open Hilbert16.Blueprint.RequestBoundsRestriction

set_option linter.defProp false

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R O : PacketRequest m n k b}

/-- Weakening the requested demands shrinks every loss domain. -/
private theorem lossDomain_weaken_subset {T : PacketTest F n b O} (E : PacketEvaluation C T)
    (h : R.Refines O) (sign : Bool) (α : PacketLabel m) :
    (E.weaken h).lossDomain sign α ⊆ E.lossDomain sign α := by
  unfold PacketEvaluation.lossDomain
  split_ifs with hα
  · exact fun _ hz => ⟨⟨T.weaken_domain_subset h hz.1.1, hz.1.2⟩, hz.2⟩
  · exact fun _ hz => hz

def UniformBackgroundLabelTransition.weaken {ι : Type}
    {A : ControlledPacketTests F b O ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {l : Fin m} {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ}
    {H : RateThreshold m} {K : ℝ}
    (U : UniformBackgroundLabelTransition A E l sign j α M H K)
    (h : R.Refines O) (htaylor : R.taylorOrder = O.taylorOrder)
    (hderiv : R.derivatives ⊆ O.derivatives) :
    UniformBackgroundLabelTransition (A.weaken h htaylor) (fun i => (E i).weaken h)
      l sign j α M H K where
  truncation := U.truncation
  truncation_terms := U.truncation_terms
  evaluation := fun i => (U.evaluation i).weaken h
    (fun _ hz => ⟨(A.test i).weaken_fringe_subset h hz.1,
      (sub_le_sub_left (refines_backstep h) _).trans hz.2.1, hz.2.2⟩)
    (fun _ hz => (A.test i).cut_lt_of_mem_weaken_domain h hz.1.1)
  estimate := fun i word hw z hz =>
    U.estimate i word (hderiv hw) z
      ⟨(A.test i).weaken_fringe_subset h hz.1,
        (sub_le_sub_left (refines_backstep h) _).trans hz.2.1, hz.2.2⟩

/-- Differentiated bounds on `O` restrict to a request `R` that keeps the Taylor
order, widens the safe interval and shrinks the collar window. -/
def DifferentiatedPacketBounds.weakenWider {ι : Type} {A : ControlledPacketTests F b O ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : DifferentiatedPacketBounds A E)
    (h : R.Refines O) (htaylor : R.taylorOrder = O.taylorOrder)
    (hsafe : O.safeIntervalLength ≤ R.safeIntervalLength)
    (hcollar : R.collarWindowConstant ≤ O.collarWindowConstant) :
    DifferentiatedPacketBounds (A.weaken h htaylor) (fun i => (E i).weaken h) := by
  have hderivatives : R.derivatives ⊆ O.derivatives := h.2.2.1
  have htransitions : ∀ t ∈ R.transitions, t ∈ O.transitions := h.2.2.2.2.2.2.1
  have hnormalizations : R.normalizations ⊆ O.normalizations := h.2.2.2.2.2.2.2.1
  let U := UniformPacketBounds.weakenWider B.toUniformPacketBounds h htaylor hsafe hcollar
  let toBase (s : PacketSourceIndex U) : PacketSourceIndex B.toUniformPacketBounds := {
    member := s.member
    sign := s.sign
    band := s.band
    atom := s.atom
    requested := RequestedSourceObject.mono h s.requested
    word := s.word
    word_requested := hderivatives s.word_requested
    direction := s.direction
    index := s.index
  }
  -- A paid point of a weakened source is a paid point of the original source.
  have hact (s : PacketSourceIndex U) : s.active ⊆ (toBase s).active := by
    intro z hz
    have hcut := (A.test s.member).cut_lt_of_mem_weaken_domain h
      (PacketSourceIndex.mem_room_of_mem_active hz)
    have hv : s.term.value z = (toBase s).term.value z := if_pos hcut
    exact ⟨sourceRegion_refines h ((A.test s.member).ownerRegion_weaken_subset h)
      le_rfl (fun _ hu => hu) hz.1, hv ▸ hz.2⟩
  let Dsrc : FixedSourceLossData (A.weaken h htaylor) (fun i => (E i).weaken h) U := {
    normalization := fun i sign r hr =>
      (B.fixedSourceLossData.normalization i sign r (hnormalizations hr)).weaken h
        (fun _ hz => (A.test i).weaken_domain_subset h hz)
        (fun _ hz => (A.test i).cut_lt_of_mem_weaken_domain h hz)
    joinWeight := B.fixedSourceLossData.joinWeight
    joinWeight_nonnegative := B.fixedSourceLossData.joinWeight_nonnegative
    joinReserve := B.fixedSourceLossData.joinReserve
    joinReserve_positive := B.fixedSourceLossData.joinReserve_positive
    joinReserve_lt_one := B.fixedSourceLossData.joinReserve_lt_one
    join_precision_room := fun s j hjoin =>
      B.fixedSourceLossData.join_precision_room (toBase s) j hjoin
  }
  exact {
    toUniformPacketBounds := U
    fixedSourceLossData := Dsrc
    sourceLossEvent := by
      intro epsilon hε
      rcases B.sourceLossEvent epsilon hε with ⟨K₀, H₀, hallowed, hlater⟩
      refine ⟨K₀, H₀, hallowed, ?_⟩
      intro K H hK₀ hH₀
      rcases hlater K H hK₀ hH₀ with ⟨hKnn, hrest⟩
      refine ⟨hKnn, ?_⟩
      intro hcmp
      have hNum := hrest hcmp
      exact {
        cost_large := fun s z hz hready =>
          hNum.cost_large (toBase s) z (hact s hz) hready
        cutoff_raw_loss := fun s hjoin sign α word hword z hz hready hdem hdom =>
          hNum.cutoff_raw_loss (toBase s) hjoin sign α word (hderivatives hword) z (hact s hz)
            hready (mainLossDemandAt_refines h ((A.test s.member).ownerRegion_weaken_subset h) hdem)
            (lossDomain_weaken_subset (E s.member) h sign α hdom)
        cutoff_background_raw_loss :=
          fun s hjoin sign j α l hlabel word hword z hz hready hdem hdom =>
          hNum.cutoff_background_raw_loss (toBase s) hjoin sign j α l
            (RequestedBackgroundLabel.mono h hlabel) word (hderivatives hword) z (hact s hz) hready
            (backgroundDemandAt_refines h ((A.test s.member).ownerRegion_weaken_subset h) hdem) hdom
        cutoff_background_loss := fun s hjoin l word hword z hz hready =>
          hNum.cutoff_background_loss (toBase s) hjoin l word (hderivatives hword) z (hact s hz)
            hready
        cutoff_rule_loss := fun s c r hr hd hl cos hc hmech word hword z hz hready =>
          hNum.cutoff_rule_loss (toBase s) c r hr hd hl cos hc hmech word
            (hderivatives hword) z (hact s hz) hready
        cutoff_normalization_loss := fun s hjoin r hr hband word hword z hz hready =>
          hNum.cutoff_normalization_loss (toBase s) hjoin r (hnormalizations hr) hband word
            (hderivatives hword) z (hact s hz) hready
        cutoff_scale_loss := fun s hjoin sign j l hjl z hz hready hroom =>
          hNum.cutoff_scale_loss (toBase s) hjoin sign j l hjl z (hact s hz) hready
            ((A.test s.member).weaken_domain_subset h hroom)
        join_normalization_loss := fun s j hjoin r hr hband word hword z hz hready hcol =>
          hNum.join_normalization_loss (toBase s) j hjoin r (hnormalizations hr) hband word
            (hderivatives hword) z (hact s hz) hready
            ((A.test s.member).weaken_collar_subset h hcol)
        later_join_normalization_loss := fun s j hjoin r hr hlt word hword z hz hready hdom =>
          hNum.later_join_normalization_loss (toBase s) j hjoin r (hnormalizations hr) hlt word
            (hderivatives hword) z (hact s hz) hready
            ((A.test s.member).weaken_domain_subset h hdom)
        join_factor_loss := fun s j hjoin z hz hready => by
          have hfac := hNum.join_factor_loss (toBase s) j hjoin z (hact s hz) hready
          exact ⟨fun sign l α hjl hα word hw hzroom hdom =>
              hfac.1 sign l α hjl (mainDemandAt_refines h ((A.test s.member).ownerRegion_weaken_subset h) hα) word
                (hderivatives hw) ((A.test s.member).weaken_domain_subset h hzroom) hdom,
            fun sign l α l' hjl hl word hw hzroom hdem hdom =>
              hfac.2.1 sign l α l' hjl (RequestedBackgroundLabel.mono h hl) word
                (hderivatives hw) ((A.test s.member).weaken_domain_subset h hzroom) (backgroundDemandAt_refines h ((A.test s.member).ownerRegion_weaken_subset h) hdem)
                hdom,
            fun sign l l' hjl word hw hzroom =>
              hfac.2.2.1 sign l l' hjl word (hderivatives hw)
                ((A.test s.member).weaken_domain_subset h hzroom),
            fun sign l l' hjl hll hzroom =>
              hfac.2.2.2 sign l l' hjl hll ((A.test s.member).weaken_domain_subset h hzroom)⟩
      }
    background_transition := fun l sign j t ht hm =>
      UniformBackgroundTransition.weaken
        (B.background_transition l sign j t (htransitions t ht) hm) h htaylor
    background_label_transition := fun l sign j α t ht hα hreq =>
      UniformBackgroundLabelTransition.weaken
        (B.background_label_transition l sign j α t (htransitions t ht) hα
          (requestedBackgroundTransition_refines h hreq)) h htaylor hderivatives
    differentiated_background_join := fun i sign j hj l word hword z hz hready =>
      B.differentiated_background_join i sign j hj l word (hderivatives hword) z
        ((A.test i).weaken_collar_subset h hz) hready
  }

def DifferentiatedPacketBounds.weaken {ι : Type} {A : ControlledPacketTests F b O ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (B : DifferentiatedPacketBounds A E)
    (h : R.Refines O) (htaylor : R.taylorOrder = O.taylorOrder)
    (hsafe : R.safeIntervalLength = O.safeIntervalLength)
    (hcollar : R.collarWindowConstant = O.collarWindowConstant) :
    DifferentiatedPacketBounds (A.weaken h htaylor) (fun i => (E i).weaken h) :=
  DifferentiatedPacketBounds.weakenWider B h htaylor hsafe.ge hcollar.le

end Hilbert16.InversePackets
