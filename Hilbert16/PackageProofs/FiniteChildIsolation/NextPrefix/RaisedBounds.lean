import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.RaisedUniformBounds
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.ThresholdTransport
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Thresholds
/-!
# Numerical source losses at a raised threshold

The original source-index map transfers every loss estimate, preserving
normalizations, weights, precision reserves and the original event witnesses.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The bounds of a family at a gated threshold above their own and a given gated threshold.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:101–127. -/
def raisedBounds {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) {H : RateThreshold m} (hH : familyGate A H) :
    DifferentiatedPacketBounds A E := by
  let U' := raisedUniformBounds B hH
  have hAbove_B : ThresholdAbove A U'.threshold B.threshold :=
    (fun i u hr e he => hr e (List.mem_append_left _ he))
  let D' : FixedSourceLossData A E U' := {
    normalization := B.normalization
    joinWeight := B.joinWeight
    joinWeight_nonnegative := B.joinWeight_nonnegative
    joinReserve := B.joinReserve
    joinReserve_positive := B.joinReserve_positive
    joinReserve_lt_one := B.joinReserve_lt_one
    join_precision_room := fun s j hj =>
      B.join_precision_room (raisedSourceIndexToLower B hH s) j hj
  }
  let B' : DifferentiatedPacketBounds A E := {
    U' with
    fixedSourceLossData := D'
    sourceLossEvent := by
      intro epsilon hepsilon
      obtain ⟨K₀, H₀, hallowed, htail⟩ := B.sourceLossEvent epsilon hepsilon
      refine ⟨K₀, H₀, hallowed, ?_⟩
      intro K H₁ hK hH₁
      obtain ⟨hKnn, hbounds⟩ := htail K H₁ hK hH₁
      refine ⟨hKnn, ?_⟩
      intro hcmp
      have hcmp₀ : ∀ e ∈ B.threshold.comparisons, e ∈ H₁.comparisons := by
        intro e he
        exact hcmp e (List.mem_append_left H.comparisons he)
      let losses := hbounds hcmp₀
      exact {
        cost_large := fun s z hz hr =>
          losses.cost_large (raisedSourceIndexToLower B hH s) z
            (raisedSourceIndexToLower_active B hH s hz) hr
        cutoff_raw_loss := fun s hj sign α word hw z hz hr hdem hdom =>
          losses.cutoff_raw_loss (raisedSourceIndexToLower B hH s) hj sign α word hw z
            (raisedSourceIndexToLower_active B hH s hz) hr hdem hdom
        cutoff_background_raw_loss := fun s hj sign j α l hl word hw z hz hr hdem hdom =>
          losses.cutoff_background_raw_loss (raisedSourceIndexToLower B hH s) hj sign j α l hl word hw z
            (raisedSourceIndexToLower_active B hH s hz) hr hdem hdom
        cutoff_background_loss := fun s hj l word hw z hz hr =>
          losses.cutoff_background_loss (raisedSourceIndexToLower B hH s) hj l word hw z
            (raisedSourceIndexToLower_active B hH s hz) hr
        cutoff_rule_loss := fun s c r hr hd hl cos hc hmech word hw z hz hready =>
          losses.cutoff_rule_loss (raisedSourceIndexToLower B hH s) c r hr hd hl cos hc hmech word hw z
            (raisedSourceIndexToLower_active B hH s hz) hready
        cutoff_normalization_loss := fun s hj r hr hband word hw z hz hready =>
          losses.cutoff_normalization_loss (raisedSourceIndexToLower B hH s) hj r hr hband word hw z
            (raisedSourceIndexToLower_active B hH s hz) hready
        cutoff_scale_loss := fun s hj sign j l hjl z hz hr hdom =>
          losses.cutoff_scale_loss (raisedSourceIndexToLower B hH s) hj sign j l hjl z
            (raisedSourceIndexToLower_active B hH s hz) hr hdom
        join_normalization_loss := fun s j hj r hr hband word hw z hz hready hcollar =>
          losses.join_normalization_loss (raisedSourceIndexToLower B hH s) j hj r hr hband word hw z
            (raisedSourceIndexToLower_active B hH s hz) hready hcollar
        later_join_normalization_loss := fun s j hj r hr hjl word hw z hz hready hdom =>
          losses.later_join_normalization_loss (raisedSourceIndexToLower B hH s) j hj r hr hjl word hw z
            (raisedSourceIndexToLower_active B hH s hz) hready hdom
        join_factor_loss := fun s j hj z hz hr =>
          losses.join_factor_loss (raisedSourceIndexToLower B hH s) j hj z
            (raisedSourceIndexToLower_active B hH s hz) hr
      }
    background_transition := fun l sign j t ht hm =>
      uniformBackgroundTransitionRaiseThreshold (B.background_transition l sign j t ht hm) hAbove_B
    background_label_transition := fun l sign j α t ht hα hl =>
      uniformBackgroundLabelTransitionRaiseThreshold (B.background_label_transition l sign j α t ht hα hl) hAbove_B
    differentiated_background_join := fun i sign j hj l word hw z hz hr =>
      B.differentiated_background_join i sign j hj l word hw z hz (hAbove_B i z.re hr)
  }
  exact B'

/-- Raise differentiated bounds without changing their fixed source data or loss events.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:101–127. -/
theorem exists_raised_bounds {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) {H : RateThreshold m} (hH : familyGate A H) :
    ∃ B' : DifferentiatedPacketBounds A E, familyGate A B'.threshold ∧
      ThresholdAbove A B'.threshold B.threshold ∧ ThresholdAbove A B'.threshold H := by
  refine ⟨raisedBounds B hH, (raisedUniformBounds B hH).threshold_expressions, ?_, ?_⟩
  · exact fun i u hr e he => hr e (List.mem_append_left _ he)
  · exact fun i u hr e he => hr e (List.mem_append_right _ he)

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
