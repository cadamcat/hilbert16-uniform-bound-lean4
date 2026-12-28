import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.LogNormAlgebra
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.PieceSourceExpansion
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.PieceValues
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SourceLossConstants
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SourceMultiplierBounds
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Thresholds
/-!
# One numerical loss choice for all coupled source multipliers

The original fixed-source loss event supplies one level, constant and gated
threshold before the family members, bands and active source points vary.
At this choice both exact multipliers use at most half the original precision.
Source: 03-separation.tex:174–205,379–411,1065–1116; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

theorem sourceLossSlope_positive (ell : Space m) : 0 < sourceLossSlope ell := by
  dsimp [sourceLossSlope, ellAbsSum]
  positivity

theorem sourceLossOffset_nonneg (ell : Space m) {K : ℝ} (hK : 0 ≤ K) :
    0 ≤ sourceLossOffset F ell K := by
  have hA : 0 ≤ ellAbsSum ell := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hE : 0 ≤ ellLogSum ell := Finset.sum_nonneg fun l _ => logPlusNorm_nonneg _
  have hF : 0 ≤ flagCoefficientLogBound F := flagCoefficientLogBound_nonneg F
  have hQ : 0 ≤ (m + 1 : ℝ) ^ (m + 6) := by positivity
  have hsum : 0 ≤ K + flagCoefficientLogBound F + 1 := by positivity
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) hK) hE) (mul_nonneg hQ hsum)

theorem exists_source_multiplier_losses (B : DifferentiatedPacketBounds A E)
    (ell : Space m) :
    ∃ (epsilon Kloss : ℝ) (H₀ : RateThreshold m),
      0 < epsilon ∧ 0 ≤ Kloss ∧ familyGate A H₀ ∧ ThresholdAbove A H₀ B.threshold ∧
      NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData
        epsilon Kloss H₀ ∧
      sourceLossSlope ell * max epsilon (epsilon / B.sourcePrecision) ≤
        B.sourcePrecision / 2 := by
  let C₁ := sourceLossSlope ell
  have hC₁ : 0 < C₁ := sourceLossSlope_positive ell
  let epsilon := min (B.sourcePrecision / (2 * C₁))
    (B.sourcePrecision ^ 2 / (2 * C₁))
  have hepsilon : 0 < epsilon := lt_min
    (div_pos B.sourcePrecision_positive (mul_pos (by norm_num) hC₁))
    (div_pos (pow_pos B.sourcePrecision_positive _) (mul_pos (by norm_num) hC₁))
  obtain ⟨Kloss, Hloss, hallowed, htail⟩ := B.sourceLossEvent epsilon hepsilon
  let H₀ : RateThreshold m := ⟨Hloss.comparisons ++ B.threshold.comparisons⟩
  have hgate : familyGate A H₀ := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hallowed e he
    · exact B.threshold_expressions e he
  have hevent := htail Kloss H₀ le_rfl
    (fun e he => List.mem_append_left B.threshold.comparisons he)
  refine ⟨epsilon, Kloss, H₀, hepsilon, hevent.1, hgate, ?_, ?_, ?_⟩
  · intro i u hr e he
    exact hr e (List.mem_append_right Hloss.comparisons he)
  · exact hevent.2 (fun e he => List.mem_append_right Hloss.comparisons he)
  · have hrho : max epsilon (epsilon / B.sourcePrecision) ≤
        B.sourcePrecision / (2 * C₁) := by
      refine max_le (min_le_left _ _) ?_
      rw [div_le_div_iff₀ B.sourcePrecision_positive (mul_pos (by norm_num) hC₁)]
      calc
        epsilon * (2 * C₁) ≤
            (B.sourcePrecision ^ 2 / (2 * C₁)) * (2 * C₁) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = B.sourcePrecision * B.sourcePrecision := by field_simp [ne_of_gt hC₁]
    calc
      _ ≤ sourceLossSlope ell * (B.sourcePrecision / (2 * C₁)) :=
        mul_le_mul_of_nonneg_left hrho hC₁.le
      _ = B.sourcePrecision / 2 := by
        change C₁ * (B.sourcePrecision / (2 * C₁)) = _
        field_simp [ne_of_gt hC₁]

theorem exists_uniform_source_multiplier_bounds (B : DifferentiatedPacketBounds A E)
    (p : Fin m) (ell : Space m) (hzeroth : [] ∈ R.derivatives) :
    ∃ H₀ : RateThreshold m, familyGate A H₀ ∧ ThresholdAbove A H₀ B.threshold ∧
      ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      (∀ (H : RateThreshold m), ThresholdAbove A H H₀ →
        ∀ (s : PacketSourceIndex B.toUniformPacketBounds), s.band ≤ p →
          ∀ z ∈ s.active, H.Ready (A.test s.member).path z.re →
            logPlusNorm (coupledFactor (A.test s.member) s.sign s.band p ell z) ≤
              (B.sourcePrecision / 2) * s.term.cost z + C₂) ∧
      (∀ (H : RateThreshold m), ThresholdAbove A H H₀ →
        ∀ (s : PacketSourceIndex B.toUniformPacketBounds), s.band ≤ p →
          ∀ (α : Space s.band.val), (s.sign, ⟨s.band.castSucc, α⟩) ∈ R.labels →
            ∀ (l r : Fin m), s.band ≤ l → l < p →
              ∀ z ∈ s.active, H.Ready (A.test s.member).path z.re →
                logPlusNorm (coupledBackgroundMultiplier (A.test s.member) s.sign
                  s.band p ell l r
                  (fun w => ((E s.member).raw s.sign ⟨s.band.castSucc, α⟩).jet [] w) z) ≤
                  (B.sourcePrecision / 2) * s.term.cost z + C₂) := by
  obtain ⟨epsilon, Kloss, H₀, hepsilon, hKloss, hgate, hAbove, losses, hSlope⟩ :=
    exists_source_multiplier_losses B ell
  refine ⟨H₀, hgate, hAbove, sourceLossOffset F ell Kloss,
    sourceLossOffset_nonneg ell hKloss, ?_, ?_⟩
  · intro H hH s hband z hz hready
    have hcost := (s.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2).le
    have hgrowth := coupledFactor_logBound B losses hepsilon.le hKloss s p ell hband
      hz.1 (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz)
      (hH s.member z.re hready) hz.2
    calc
      _ ≤ ellAbsSum ell *
          (max epsilon (epsilon / B.sourcePrecision) * s.term.cost z + Kloss) := hgrowth
      _ ≤ sourceLossSlope ell *
          (max epsilon (epsilon / B.sourcePrecision) * s.term.cost z) +
            sourceLossOffset F ell Kloss :=
        coupled_factor_growth_compare ell
          (mul_nonneg (le_max_of_le_left hepsilon.le) hcost) hKloss
      _ ≤ (B.sourcePrecision / 2) * s.term.cost z + sourceLossOffset F ell Kloss := by
        rw [← mul_assoc]
        exact add_le_add_left (mul_le_mul_of_nonneg_right hSlope hcost) _
  · intro H hH s hband α hlabel l r hle hlt z hz hready
    have hcost := (s.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2).le
    have hgrowth := coupledBackgroundMultiplier_logBound B losses hepsilon.le hKloss
      (hzeroth := hzeroth) s p ell hband hlabel l r hle hlt hz.1
      (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz)
      (hH s.member z.re hready) hz.2
    calc
      _ ≤ sourceLossSlope ell *
          (max epsilon (epsilon / B.sourcePrecision) * s.term.cost z) +
            sourceLossOffset F ell Kloss := hgrowth
      _ ≤ (B.sourcePrecision / 2) * s.term.cost z + sourceLossOffset F ell Kloss := by
        rw [← mul_assoc]
        exact add_le_add_left (mul_le_mul_of_nonneg_right hSlope hcost) _

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
