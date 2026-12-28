import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.LogNormAlgebra
/-!
# Scale losses at the original source indices

Both cutoff and join mechanisms retain their actual costs. The positive
source cost lower bound converts the join estimate to that same source cost.
Source: 03-separation.tex:174–205,379–411,1065–1116; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem packetSource_scale_log_loss {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) {epsilon Kloss : ℝ} {Hloss : RateThreshold m}
    (losses : NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData
      epsilon Kloss Hloss) (hepsilon : 0 ≤ epsilon) (hKloss : 0 ≤ Kloss)
    (s : PacketSourceIndex B.toUniformPacketBounds) {a : Fin m} (hle : s.band ≤ a)
    {z : ℂ} (hzs : z ∈ (A.test s.member).sourceRegion B.threshold s.sign s.band s.atom)
    (hready : B.threshold.Ready (A.test s.member).path z.re)
    (hreadyLoss : Hloss.Ready (A.test s.member).path z.re)
    (hne : s.term.value z ≠ 0) :
    |(((A.test s.member).geometry.determination s.sign s.band).scale a z).re| ≤
        max epsilon (epsilon / B.sourcePrecision) *
          s.term.cost z + Kloss ∧
      logPlusNorm (((A.test s.member).geometry.determination s.sign s.band).scale a z) ≤
        max epsilon (epsilon / B.sourcePrecision) *
          s.term.cost z + Kloss := by
  have hz : z ∈ ((A.test s.member).geometry.room s.sign s.band).domain :=
    BandRoom.belowSide_subset_domain _ hzs.1.1
  let ρ : ℝ := max epsilon (epsilon / B.sourcePrecision)
  have hcost : 0 < s.term.cost z := s.term.cost_positive z hz hready hne
  have hactive : z ∈ s.active := ⟨hzs, hne⟩
  cases hmechanism : s.term.mechanism with
  | cutoff rule node hnode hdep hchild cosine hlater =>
      have hnone : s.term.mechanism.joinIndex = none := by
        rw [hmechanism]
        rfl
      have hscale := losses.cutoff_scale_loss s hnone s.sign s.band a hle
        z hactive hreadyLoss hz
      have hupper : |(((A.test s.member).geometry.determination s.sign s.band).scale a z).re| +
          logPlusNorm (((A.test s.member).geometry.determination s.sign s.band).scale a z) ≤
            ρ * s.term.cost z + Kloss := by
        calc
          _ ≤ epsilon * s.term.cost z + Kloss := hscale
          _ ≤ ρ * s.term.cost z + Kloss := by
            dsimp [ρ]
            exact add_le_add_left
              (mul_le_mul_of_nonneg_right (le_max_left _ _) hcost.le) Kloss
      constructor
      · exact (le_add_of_nonneg_right (logPlusNorm_nonneg _)).trans hupper
      · exact (le_add_of_nonneg_left (abs_nonneg _)).trans hupper
  | join node hnode =>
      have hjoin : s.term.mechanism.joinIndex = some node := by
        rw [hmechanism]
        rfl
      have hFactors := losses.join_factor_loss s node hjoin z hactive hreadyLoss
      have hscale := hFactors.2.2.2 s.sign s.band a hnode hle hz
      have hcostLower : B.sourcePrecision ≤ s.term.costLower :=
        B.source_cost_lower s.member s.sign s.band s.atom s.requested s.word
          s.word_requested s.direction s.index
      have hnodeStart : ((A.test s.member).geometry.room s.sign node).start < z.re := by
        calc
          ((A.test s.member).geometry.room s.sign node).start =
              (A.test s.member).geometry.commonStart :=
            (A.test s.member).geometry.common_start s.sign node
          _ = ((A.test s.member).geometry.room s.sign s.band).start :=
            ((A.test s.member).geometry.common_start s.sign s.band).symm
          _ < z.re := hz.1
      have hrate : 0 < (A.test s.member).path.rate node z.re :=
        (A.test s.member).geometry.rates_positive s.sign node z.re hnodeStart
      have hjoinCost : 0 ≤ (A.test s.member).path.joinCost node z.re := by
        dsimp [FreePath.joinCost, FreePath.scale]
        exact div_nonneg (Real.exp_pos _).le hrate.le
      have hcostComp := s.term.cost_comparison z hz hready hne
      rw [hmechanism] at hcostComp
      have hcostComp' : s.term.costLower * (A.test s.member).path.joinCost node z.re ≤
          s.term.cost z := hcostComp
      have hpcost : B.sourcePrecision * (A.test s.member).path.joinCost node z.re ≤
          s.term.cost z :=
        (mul_le_mul_of_nonneg_right hcostLower hjoinCost).trans hcostComp'
      have hjoinCost_le : (A.test s.member).path.joinCost node z.re ≤
          s.term.cost z / B.sourcePrecision :=
        (le_div_iff₀ B.sourcePrecision_positive).2 (by simpa [mul_comm] using hpcost)
      have hlossCost : epsilon *
          (A.test s.member).path.joinCost node z.re ≤
          (epsilon / B.sourcePrecision) * s.term.cost z := by
        calc
          _ ≤ epsilon * (s.term.cost z / B.sourcePrecision) :=
            mul_le_mul_of_nonneg_left hjoinCost_le hepsilon
          _ = _ := by field_simp [ne_of_gt B.sourcePrecision_positive]
      have hlossCost' : (epsilon / B.sourcePrecision) * s.term.cost z ≤
          ρ * s.term.cost z := by
        dsimp [ρ]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hcost.le
      have hupper : |(((A.test s.member).geometry.determination s.sign s.band).scale a z).re| +
          logPlusNorm (((A.test s.member).geometry.determination s.sign s.band).scale a z) ≤
            ρ * s.term.cost z + Kloss := by
        calc
          _ ≤ epsilon * (A.test s.member).path.joinCost node z.re +
                Kloss := hscale
          _ ≤ ρ * s.term.cost z + Kloss := by
            exact add_le_add_left (hlossCost.trans hlossCost') Kloss
      constructor
      · exact (le_add_of_nonneg_right (logPlusNorm_nonneg _)).trans hupper
      · exact (le_add_of_nonneg_left (abs_nonneg _)).trans hupper

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
