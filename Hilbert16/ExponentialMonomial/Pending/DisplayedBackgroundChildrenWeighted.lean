import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedFactorTransitionData
import Hilbert16.ExponentialMonomial.DisplayedItems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.ExponentialMonomial.Pending.DisplayedBackgroundChildFringeGrowth
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
import Hilbert16.PacketCalculus.SourceChildEvaluations
/-! # Weighted jets of actual deep background children -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceAlgebra

private lemma norm_le_exp_of_logPlusNorm_le {x : ℂ} {L : ℝ} (h : logPlusNorm x ≤ L) :
    ‖x‖ ≤ Real.exp L := by
  have hpos : 0 < max (1 : ℝ) ‖x‖ := zero_lt_one.trans_le (le_max_left _ _)
  calc
    ‖x‖ ≤ max 1 ‖x‖ := le_max_right _ _
    _ = Real.exp (Real.log (max 1 ‖x‖)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp L := Real.exp_le_exp.mpr h

private lemma list_sum_map_mul_right_real {α : Type} (L : List α)
    (f : α → ℝ) (c : ℝ) :
    (L.map fun x => f x * c).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih, add_mul]

/-- The differentiated weighted child spends half a unit of its exponent.
Combine the actual coefficient fringe growth at loss1/4 with the existing
transitionWeightJet_family_small_loss at loss1/4. Every ordered Leibniz split
is requested by sublist closure and h_src. Use norm_le_exp_of_logPlusNorm_le,
then factor exp(-(a-1/2)*ReZ) through the triangle inequality. The prefactor
is the existing exact wordSplits sum, including all multiplicities.
Source: 04-calculus.tex:291–308,356–367. -/
theorem displayedDeepBackgroundChildren_weighted_bound {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C γ scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E)
    (K : ℝ) (hG : PacketLabelGrowth A E
      (displayedSourceRequest F C γ scaleCoeff scaleRep R) K)
    (hside : displayedSideNeed F C γ scaleCoeff R K ≤ Q.minimumSideWeight) :
    ∃ (H : RateThreshold m) (Bweight : ℝ), 1 ≤ Bweight ∧
      (∀ e ∈ H.comparisons, ∃ u ∈ A.threshold.comparisons, e.1 = u.1) ∧
      ∀ (t : TransitionRequest m) (ht : t ∈ R.transitions)
        (hnext : t.band.val + 1 < m) (l : Fin m) (a : ℝ),
        a ∈ (displayedBackgroundDeepTransition C γ scaleCoeff scaleRep h_src A E B
          t ht l).truncation.terms →
        ∀ (idx : ι) (word : List (ComplexDerivativeSlot (n + k))),
        word ∈ R.derivatives → ∀ z : ℂ,
        z ∈ ((A.test idx).geometry.room t.sign t.band).fringe →
        (A.test idx).InWindow B.threshold z.re → H.Ready (A.test idx).path z.re →
        ‖((wordSplits word).map fun qp =>
          transitionWeightJet (E idx) t.sign t.band a qp.1 z *
            ((E idx).backgroundRaw l t.sign (PacketLabel.child t.band 0 a)).jet qp.2 z).sum‖ ≤
          polySourceChildWeightFactor F t.band a Bweight |K| word *
            Real.exp (-(a - (1 / 2 : ℝ)) *
              (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re) := by
  obtain ⟨Hfringe, hfringeExpressions, hfringe⟩ :=
    displayedDeepBackgroundChildren_fringe_growth C γ scaleCoeff scaleRep h_src A E B K hG hside
  have hη_pos : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨Bweight, hBweight, hweight⟩ :=
    transitionWeightJet_family_small_loss B (1 / 4) hη_pos
  let Hweight := transitionWeightLossThreshold A (1 / 4)
  let H : RateThreshold m := ⟨Hfringe.comparisons ++ Hweight.comparisons⟩
  have hprepDerivatives : R.derivatives ⊆ Q.derivatives := h_src.2.2.1
  refine ⟨H, Bweight, hBweight, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp (by simpa [H] using he) with he | he
    · exact hfringeExpressions e he
    · exact transitionWeightLossThreshold_expressions A (1 / 4) e he
  · intro t ht hnext l a ha idx word hword z hz hbaseReady hReady
    let S := (((A.test idx).geometry.determination t.sign t.band).scale t.band z).re
    have hReadyFringe : Hfringe.Ready (A.test idx).path z.re := by
      intro e he
      exact hReady e (by simp [H, he])
    have hReadyWeight : Hweight.Ready (A.test idx).path z.re := by
      intro e he
      exact hReady e (by simp [H, he])
    have hweightRoom : z ∈ ((A.test idx).geometry.room t.sign t.band).belowSide :=
      BandRoom.fringe_subset_belowSide _ hz
    have hterm : ∀ qp ∈ wordSplits word,
        ‖transitionWeightJet (E idx) t.sign t.band a qp.1 z *
          ((E idx).backgroundRaw l t.sign (PacketLabel.child t.band 0 a)).jet qp.2 z‖ ≤
          (transitionWeightJetFactor F t.band qp.1 a Bweight
              (((m : ℝ) + 1) * Real.exp 1) *
            Real.exp |K|) *
            Real.exp (-(a - (1 / 2 : ℝ)) * S) := by
      intro qp hqp
      have hsub := wordSplits_sublist word qp hqp
      have hwordWeight : qp.1 ∈ Q.derivatives :=
        hprepDerivatives (R.derivatives_sublist word hword qp.1 hsub.1)
      have hwordChild : qp.2 ∈ R.derivatives :=
        R.derivatives_sublist word hword qp.2 hsub.2
      have hwt := hweight idx t.sign t.band a qp.1 hwordWeight z hweightRoom
        hbaseReady.2 hReadyWeight
      have hchildLog := hfringe t ht hnext l a ha idx qp.2 hwordChild z hz
        hbaseReady hReadyFringe
      have hchildNorm := norm_le_exp_of_logPlusNorm_le hchildLog
      have hfactorNonneg := transitionWeightJetFactor_nonneg F t.band qp.1 a Bweight
        (((m : ℝ) + 1) * Real.exp 1)
      have hweightUpperNonneg : 0 ≤
          transitionWeightJetFactor F t.band qp.1 a Bweight
            (((m : ℝ) + 1) * Real.exp 1) * Real.exp (-(a - (1 / 4 : ℝ)) * S) :=
        mul_nonneg hfactorNonneg (Real.exp_nonneg _)
      rw [norm_mul]
      calc
        ‖transitionWeightJet (E idx) t.sign t.band a qp.1 z‖ *
            ‖((E idx).backgroundRaw l t.sign (PacketLabel.child t.band 0 a)).jet qp.2 z‖
          ≤ (transitionWeightJetFactor F t.band qp.1 a Bweight
                (((m : ℝ) + 1) * Real.exp 1) *
                Real.exp (-(a - (1 / 4 : ℝ)) * S)) *
              ‖((E idx).backgroundRaw l t.sign (PacketLabel.child t.band 0 a)).jet qp.2 z‖ :=
            mul_le_mul_of_nonneg_right hwt (norm_nonneg _)
        _ ≤ (transitionWeightJetFactor F t.band qp.1 a Bweight
                (((m : ℝ) + 1) * Real.exp 1) *
                Real.exp (-(a - (1 / 4 : ℝ)) * S)) *
              Real.exp ((1 / 4 : ℝ) * S + |K|) :=
            mul_le_mul_of_nonneg_left hchildNorm hweightUpperNonneg
        _ = (transitionWeightJetFactor F t.band qp.1 a Bweight
                (((m : ℝ) + 1) * Real.exp 1) *
                Real.exp |K|) *
              Real.exp (-(a - (1 / 2 : ℝ)) * S) := by
            calc
              _ = transitionWeightJetFactor F t.band qp.1 a Bweight
                    (((m : ℝ) + 1) * Real.exp 1) *
                  (Real.exp (-(a - (1 / 4 : ℝ)) * S) *
                    Real.exp ((1 / 4 : ℝ) * S + |K|)) := by
                rw [mul_assoc]
              _ = transitionWeightJetFactor F t.band qp.1 a Bweight
                    (((m : ℝ) + 1) * Real.exp 1) *
                  Real.exp (-(a - (1 / 4 : ℝ)) * S + ((1 / 4 : ℝ) * S + |K|)) := by
                rw [← Real.exp_add]
              _ = transitionWeightJetFactor F t.band qp.1 a Bweight
                    (((m : ℝ) + 1) * Real.exp 1) *
                  Real.exp (|K| + -(a - (1 / 2 : ℝ)) * S) := by
                congr 2
                ring
              _ = transitionWeightJetFactor F t.band qp.1 a Bweight
                    (((m : ℝ) + 1) * Real.exp 1) *
                  (Real.exp |K| * Real.exp (-(a - (1 / 2 : ℝ)) * S)) := by
                rw [Real.exp_add]
              _ = _ := by rw [mul_assoc]
    calc
      _ ≤ ((wordSplits word).map fun qp =>
            ‖transitionWeightJet (E idx) t.sign t.band a qp.1 z *
              ((E idx).backgroundRaw l t.sign (PacketLabel.child t.band 0 a)).jet qp.2 z‖).sum :=
          norm_list_sum_le_map _ _
      _ ≤ ((wordSplits word).map fun qp =>
            (transitionWeightJetFactor F t.band qp.1 a Bweight
                (((m : ℝ) + 1) * Real.exp 1) *
                Real.exp |K|) *
              Real.exp (-(a - (1 / 2 : ℝ)) * S)).sum :=
          List.sum_le_sum hterm
      _ = polySourceChildWeightFactor F t.band a Bweight |K| word *
            Real.exp (-(a - (1 / 2 : ℝ)) * S) := by
          rw [polySourceChildWeightFactor, list_sum_map_mul_right_real]

end Hilbert16.ExponentialMonomial
