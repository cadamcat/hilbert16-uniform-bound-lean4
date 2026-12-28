import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.BoundedGapWeights
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CentralWeightedOptimization
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.LargeCentralSuppression
/-!
# Bounded positive central slopes give preceding join-cost decay

The original gap speed is smaller than the preceding real speed. The
bounded-slope weight and central height therefore pay the preceding join
cost, after one common gap threshold has absorbed the fixed growth term.
Source: 03-separation.tex:921–942,1396–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Half the actual bounded weight times the central height dominates a
common positive multiple of the preceding join cost. -/
theorem probe_central_weight_pays_join_cost (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (i : ι) (hp : 0 < p.val) {a : ℂ}
    (ha : a ∈ centralCoupledTargets B i)
    (hr : ratios.far.threshold.Ready (A.test i).path a.re)
    (precision c : ℝ) (hprecision : 0 < precision) (hc : 0 < c) :
    (precision * c / (4 * ratios.comparison)) *
        (A.test i).path.joinCost (previousLevel p hp) a.re ≤
      (precision / 2 * (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re)) / 2 * B.x i a := by
  have hd : 0 < precedingGapSpeed (A.test i).path p hp a.re :=
    probe_preceding_gap_speed_positive B i hp ha.1
  have hrp : 0 < (A.test i).path.rate p a.re := by
    obtain ⟨sign, j, hj, hroom, hstop⟩ := ha.1
    have hf := (B.narrowing i).geometry.reference_positive sign j p a.re hroom.1
    exact (div_pos (by linarith : 0 < (A.test i).path.referenceLog p a.re)
      (B.narrowing i).geometry.constant_positive).trans_le
        ((B.narrowing i).geometry.real_rate_bounds sign j p a.re hroom.1).1
  have hdle : precedingGapSpeed (A.test i).path p hp a.re ≤
      (A.test i).path.rate (previousLevel p hp) a.re := by
    unfold precedingGapSpeed
    linarith
  have hcoef : 0 < precision * c / (4 * ratios.comparison) :=
    div_pos (mul_pos hprecision hc) (mul_pos (by norm_num) ratios.comparison_positive)
  have hheight := (ratios.central_comparison i a ha hr).1
  have hphase : Real.exp ((A.test i).path.referenceLog (previousLevel p hp) a.re) =
      Real.exp (precedingGap (A.test i).path p hp a.re) *
        Real.exp ((A.test i).path.referenceLog p a.re) := by
    rw [← Real.exp_add]
    congr 1
    unfold precedingGap
    ring
  calc
    _ = (precision * c / (4 * ratios.comparison)) *
        (Real.exp ((A.test i).path.referenceLog (previousLevel p hp) a.re) /
          (A.test i).path.rate (previousLevel p hp) a.re) := rfl
    _ ≤ (precision * c / (4 * ratios.comparison)) *
        (Real.exp ((A.test i).path.referenceLog (previousLevel p hp) a.re) /
          precedingGapSpeed (A.test i).path p hp a.re) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Real.exp_pos _).le hd hdle) hcoef.le
    _ = (precision / 2 * (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re)) / 2 *
        ((A.test i).path.scale p a.re / ratios.comparison) := by
      rw [hphase]
      dsimp only [FreePath.scale]
      field_simp
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hheight (by positivity)

/-- The bounded central part of the original suppression conclusion
follows on the same proxies, without assuming a preceding-fringe estimate. -/
theorem probe_bounded_central_suppression_of_weight (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (hp : 0 < p.val)
    (C₀ D low high c : ℝ) (hD : 0 ≤ D) (hc : 0 < c) (T : RateThreshold m)
    (expressions : ∀ e ∈ T.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (bound : ∀ i a, a ∈ centralCoupledTargets B i → T.Ready (A.test i).path a.re →
      low ≤ precedingSlope (A.test i).path p hp a.re →
      precedingSlope (A.test i).path p hp a.re ≤ high →
      ‖B.value i a‖ ≤ Real.exp (C₀ + D * (B.scale i p a).re - (3 / 4 : ℝ) *
        (G.sourcePrecision / 2 * (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re)) * B.x i a)) :
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∃ far : CoupledFarThreshold G,
      ∀ i (hp' : 0 < p.val) a, a ∈ centralCoupledTargets B i →
        (A.test i).workingAnchor ≤ a.re → far.threshold.Ready (A.test i).path a.re →
        low ≤ precedingSlope (A.test i).path p hp' a.re →
        precedingSlope (A.test i).path p hp' a.re ≤ high →
        ‖B.value i a‖ ≤ K * Real.exp (-η * (A.test i).path.joinCost (previousLevel p hp') a.re) := by
  obtain ⟨U, hU, hpay⟩ := probe_bounded_weight_threshold B hp G.sourcePrecision c
    (4 * D * (B.comparison * ratios.comparison)) G.sourcePrecision_positive hc
    (mul_nonneg (mul_nonneg (by norm_num) hD)
      (mul_pos B.comparison_positive ratios.comparison_positive).le)
  let gap : RateExpression m := .add (.logarithm (previousLevel p hp))
    (.mul (.constant (-1)) (.logarithm p))
  let H : RateThreshold m := ⟨T.comparisons ++ (ratios.far.threshold.comparisons ++ [(gap, U)])⟩
  have hparts (i : ι) (u : ℝ) (hr : H.Ready (A.test i).path u) :
      T.Ready (A.test i).path u ∧ ratios.far.threshold.Ready (A.test i).path u ∧
      U ≤ precedingGap (A.test i).path p hp u := by
    refine ⟨fun e he => hr e (List.mem_append_left _ he),
      fun e he => hr e (List.mem_append_right _ (List.mem_append_left _ he)), ?_⟩
    have h := hr (gap, U) (List.mem_append_right _ (List.mem_append_right _ (by simp)))
    simpa only [gap, RateExpression.eval, precedingGap, neg_mul, one_mul, ← sub_eq_add_neg] using h
  let far : CoupledFarThreshold G := {
    threshold := H
    expressions := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact expressions e he
      rcases List.mem_append.mp he with he | he
      · exact ratios.far.expressions e he
      have heq : e = (gap, U) := List.mem_singleton.mp he
      subst e
      obtain ⟨t, ht, heq⟩ := A.gap_comparisons (previousLevel p hp) p
        (by change p.val - 1 < p.val; omega)
      exact ⟨t, ht, heq.symm⟩
    packet_ready := fun i u hr => ratios.far.packet_ready i u (hparts i u hr).2.1
  }
  let η := G.sourcePrecision * c / (4 * ratios.comparison)
  have hη : 0 < η := div_pos (mul_pos G.sourcePrecision_positive hc)
    (mul_pos (by norm_num) ratios.comparison_positive)
  refine ⟨Real.exp C₀, η, Real.exp_pos _, hη, far, ?_⟩
  intro i hp' a ha hanchor hr hlo hhi
  have h := hparts i a.re hr
  let weight := G.sourcePrecision / 2 * (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
    precedingGapSpeed (A.test i).path p hp a.re)
  have hweight : 4 * D * (B.comparison * ratios.comparison) ≤ weight := hpay i a ha.1 h.2.2
  have hx : 0 ≤ B.x i a := (B.positive i a ha.1).le
  have hgrowth : D * (B.scale i p a).re ≤ weight / 4 * B.x i a := by
    calc
      _ ≤ D * ((B.comparison * ratios.comparison) * B.x i a) :=
        mul_le_mul_of_nonneg_left (probe_central_proxy_scale_bound B ratios i ha h.2.1) hD
      _ = (D * (B.comparison * ratios.comparison)) * B.x i a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hweight]) hx
  have hcost := probe_central_weight_pays_join_cost B ratios i hp ha h.2.1
    G.sourcePrecision c G.sourcePrecision_positive hc
  apply (bound i a ha h.1 hlo hhi).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change C₀ + D * (B.scale i p a).re - (3 / 4 : ℝ) * weight * B.x i a ≤
    C₀ + -η * (A.test i).path.joinCost (previousLevel p hp') a.re
  change η * (A.test i).path.joinCost (previousLevel p hp) a.re ≤ weight / 2 * B.x i a at hcost
  nlinarith

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
