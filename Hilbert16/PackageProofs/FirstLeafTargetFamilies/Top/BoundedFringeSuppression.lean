import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.BoundedCentralSuppression
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.BoundedGapWeights
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CentralWeightedOptimization
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FringeHeightBounds
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FringeWeightedOptimization
/-!
# Bounded preceding-fringe suppression

The actual fringe comparison converts the bounded weight into the preceding
join cost exactly. One common gap threshold absorbs the fixed growth term,
uniformly over slopes down to zero.
Source: 03-separation.tex:921–942,1396–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Half the bounded weight times the actual fringe height pays the
preceding join cost, with no positive lower slope assumption. -/
theorem leaf_fringe_weight_pays_join_cost (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (i : ι) (sign : Bool) (hp : 0 < p.val) {a : ℂ}
    (ha : a ∈ precedingFringeTargets B i sign hp)
    (hr : ratios.far.threshold.Ready (A.test i).path a.re)
    (precision c : ℝ) (hprecision : 0 < precision) (hc : 0 < c) :
    (precision * c / (4 * ratios.comparison)) *
        (A.test i).path.joinCost (previousLevel p hp) a.re ≤
      (precision / 2 * (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re)) / 2 * B.x i a := by
  have hdomain : a ∈ B.domain i := ⟨sign, ha.1⟩
  have hd := leaf_preceding_gap_speed_positive B i hp hdomain
  have hv := (leaf_real_speed_polynomial_bound B i hdomain).1
  have hvprev : 0 < (A.test i).path.rate (previousLevel p hp) a.re := by
    unfold precedingGapSpeed at hd
    linarith
  have hden : 1 + precedingSlope (A.test i).path p hp a.re =
      (A.test i).path.rate (previousLevel p hp) a.re / (A.test i).path.rate p a.re := by
    unfold precedingSlope precedingGapSpeed
    field_simp [ne_of_gt hv]
    <;> ring
  have hphase : Real.exp ((A.test i).path.referenceLog (previousLevel p hp) a.re) =
      Real.exp (precedingGap (A.test i).path p hp a.re) *
        Real.exp ((A.test i).path.referenceLog p a.re) := by
    rw [← Real.exp_add]
    congr 1
    unfold precedingGap
    ring
  have hdne : (A.test i).path.rate (previousLevel p hp) a.re -
      (A.test i).path.rate p a.re ≠ 0 := ne_of_gt hd
  calc
    _ = (precision / 2 * (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re)) / 2 *
        (((A.test i).path.scale p a.re * precedingSlope (A.test i).path p hp a.re /
          (1 + precedingSlope (A.test i).path p hp a.re)) / ratios.comparison) := by
      rw [hden]
      dsimp only [FreePath.joinCost, FreePath.scale]
      rw [hphase]
      dsimp only [precedingSlope, precedingGapSpeed]
      field_simp [hdne, ne_of_gt hv, ne_of_gt hvprev, ne_of_gt ratios.comparison_positive]
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ratios.fringe_comparison i sign hp a ha hr).1
      (by positivity)

/-- The actual bounded-fringe weighted estimate gives a common multiple
of exponential preceding-join decay, uniformly for every slope below M. -/
theorem leaf_bounded_fringe_suppression_of_weight (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (hp : 0 < p.val)
    (C₀ D M c : ℝ) (hD : 0 ≤ D) (hc : 0 < c) (T : RateThreshold m)
    (expressions : ∀ e ∈ T.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (bound : ∀ i sign a, a ∈ precedingFringeTargets B i sign hp →
      T.Ready (A.test i).path a.re → precedingSlope (A.test i).path p hp a.re ≤ M →
      ‖B.value i a‖ ≤ Real.exp (C₀ + D * (B.scale i p a).re - (3 / 4 : ℝ) *
        (G.sourcePrecision / 2 * (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
          precedingGapSpeed (A.test i).path p hp a.re)) * B.x i a)) :
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∃ far : CoupledFarThreshold G,
      ∀ i sign (hp' : 0 < p.val) a, a ∈ precedingFringeTargets B i sign hp' →
        (A.test i).workingAnchor ≤ a.re → far.threshold.Ready (A.test i).path a.re →
        precedingSlope (A.test i).path p hp' a.re ≤ M →
        ‖B.value i a‖ ≤ K * Real.exp (-η * (A.test i).path.joinCost (previousLevel p hp') a.re) := by
  obtain ⟨U, hU, hpay⟩ := leaf_bounded_weight_threshold B hp G.sourcePrecision c
    (4 * D * ratios.comparison) G.sourcePrecision_positive hc
      (mul_nonneg (mul_nonneg (by norm_num) hD) ratios.comparison_positive.le)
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
  intro i sign hp' a ha hanchor hr hslope
  have h := hparts i a.re hr
  have hdomain : a ∈ B.domain i := ⟨sign, ha.1⟩
  let weight := G.sourcePrecision / 2 * (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
    precedingGapSpeed (A.test i).path p hp a.re)
  have hweight : 4 * D * ratios.comparison ≤ weight := hpay i a hdomain h.2.2
  have hx : 0 ≤ B.x i a := (B.positive i a hdomain).le
  have hscale : (B.scale i p a).re ≤ ratios.comparison * B.x i a := by
    have hs := (div_le_iff₀ ratios.comparison_positive).mp
      (ratios.fringe_comparison i sign hp' a ha h.2.1).2.2.1
    nlinarith
  have hgrowth : D * (B.scale i p a).re ≤ weight / 4 * B.x i a := by
    calc
      _ ≤ D * (ratios.comparison * B.x i a) := mul_le_mul_of_nonneg_left hscale hD
      _ = (D * ratios.comparison) * B.x i a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [hweight]) hx
  have hcost := leaf_fringe_weight_pays_join_cost B ratios i sign hp' ha h.2.1
    G.sourcePrecision c G.sourcePrecision_positive hc
  apply (bound i sign a ha h.1 hslope).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change C₀ + D * (B.scale i p a).re - (3 / 4 : ℝ) * weight * B.x i a ≤
    C₀ + -η * (A.test i).path.joinCost (previousLevel p hp') a.re
  change η * (A.test i).path.joinCost (previousLevel p hp') a.re ≤ weight / 2 * B.x i a at hcost
  nlinarith

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
