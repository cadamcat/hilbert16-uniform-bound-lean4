import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.Pending.AdmissibleTubeGeometry
import Hilbert16.Separation.PrecedingTubeAdmissible
import Hilbert16.Separation.TubeGeometry
/-!
Exponential logarithmic gaps absorb the corresponding rate ratios, so
earlier join costs dominate later ones on a common numerical threshold.
Every active join source then pays the preceding scale divided by its rate,
including the absolute proxy-coordinate error on the wide tube.
Source: §3, lines 983–987.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

/-- One exponential gap absorbs one plus every nonnegative rate gap
bounded by the fixed logarithmic polynomial. -/
theorem exists_exp_gap_ge_one_add_polylog_bound (D : ℝ) (N : ℕ) (hD : 0 < D) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ g L : ℝ, T ≤ g → 0 ≤ L →
      L ≤ D * g * (1 + Real.log g) ^ N → 1 + L ≤ Real.exp g := by
  obtain ⟨T, hT, hbound⟩ := exists_exp_half_le_scaled_exp_div_of_polylog
    (D + 1) 1 N (by linarith only [hD]) zero_lt_one
  refine ⟨T, hT, ?_⟩
  intro g L hg hL hupper
  have hg1 := hT.trans hg
  have hlog := Real.log_nonneg hg1
  have hpow : 1 ≤ (1 + Real.log g) ^ N := one_le_pow₀ (by linarith only [hlog])
  have hbudget : 1 ≤ g * (1 + Real.log g) ^ N := one_le_mul_of_one_le_of_one_le hg1 hpow
  have hupper' : 1 + L ≤ (D + 1) * g * (1 + Real.log g) ^ N := by
    nlinarith only [hupper, hbudget]
  have h := hbound g (1 + L) hg (by linarith only [hL]) hupper'
  rw [one_mul] at h
  have hexp : 1 ≤ Real.exp (g / 2) := Real.one_le_exp_iff.mpr (by linarith only [hg1])
  have hdiv := (le_div_iff₀ (by linarith only [hL] : 0 < 1 + L)).mp (hexp.trans h)
  simpa only [one_mul] using hdiv

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Earlier scale-over-rate join costs dominate all later join costs
on one permitted common threshold, preserving any prescribed base. -/
theorem exists_joinCost_antitone_threshold (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (j r : Fin m) (u : ℝ), (A.test i).geometry.commonStart < u →
        far.threshold.Ready (A.test i).path u → j ≤ r →
        (A.test i).path.joinCost r u ≤ (A.test i).path.joinCost j u := by
  obtain ⟨T, hT, hgapBound⟩ := exists_exp_gap_ge_one_add_polylog_bound
    A.commonBound Q.polylogPower A.commonBound_positive
  let far := enlargeCoupledFarThreshold base T
  refine ⟨far, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i j r u hu hready hjr
  rcases lt_or_eq_of_le hjr with hjr | rfl
  · let P := (A.test i).path
    let g := P.referenceLog j u - P.referenceLog r u
    have hroom : ((A.test i).geometry.room true j).start < u := by
      rwa [(A.test i).geometry.common_start]
    have hrroom : ((A.test i).geometry.room true r).start < u := by
      rwa [(A.test i).geometry.common_start]
    have hjpos := (A.test i).geometry.rates_positive true j u hroom
    have hrpos := (A.test i).geometry.rates_positive true r u hrroom
    have hrateGap := (A.test i).geometry.real_rate_order true j j r u hroom hjr
    have hr1 : 1 ≤ P.rate r u := by
      obtain ⟨e, he, hexpr⟩ := A.speed_comparisons r
      have h := raiseComparisonThreshold_level hready he
      rw [hexpr] at h
      exact hT.trans h
    have hg : T ≤ g := by
      obtain ⟨e, he, hexpr⟩ := A.gap_comparisons j r hjr
      have h := raiseComparisonThreshold_level hready he
      rw [hexpr] at h
      dsimp only [RateExpression.eval] at h
      dsimp only [g, P]
      linarith only [h]
    have hg1 := hT.trans hg
    have hlog := Real.log_nonneg hg1
    have hpow := pow_le_pow_right₀ (show 1 ≤ 1 + Real.log g by linarith only [hlog])
      (Q.polylog_bound i)
    have hraw := ((A.test i).geometry.real_gap_bounds true j j r u hroom hjr).2
    have hupper : P.rate j u - P.rate r u ≤
        A.commonBound * g * (1 + Real.log g) ^ Q.polylogPower := by
      calc
        _ ≤ (A.test i).geometry.constant * g *
            (1 + Real.log g) ^ (A.test i).geometry.polylogPower := hraw
        _ ≤ A.commonBound * g * (1 + Real.log g) ^ (A.test i).geometry.polylogPower :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (A.geometry_bound i) (zero_le_one.trans hg1))
            (pow_nonneg (by linarith only [hlog]) _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hpow
          (mul_nonneg A.commonBound_positive.le (zero_le_one.trans hg1))
    have hexp := hgapBound g (P.rate j u - P.rate r u) hg (sub_nonneg.mpr hrateGap.le) hupper
    have hrate : P.rate j u ≤ P.rate r u * Real.exp g := by
      have hproduct := mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hrateGap.le)
      have h := mul_le_mul_of_nonneg_left hexp hrpos.le
      nlinarith only [hproduct, h]
    have hscale : P.scale j u = P.scale r u * Real.exp g := by
      dsimp only [FreePath.scale, g]
      rw [← Real.exp_add]
      congr 1
      ring
    change P.scale r u / P.rate r u ≤ P.scale j u / P.rate j u
    apply (div_le_div_iff₀ hrpos hjpos).mpr
    calc
      _ ≤ P.scale r u * (P.rate r u * Real.exp g) :=
        mul_le_mul_of_nonneg_left hrate (Real.exp_pos _).le
      _ = _ := by rw [hscale]; ring
  · exact le_rfl

/-- Every active join source pays the preceding reference join cost,
regardless of its owning inner band or its physical height. -/
theorem exists_joinSource_preceding_reference_bound (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (j : Fin m) (hj : j < (G.packet i sign).sourceBand q),
        ((G.packet i sign).source q).mechanism = .join j hj →
        ∀ z : ℂ, far.threshold.Ready (A.test i).path z.re →
          ((G.packet i sign).source q).value z ≠ 0 →
          G.sourcePrecision * (A.test i).path.joinCost (previousLevel p hp) z.re ≤
            ((G.packet i sign).source q).cost z := by
  obtain ⟨far, hbase, hjoin⟩ := exists_joinCost_antitone_threshold Q base
  refine ⟨far, hbase, ?_⟩
  intro i sign hp q j hj hmechanism z hready hactive
  have hband := (G.packet i sign).source_in_band q hactive
  have hu : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hband.1
  have hjprev : j ≤ previousLevel p hp := by
    have hsource := (G.packet i sign).sourceBand_le q
    change j.val ≤ p.val - 1
    change j.val < ((G.packet i sign).sourceBand q).val at hj
    change ((G.packet i sign).sourceBand q).val ≤ p.val at hsource
    omega
  have hcost := ((G.packet i sign).source q).cost_comparison z hband
    (far.packet_ready i z.re hready) hactive
  rw [hmechanism] at hcost
  change ((G.packet i sign).source q).costLower * (A.test i).path.joinCost j z.re ≤
    ((G.packet i sign).source q).cost z at hcost
  have hnonneg : 0 ≤ (A.test i).path.joinCost j z.re :=
    div_nonneg (Real.exp_pos _).le
      ((A.test i).geometry.rates_positive sign j z.re
        (by rwa [(A.test i).geometry.common_start])).le
  exact (mul_le_mul_of_nonneg_left (hjoin i j (previousLevel p hp) z.re hu hready hjprev)
    G.sourcePrecision_positive.le).trans
    ((mul_le_mul_of_nonneg_right (G.source_cost i sign q) hnonneg).trans hcost)

/-- Actual dependent preceding tubes give the required exponential
coordinate-over-rate lower bound for every active join source. -/
theorem exists_joinSource_preceding_proxy_bound (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ d : ℝ, 0 < d ∧ ∃ (far : CoupledFarThreshold G) (M : ℝ), 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (j : Fin m) (hj : j < (G.packet i sign).sourceBand q),
        ((G.packet i sign).source q).mechanism = .join j hj →
        ∀ z : ℂ, PrecedingTubeAdmissible A p i hp →
          (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
          (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
          M ≤ precedingSlope (A.test i).path p hp z.re →
          |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
          ((G.packet i sign).source q).value z ≠ 0 →
          d * (Real.exp (B.logarithm i (previousLevel p hp) z).re /
            (A.test i).path.rate (previousLevel p hp) z.re) ≤
              ((G.packet i sign).source q).cost z := by
  obtain ⟨reference, hbase, hreference⟩ := exists_joinSource_preceding_reference_bound Q base
  obtain ⟨far, M, hM, hM64, hreferenceReady, hgeometry⟩ :=
    exists_preceding_tube_geometry_of_admissible B Q reference hW hε hεW
  let d := G.sourcePrecision * Real.exp (-ε)
  refine ⟨d, mul_pos G.sourcePrecision_positive (Real.exp_pos _), far, M, hM, hM64,
    fun i u h => hbase i u (hreferenceReady i u h), ?_⟩
  intro i sign hp q j hj hmechanism z hdep hstart hready hmargin hslope hheight hactive
  have hgeometryData := hgeometry i hp z hdep hstart hready hmargin hslope hheight
  have hrate := rate_pos_of_proxy_mem B (previousLevel p hp) hgeometryData.1
  have hre := (abs_le.mp hgeometryData.2.1).2
  have hexp : Real.exp (-ε) * Real.exp (B.logarithm i (previousLevel p hp) z).re ≤
      Real.exp ((A.test i).path.referenceLog (previousLevel p hp) z.re) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hre])
  have hcost := hreference i sign hp q j hj hmechanism z
    (hreferenceReady i z.re hready) hactive
  calc
    _ = G.sourcePrecision *
        (Real.exp (-ε) * Real.exp (B.logarithm i (previousLevel p hp) z).re /
          (A.test i).path.rate (previousLevel p hp) z.re) := by dsimp only [d]; ring
    _ ≤ G.sourcePrecision * (Real.exp ((A.test i).path.referenceLog (previousLevel p hp) z.re) /
          (A.test i).path.rate (previousLevel p hp) z.re) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hexp hrate.le) G.sourcePrecision_positive.le
    _ = G.sourcePrecision * (A.test i).path.joinCost (previousLevel p hp) z.re := rfl
    _ ≤ _ := hcost

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_exp_gap_ge_one_add_polylog_bound
#print axioms Hilbert16.Separation.exists_joinCost_antitone_threshold
#print axioms Hilbert16.Separation.exists_joinSource_preceding_reference_bound
#print axioms Hilbert16.Separation.exists_joinSource_preceding_proxy_bound
