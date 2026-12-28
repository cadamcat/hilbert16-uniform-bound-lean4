import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.Separation.FringeLeftHeights
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.SlopeWeights
/-!
The weight exp(g)/g' exceeds every fixed coefficient uniformly on a common
forward threshold. Its product with the actual target barrier controls the
preceding join cost, both on the fringe and at central targets. These are
the scale comparisons in §3, lines 928–943.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every proxy-domain point lies after the original common start. -/
theorem original_commonStart_lt_of_proxy_mem (B : CoupledProxyFamily G)
    {i : ι} {z : ℂ} (hz : z ∈ B.domain i) : (A.test i).geometry.commonStart < z.re := by
  obtain ⟨sign, hz⟩ := hz
  obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset sign hz
  simpa only [(A.test i).geometry.common_start] using hband.1

/-- Every actual real reference rate is positive at a proxy-domain point. -/
theorem rate_pos_of_proxy_mem (B : CoupledProxyFamily G)
    {i : ι} {z : ℂ} (j : Fin m) (hz : z ∈ B.domain i) : 0 < (A.test i).path.rate j z.re := by
  exact (A.test i).geometry.rates_positive true j z.re
    (by simpa only [(A.test i).geometry.common_start] using original_commonStart_lt_of_proxy_mem B hz)

/-- The actual preceding gap speed has the common polylogarithmic bound. -/
theorem precedingGapSpeed_le_common_polylog (Q : CoupledQuantitativeControl G)
    {i : ι} (hp : 0 < p.val) {u : ℝ} (hstart : (A.test i).geometry.commonStart < u)
    (hg : 1 ≤ precedingGap (A.test i).path p hp u) :
    precedingGapSpeed (A.test i).path p hp u ≤
      A.commonBound * precedingGap (A.test i).path p hp u *
        (1 + Real.log (precedingGap (A.test i).path p hp u)) ^ Q.polylogPower := by
  have hroom : ((A.test i).geometry.room true p).start < u := by
    rwa [(A.test i).geometry.common_start]
  have hlevels : previousLevel p hp < p := by change p.val - 1 < p.val; omega
  have hbound := ((A.test i).geometry.real_gap_bounds true p (previousLevel p hp) p u hroom hlevels).2
  have hlog := Real.log_nonneg hg
  have hgpos : 0 < precedingGap (A.test i).path p hp u := zero_lt_one.trans_le hg
  have hpow := pow_le_pow_right₀
    (show 1 ≤ 1 + Real.log (precedingGap (A.test i).path p hp u) by linarith) (Q.polylog_bound i)
  calc
    _ ≤ (A.test i).geometry.constant * precedingGap (A.test i).path p hp u *
        (1 + Real.log (precedingGap (A.test i).path p hp u)) ^ (A.test i).geometry.polylogPower := hbound
    _ ≤ A.commonBound * precedingGap (A.test i).path p hp u *
        (1 + Real.log (precedingGap (A.test i).path p hp u)) ^ (A.test i).geometry.polylogPower :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (A.geometry_bound i) hgpos.le) (pow_nonneg (by linarith) _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg A.commonBound_positive.le hgpos.le)

/-- A common allowed enlargement makes the actual bounded-slope weight
larger than any prescribed fixed positive coefficient. -/
theorem exists_bounded_weight_floor (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {c D : ℝ} (hc : 0 < c) (hD : 0 < D) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i (hp : 0 < p.val) z, z ∈ B.domain i → far.threshold.Ready (A.test i).path z.re →
        D ≤ c * Real.exp (precedingGap (A.test i).path p hp z.re) /
          precedingGapSpeed (A.test i).path p hp z.re := by
  obtain ⟨T, hT1, hT⟩ := exists_exp_half_le_scaled_exp_div_of_polylog
    A.commonBound (c / D) Q.polylogPower A.commonBound_positive (div_pos hc hD)
  let far := enlargeCoupledFarThreshold base T
  refine ⟨far, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i hp z hz hready
  have hlevels : previousLevel p hp < p := by change p.val - 1 < p.val; omega
  obtain ⟨e, he, hexpr⟩ := A.gap_comparisons (previousLevel p hp) p hlevels
  have hgapT := raiseComparisonThreshold_level hready he
  rw [hexpr] at hgapT
  dsimp only [RateExpression.eval] at hgapT
  have hgT : T ≤ precedingGap (A.test i).path p hp z.re := by
    dsimp only [precedingGap]
    linarith
  have hg1 := hT1.trans hgT
  have hspeed := precedingGapSpeed_pos_of_proxy_mem B hp hz
  have hnum : 1 ≤ (c / D) *
      (Real.exp (precedingGap (A.test i).path p hp z.re) /
        precedingGapSpeed (A.test i).path p hp z.re) := by
    calc
      1 = Real.exp 0 := by simp
      _ ≤ Real.exp (precedingGap (A.test i).path p hp z.re / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := hT _ _ hgT hspeed (precedingGapSpeed_le_common_polylog Q hp
        (original_commonStart_lt_of_proxy_mem B hz) hg1)
  calc
    D = D * 1 := by ring
    _ ≤ D * ((c / D) * (Real.exp (precedingGap (A.test i).path p hp z.re) /
        precedingGapSpeed (A.test i).path p hp z.re)) := mul_le_mul_of_nonneg_left hnum hD.le
    _ = _ := by field_simp [hD.ne', hspeed.ne']

/-- The preceding exponential gap converts the current reference scale
exactly to the preceding reference scale. -/
theorem exp_precedingGap_mul_scale (P : FreePath F) (p : Fin m)
    (hp : 0 < p.val) (u : ℝ) :
    Real.exp (precedingGap P p hp u) * P.scale p u = P.scale (previousLevel p hp) u := by
  rw [FreePath.scale, FreePath.scale, ← Real.exp_add]
  congr 1
  dsimp only [precedingGap]
  ring

/-- The actual fringe comparison converts the bounded-slope weight into
the preceding join cost with the same common comparison constant. -/
theorem bounded_fringe_weight_mul_barrier_ge_joinCost (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) {i : ι} {sign : Bool} (hp : 0 < p.val)
    {z : ℂ} {c : ℝ} (hc : 0 < c) (hz : z ∈ precedingFringeTargets B i sign hp)
    (hready : ratios.far.threshold.Ready (A.test i).path z.re) :
    c / ratios.comparison * (A.test i).path.joinCost (previousLevel p hp) z.re ≤
      (c * Real.exp (precedingGap (A.test i).path p hp z.re) /
        precedingGapSpeed (A.test i).path p hp z.re) * B.x i z := by
  have hdom : z ∈ B.domain i := ⟨sign, hz.1⟩
  have hrate := rate_pos_of_proxy_mem B p hdom
  have hprevious := rate_pos_of_proxy_mem B (previousLevel p hp) hdom
  have hspeed := precedingGapSpeed_pos_of_proxy_mem B hp hdom
  have hdenominator : 1 + precedingSlope (A.test i).path p hp z.re =
      (A.test i).path.rate (previousLevel p hp) z.re / (A.test i).path.rate p z.re := by
    calc
      _ = ((A.test i).path.rate p z.re + precedingGapSpeed (A.test i).path p hp z.re) /
          (A.test i).path.rate p z.re := by
        simp only [add_div, div_self hrate.ne', precedingSlope]
      _ = _ := by dsimp only [precedingGapSpeed]; congr 1; ring
  have hfraction : precedingSlope (A.test i).path p hp z.re /
      (1 + precedingSlope (A.test i).path p hp z.re) =
      precedingGapSpeed (A.test i).path p hp z.re / (A.test i).path.rate (previousLevel p hp) z.re := by
    rw [hdenominator]
    dsimp only [precedingSlope]
    field_simp [hrate.ne', hprevious.ne']
  have hexpected : (A.test i).path.scale p z.re * precedingSlope (A.test i).path p hp z.re /
      (1 + precedingSlope (A.test i).path p hp z.re) =
      (A.test i).path.scale p z.re * (precedingGapSpeed (A.test i).path p hp z.re /
        (A.test i).path.rate (previousLevel p hp) z.re) := by rw [mul_div_assoc, hfraction]
  have hcomparison := (ratios.fringe_comparison i sign hp z hz hready).1
  have hscaled := mul_le_mul_of_nonneg_left hcomparison
    (div_pos (mul_pos hc (Real.exp_pos (precedingGap (A.test i).path p hp z.re))) hspeed).le
  calc
    _ = (c * Real.exp (precedingGap (A.test i).path p hp z.re) /
        precedingGapSpeed (A.test i).path p hp z.re) *
        (((A.test i).path.scale p z.re * precedingSlope (A.test i).path p hp z.re /
          (1 + precedingSlope (A.test i).path p hp z.re)) / ratios.comparison) := by
      rw [FreePath.joinCost, ← exp_precedingGap_mul_scale (A.test i).path p hp z.re, hexpected]
      field_simp [hprevious.ne', hspeed.ne', ratios.comparison_positive.ne']
    _ ≤ _ := hscaled

/-- The central comparison gives the same join-cost lower bound because
the preceding gap speed is at most the preceding rate. -/
theorem bounded_central_weight_mul_barrier_ge_joinCost (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) {i : ι} (hp : 0 < p.val)
    {z : ℂ} {c : ℝ} (hc : 0 < c) (hz : z ∈ centralCoupledTargets B i)
    (hready : ratios.far.threshold.Ready (A.test i).path z.re) :
    c / ratios.comparison * (A.test i).path.joinCost (previousLevel p hp) z.re ≤
      (c * Real.exp (precedingGap (A.test i).path p hp z.re) /
        precedingGapSpeed (A.test i).path p hp z.re) * B.x i z := by
  have hrate := rate_pos_of_proxy_mem B p hz.1
  have hspeed := precedingGapSpeed_pos_of_proxy_mem B hp hz.1
  have hspeedle : precedingGapSpeed (A.test i).path p hp z.re ≤
      (A.test i).path.rate (previousLevel p hp) z.re := by
    dsimp only [precedingGapSpeed]
    linarith
  have hdiv := div_le_div_of_nonneg_left (Real.exp_pos
    ((A.test i).path.referenceLog (previousLevel p hp) z.re)).le hspeed hspeedle
  have hcomparison := (ratios.central_comparison i z hz hready).1
  have hscaled := mul_le_mul_of_nonneg_left hcomparison
    (div_pos (mul_pos hc (Real.exp_pos (precedingGap (A.test i).path p hp z.re))) hspeed).le
  calc
    _ ≤ (c / ratios.comparison) * ((A.test i).path.scale (previousLevel p hp) z.re /
        precedingGapSpeed (A.test i).path p hp z.re) :=
      mul_le_mul_of_nonneg_left hdiv (div_pos hc ratios.comparison_positive).le
    _ = (c * Real.exp (precedingGap (A.test i).path p hp z.re) /
        precedingGapSpeed (A.test i).path p hp z.re) *
        ((A.test i).path.scale p z.re / ratios.comparison) := by
      rw [← exp_precedingGap_mul_scale (A.test i).path p hp z.re]
      ring
    _ ≤ _ := hscaled

end Hilbert16.Separation

#print axioms Hilbert16.Separation.original_commonStart_lt_of_proxy_mem
#print axioms Hilbert16.Separation.rate_pos_of_proxy_mem
#print axioms Hilbert16.Separation.precedingGapSpeed_le_common_polylog
#print axioms Hilbert16.Separation.exists_bounded_weight_floor
#print axioms Hilbert16.Separation.exp_precedingGap_mul_scale
#print axioms Hilbert16.Separation.bounded_fringe_weight_mul_barrier_ge_joinCost
#print axioms Hilbert16.Separation.bounded_central_weight_mul_barrier_ge_joinCost
