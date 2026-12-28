import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.SmallNeighbourClose.PointFacts
import Hilbert16.MixedLayers.Weighted.Pending.SmallNeighbourClose.TruncCoeff
import Hilbert16.MixedLayers.Weighted.Pending.SmallStageClose.Basic
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.SmallWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.MatchesFinite
/-!
# Neighbouring truncations of the small-damping extractions on a small ball

After the bin transition, at a band up to the last band with bins, the extractions of the bins `p` and `p + 1` are finite
sums over the matched multi-indices of the Taylor coefficients of the two stage-true values at the band point times the
powers of the extracted bases. On the ball of radius `c₀ / (W^{m+1} 2^p)` about a point of bin `p` the band points keep
the stage-true wide rooms, and the coefficient comparison `smallNeighbour_trunc_smallTaylorCoeff` and the bases
`≤ K₆ W` bound the difference by `K W^{N₁} 2^{-Q_p}`. Source: `08-mixed.tex:737–768,1166–1183,1197–1210`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Band points of the doubled chart ball with slots below `7/4` of the slot radius lie in the stage-true wide room of
every bin. -/
theorem smallNeighbour_mem_wide_true {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (κ : MixedSmallConstants g G) (ν : ℝ) (p : ℤ)
    (z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
    (hOrd : z.2 ∈ (fastChartData A).ordinaryDomain)
    (hzb : z.2 ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius))
    (hSlots : ∀ t, ‖z.1 t‖ ≤ 7 / 4 * κ.slot) :
    z ∈ smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p := by
  have hsl := κ.slot_pos
  have hcut := κ.cutoff_pos
  have hθz : ∀ c : Fin 2, ‖smallTheta g c z.1‖ ≤ 1 / 2 := fun c => by
    have h1 := smallStage_theta_le g κ c z.1 hSlots
    have e : 7 / 4 * κ.slot / (8 * κ.slot) = 7 / 32 := by field_simp; ring
    rw [e] at h1
    linarith
  have hone : ∀ c : Fin 2, 1 + smallTheta g c z.1 ≠ 0 := by
    intro c h0
    have e : smallTheta g c z.1 = -1 := by linear_combination h0
    have := hθz c
    rw [e, norm_neg, norm_one] at this
    norm_num at this
  have hzb2 : z.2 ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) := Metric.ball_subset_closedBall hzb
  obtain ⟨_, _, hU4096⟩ := smallStage_ratioUnit_ball g κ z.2 hzb2
  have hU0 : g.ratioUnit (fastExtension D) z.2 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hU4096
    linarith
  have hcover : fastCoefficientPoint (fastChartData A) z.2 ∈ smallCoefficientRoom G := κ.coefficient_cover z.2 hzb
  have hpt := smallStage_coefficientRoom_add G hcover (q := 0) (by
    have := G.amplitude_positive; have := G.input_positive; have := G.parameter_positive
    have hβ : 0 < mixedContourBase (mixedRoomData S) :=
      lt_of_lt_of_le (by norm_num) (one_le_mixedContourBase (mixedRoomData S))
    simp only [norm_zero]
    positivity)
  rw [add_zero] at hpt
  refine ⟨hOrd, hpt, fun t => lt_of_le_of_lt (hSlots t) (by linarith), ?_, ?_, fun h => absurd h (by decide),
    by linarith⟩
  · rw [smallStage_numerator_eq g (fastExtension D) z]
    exact mul_ne_zero hU0 (hone 0)
  · rw [smallStage_denominator_eq g (fastExtension D) z]
    exact hone 1

set_option maxHeartbeats 3200000 in
/-- After the bin transition, at a band up to the last band with bins, the extractions of the bins `p` and `p + 1`
differ, on the ball of radius `c₀ / (W^{m+1} 2^p)` about a box point of bin `p` whose band point has slots below the slot
radius, by at most `K W^{N₁} 2^{-Q_p}`; the difference is holomorphic there.
Source: `08-mixed.tex:737–768,1166–1183,1197–1210`. -/
theorem smallNeighbour_ratio_ball {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (aword : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m) (α : Space j.val)
    (hjret : j.val ≤ g.retirementNode.val) :
    ∃ (K c₀ : ℝ) (N₁ : ℕ), 0 ≤ K ∧ 0 < c₀ ∧
      ∀ (p : ℤ) (W : ℝ) (x : ComplexSpace (n + k)),
        1 ≤ (2 : ℝ) ^ p → 1 ≤ W →
        complexOrdinaryPart x ∈ κ.box →
        (∀ t, ‖((smallBasePres g (fastChartData A) ν hν).pointAt j.val x).1 t‖ < κ.slot) →
        binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
        (∀ t, ‖(smallBasePres g (fastChartData A) ν hν).shifted j.val t x‖ ≤ W) →
        (∀ l : Fin m, j.val ≤ l.val → ‖flagScales (fastExtension D) x l‖ ≤ W) →
        AnalyticOnNhd ℂ (fun y : ComplexSpace (n + k) =>
            ((smallBasePres g (fastChartData A) ν hν).withRoomValue
              (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
              (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
              (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p)
              (smallValue_analytic_wide G g I κ aword ν true p)).extract j.val (LT.lt.le j.isLt) α y -
            ((smallBasePres g (fastChartData A) ν hν).withRoomValue
              (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true (p + 1))
              (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true (p + 1))
              (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true (p + 1))
              (smallValue_analytic_wide G g I κ aword ν true (p + 1))).extract j.val (LT.lt.le j.isLt) α y)
          (Metric.ball x (c₀ / (W ^ (m + 1) * 2 ^ p))) ∧
        ∀ y ∈ Metric.ball x (c₀ / (W ^ (m + 1) * 2 ^ p)),
          ‖((smallBasePres g (fastChartData A) ν hν).withRoomValue
              (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
              (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
              (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p)
              (smallValue_analytic_wide G g I κ aword ν true p)).extract j.val (LT.lt.le j.isLt) α y -
            ((smallBasePres g (fastChartData A) ν hν).withRoomValue
              (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true (p + 1))
              (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true (p + 1))
              (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true (p + 1))
              (smallValue_analytic_wide G g I κ aword ν true (p + 1))).extract j.val (LT.lt.le j.isLt) α y‖ ≤
            K * W ^ N₁ * (1 / 2) ^ fastGevreyDegree κ.gevrey p := by
  classical
  set B := smallBasePres g (fastChartData A) ν hν with hB
  obtain ⟨c₀, K₆, hc₀, hK₆, hpts⟩ := smallNeighbour_point_facts g κ ν hν
  let early := B.Early j.val
  let decEarly : DecidablePred early := fun t => Classical.propDecidable (early t)
  have hinvLate : ¬ early (fastPoleRatio g (fastExtension D)).inverseSlot :=
    smallNeighbour_inverse_late g ν hν j.val hjret
  have hcoefAll := @smallNeighbour_trunc_smallTaylorCoeff m n k F b D S a K C A g G I κ aword ν hν early decEarly
    hinvLate
  have hfin := B.matches_finite j.val (LT.lt.le j.isLt) α
  set T := hfin.toFinset with hTdef
  have hTβ : ∀ β ∈ T, ∀ t, β t ≠ 0 → early t := by
    intro β hβT t ht
    have hm : B.Matches j.val (LT.lt.le j.isLt) α β := (Set.Finite.mem_toFinset hfin).mp hβT
    by_contra hE
    exact ht (hm.1 t hE)
  have key := fun β (hβT : β ∈ T) => hcoefAll β (hTβ β hβT)
  choose M₀f hM₀f hbdf using key
  set K₆' : ℝ := max 1 K₆ with hK₆'
  set N₁ : ℕ := ∑ β ∈ T, ∑ t, β t with hN₁
  set Kc : ℝ := ∑ β ∈ T.attach, M₀f β.1 β.2 * K₆' ^ (∑ t, β.1 t) with hKc
  have hKc0 : 0 ≤ Kc := Finset.sum_nonneg fun β _ => by have := hM₀f β.1 β.2; positivity
  refine ⟨Kc, c₀, N₁, hKc0, hc₀, ?_⟩
  intro p W x hp1 hW hbox hXslot hbin hshift hscale
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  have hball1 : ∀ y ∈ Metric.ball x (c₀ / (W ^ (m + 1) * 2 ^ p)),
      y ∈ Metric.ball x (c₀ * 1 / (W ^ (m + 1) * 2 ^ p)) := fun y hy => by simpa using hy
  have hfacts := fun y (hy : y ∈ Metric.ball x (c₀ / (W ^ (m + 1) * 2 ^ p))) =>
    hpts j.val p W 1 x hjret hp1 hW one_pos le_rfl hbox hXslot hbin hscale hshift y (hball1 y hy)
  set X := B.pointAt j.val x with hX
  have hXslot' : ∀ t, ‖X.1 t‖ ≤ κ.slot := fun t => (hXslot t).le
  have hbox' : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (κ.radius / 2) := κ.box_inner hbox
  have hxcl : complexOrdinaryPart x ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [κ.radius_pos]) hbox')
  have hXinv : X.1 (fastPoleRatio g (fastExtension D)).inverseSlot =
      B.argument (fastPoleRatio g (fastExtension D)).inverseSlot x := by
    have hnotE : ¬ B.Early j.val (fastPoleRatio g (fastExtension D)).inverseSlot := hinvLate
    simp [hX, FlagPresentation.pointAt, hnotE]
  obtain ⟨hinvlo, hinvhi⟩ := smallNeighbour_inverse_bin g ν hν p x hbin
  rw [← hXinv] at hinvlo hinvhi
  obtain ⟨_, hhhi⟩ := smallNeighbour_inverseRatio_bounds g κ X hxcl hXslot' p hinvlo hinvhi
  have hYfacts : ∀ y ∈ Metric.ball x (c₀ / (W ^ (m + 1) * 2 ^ p)),
      (B.pointAt j.val y).2 ∈ (fastChartData A).ordinaryDomain ∧
      (B.pointAt j.val y).2 ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) ∧
      (∀ t, ‖(B.pointAt j.val y).1 t‖ ≤ 5 / 4 * κ.slot) ∧
      ‖smallInverseRatio g (fastExtension D) (B.pointAt j.val y)‖ ≤
        65 / 64 * (6 / ((g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (-3 * κ.backgroundBound))) *
          (2 : ℝ) ^ (-p) ∧
      (∀ t, ‖B.shifted j.val t y‖ ≤ K₆ * W) := by
    intro y hy
    obtain ⟨hOrd, hyb, hYX, hrel, _, hsh⟩ := hfacts y hy
    refine ⟨hOrd, hyb, fun t => ?_, ?_, hsh⟩
    · have h1 := norm_le_norm_add_norm_sub' ((B.pointAt j.val y).1 t) (X.1 t)
      have h2 := hYX t
      have h3 := hXslot' t
      linarith [κ.slot_pos]
    · have h1 := norm_le_norm_add_norm_sub' (smallInverseRatio g (fastExtension D) (B.pointAt j.val y))
        (smallInverseRatio g (fastExtension D) X)
      have h2 : ‖smallInverseRatio g (fastExtension D) X‖ ≤
          6 / ((g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (-3 * κ.backgroundBound)) * (2 : ℝ) ^ (-p) := hhhi
      calc _ ≤ ‖smallInverseRatio g (fastExtension D) X‖ + ‖smallInverseRatio g (fastExtension D) X‖ / 64 := by
            linarith
        _ = 65 / 64 * ‖smallInverseRatio g (fastExtension D) X‖ := by ring
        _ ≤ _ := by rw [mul_assoc]; gcongr
  have hwide : ∀ (q : ℤ) (y), y ∈ Metric.ball x (c₀ / (W ^ (m + 1) * 2 ^ p)) →
      B.pointAt j.val y ∈ smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true q := by
    intro q y hy
    obtain ⟨hOrd, hyb, hslots, _, _⟩ := hYfacts y hy
    exact smallNeighbour_mem_wide_true g G κ ν q _ hOrd hyb (fun t => (hslots t).trans (by linarith [κ.slot_pos]))
  set PFw := B.withRoomValue
    (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p)
    (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true p)
    (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p) (smallValue_analytic_wide G g I κ aword ν true p)
    with hPFw
  set PTw := B.withRoomValue
    (smallPresWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true (p + 1))
    (smallPresWideRoom_isOpen G g (fastChartData A) κ.cutoff κ.slot ν true (p + 1))
    (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true (p + 1))
    (smallValue_analytic_wide G g I κ aword ν true (p + 1)) with hPTw
  refine ⟨?_, ?_⟩
  · have hsubF : Metric.ball x (c₀ / (W ^ (m + 1) * 2 ^ p)) ⊆ PFw.extractDomain j.val :=
      fun y hy => ⟨(hYfacts y hy).1, hwide p y hy⟩
    have hsubT : Metric.ball x (c₀ / (W ^ (m + 1) * 2 ^ p)) ⊆ PTw.extractDomain j.val :=
      fun y hy => ⟨(hYfacts y hy).1, hwide (p + 1) y hy⟩
    exact ((PFw.analyticOnNhd_extract _ (LT.lt.le j.isLt) α).mono hsubF).sub
      ((PTw.analyticOnNhd_extract _ (LT.lt.le j.isLt) α).mono hsubT)
  · intro y hy
    obtain ⟨hOrd, hyb, hslots, hhY, hsh⟩ := hYfacts y hy
    set Y := B.pointAt j.val y with hY
    have hEF : PFw.extract j.val (LT.lt.le j.isLt) α y = ∑ β ∈ T,
        smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p) Y β *
          ∏ t, B.shifted j.val t y ^ β t :=
      PFw.extract_eq_sum _ (LT.lt.le j.isLt) α hfin y
    have hET : PTw.extract j.val (LT.lt.le j.isLt) α y = ∑ β ∈ T,
        smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true (p + 1)) Y β *
          ∏ t, B.shifted j.val t y ^ β t :=
      PTw.extract_eq_sum _ (LT.lt.le j.isLt) α hfin y
    rw [hEF, hET, ← Finset.sum_sub_distrib]
    set Q := fastGevreyDegree κ.gevrey p with hQ
    have hterm : ∀ β (hβT : β ∈ T),
        ‖smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true p) Y β *
            ∏ t, B.shifted j.val t y ^ β t -
          smallTaylorCoeff (smallValue g (fastChartData A) aword κ.cutoff κ.gevrey ν true (p + 1)) Y β *
            ∏ t, B.shifted j.val t y ^ β t‖ ≤
        M₀f β hβT * K₆' ^ (∑ t, β t) * W ^ N₁ * (1 / 2) ^ Q := by
      intro β hβT
      have hcf := hbdf β hβT p Y hOrd hyb hslots hhY
      have hprod : ‖∏ t, B.shifted j.val t y ^ β t‖ ≤ (K₆' * W) ^ (∑ t, β t) := by
        rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) fun t _ => ?_
        rw [norm_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ((hsh t).trans ?_) _
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hWpos.le
      have hNle : ∑ t, β t ≤ N₁ := Finset.single_le_sum (f := fun β => ∑ t, β t) (fun _ _ => Nat.zero_le _) hβT
      have hW1 : W ^ (∑ t, β t) ≤ W ^ N₁ := pow_le_pow_right₀ hW hNle
      have hM₀ := hM₀f β hβT
      rw [← sub_mul, norm_mul]
      calc _ ≤ M₀f β hβT * (1 / 2) ^ Q * (K₆' * W) ^ (∑ t, β t) :=
            mul_le_mul hcf hprod (norm_nonneg _) (by positivity)
        _ = M₀f β hβT * K₆' ^ (∑ t, β t) * W ^ (∑ t, β t) * (1 / 2) ^ Q := by
            rw [mul_pow]; ring
        _ ≤ M₀f β hβT * K₆' ^ (∑ t, β t) * W ^ N₁ * (1 / 2) ^ Q := by gcongr
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_attach T]
    refine (Finset.sum_le_sum fun β _ => hterm β.1 β.2).trans (le_of_eq ?_)
    rw [hKc, Finset.sum_mul, Finset.sum_mul]

end Hilbert16.MixedLayers
