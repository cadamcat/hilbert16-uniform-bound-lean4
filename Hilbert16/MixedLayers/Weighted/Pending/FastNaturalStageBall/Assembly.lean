import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleMargin
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastNaturalStageBall.DiffTaylor
import Hilbert16.MixedLayers.Weighted.Pending.FastNaturalStageBall.PointFacts
import Hilbert16.MixedLayers.Weighted.Pending.FastNaturalStageBall.PolydiscRoom
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleInverseLate
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.FastWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.MatchesFinite
/-!
# The natural-charge stage comparison on a ball: assembly

The extractions of the two stages at the band after the ratio node are finite sums over the matched multi-indices of the
Taylor coefficients of the two values at the extraction point times the powers of the extracted bases. On the natural
ball every extraction point keeps the hypotheses of the coefficient comparison (`fastNaturalBall_point_facts`) with the
ratio at most `U₀ 2^p`; the coefficient comparison at the scale `(1 + U₀ 2^p) W` (`fastValue_stage_diff_smallTaylorCoeff`)
and the bases `≤ K₆ W` give the bound, the powers of `2^p` being absorbed by halving the rate. Both extractions are
holomorphic on the ball because the extraction points lie in the wide rooms of both stages.
Source: `08-mixed.tex:664–670,707–768,1056–1137`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- A polynomial in `2^p` against an exponential, after halving the rate. -/
private theorem natBall_poly_exp (U a : ℝ) (hU : 0 ≤ U) (ha : 0 < a) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (1 + U * T) ^ N * Real.exp (-(a * T)) ≤
      ((1 + U) ^ N * 2 ^ N * (1 + (N.factorial : ℝ) * (a / 2)⁻¹ ^ N)) * Real.exp (-(a / 2 * T)) := by
  have hb : 0 < a / 2 := by positivity
  have h1 : 1 + U * T ≤ (1 + U) * (1 + T) := by nlinarith
  have h2 : (1 + T) ^ N ≤ 2 ^ N * (1 + T ^ N) := by
    rcases le_total T 1 with hT1 | hT1
    · calc (1 + T) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
        _ ≤ 2 ^ N * (1 + T ^ N) :=
          le_mul_of_one_le_right (by positivity) (by have := pow_nonneg hT N; linarith)
    · calc (1 + T) ^ N ≤ (2 * T) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
        _ = 2 ^ N * T ^ N := mul_pow _ _ _
        _ ≤ 2 ^ N * (1 + T ^ N) := by gcongr; linarith
  have h3 : T ^ N ≤ (N.factorial : ℝ) * (a / 2)⁻¹ ^ N * Real.exp (a / 2 * T) := by
    have hx := Real.pow_div_factorial_le_exp (x := a / 2 * T) (by positivity) N
    have hf : (0 : ℝ) < N.factorial := by positivity
    rw [div_le_iff₀ hf, mul_pow] at hx
    have hinv : (a / 2)⁻¹ ^ N * (a / 2) ^ N = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hb.ne', one_pow]
    calc T ^ N = (a / 2)⁻¹ ^ N * ((a / 2) ^ N * T ^ N) := by rw [← mul_assoc, hinv, one_mul]
      _ ≤ (a / 2)⁻¹ ^ N * (Real.exp (a / 2 * T) * N.factorial) := by gcongr
      _ = _ := by ring
  have he : Real.exp (-(a * T)) = Real.exp (-(a / 2 * T)) * Real.exp (-(a / 2 * T)) := by
    rw [← Real.exp_add]; ring_nf
  have he2 : Real.exp (a / 2 * T) * Real.exp (-(a / 2 * T)) = 1 := by
    rw [← Real.exp_add]; simp
  have hle1 : Real.exp (-(a / 2 * T)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hUT : 0 ≤ 1 + U * T := by positivity
  calc (1 + U * T) ^ N * Real.exp (-(a * T))
      ≤ ((1 + U) * (1 + T)) ^ N * Real.exp (-(a * T)) := by gcongr
    _ = (1 + U) ^ N * (1 + T) ^ N * Real.exp (-(a * T)) := by rw [mul_pow]
    _ ≤ (1 + U) ^ N * (2 ^ N * (1 + T ^ N)) * Real.exp (-(a * T)) := by gcongr
    _ ≤ (1 + U) ^ N * (2 ^ N * (1 + (N.factorial : ℝ) * (a / 2)⁻¹ ^ N * Real.exp (a / 2 * T))) *
          Real.exp (-(a * T)) := by gcongr
    _ = (1 + U) ^ N * 2 ^ N * (Real.exp (-(a / 2 * T)) + (N.factorial : ℝ) * (a / 2)⁻¹ ^ N *
          (Real.exp (a / 2 * T) * Real.exp (-(a / 2 * T)))) * Real.exp (-(a / 2 * T)) := by rw [he]; ring
    _ ≤ (1 + U) ^ N * 2 ^ N * (1 + (N.factorial : ℝ) * (a / 2)⁻¹ ^ N) * Real.exp (-(a / 2 * T)) := by
        rw [he2, mul_one]; gcongr

/-- The extraction does not depend on the room. -/
private theorem natBall_extract_room {E : FlagChartExtension D} (P : FlagPresentation E)
    (R₁ R₂ : Set ((Fin P.count → ℂ) × ComplexSpace n)) (h₁ : IsOpen R₁) (h₂ : IsOpen R₂)
    (v : (Fin P.count → ℂ) × ComplexSpace n → ℂ) (hv₁ : AnalyticOnNhd ℂ v R₁) (hv₂ : AnalyticOnNhd ℂ v R₂)
    (j : ℕ) (hj : j ≤ m) (α : Space j) :
    (P.withRoomValue R₁ h₁ v hv₁).extract j hj α = (P.withRoomValue R₂ h₂ v hv₂).extract j hj α := rfl

private theorem natBall_wide_true {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ) :
    fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p ⊆
      fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p := by
  intro q hq
  obtain ⟨h1, h2, h3, h4, h5, h6, _, h8⟩ := hq
  exact ⟨h1, h2, h3, h4, h5, h6, fun h => absurd h (by decide), h8⟩

private theorem natBall_zeroShift {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) (ν : ℝ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    fastSlotShift g (fastOmega S : ℝ) ν (0 : ℂ × ℂ) z = z := by
  funext t
  cases hc : ((fastSlotEquiv g).symm t).1 <;> simp [fastSlotShift, hc, fastClockShift]

set_option maxHeartbeats 1600000 in
/-- The natural-charge stage comparison on a ball (the statement of `fastPreChart_natural_ball_bound`). -/
theorem fastPreChart_natural_ball_bound_core (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (aword : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) (hnat : ∃ r : ℕ, (r : ℝ) = ν)
    (α : Space (g.ratioNode.val + 1)) :
    ∃ (K : ℝ) (a' : ℝ) (c₀ : ℝ) (N₁ : ℕ), 0 ≤ K ∧ 0 < a' ∧ 0 < c₀ ∧
      ∀ (p : ℤ) (W delta : ℝ) (x : ComplexSpace (n + k)),
        1 ≤ W → 0 < delta → delta ≤ 1 → ((fastPoleRatio g (fastExtension D)).Regular ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x) ∧
              poleRatioSector (1 / 256)
                ((fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x)) ∧
              (fastPoleLattices S ν).Separated
                ((fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x)) delta) →
              poleRatioTransverse
                ((fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt (g.ratioNode.val + 1) x)) →
              complexOrdinaryPart x ∈ κ.box →
          x ∈ ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
        (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
        (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p)
          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p))).extractDomain (g.ratioNode.val + 1) →
            x ∈ ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
        (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true p)
        (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν true p)
          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p))).extractDomain (g.ratioNode.val + 1) →
              binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
              (∀ l : Fin m, g.ratioNode.val + 1 ≤ l.val → ‖flagScales (fastExtension D) x l‖ ≤ W) →
                (∀ (t : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count), ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).shifted (g.ratioNode.val + 1) t x‖ ≤ W) →
                  AnalyticOnNhd ℂ (fun y : ComplexSpace (n + k) => ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
        (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
        (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p)
          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p))).extract (g.ratioNode.val + 1) g.ratioNode.isLt α y - ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
        (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true p)
        (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν true p)
          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p))).extract (g.ratioNode.val + 1) g.ratioNode.isLt α y)
                      (Metric.ball x (c₀ * delta / (W ^ (m + 1) * 2 ^ p))) ∧
                    ∀ y ∈ Metric.ball x (c₀ * delta / (W ^ (m + 1) * 2 ^ p)),
                      ‖((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
        (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p)
        (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν false p)
          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p))).extract (g.ratioNode.val + 1) g.ratioNode.isLt α y - ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
        (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true p)
        (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ aword ν true p)
          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p))).extract (g.ratioNode.val + 1) g.ratioNode.isLt α y‖ ≤ K * delta⁻¹ ^ N₁ * W ^ N₁ * Real.exp (-(a' * 2 ^ p)) := by
  classical
  set B := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν with hB
  obtain ⟨c₀, U₀, K₆, hc₀, hU₀, hK₆, hpts⟩ := fastNaturalBall_point_facts g Φ κ ν hν
  obtain ⟨a₀, ha₀, hdiff⟩ := fastValue_stage_diff_smallTaylorCoeff h g Φ κ aword ν hν
  obtain ⟨c₁, hc₁, hroom⟩ := fastStageDiff_polydisc_room g Φ κ ν
  have hfin := B.matches_finite (g.ratioNode.val + 1) g.ratioNode.isLt α
  set T := hfin.toFinset with hTdef
  have hTβ : ∀ β ∈ T, ∀ t, β t ≠ 0 → B.Early (g.ratioNode.val + 1) t := by
    intro β hβT t ht
    have hm : B.Matches (g.ratioNode.val + 1) g.ratioNode.isLt α β := (Set.Finite.mem_toFinset hfin).mp hβT
    by_contra hE
    exact ht (hm.1 t hE)
  have key := fun β (hβT : β ∈ T) => hdiff β (hTβ β hβT)
  choose M₀f N₀f hM₀f hbdf using key
  set K₆' : ℝ := max 1 K₆ with hK₆'
  have hK₆'1 : 1 ≤ K₆' := le_max_left _ _
  set Kx : ℕ → ℝ := fun N => (1 + U₀) ^ N * 2 ^ N * (1 + (N.factorial : ℝ) * (a₀ / 2)⁻¹ ^ N) with hKx
  have hKx0 : ∀ N, 0 ≤ Kx N := fun N => by simp only [hKx]; positivity
  set N₁ : ℕ := ∑ β ∈ T.attach, (N₀f β.1 β.2 + ∑ t, β.1 t) with hN₁
  set Kc : ℝ := ∑ β ∈ T.attach, M₀f β.1 β.2 * 2 ^ N₀f β.1 β.2 * Kx (N₀f β.1 β.2) * K₆' ^ (∑ t, β.1 t)
    with hKc
  have hKc0 : 0 ≤ Kc := Finset.sum_nonneg fun β _ => by
    have := hM₀f β.1 β.2; have := hKx0 (N₀f β.1 β.2); positivity
  refine ⟨Kc, a₀ / 2, c₀, N₁, hKc0, by positivity, hc₀, ?_⟩
  intro p W delta x hW hdelta hdelta1 hpole _htrans hbox hxF _hxT hbin hscale hshift
  obtain ⟨_hreg, hsec, hsep⟩ := hpole
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  set Tp : ℝ := (2 : ℝ) ^ p with hTp
  have hTp0 : 0 < Tp := by positivity
  set W' : ℝ := (1 + U₀ * Tp) * W with hW'
  have hW'1 : 1 ≤ W' := by
    have : 1 ≤ 1 + U₀ * Tp := by have := mul_pos hU₀ hTp0; linarith
    nlinarith
  have hfacts := fun y (hy : y ∈ Metric.ball x (c₀ * delta / (W ^ (m + 1) * 2 ^ p))) =>
    hpts p W delta x hW hdelta hdelta1 hsec hsep hbox hxF.2 hbin hscale hshift y hy
  let early := B.Early (g.ratioNode.val + 1)
  let decEarly : DecidablePred early := fun t => Classical.propDecidable (early t)
  have hlate : ¬ early (fastPoleRatio g (fastExtension D)).inverseSlot := by
    intro ht
    change flagFirstIndex (B.exponent (fastPoleRatio g (fastExtension D)).inverseSlot) < g.ratioNode.val + 1 at ht
    have hh : g.ratioNode.val < flagFirstIndex (B.exponent (fastPoleRatio g (fastExtension D)).inverseSlot) :=
      fastPreChart_pole_inverse_late g ν hν
    omega
  -- the extraction points lie in the wide rooms
  have hwide : ∀ y ∈ Metric.ball x (c₀ * delta / (W ^ (m + 1) * 2 ^ p)),
      B.pointAt (g.ratioNode.val + 1) y ∈
        fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p := by
    intro y hy
    obtain ⟨hOrd, _hcb, hunit, hamp, hstate, hparam, hslots, hreg', h300, h240, hsec3, hCU, hmar, hpf, _hsh⟩ :=
      hfacts y hy
    set Y := B.pointAt (g.ratioNode.val + 1) y with hY
    have hCW : ‖(fastPoleRatio g (fastExtension D)).value Y‖ ≤ W' := by
      refine hCU.trans ?_
      have : U₀ * Tp ≤ (1 + U₀ * Tp) * W := by nlinarith [mul_pos hU₀ hTp0]
      linarith
    have hr : 0 < c₁ * (delta / 2) / W' := by positivity
    have hq := (@hroom p W' (delta / 2) hW'1 (by positivity) (by linarith) Y hOrd hunit hamp hstate hparam hslots
      hreg' h300 h240 hsec3 hCW hmar hpf early decEarly hlate Y rfl (fun t => by simpa using hr.le) 0
      (by simpa using hr)).1
    simp only [ite_self, Prod.fst_zero, Prod.snd_zero, add_zero, natBall_zeroShift] at hq
    exact hq
  -- the wide presentations
  set PFw := B.withRoomValue
    (fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
    (fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p)
    (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p) (fastValue_analytic_wide g Φ κ aword ν false p)
    with hPFw
  set PTw := B.withRoomValue
    (fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
    (fastPresWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p)
    (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true p) (fastValue_analytic_wide g Φ κ aword ν true p)
    with hPTw
  suffices hmain : AnalyticOnNhd ℂ (fun y => PFw.extract (g.ratioNode.val + 1) g.ratioNode.isLt α y -
        PTw.extract (g.ratioNode.val + 1) g.ratioNode.isLt α y) (Metric.ball x (c₀ * delta / (W ^ (m + 1) * Tp))) ∧
      ∀ y ∈ Metric.ball x (c₀ * delta / (W ^ (m + 1) * Tp)),
        ‖PFw.extract (g.ratioNode.val + 1) g.ratioNode.isLt α y -
          PTw.extract (g.ratioNode.val + 1) g.ratioNode.isLt α y‖ ≤
          Kc * delta⁻¹ ^ N₁ * W ^ N₁ * Real.exp (-(a₀ / 2 * Tp)) by exact hmain
  refine ⟨?_, ?_⟩
  · have hsubF : Metric.ball x (c₀ * delta / (W ^ (m + 1) * 2 ^ p)) ⊆ PFw.extractDomain (g.ratioNode.val + 1) :=
      fun y hy => ⟨(hfacts y hy).1, hwide y hy⟩
    have hsubT : Metric.ball x (c₀ * delta / (W ^ (m + 1) * 2 ^ p)) ⊆ PTw.extractDomain (g.ratioNode.val + 1) :=
      fun y hy => ⟨(hfacts y hy).1, natBall_wide_true g Φ κ ν p (hwide y hy)⟩
    exact ((PFw.analyticOnNhd_extract _ g.ratioNode.isLt α).mono hsubF).sub
      ((PTw.analyticOnNhd_extract _ g.ratioNode.isLt α).mono hsubT)
  · intro y hy
    obtain ⟨hOrd, _hcb, hunit, hamp, hstate, hparam, hslots, hreg', h300, h240, hsec3, hCU, hmar, hpf, hsh⟩ :=
      hfacts y hy
    set Y := B.pointAt (g.ratioNode.val + 1) y with hY
    have hCW : ‖(fastPoleRatio g (fastExtension D)).value Y‖ ≤ W' := by
      refine hCU.trans ?_
      have : U₀ * Tp ≤ (1 + U₀ * Tp) * W := by nlinarith [mul_pos hU₀ hTp0]
      linarith
    have hEarly0 : ∀ t, B.Early (g.ratioNode.val + 1) t → Y.1 t = 0 := by
      intro t ht
      simp [hY, FlagPresentation.pointAt, ht]
    have hEF : PFw.extract (g.ratioNode.val + 1) g.ratioNode.isLt α y = ∑ β ∈ T,
        smallTaylorCoeff (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p) Y β *
          ∏ t, B.shifted (g.ratioNode.val + 1) t y ^ β t :=
      PFw.extract_eq_sum _ g.ratioNode.isLt α hfin y
    have hET : PTw.extract (g.ratioNode.val + 1) g.ratioNode.isLt α y = ∑ β ∈ T,
        smallTaylorCoeff (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true p) Y β *
          ∏ t, B.shifted (g.ratioNode.val + 1) t y ^ β t :=
      PTw.extract_eq_sum _ g.ratioNode.isLt α hfin y
    rw [hEF, hET, ← Finset.sum_sub_distrib]
    have hd1 : 1 ≤ delta⁻¹ := (one_le_inv₀ hdelta).mpr hdelta1
    have hterm : ∀ β (hβT : β ∈ T),
        ‖smallTaylorCoeff (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν false p) Y β *
            ∏ t, B.shifted (g.ratioNode.val + 1) t y ^ β t -
          smallTaylorCoeff (fastValue g (fastChartData A) Φ aword κ.cutoff κ.gevrey ν true p) Y β *
            ∏ t, B.shifted (g.ratioNode.val + 1) t y ^ β t‖ ≤
        M₀f β hβT * 2 ^ N₀f β hβT * Kx (N₀f β hβT) * K₆' ^ (∑ t, β t) *
          delta⁻¹ ^ N₁ * W ^ N₁ * Real.exp (-(a₀ / 2 * 2 ^ p)) := by
      intro β hβT
      have hc := hbdf β hβT p W' (delta / 2) hW'1 (by positivity) (by linarith) Y hOrd hunit hamp hstate hparam
        hslots hEarly0 hreg' h300 h240 hsec3 hCW hmar hpf
      set N₀ := N₀f β hβT
      set M₀ := M₀f β hβT
      have hM₀ := hM₀f β hβT
      have hprod : ‖∏ t, B.shifted (g.ratioNode.val + 1) t y ^ β t‖ ≤ (K₆' * W) ^ (∑ t, β t) := by
        rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) fun t _ => ?_
        rw [norm_pow]
        refine pow_le_pow_left₀ (norm_nonneg _) ((hsh t).trans ?_) _
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hWpos.le
      have hNle : N₀ + ∑ t, β t ≤ N₁ := by
        have := Finset.single_le_sum (f := fun β : T => N₀f β.1 β.2 + ∑ t, β.1 t) (fun _ _ => Nat.zero_le _)
          (Finset.mem_attach T ⟨β, hβT⟩)
        simpa [hN₁] using this
      have hW1 : W ^ (N₀ + ∑ t, β t) ≤ W ^ N₁ := pow_le_pow_right₀ hW hNle
      have hd2 : delta⁻¹ ^ N₀ ≤ delta⁻¹ ^ N₁ := pow_le_pow_right₀ hd1 (le_trans (Nat.le_add_right _ _) hNle)
      have hexp := natBall_poly_exp U₀ a₀ hU₀.le ha₀ N₀ hTp0.le
      rw [← sub_mul, norm_mul]
      have hW'pow : W' ^ N₀ = (1 + U₀ * Tp) ^ N₀ * W ^ N₀ := by rw [hW', mul_pow]
      have hδ2 : (delta / 2)⁻¹ ^ N₀ = 2 ^ N₀ * delta⁻¹ ^ N₀ := by
        rw [inv_div, div_eq_mul_inv, mul_pow]
      have hK6W : (K₆' * W) ^ (∑ t, β t) = K₆' ^ (∑ t, β t) * W ^ (∑ t, β t) := mul_pow _ _ _
      calc _ ≤ M₀ * W' ^ N₀ * (delta / 2)⁻¹ ^ N₀ * Real.exp (-(a₀ * 2 ^ p)) * (K₆' * W) ^ (∑ t, β t) :=
            mul_le_mul hc hprod (norm_nonneg _) (by positivity)
        _ = M₀ * 2 ^ N₀ * K₆' ^ (∑ t, β t) * delta⁻¹ ^ N₀ * W ^ (N₀ + ∑ t, β t) *
              ((1 + U₀ * Tp) ^ N₀ * Real.exp (-(a₀ * Tp))) := by
            rw [hW'pow, hδ2, hK6W, pow_add]; ring
        _ ≤ M₀ * 2 ^ N₀ * K₆' ^ (∑ t, β t) * delta⁻¹ ^ N₁ * W ^ N₁ *
              (Kx N₀ * Real.exp (-(a₀ / 2 * Tp))) := by
            gcongr
        _ = _ := by ring
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_attach T]
    refine (Finset.sum_le_sum fun β _ => hterm β.1 β.2).trans (le_of_eq ?_)
    rw [hKc, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]

end Hilbert16.MixedLayers
