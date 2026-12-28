import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalGrowthCorrectionClock
import Hilbert16.CleanRoom.Calculus.TerminalGrowthGeometryClock
import Hilbert16.CleanRoom.Calculus.TerminalGrowthLevelsClock
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.InnerMaximum
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.Pending.CoshBarrier
import Hilbert16.Separation.Pending.InnerBarrierMaximum
import Hilbert16.Separation.Pending.InnerGoodBandPiece
import Hilbert16.Separation.Pending.InnerGoodImBound
import Hilbert16.Separation.Pending.InnerGoodProxyDomain
import Hilbert16.Separation.Pending.InnerGoodSlab
import Hilbert16.Separation.Pending.InnerLateralGrowth
import Hilbert16.Separation.Pending.InnerSafeBox
import Hilbert16.Separation.Pending.OuterCoupledGrowth
import Hilbert16.Separation.Pending.ReferenceBackstep
import Hilbert16.Separation.ProxyGrowth
import Hilbert16.Separation.UniformFamilies
/-! # The inner maximum principles with bounded clocks

The growth and safe-column estimates read their sources on common rays
before the points of comparison. The clock values grow only by the widths
of those rays, while the error and coefficient constants affect the
absolute thresholds.
Source: `03-separation.tex:450–500,1376–1394`; `04-calculus.tex:59–72`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

open private entering_eq_exceptional uniform_entering_speed
  from Hilbert16.Separation.Pending.InnerSafeBox

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}

set_option maxHeartbeats 10000000 in
/-- The inner growth estimate adds the prescribed safe-ray width to its clock allowance. -/
theorem innerLevelGrowth_within_of_prior_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p) {c : ℝ} (hc : 0 < c)
    (rate : ReferenceRateBelow A c) {S₀ v vPrior : ℝ} (hprior : InnerPriorGrowthAtClock G (Q.inner_proxies hp) q S₀ vPrior)
    (nonneg : 0 ≤ v) (proxyClock : ClockValuesAtMost (Q.inner_proxies hp).far.threshold v)
    (controlClock : ClockValuesAtMost Q.far.threshold v) (boundsClock : ClockValuesAtMost G.bounds.threshold v) :
    InnerLevelGrowthAtClock G (Q.inner_proxies hp) q hq
      (S₀ + 3 * (Q.inner_proxies hp).offset + 5 + c * Real.log 3 + |R.safeIntervalLength|)
      (max vPrior (v + 1) + (c * Real.log 3 + |R.safeIntervalLength| + 1) + 1) := by
  set M := Q.inner_proxies hp with hMdef
  set r := innerNext p q hq with hrdef
  obtain ⟨K₀, s₀, Hp, hK₀, hs₀, hs₀le, priorClock, hHp, hP1, hP2⟩ := hprior
  obtain ⟨K₁, s₁, Hl, hK₁, hs₁, hs₁le, lateralClock, hHl, hlat⟩ :=
    inner_lateral_growth_within_clockWithin G Q hp q hq proxyClock
  obtain ⟨sc, Hc, hsc, hscle, correctionClock, hHc, hcorr⟩ :=
    inner_cauchy_correction_within_clockWithin G Q hp q hq K₁ hK₁.le proxyClock controlClock boundsClock
  rw [max_eq_left nonneg, max_self, max_self] at correctionClock
  obtain ⟨a₀, s₃, Ha, ha₀, hs₃, hs₃le, angleClock, hHa, hang⟩ :=
    inner_barrier_angle_of_proxies_within_clockWithin G Q hp q hq proxyClock
  have hscle' : sc ≤ M.offset + 1 := hscle
  have hs₃le' : s₃ ≤ M.offset + 1 := hs₃le
  obtain ⟨Hr, realClock, hHr, hreal⟩ := inner_proxy_real_parts_clockWithin G Q hp q hq proxyClock
  -- the fixed backstep at the lower rate constant `c` multiplies the reference logarithm by three
  set sB := c * Real.log 3 with hsBdef
  have hsB : 0 ≤ sB := mul_nonneg hc.le (Real.log_nonneg (by norm_num))
  have hback := reference_backstep_of_rate A hc rate q 3 (by norm_num)
  set L := R.safeIntervalLength with hLdef
  -- the window reaches the fixed width `W` before the point; every threshold read there holds on it
  set W := sB + |L| + 1 with hWdef
  obtain ⟨Hp', HpClock', hHp', hrayP⟩ := exists_ray_threshold_clockWithin Q hp Hp hHp W priorClock
  obtain ⟨Hl', HlClock', hHl', hrayL⟩ := exists_ray_threshold_clockWithin Q hp Hl hHl W lateralClock
  obtain ⟨Hc', HcClock', hHc', hrayC⟩ := exists_ray_threshold_clockWithin Q hp Hc hHc W correctionClock
  obtain ⟨Ha', HaClock', hHa', hrayA⟩ := exists_ray_threshold_clockWithin Q hp Ha hHa W angleClock
  obtain ⟨Hr', HrClock', hHr', hrayR⟩ := exists_ray_threshold_clockWithin Q hp Hr hHr W realClock
  obtain ⟨HG', HGClock', hHG', hrayG⟩ := exists_ray_threshold_clockWithin Q hp G.bounds.threshold
    G.bounds.threshold_expressions W boundsClock
  -- the cut of the proxies, one unit before the window
  let Hm : RateThreshold m := farAt p M.far.threshold M.position (W + 1)
  have hHm : ∀ e ∈ Hm.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 :=
    farAt_gate p M.far.expressions _ _
  have hoff := M.offset_nonnegative
  set S := s₀ + s₁ + sc + s₃ + M.offset + 1 with hSdef
  set A₀ := 4 * K₀ + 1 with hA₀def
  have hA₀ : 0 ≤ A₀ := by positivity
  let vOut := max vPrior (v + 1) + W + 1
  have priorLe : vPrior ≤ max vPrior (v + 1) := le_max_left _ _
  have proxyLe : v + 1 ≤ max vPrior (v + 1) := le_max_right _ _
  have ccP := HpClock'.mono (show vPrior + W ≤ vOut by dsimp [vOut]; linarith)
  have ccL := HlClock'.mono (show v + W ≤ vOut by dsimp [vOut]; linarith)
  have ccC := HcClock'.mono (show v + W ≤ vOut by dsimp [vOut]; linarith)
  have ccA := HaClock'.mono (show v + 1 + W ≤ vOut by dsimp [vOut]; linarith)
  have ccR := HrClock'.mono (show v + W ≤ vOut by dsimp [vOut]; linarith)
  have ccG := HGClock'.mono (show v + W ≤ vOut by dsimp [vOut]; linarith)
  have ccM : ClockValuesAtMost Hm vOut :=
    (clockValuesAtMost_farAt proxyClock).mono (by dsimp [vOut]; linarith)
  have clockAll := clockValuesAtMost_append_same
    (clockValuesAtMost_append_same
      (clockValuesAtMost_append_same (clockValuesAtMost_append_same
        (clockValuesAtMost_append_same (clockValuesAtMost_append_same ccP ccL) ccC) ccA) ccR) ccG) ccM
  refine ⟨2 * K₁ + 2 + 8 * A₀, S + sB + |L| + 1,
    ⟨Hp'.comparisons ++ Hl'.comparisons ++ Hc'.comparisons ++ Ha'.comparisons ++ Hr'.comparisons ++
      HG'.comparisons ++ Hm.comparisons⟩, by positivity, by positivity,
    by rw [hSdef]; linarith,
    clockAll,
    gate_append (gate_append (gate_append (gate_append (gate_append (gate_append hHp' hHl') hHc') hHa')
      hHr') hHG') hHm,
    ?_⟩
  intro i z₀ hz₀ hre₀ hready₀
  have hstart₀ : (A.test i).path.start < z₀.re :=
    (A.test i).geometry.path_start.trans_lt hz₀.1
  have hPw := hrayP i z₀.re (ready_of_subset (fun e he => by simp [he]) hready₀) hstart₀
  have hLw := hrayL i z₀.re (ready_of_subset (fun e he => by simp [he]) hready₀) hstart₀
  have hCw := hrayC i z₀.re (ready_of_subset (fun e he => by simp [he]) hready₀) hstart₀
  have hAw := hrayA i z₀.re (ready_of_subset (fun e he => by simp [he]) hready₀) hstart₀
  have hRw := hrayR i z₀.re (ready_of_subset (fun e he => by simp [he]) hready₀) hstart₀
  have hGw := hrayG i z₀.re (ready_of_subset (fun e he => by simp [he]) hready₀) hstart₀
  have hcut₀ : Hm.Ready (A.test i).path z₀.re := ready_of_subset (fun e he => by simp [he]) hready₀
  set geom := (A.test i).geometry with hgeom
  set D := (A.test i).path.exceptional q with hDdef
  have hD : 0 ≤ D := exceptional_nonneg q
  have hcw : geom.commonStart = (A.test i).workingAnchor - R.backstep :=
    (A.test i).geometry_backstep
  have hSnn : 0 ≤ S := by positivity
  -- the safe left column, in the window
  set a := z₀.re - sB - |L| - 1 with hadef
  have haS : (A.test i).workingAnchor - R.backstep + S ≤ a := by
    simp only [hadef]; linarith
  have hstart_a : (A.test i).geometry.commonStart < a := by
    have := geom.path_start; linarith
  have haW : z₀.re - W ≤ a := by simp only [hadef, hWdef]; linarith
  obtain ⟨ub, hub, hsafe⟩ := G.bounds.safe_columns i a hstart_a (fun u hu =>
    hGw u (by linarith [hu.1]) (by linarith [hu.1]))
  have hubS : (A.test i).workingAnchor - R.backstep + S ≤ ub := haS.trans hub.1
  have hub_lt : ub + sB + 1 ≤ z₀.re := by
    have := hub.2; have := le_abs_self L; linarith
  have hstart_ub : geom.commonStart < ub := by linarith
  set U := innerGoodDomain geom q ∩ {w : ℂ | ub < w.re} with hUdef
  obtain ⟨hclU, hfrU⟩ := innerGoodDomain_slab_closure geom q hstart_ub
  set V := innerProxyDomain geom q ∩
    {w : ℂ | (A.test i).workingAnchor - R.backstep + M.offset < w.re ∧ M.position < w.re ∧
      ∀ e ∈ M.far.threshold.comparisons, e.1 = RateExpression.sinceAnchor →
        (A.test i).path.anchor + e.2 < w.re} with hVdef
  have hVopen : IsOpen V :=
    (innerProxyDomain_isOpen geom q).inter (isOpen_proxyCut _ _ _ _)
  -- facts on the closure
  have hcl : ∀ w ∈ closure U, ub ≤ w.re ∧
      (∀ sign, signedHeight sign w ≤ (geom.room sign q).good w.re) ∧
      (A.test i).workingAnchor - R.backstep + S ≤ w.re ∧ w ∈ V ∧
        w ∈ fullCoupledDomain geom p := by
    intro w hw
    obtain ⟨hwub, hwh⟩ := hclU w hw
    have hws : geom.commonStart < w.re := by linarith
    obtain ⟨hprox, -⟩ := innerGood_mem_proxyDomain geom q hws hwh
    obtain ⟨sign, j, -, -, -, -, hcd⟩ := innerGood_band_piece geom q p hq hws hwh
    have hcut := farAt_lt hcut₀ hstart₀ (show z₀.re - (W + 1) < w.re by linarith [hub.1, haW])
    exact ⟨hwub, hwh, by linarith, ⟨hprox, by
      show (A.test i).workingAnchor - R.backstep + M.offset < w.re; linarith, hcut.1, hcut.2⟩,
      ⟨sign, hcd⟩⟩
  have hUcl : U ⊆ closure U := subset_closure
  have hclV : closure U ⊆ V := fun w hw => (hcl w hw).2.2.2.1
  have hclF : closure U ⊆ fullCoupledDomain geom p := fun w hw => (hcl w hw).2.2.2.2
  have hdr : DifferentiableOn ℂ (M.scale i r) V :=
    M.scale_holomorphic i q r hq (Or.inr rfl)
  have hdq : DifferentiableOn ℂ (M.scale i q) V := M.scale_holomorphic i q q hq (Or.inl rfl)
  have hdL : DifferentiableOn ℂ (M.logarithm i q) V := M.logarithm_holomorphic i q hq
  have hGc : ContinuousOn (fullCoupledValue G i) (closure U) :=
    continuousOn_fullCoupledValue_closure Q i hclF fun w hw =>
      ⟨by linarith [(hcl w hw).2.2.1],
        hGw w.re (by linarith [(hcl w hw).1, hub.1]) (by linarith [(hcl w hw).1])⟩
  obtain ⟨T, hTc, hTb, hTd⟩ := hcorr i ub (by linarith) (hCw ub (by linarith [hub.1]) (by linarith))
  set h : ℂ → ℂ := fun w => fullCoupledValue G i w *
    Complex.exp (-(K₁ : ℂ) * M.scale i r w) - T w with hhdef
  have hh : DiffContOnCl ℂ h U := ⟨hTd, (hGc.mul ((Complex.continuous_exp.comp_continuousOn
    ((continuousOn_const.mul (hdr.continuousOn.mono hclV))))) ).sub hTc.continuousOn⟩
  have hZ : DiffContOnCl ℂ (M.scale i q) U :=
    ⟨hdq.mono (hUcl.trans hclV), hdq.continuousOn.mono hclV⟩
  have hL : DiffContOnCl ℂ (M.logarithm i q) U :=
    ⟨hdL.mono (hUcl.trans hclV), hdL.continuousOn.mono hclV⟩
  set f := (A.test i).path.referenceLog q with hfdef
  set fb := f ub with hfbdef
  have hfb1 : 1 ≤ Real.exp fb := Real.one_le_exp
    (le_of_lt (lt_trans zero_lt_one (geom.reference_positive true q q ub
      (by rw [geom.common_start]; exact hstart_ub))))
  -- pointwise data on the closure
  have hangw : ∀ w ∈ closure U, |(M.logarithm i q w).im| < Real.pi / 2 ∧
      |(M.logarithm i q w).re - f w.re| ≤ 1 ∧
      Real.exp (a₀ * w.re) / 2 * (M.scale i q w).re ≤
        (M.scale i q w * Complex.exp ((a₀ : ℂ) * w)).re := fun w hw =>
    hang i w (by linarith [(hcl w hw).2.2.1])
      (hAw w.re (by linarith [(hcl w hw).1, hub.1]) (by linarith [(hcl w hw).1])) (hcl w hw).2.1
  have hrealw : ∀ w ∈ closure U, 1 ≤ (M.scale i q w).re ∧ 1 ≤ (M.scale i r w).re :=
    fun w hw => hreal i w (by linarith [(hcl w hw).1])
      (hRw w.re (by linarith [(hcl w hw).1, hub.1]) (by linarith [(hcl w hw).1])) (hcl w hw).2.1
  have hliftw : ∀ w ∈ closure U, Complex.exp (M.logarithm i q w) = M.scale i q w :=
    fun w hw => M.lifted_identity i q w hq (hcl w hw).2.2.2.1.1 (hcl w hw).2.2.2.1.2
  -- the divisor is at most one
  have hdiv : ∀ w ∈ closure U, ‖Complex.exp (-(K₁ : ℂ) * M.scale i r w)‖ ≤ 1 := by
    intro w hw
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.mpr
    have h1 := (hrealw w hw).2
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    nlinarith
  have hhle : ∀ w ∈ closure U, ‖h w‖ ≤ ‖fullCoupledValue G i w‖ *
      ‖Complex.exp (-(K₁ : ℂ) * M.scale i r w)‖ + 1 := by
    intro w hw
    calc ‖h w‖ ≤ ‖fullCoupledValue G i w * Complex.exp (-(K₁ : ℂ) * M.scale i r w)‖ + ‖T w‖ :=
          norm_sub_le _ _
      _ ≤ _ := by rw [norm_mul]; linarith [hTb w]
  set E₀ := (A.test i).path.enteringExceptional q with hE₀def
  -- the prior growth on the closure
  have hP1cl : ∀ w ∈ closure U, logPlusNorm (fullCoupledValue G i w) ≤
      K₀ * (M.scale i q w).re + K₀ * (1 + E₀) := by
    intro w hw
    refine ContinuousWithinAt.closure_le (f := fun w => logPlusNorm (fullCoupledValue G i w))
      (g := fun w => K₀ * (M.scale i q w).re + K₀ * (1 + E₀)) hw ?_ ?_ ?_
    · exact (continuous_logPlusNorm.comp_continuousOn hGc w hw).mono hUcl
    · exact (((continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
        (hdq.continuousOn.mono hclV))).add continuousOn_const) w hw).mono hUcl
    · intro y hy
      exact hP1 i y hy.1 (by linarith [(hcl y (hUcl hy)).2.2.1])
        (hPw y.re (by linarith [(hcl y (hUcl hy)).1, hub.1]) (by linarith [(hcl y (hUcl hy)).1]))
  have hgrowth : ∀ w ∈ closure U, ‖h w‖ ≤
      Real.exp (K₀ * (M.scale i q w).re + (K₀ * (1 + E₀) + 1)) := by
    intro w hw
    have hG := norm_le_exp_of_logPlusNorm_le (hP1cl w hw)
    have hE : 0 ≤ E₀ := enteringExceptional_nonneg _ q
    have hnn : 0 ≤ K₀ * (M.scale i q w).re + K₀ * (1 + E₀) := by
      have := (hrealw w hw).1; positivity
    calc ‖h w‖ ≤ ‖fullCoupledValue G i w‖ * 1 + 1 :=
          (hhle w hw).trans (by gcongr; exact hdiv w hw)
      _ ≤ Real.exp (K₀ * (M.scale i q w).re + K₀ * (1 + E₀)) + 1 := by linarith
      _ ≤ _ := by rw [← add_assoc]; exact exp_add_one_le_exp_add_one hnn
  set Λ := K₁ * (1 + D) + 1 with hΛdef
  have hfront : ∀ w ∈ frontier U, ‖h w‖ ≤ Real.exp Λ ∨
      (w.re = ub ∧ ‖h w‖ ≤ Real.exp (A₀ * Real.exp fb)) := by
    intro w hw
    have hwcl : w ∈ closure U := frontier_subset_closure hw
    by_cases hlatw : ∃ sign, signedHeight sign w = (geom.room sign q).good w.re
    · left
      obtain ⟨sign, hsign⟩ := hlatw
      have hb := hlat i sign w (by linarith [(hcl w hwcl).2.2.1])
        (hLw w.re (by linarith [(hcl w hwcl).1, hub.1]) (by linarith [(hcl w hwcl).1])) hsign
      have hG := norm_le_exp_of_logPlusNorm_le hb
      have hdivw : ‖Complex.exp (-(K₁ : ℂ) * M.scale i r w)‖ =
          Real.exp (-(K₁ * (M.scale i r w).re)) := by
        rw [Complex.norm_exp]; congr 1
        simp [Complex.mul_re]
      have hnn : 0 ≤ K₁ * (1 + D) := by positivity
      calc ‖h w‖ ≤ ‖fullCoupledValue G i w‖ * ‖Complex.exp (-(K₁ : ℂ) * M.scale i r w)‖ + 1 :=
            hhle w hwcl
        _ ≤ Real.exp (K₁ * (M.scale i r w).re + K₁ * (1 + D)) *
              Real.exp (-(K₁ * (M.scale i r w).re)) + 1 := by
            rw [hdivw]; gcongr
        _ = Real.exp (K₁ * (1 + D)) + 1 := by
            rw [← Real.exp_add]; congr 2; ring
        _ ≤ Real.exp Λ := exp_add_one_le_exp_add_one hnn
    · right
      simp only [not_exists] at hlatw
      have hwre : w.re = ub := by
        rcases hfrU w hw with h1 | ⟨sign, h2⟩
        · exact h1
        · exact absurd h2 (hlatw sign)
      refine ⟨hwre, ?_⟩
      have hwU : w ∈ innerGoodDomain geom q := ⟨by linarith [(hcl w hwcl).1],
        fun sign => lt_of_le_of_ne ((hcl w hwcl).2.1 sign) (hlatw sign)⟩
      have hb := hP2 i ub (by linarith) (hPw ub (by linarith [hub.1]) (by linarith)) hsafe w hwU hwre
      obtain ⟨-, hXw, -⟩ := hangw w hwcl
      have hZle : (M.scale i q w).re ≤ Real.exp (fb + 1) := by
        calc (M.scale i q w).re ≤ ‖M.scale i q w‖ := Complex.re_le_norm _
          _ = Real.exp (M.logarithm i q w).re := by
              rw [← hliftw w hwcl, Complex.norm_exp]
          _ ≤ Real.exp (fb + 1) := by
              apply Real.exp_le_exp.mpr
              have := (abs_le.mp hXw).2; rw [hwre] at this; linarith
      have he : Real.exp (fb + 1) ≤ 3 * Real.exp fb := by
        rw [Real.exp_add]
        have := Real.exp_one_lt_three; have := Real.exp_pos fb; nlinarith
      have hG := norm_le_exp_of_logPlusNorm_le hb
      have hnn : 0 ≤ K₀ * (M.scale i q w).re + K₀ := by
        have := (hrealw w hwcl).1; positivity
      calc ‖h w‖ ≤ ‖fullCoupledValue G i w‖ * 1 + 1 :=
            (hhle w hwcl).trans (by gcongr; exact hdiv w hwcl)
        _ ≤ Real.exp (K₀ * (M.scale i q w).re + K₀) + 1 := by linarith
        _ ≤ Real.exp (K₀ * (M.scale i q w).re + K₀ + 1) := exp_add_one_le_exp_add_one hnn
        _ ≤ Real.exp (A₀ * Real.exp fb) := by
            apply Real.exp_le_exp.mpr
            simp only [hA₀def]
            nlinarith
  have hz₀U : z₀ ∈ U := ⟨hz₀, by show ub < z₀.re; linarith⟩
  have hmono : MonotoneOn f (Ici ub) :=
    (referenceLog_strictMonoOn geom q).monotoneOn.mono (fun x hx => lt_of_lt_of_le hstart_ub hx)
  have hmax := norm_le_of_two_barriers (f := f) (fb := fb) (B := geom.constant ^ 2)
    (c := K₀ * (1 + E₀) + 1) hh hZ hL (by positivity) hA₀ hK₀.le ha₀
    (fun w hw => (hcl w hw).1) hliftw (fun w hw => (hangw w hw).1)
    (fun w hw => (hangw w hw).2.1) hmono rfl (fun w hw => (hangw w hw).2.2)
    (fun w hw => (hrealw w hw).1)
    (fun w hw => innerGood_im_bound geom q (by linarith [(hcl w hw).1]) (hcl w hw).2.1)
    hgrowth hfront hz₀U
  -- the left barrier is bounded at the target after the backstep
  have hz₀cl : z₀ ∈ closure U := hUcl hz₀U
  have hX₀ := (abs_le.mp (hangw z₀ hz₀cl).2.1).1
  have hfz : 3 * fb ≤ f z₀.re := hback i ub z₀.re hstart_ub (by linarith)
  have hleft : 4 * A₀ * Real.exp (3 / 2 * fb) * Real.exp (-(M.logarithm i q z₀).re / 2) ≤
      8 * A₀ := by
    have h1 : Real.exp (3 / 2 * fb) * Real.exp (-(M.logarithm i q z₀).re / 2) ≤ 2 := by
      rw [← Real.exp_add]
      calc Real.exp (3 / 2 * fb + -(M.logarithm i q z₀).re / 2) ≤ Real.exp (1 / 2) :=
            Real.exp_le_exp.mpr (by linarith)
        _ ≤ 2 := by
            have := Real.exp_one_lt_three
            have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
              rw [← Real.exp_add]; norm_num
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc 4 * A₀ * Real.exp (3 / 2 * fb) * Real.exp (-(M.logarithm i q z₀).re / 2) =
          4 * A₀ * (Real.exp (3 / 2 * fb) * Real.exp (-(M.logarithm i q z₀).re / 2)) := by ring
      _ ≤ 4 * A₀ * 2 := by gcongr
      _ = 8 * A₀ := by ring
  have hhz : ‖h z₀‖ ≤ Real.exp (Λ + 8 * A₀) :=
    hmax.trans (Real.exp_le_exp.mpr (by linarith))
  -- restore the divisor and the correction
  have hR1 := (hrealw z₀ hz₀cl).2
  have hGeq : fullCoupledValue G i z₀ =
      (h z₀ + T z₀) * Complex.exp ((K₁ : ℂ) * M.scale i r z₀) := by
    simp only [hhdef, sub_add_cancel, mul_assoc, ← Complex.exp_add]
    rw [show -(K₁ : ℂ) * M.scale i r z₀ + (K₁ : ℂ) * M.scale i r z₀ = 0 by ring,
      Complex.exp_zero, mul_one]
  have hnormG : ‖fullCoupledValue G i z₀‖ ≤
      Real.exp (Λ + 8 * A₀ + 1 + K₁ * (M.scale i r z₀).re) := by
    have hnn : 0 ≤ Λ + 8 * A₀ := by positivity
    rw [hGeq, norm_mul, Complex.norm_exp]
    have hre' : ((K₁ : ℂ) * M.scale i r z₀).re = K₁ * (M.scale i r z₀).re := by
      simp [Complex.mul_re]
    rw [hre', Real.exp_add (Λ + 8 * A₀ + 1)]
    gcongr
    calc ‖h z₀ + T z₀‖ ≤ ‖h z₀‖ + ‖T z₀‖ := norm_add_le _ _
      _ ≤ Real.exp (Λ + 8 * A₀) + 1 := by linarith [hTb z₀]
      _ ≤ _ := exp_add_one_le_exp_add_one hnn
  have hlog := logPlusNorm_le_of_norm_le_exp (by positivity) hnormG
  calc logPlusNorm (fullCoupledValue G i z₀) ≤ Λ + 8 * A₀ + 1 + K₁ * (M.scale i r z₀).re := hlog
    _ ≤ (2 * K₁ + 2 + 8 * A₀) * (M.scale i r z₀).re + (2 * K₁ + 2 + 8 * A₀) * D := by
        simp only [hΛdef]
        nlinarith

set_option maxHeartbeats 10000000 in
/-- The safe box uses the estimates one unit before its column. -/
theorem innerLevelSafe_box_within_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p)
    {S_g v vGrowth : ℝ} (hgrowth : InnerLevelGrowthAtClock G (Q.inner_proxies hp) q hq S_g vGrowth)
    (nonneg : 0 ≤ v) (proxyClock : ClockValuesAtMost (Q.inner_proxies hp).far.threshold v)
    (controlClock : ClockValuesAtMost Q.far.threshold v) (boundsClock : ClockValuesAtMost G.bounds.threshold v) :
    ∃ (K s : ℝ) (Hz : RateThreshold m), 0 < K ∧ 0 ≤ s ∧ s ≤ S_g + 3 * (Q.inner_proxies hp).offset + 5 ∧
      ClockValuesAtMost Hz (max vGrowth (v + 1) + 1) ∧
      (∀ e ∈ Hz.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i u, (A.test i).workingAnchor - R.backstep + s ≤ u → Hz.Ready (A.test i).path u →
      SafeColumn (E i) G.bounds.threshold G.bounds.constant u →
      (A.test i).path.scale (innerNext p q hq) u /
          Real.rpow ((A.test i).path.referenceLog (innerNext p q hq) u)
            ((A.test i).geometry.sidePower + 3) < (A.test i).path.exceptional q →
      ∀ z ∈ innerGoodDomain (A.test i).geometry q, z.re = u →
        logPlusNorm (fullCoupledValue G i z) ≤
          K * ((Q.inner_proxies hp).scale i (innerNext p q hq) z).re := by
  set M := Q.inner_proxies hp
  set r := innerNext p q hq
  obtain ⟨K_g, s_g, Hg, hK_g, hs_g, hs_gle, growthClock, hHg, hgrowth_bound⟩ := hgrowth
  obtain ⟨K_lat, s_lat, Hl, hK_lat, hs_lat, hs_latle, lateralClock, hHl, hlat⟩ :=
    inner_lateral_safe_within_clockWithin G Q hp q hq proxyClock
  obtain ⟨_, s_ang, Ha, _, hs_ang, hs_angle, angleClock, hHa, hAng⟩ :=
    inner_barrier_angle_of_proxies_within_clockWithin G Q hp q hq proxyClock
  obtain ⟨Hr, realClock, hHr, hreal⟩ := inner_proxy_real_parts_clockWithin G Q hp q hq proxyClock
  set K₁ := max K_g K_lat
  have hK₁ : 0 < K₁ := lt_max_of_lt_left hK_g
  have hKg_le : K_g ≤ K₁ := le_max_left _ _
  have hKlat_le : K_lat ≤ K₁ := le_max_right _ _
  obtain ⟨s_corr, Hc, hs_corr, hs_corrle, correctionClock, hHc, hcorr⟩ :=
    inner_cauchy_correction_within_clockWithin G Q hp q hq K₁ hK₁.le proxyClock controlClock boundsClock
  rw [max_eq_left nonneg, max_self, max_self] at correctionClock
  -- the box lies within one unit before the column; every threshold read in it holds there
  obtain ⟨Hg', HgClock', hHg', hrayG'⟩ := exists_ray_threshold_clockWithin Q hp Hg hHg 1 growthClock
  obtain ⟨Hl', HlClock', hHl', hrayL⟩ := exists_ray_threshold_clockWithin Q hp Hl hHl 1 lateralClock
  obtain ⟨Ha', HaClock', hHa', hrayA⟩ := exists_ray_threshold_clockWithin Q hp Ha hHa 1 angleClock
  obtain ⟨Hr', HrClock', hHr', hrayR⟩ := exists_ray_threshold_clockWithin Q hp Hr hHr 1 realClock
  obtain ⟨HB', HBClock', hHB', hrayB⟩ := exists_ray_threshold_clockWithin Q hp G.bounds.threshold
    G.bounds.threshold_expressions 1 boundsClock
  obtain ⟨Hc', HcClock', hHc', hrayC⟩ := exists_ray_threshold_clockWithin Q hp Hc hHc 1 correctionClock
  -- the cut of the proxies, one unit before the column
  let Hm : RateThreshold m := farAt p M.far.threshold M.position 1
  have hHm : ∀ e ∈ Hm.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 :=
    farAt_gate p M.far.expressions _ _
  set C₁ : ℝ := R.collarWindowConstant
  have hC₁ : 2 ≤ C₁ := Q.collar_window hp
  have hC₁pos : 0 < C₁ := by linarith
  set Mconst : ℝ := C₁ * A.commonBound * Real.exp A.startFloor
  have hMconst : 0 < Mconst := by
    have := A.commonBound_positive
    have := Real.exp_pos A.startFloor
    positivity
  set D₁ : ℝ := max A.commonBound (max (Real.exp 2) (max (4 * Mconst) 2))
  have hD₁pos : 0 < D₁ := by
    dsimp [D₁]
    exact lt_max_of_lt_left A.commonBound_positive
  set κ : ℝ := 1 / 2
  have hκ0 : 0 < κ := by norm_num [κ]
  have hκ1 : κ < 1 := by norm_num [κ]
  set θ : ℝ := κ * (Real.pi / 2)
  have hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor
    · dsimp [θ, κ]; nlinarith [Real.pi_pos]
    · dsimp [θ, κ]; nlinarith [Real.pi_pos]
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
  set Cextra : ℝ := 2 * Real.exp 1 * Real.cosh κ / Real.cos θ
  have hCextra : 0 < Cextra := by
    have := Real.cosh_pos κ
    have := Real.exp_pos (1 : ℝ)
    exact div_pos (by nlinarith) hcos
  have hoff : 0 ≤ M.offset := M.offset_nonnegative
  set s₀ : ℝ := s_g + s_lat + s_corr + s_ang + M.offset + 1
  set s : ℝ := s₀ + 1
  set K : ℝ := max (K₁ * (1 + D₁)) (K₁ * (2 + Cextra) + 2)
  have hKpos : 0 < K := by
    have : 0 < K₁ * (1 + D₁) := by positivity
    exact lt_max_of_lt_left this
  have hsnonneg : 0 ≤ s := by positivity
  let vOut := max vGrowth (v + 1) + 1
  have growthLe : vGrowth ≤ max vGrowth (v + 1) := le_max_left _ _
  have proxyLe : v + 1 ≤ max vGrowth (v + 1) := le_max_right _ _
  have ccG := HgClock'.mono (show vGrowth + 1 ≤ vOut by dsimp [vOut]; linarith)
  have ccL := HlClock'.mono (show v + 1 ≤ vOut by dsimp [vOut]; linarith)
  have ccA := HaClock'.mono (show v + 1 + 1 ≤ vOut by dsimp [vOut]; linarith)
  have ccR := HrClock'.mono (show v + 1 ≤ vOut by dsimp [vOut]; linarith)
  have ccB := HBClock'.mono (show v + 1 ≤ vOut by dsimp [vOut]; linarith)
  have ccC := HcClock'.mono (show v + 1 ≤ vOut by dsimp [vOut]; linarith)
  have ccM : ClockValuesAtMost Hm vOut :=
    (clockValuesAtMost_farAt proxyClock).mono (by dsimp [vOut]; linarith)
  have clockAll := clockValuesAtMost_append_same
    (clockValuesAtMost_append_same
      (clockValuesAtMost_append_same (clockValuesAtMost_append_same
        (clockValuesAtMost_append_same (clockValuesAtMost_append_same ccG ccL) ccA) ccR) ccB) ccC) ccM
  refine ⟨K, s, ⟨Hg'.comparisons ++ Hl'.comparisons ++ Ha'.comparisons ++ Hr'.comparisons ++
      HB'.comparisons ++ Hc'.comparisons ++ Hm.comparisons⟩, hKpos, hsnonneg,
    (by
      have h₁ : s_corr ≤ M.offset + 1 := hs_corrle
      have h₂ : s_ang ≤ M.offset + 1 := hs_angle
      have e : s = s_g + s_lat + s_corr + s_ang + M.offset + 1 + 1 := rfl
      linarith),
    clockAll,
    gate_append (gate_append (gate_append (gate_append (gate_append (gate_append hHg' hHl') hHa') hHr')
      hHB') hHc') hHm,
    ?_⟩
  intro i u hu hzr hsafe hentering z hz hzu
  set geom := (A.test i).geometry
  set w₀ : ℝ := (A.test i).workingAnchor - R.backstep
  have hcw : geom.commonStart = w₀ := (A.test i).geometry_backstep
  have hcu : geom.commonStart < u := by
    rw [hcw]
    dsimp [s, s₀] at hu
    linarith [hs_g, hs_lat, hs_corr, hs_ang, M.offset_nonnegative]
  have hstartU : (A.test i).path.start < u := geom.path_start.trans_lt hcu
  have hGw := hrayG' i u (ready_of_subset (fun e he => by simp [he]) hzr) hstartU
  have hLw := hrayL i u (ready_of_subset (fun e he => by simp [he]) hzr) hstartU
  have hAw := hrayA i u (ready_of_subset (fun e he => by simp [he]) hzr) hstartU
  have hRw := hrayR i u (ready_of_subset (fun e he => by simp [he]) hzr) hstartU
  have hBw := hrayB i u (ready_of_subset (fun e he => by simp [he]) hzr) hstartU
  have hCw := hrayC i u (ready_of_subset (fun e he => by simp [he]) hzr) hstartU
  have hcutU : Hm.Ready (A.test i).path u := ready_of_subset (fun e he => by simp [he]) hzr
  set D : ℝ := (A.test i).path.exceptional q
  have hDnn : 0 ≤ D := exceptional_nonneg q
  set f : ℝ → ℝ := (A.test i).path.referenceLog q
  by_cases hDsmall : D ≤ D₁
  · have hheights : ∀ sign, signedHeight sign z ≤ (geom.room sign q).good z.re :=
      fun sign => (hz.2 sign).le
    have hsg_le : w₀ + s_g ≤ z.re := by
      rw [hzu]
      dsimp [s, s₀] at hu
      linarith [hs_g, hs_lat, hs_corr, hs_ang, hoff]
    have hRe1 : (1 : ℝ) ≤ (M.scale i r z).re :=
      (hreal i z (by rw [hzu]; exact hcu)
        (hRw z.re (by rw [hzu]; linarith) (by rw [hzu]; exact hcu.le)) hheights).2
    have hRe0 : 0 ≤ (M.scale i r z).re := le_trans zero_le_one hRe1
    have hg := hgrowth_bound i z hz hsg_le
      (hGw z.re (by rw [hzu]; linarith) (by rw [hzu]; exact hcu.le))
    have hKsmall : K_g * (1 + D₁) ≤ K := by
      have h1 : 0 ≤ 1 + D₁ := by linarith
      exact (mul_le_mul_of_nonneg_right hKg_le h1).trans (le_max_left _ _)
    have hDle : K_g * D ≤ K_g * D₁ := mul_le_mul_of_nonneg_left hDsmall hK_g.le
    have habsorb : K_g * D₁ ≤ K_g * D₁ * (M.scale i r z).re := by
      have := mul_le_mul_of_nonneg_left hRe1 (mul_nonneg hK_g.le hD₁pos.le)
      simpa using this
    calc logPlusNorm (fullCoupledValue G i z)
        ≤ K_g * (M.scale i r z).re + K_g * D := hg
      _ ≤ K_g * (M.scale i r z).re + K_g * D₁ := add_le_add le_rfl hDle
      _ ≤ K_g * (M.scale i r z).re + K_g * D₁ * (M.scale i r z).re := add_le_add le_rfl habsorb
      _ = K_g * (1 + D₁) * (M.scale i r z).re := by ring
      _ ≤ K * (M.scale i r z).re := mul_le_mul_of_nonneg_right hKsmall hRe0
  · have hDbig : D₁ < D := lt_of_not_ge hDsmall
    dsimp [D₁] at hDbig
    have hDb : A.commonBound < D := lt_of_le_of_lt (le_max_left _ _) hDbig
    have hDtail : max (Real.exp 2) (max (4 * Mconst) 2) < D :=
      lt_of_le_of_lt (le_max_right _ _) hDbig
    have hDexp : Real.exp 2 < D := lt_of_le_of_lt (le_max_left _ _) hDtail
    have hDtail2 : max (4 * Mconst) 2 < D := lt_of_le_of_lt (le_max_right _ _) hDtail
    have hD4 : 4 * Mconst < D := lt_of_le_of_lt (le_max_left _ _) hDtail2
    have hD2 : (2 : ℝ) < D := lt_of_le_of_lt (le_max_right _ _) hDtail2
    have hloggt : 2 < Real.log (2 + D) := by
      have hlt : Real.log (Real.exp 2) < Real.log (2 + D) :=
        Real.log_lt_log (Real.exp_pos 2) (by linarith)
      simpa [Real.log_exp] using hlt
    have hClog : 4 < C₁ * Real.log (2 + D) := by
      have hlogpos : 0 ≤ Real.log (2 + D) := by linarith
      have hmul : 2 * Real.log (2 + D) ≤ C₁ * Real.log (2 + D) :=
        mul_le_mul_of_nonneg_right hC₁ hlogpos
      exact (by linarith : (4 : ℝ) < 2 * Real.log (2 + D)).trans_le hmul
    have hlog_le : Real.log (2 + D) ≤ 1 + D := by
      have h := Real.log_le_sub_one_of_pos (show 0 < 2 + D by linarith)
      linarith
    have hquad : D ^ 2 / 2 ≤ Real.exp D := by
      have hq := Real.quadratic_le_exp_of_nonneg (x := D) hDnn
      linarith
    have h1D : 1 + D ≤ 2 * D := by linarith
    have hstep : Mconst * (1 + D) ≤ D ^ 2 / 2 := by
      have h4 : 4 * Mconst ≤ D := hD4.le
      have hDpos : 0 < D := by linarith
      have hmul : 4 * Mconst * D ≤ D * D := mul_le_mul_of_nonneg_right h4 hDpos.le
      have hhalf : 2 * Mconst * D ≤ D ^ 2 / 2 := by
        have hmul4 : (2 * Mconst * D) * 2 ≤ D ^ 2 := by
          calc (2 * Mconst * D) * 2 = 4 * Mconst * D := by ring
            _ ≤ D * D := hmul
            _ = D ^ 2 := by ring
        exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hmul4
      calc Mconst * (1 + D) ≤ Mconst * (2 * D) := mul_le_mul_of_nonneg_left h1D hMconst.le
        _ = 2 * Mconst * D := by ring
        _ ≤ D ^ 2 / 2 := hhalf
    have hMlog : Mconst * Real.log (2 + D) ≤ Real.exp D := by
      calc Mconst * Real.log (2 + D) ≤ Mconst * (1 + D) :=
          mul_le_mul_of_nonneg_left hlog_le hMconst.le
        _ ≤ D ^ 2 / 2 := hstep
        _ ≤ Real.exp D := hquad
    set ρ : ℝ := Real.exp (D - A.startFloor) / A.commonBound with hρdef
    have hρlog : C₁ * Real.log (2 + D) ≤ ρ := by
      have hgoal : C₁ * Real.log (2 + D) * A.commonBound * Real.exp A.startFloor ≤
          Real.exp D := by
        calc C₁ * Real.log (2 + D) * A.commonBound * Real.exp A.startFloor
            = Mconst * Real.log (2 + D) := by simp only [Mconst]; ring
          _ ≤ Real.exp D := hMlog
      rw [hρdef, Real.exp_sub]
      apply (le_div_iff₀ A.commonBound_positive).mpr
      apply (le_div_iff₀ (Real.exp_pos A.startFloor)).mpr
      simpa [mul_assoc] using hgoal
    set Rb : ℝ := C₁ * Real.log (2 + D) - 2
    set Rf : ℝ := C₁ * Real.log (2 + D) - 1
    have hRb : 0 < Rb := by dsimp [Rb]; linarith
    have hRf : 0 < Rf := by dsimp [Rf]; linarith
    have hρRf : Rf < ρ := by dsimp [Rf]; linarith
    have hrpos : 0 < r.val := by dsimp [r, innerNext]; omega
    have hpred : (⟨r.val - 1, by omega⟩ : Fin m) = q := by
      apply Fin.ext
      simp [r, innerNext]
    have hentEq : (A.test i).path.enteringExceptional r = D :=
      entering_eq_exceptional (A.test i).path q r (by simp [r, innerNext])
    have hrate : ∀ v, geom.commonStart < v → ρ ≤ (A.test i).path.rate q v := by
      intro v hv
      have hspeed := uniform_entering_speed i true r hrpos v hv (by rwa [hentEq])
      rw [hentEq, hpred, ← hρdef] at hspeed
      exact hspeed
    -- the left end of the box: past the fixed widths after the start, one unit before the column
    set u₀ : ℝ := max (w₀ + s₀) (u - 1)
    have hu₀₁ : w₀ + s₀ ≤ u₀ := le_max_left _ _
    have hu₀₂ : u - 1 ≤ u₀ := le_max_right _ _
    have hu₀lt : geom.commonStart < u₀ := by
      have h₀ : w₀ + s₀ ≤ u₀ := hu₀₁
      dsimp [s₀] at h₀
      linarith [hs_g, hs_lat, hs_corr, hs_ang, hoff, hcw]
    have hu_gap : u₀ + 1 ≤ u := by
      have h₁ : w₀ + s₀ + 1 ≤ u := by dsimp [s] at hu; linarith
      have h₂ : u₀ ≤ u - 1 := max_le (by linarith) le_rfl
      linarith
    have hpast {t : ℝ} (ht : u₀ ≤ t) :
        w₀ + s_g ≤ t ∧ w₀ + s_lat ≤ t ∧
        w₀ + s_ang ≤ t ∧ geom.commonStart < t ∧
        w₀ + M.offset < t := by
      have ht' : w₀ + s₀ ≤ t := hu₀₁.trans ht
      dsimp [s₀] at ht'
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith [ht', hs_g, hs_lat, hs_corr, hs_ang, hoff, hcw]
    have hpastR {t : ℝ} (ht : u₀ ≤ t) : u - 1 ≤ t ∧ geom.commonStart ≤ t ∧ w₀ ≤ t := by
      have ht' : w₀ + s₀ ≤ t := hu₀₁.trans ht
      dsimp [s₀] at ht'
      refine ⟨by linarith, ?_, ?_⟩ <;> linarith [ht', hs_g, hs_lat, hs_corr, hs_ang, hoff, hcw]
    have hcorr_le : w₀ + s_corr ≤ u₀ := by
      have h₀ : w₀ + s₀ ≤ u₀ := hu₀₁
      dsimp [s₀] at h₀
      linarith [hs_g, hs_lat, hs_ang, hoff]
    have hinc {a b : ℝ} (hab : a < b) (ha : geom.commonStart < a) :
        ρ * (b - a) ≤ f b - f a := by
      apply (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
        (fun v _ =>
          (hasDerivAt_referenceLog (A.test i).path q v).continuousAt.continuousWithinAt)
        (fun v _ =>
          (hasDerivAt_referenceLog (A.test i).path q v).differentiableAt.differentiableWithinAt)
      · intro v hv
        rw [interior_Icc] at hv
        rw [(hasDerivAt_referenceLog (A.test i).path q v).deriv]
        exact hrate v (ha.trans hv.1)
      · exact ⟨le_rfl, hab.le⟩
      · exact ⟨hab.le, le_rfl⟩
      · exact hab.le
    have hcont : Continuous f := ((A.test i).path.referenceLog_smooth q).continuous
    have hρ0 : 0 ≤ ρ := by
      rw [hρdef]
      exact div_nonneg (Real.exp_pos _).le A.commonBound_positive.le
    have hleft_inc : ρ ≤ f u - f u₀ := by
      have hmul := hinc (by linarith : u₀ < u) hu₀lt
      have hlen : (1 : ℝ) ≤ u - u₀ := by linarith
      exact le_trans (by nlinarith) hmul
    have hbelow : f u₀ < f u - Rf := by linarith
    obtain ⟨uLeft, huLeft, huLeftEq⟩ := intermediate_value_Ioo (by linarith : u₀ ≤ u)
      hcont.continuousOn ⟨hbelow, by linarith⟩
    have hright_inc : ρ ≤ f (u + 1) - f u := by
      have hmul := hinc (by linarith : u < u + 1) (by linarith : geom.commonStart < u)
      have hlen : ρ * ((u + 1) - u) = ρ := by ring
      linarith
    have habove : f u + Rf < f (u + 1) := by linarith
    obtain ⟨uRight, huRight, huRightEq⟩ := intermediate_value_Ioo (by linarith : u ≤ u + 1)
      hcont.continuousOn ⟨by linarith, habove⟩
    set U := innerGoodDomain geom q ∩ {w : ℂ | uLeft < w.re} ∩ {w : ℂ | w.re < uRight}
    have hUopen : IsOpen U :=
      ((innerGoodDomain_isOpen geom q).inter
          (isOpen_lt continuous_const Complex.continuous_re)).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hleft {w : ℂ} (hw : w ∈ closure U) : uLeft ≤ w.re := by
      have hsubset : U ⊆ {x : ℂ | uLeft < x.re} := fun x hx => hx.1.2
      exact closure_lt_subset_le continuous_const Complex.continuous_re (closure_mono hsubset hw)
    have hright {w : ℂ} (hw : w ∈ closure U) : w.re ≤ uRight := by
      have hsubset : U ⊆ {x : ℂ | x.re < uRight} := fun x hx => hx.2
      exact closure_lt_subset_le Complex.continuous_re continuous_const (closure_mono hsubset hw)
    have hgood {w : ℂ} (hw : w ∈ closure U) (sign : Bool) :
        signedHeight sign w ≤ (geom.room sign q).good w.re := by
      have hsubset : U ⊆ {x : ℂ | signedHeight sign x < (geom.room sign q).good x.re} :=
        fun x hx => hx.1.1.2 sign
      exact closure_lt_subset_le (continuous_const.mul Complex.continuous_im)
        ((geom.room sign q).continuous_good.comp Complex.continuous_re)
        (closure_mono hsubset hw)
    set V := innerProxyDomain geom q ∩
      {w : ℂ | w₀ + M.offset < w.re ∧ M.position < w.re ∧
        ∀ e ∈ M.far.threshold.comparisons, e.1 = RateExpression.sinceAnchor →
          (A.test i).path.anchor + e.2 < w.re}
    have hVopen : IsOpen V :=
      (innerProxyDomain_isOpen geom q).inter (isOpen_proxyCut _ _ _ _)
    have hcl : ∀ w ∈ closure U, uLeft ≤ w.re ∧ w.re ≤ uRight ∧
        (∀ sign, signedHeight sign w ≤ (geom.room sign q).good w.re) ∧
        w ∈ V ∧ w ∈ fullCoupledDomain geom p := by
      intro w hw
      have hwL := hleft hw
      have hwR := hright hw
      have hwH : ∀ sign, signedHeight sign w ≤ (geom.room sign q).good w.re :=
        fun sign => hgood hw sign
      have hstart : geom.commonStart < w.re := by linarith [huLeft.1]
      obtain ⟨hprox, -⟩ := innerGood_mem_proxyDomain geom q hstart hwH
      obtain ⟨sign, _, _, _, _, _, hcd⟩ := innerGood_band_piece geom q p hq hstart hwH
      have hoffw : w₀ + M.offset < w.re :=
        (hpast (by linarith [huLeft.1])).2.2.2.2
      have hcut := farAt_lt hcutU hstartU (show u - 1 < w.re by linarith [huLeft.1, hu₀₂])
      exact ⟨hwL, hwR, hwH, ⟨hprox, hoffw, hcut.1, hcut.2⟩, ⟨sign, hcd⟩⟩
    have hclV : closure U ⊆ V := fun w hw => (hcl w hw).2.2.2.1
    have hclF : closure U ⊆ fullCoupledDomain geom p := fun w hw => (hcl w hw).2.2.2.2
    have hdr : DifferentiableOn ℂ (M.scale i r) V :=
      M.scale_holomorphic i q r hq (Or.inr rfl)
    have hdL : DifferentiableOn ℂ (M.logarithm i q) V := M.logarithm_holomorphic i q hq
    have hGc : ContinuousOn (fullCoupledValue G i) (closure U) :=
      continuousOn_fullCoupledValue_closure Q i hclF fun w hw =>
        have hR := hpastR (by linarith [(hcl w hw).1, huLeft.1])
        ⟨hR.2.2, hBw w.re hR.1 hR.2.1⟩
    obtain ⟨T, hTc, hTb, hTd⟩ := hcorr i u₀ hcorr_le (hCw u₀ hu₀₂ hu₀lt.le)
    set h : ℂ → ℂ := fun w => fullCoupledValue G i w *
      Complex.exp (-(K₁ : ℂ) * M.scale i r w) - T w with hhdef
    have hUslab : U ⊆ innerGoodDomain geom q ∩ {w : ℂ | u₀ < w.re} := by
      intro w hw
      exact ⟨hw.1.1, huLeft.1.trans hw.1.2⟩
    have hh_diff : DifferentiableOn ℂ h U := by
      simpa [hhdef] using hTd.mono hUslab
    have hUcl : U ⊆ closure U := subset_closure
    have hh : DiffContOnCl ℂ h U := ⟨hh_diff, (hGc.mul ((Complex.continuous_exp.comp_continuousOn
      ((continuousOn_const.mul (hdr.continuousOn.mono hclV)))))).sub hTc.continuousOn⟩
    have hLdc : DiffContOnCl ℂ (M.logarithm i q) U :=
      ⟨hdL.mono (hUcl.trans hclV), hdL.continuousOn.mono hclV⟩
    have hUbd : Bornology.IsBounded U := by
      refine isBounded_iff_forall_norm_le.mpr ⟨uRight + geom.constant ^ 2, ?_⟩
      intro w hw
      have hre_lt : geom.commonStart < w.re :=
        hu₀lt.trans (huLeft.1.trans hw.1.2)
      have hre_pos : 0 < w.re := lt_of_le_of_lt (commonStart_nonneg geom) hre_lt
      have hre_abs : |w.re| ≤ uRight := by
        rw [abs_of_pos hre_pos]
        exact hw.2.le
      have him : |w.im| ≤ geom.constant ^ 2 :=
        innerGood_im_bound geom q hre_lt (fun sign => (hw.1.1.2 sign).le)
      calc ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
        _ ≤ uRight + geom.constant ^ 2 := add_le_add hre_abs him
    have hangw : ∀ w ∈ closure U, |(M.logarithm i q w).im| < Real.pi / 2 ∧
        |(M.logarithm i q w).re - f w.re| ≤ 1 := by
      intro w hw
      have hwre : u₀ ≤ w.re := by linarith [hleft hw, huLeft.1]
      have h1 := hAng i w (hpast hwre).2.2.1 (hAw w.re (hpastR hwre).1 (hpastR hwre).2.1)
        (fun sign => hgood hw sign)
      exact ⟨h1.1, h1.2.1⟩
    have hrealw : ∀ w ∈ closure U, 1 ≤ (M.scale i r w).re := by
      intro w hw
      have hwre : u₀ ≤ w.re := by linarith [hleft hw, huLeft.1]
      exact (hreal i w (hpast hwre).2.2.2.1 (hRw w.re (hpastR hwre).1 (hpastR hwre).2.1)
        (fun sign => hgood hw sign)).2
    have hmono : MonotoneOn f (Icc uLeft uRight) :=
      (referenceLog_strictMonoOn geom q).monotoneOn.mono fun x hx =>
        lt_of_lt_of_le (by linarith [huLeft.1]) hx.1
    have hwindow_cl : ∀ w ∈ closure U, |f w.re - f u| ≤ C₁ * Real.log (2 + D) := by
      intro w hw
      have hreI : w.re ∈ Icc uLeft uRight := ⟨hleft hw, hright hw⟩
      have hspan : uLeft ≤ uRight := by linarith [huLeft.2, huRight.1]
      have hlow : f uLeft ≤ f w.re :=
        hmono ⟨le_rfl, hspan⟩ hreI hreI.1
      have hhigh : f w.re ≤ f uRight :=
        hmono hreI ⟨hspan, le_rfl⟩ hreI.2
      rw [huLeftEq] at hlow
      rw [huRightEq] at hhigh
      have habs : |f w.re - f u| ≤ Rf := abs_le.mpr ⟨by linarith, by linarith⟩
      refine habs.trans ?_
      dsimp [Rf]
      linarith
    have hdivw (w : ℂ) : ‖Complex.exp (-(K₁ : ℂ) * M.scale i r w)‖ =
        Real.exp (-(K₁ * (M.scale i r w).re)) := by
      rw [Complex.norm_exp]
      congr 1
      simp [Complex.mul_re]
    have hhle (w : ℂ) : ‖h w‖ ≤ ‖fullCoupledValue G i w‖ *
        ‖Complex.exp (-(K₁ : ℂ) * M.scale i r w)‖ + 1 := by
      calc ‖h w‖ ≤ ‖fullCoupledValue G i w * Complex.exp (-(K₁ : ℂ) * M.scale i r w)‖ +
            ‖T w‖ := norm_sub_le _ _
        _ = ‖fullCoupledValue G i w‖ * ‖Complex.exp (-(K₁ : ℂ) * M.scale i r w)‖ + ‖T w‖ := by
            rw [norm_mul]
        _ ≤ ‖fullCoupledValue G i w‖ * ‖Complex.exp (-(K₁ : ℂ) * M.scale i r w)‖ + 1 := by
            linarith [hTb w]
    set Ab : ℝ := K₁ + 1
    set B : ℝ := K₁ * D
    have hBnn : 0 ≤ B := by positivity
    have hfront : ∀ w ∈ frontier U, ‖h w‖ ≤ Real.exp Ab ∨
        (Rb ≤ |(M.logarithm i q w).re - f u| ∧ ‖h w‖ ≤ Real.exp (Ab + B)) := by
      intro w hw
      have hwcl : w ∈ closure U := frontier_subset_closure hw
      have hnot : w ∉ U := by
        rw [hUopen.frontier_eq] at hw
        exact hw.2
      have hwre : u₀ ≤ w.re := by linarith [hleft hwcl, huLeft.1]
      obtain ⟨hsG, hsLat, hsAng, hsReal, _⟩ := hpast hwre
      have hRe1 : 1 ≤ (M.scale i r w).re := hrealw w hwcl
      by_cases hlatw : ∃ sign, signedHeight sign w = (geom.room sign q).good w.re
      · left
        obtain ⟨sign, hsign⟩ := hlatw
        have hb := hlat i u sign w hsLat (hLw w.re (hpastR hwre).1 (hpastR hwre).2.1) hsafe hentering
          (hwindow_cl w hwcl) hsign
        have hG := norm_le_exp_of_logPlusNorm_le hb
        have hnn : 0 ≤ K_lat := hK_lat.le
        calc ‖h w‖ ≤ ‖fullCoupledValue G i w‖ *
              ‖Complex.exp (-(K₁ : ℂ) * M.scale i r w)‖ + 1 := hhle w
          _ ≤ Real.exp (K_lat * (M.scale i r w).re + K_lat) *
                Real.exp (-(K₁ * (M.scale i r w).re)) + 1 := by
              rw [hdivw]; gcongr
          _ = Real.exp ((K_lat - K₁) * (M.scale i r w).re + K_lat) + 1 := by
              rw [← Real.exp_add]; congr 1; congr 1; ring
          _ ≤ Real.exp K_lat + 1 := by
              gcongr
              exact add_le_of_nonpos_left (a := K_lat)
                (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hKlat_le)
                  (le_trans zero_le_one hRe1))
          _ ≤ Real.exp (K_lat + 1) := exp_add_one_le_exp_add_one hnn
          _ ≤ Real.exp Ab := by
              apply Real.exp_le_exp.mpr
              dsimp [Ab]
              linarith
      · right
        have hstrict : ∀ sign, signedHeight sign w < (geom.room sign q).good w.re := by
          intro sign
          exact lt_of_le_of_ne (hgood hwcl sign) (fun heq => hlatw ⟨sign, heq⟩)
        have hwEnd : w.re = uLeft ∨ w.re = uRight := by
          by_contra hne
          push Not at hne
          have hlt : uLeft < w.re := lt_of_le_of_ne (hleft hwcl) hne.1.symm
          have hgt : w.re < uRight := lt_of_le_of_ne (hright hwcl) hne.2
          apply hnot
          exact ⟨⟨⟨by linarith [huLeft.1], hstrict⟩, hlt⟩, hgt⟩
        have hwGood : w ∈ innerGoodDomain geom q :=
          ⟨by linarith [huLeft.1], hstrict⟩
        have hb := hgrowth_bound i w hwGood hsG (hGw w.re (hpastR hwre).1 (hpastR hwre).2.1)
        have hG := norm_le_exp_of_logPlusNorm_le hb
        have hcd : 0 ≤ K_g * D := by positivity
        have hnormEnd : ‖h w‖ ≤ Real.exp (Ab + B) := by
          calc ‖h w‖ ≤ ‖fullCoupledValue G i w‖ *
                ‖Complex.exp (-(K₁ : ℂ) * M.scale i r w)‖ + 1 := hhle w
            _ ≤ Real.exp (K_g * (M.scale i r w).re + K_g * D) *
                  Real.exp (-(K₁ * (M.scale i r w).re)) + 1 := by
                rw [hdivw]; gcongr
            _ = Real.exp ((K_g - K₁) * (M.scale i r w).re + K_g * D) + 1 := by
                rw [← Real.exp_add]; congr 1; congr 1; ring
            _ ≤ Real.exp (K_g * D) + 1 := by
                gcongr
                exact add_le_of_nonpos_left (a := K_g * D)
                  (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hKg_le)
                    (le_trans zero_le_one hRe1))
            _ ≤ Real.exp (K_g * D + 1) := exp_add_one_le_exp_add_one hcd
            _ ≤ Real.exp (Ab + B) := by
                apply Real.exp_le_exp.mpr
                dsimp [Ab, B]
                nlinarith [hKg_le, hDnn]
        have hend : |f w.re - f u| = Rf := by
          rcases hwEnd with hre | hre
          · rw [hre, huLeftEq]
            have : (f u - Rf) - f u = -Rf := by ring
            rw [this, abs_neg, abs_of_pos hRf]
          · rw [hre, huRightEq]
            have : (f u + Rf) - f u = Rf := by ring
            rw [this, abs_of_pos hRf]
        have hAng : |(M.logarithm i q w).re - f w.re| ≤ 1 := (hangw w hwcl).2
        have hsum : ((M.logarithm i q w).re - f u) + (f w.re - (M.logarithm i q w).re) =
            f w.re - f u := by ring
        have htri := abs_add_le ((M.logarithm i q w).re - f u) (f w.re - (M.logarithm i q w).re)
        rw [hsum] at htri
        have hcomm : |f w.re - (M.logarithm i q w).re| =
            |(M.logarithm i q w).re - f w.re| := abs_sub_comm _ _
        have hgap : Rb ≤ |(M.logarithm i q w).re - f u| := by
          have hle : Rf ≤ |(M.logarithm i q w).re - f u| + 1 := by
            calc Rf = |f w.re - f u| := hend.symm
              _ ≤ |(M.logarithm i q w).re - f u| + |f w.re - (M.logarithm i q w).re| := htri
              _ = |(M.logarithm i q w).re - f u| + |(M.logarithm i q w).re - f w.re| := by
                  rw [hcomm]
              _ ≤ |(M.logarithm i q w).re - f u| + 1 := add_le_add le_rfl hAng
          have : Rf - 1 ≤ |(M.logarithm i q w).re - f u| := by linarith
          dsimp [Rb, Rf]
          linarith
        exact ⟨hgap, hnormEnd⟩
    have hzU : z ∈ U := by
      refine ⟨⟨hz, ?_⟩, ?_⟩
      · show uLeft < z.re
        rw [hzu]
        exact huLeft.2
      · show z.re < uRight
        rw [hzu]
        exact huRight.1
    have hzcl : z ∈ closure U := hUcl hzU
    have hcenter : |(M.logarithm i q z).re - f u| ≤ 1 := by
      simpa [hzu] using (hangw z hzcl).2
    have hbarrier := norm_le_of_cosh_barrier (U := U) (h := h) (L := M.logarithm i q)
      (κ := κ) (R := Rb) (x₀ := f u) (A := Ab) (B := B)
      hUbd hh hLdc hκ0 hκ1 hRb hBnn
      (fun w hw => (hangw w hw).1.le) hfront hzU hcenter
    have hcoshLower : (2 + D) / (2 * Real.exp 1) ≤ Real.cosh (κ * Rb) := by
      have hκC : (1 : ℝ) ≤ κ * C₁ := by
        dsimp [κ]
        nlinarith
      have hlogpos : 0 ≤ Real.log (2 + D) := by linarith
      have hκRb : Real.log (2 + D) - 1 ≤ κ * Rb := by
        have hmul : Real.log (2 + D) ≤ (κ * C₁) * Real.log (2 + D) :=
          le_mul_of_one_le_left hlogpos hκC
        calc Real.log (2 + D) - 1 ≤ (κ * C₁) * Real.log (2 + D) - 1 := by linarith
          _ = κ * (C₁ * Real.log (2 + D) - 2) := by
              dsimp [κ]; ring
          _ = κ * Rb := by simp [Rb]
      have hexp : Real.exp (Real.log (2 + D) - 1) ≤ Real.exp (κ * Rb) :=
        Real.exp_le_exp.mpr hκRb
      have hexp' : (2 + D) / Real.exp 1 ≤ Real.exp (κ * Rb) := by
        rw [Real.exp_sub, Real.exp_log (by linarith : 0 < 2 + D)] at hexp
        exact hexp
      have hhalf : Real.exp (κ * Rb) / 2 ≤ Real.cosh (κ * Rb) := by
        rw [Real.cosh_eq]
        have hnn : 0 ≤ Real.exp (-(κ * Rb)) := (Real.exp_pos _).le
        have : Real.exp (κ * Rb) ≤ Real.exp (κ * Rb) + Real.exp (-(κ * Rb)) :=
          le_add_of_nonneg_right hnn
        have h2 : (0 : ℝ) < 2 := by norm_num
        exact (div_le_div_iff_of_pos_right h2).mpr this
      calc (2 + D) / (2 * Real.exp 1) = ((2 + D) / Real.exp 1) / 2 := by ring
        _ ≤ Real.exp (κ * Rb) / 2 := by gcongr
        _ ≤ Real.cosh (κ * Rb) := hhalf
    have hextra : B / Real.cos θ * (Real.cosh κ / Real.cosh (κ * Rb)) ≤ K₁ * Cextra := by
      set d := Real.cosh (κ * Rb)
      have hdpos : 0 < d := by
        dsimp [d]
        exact Real.cosh_pos _
      have h2e : 0 < 2 * Real.exp 1 := by positivity
      have hden : 0 < Real.cos θ * d := mul_pos hcos hdpos
      have hspan : 2 + D ≤ d * (2 * Real.exp 1) := (div_le_iff₀ h2e).mp hcoshLower
      have hDle : D ≤ d * (2 * Real.exp 1) := by linarith
      have hrewrite : K₁ * Cextra * (Real.cos θ * d) =
          K₁ * (2 * Real.exp 1) * Real.cosh κ * d := by
        dsimp [Cextra]
        field_simp [hcos.ne']
      have hnum : B * Real.cosh κ ≤ K₁ * Cextra * (Real.cos θ * d) := by
        rw [hrewrite]
        dsimp [B]
        calc K₁ * D * Real.cosh κ ≤ K₁ * (d * (2 * Real.exp 1)) * Real.cosh κ := by
              gcongr
          _ = K₁ * (2 * Real.exp 1) * Real.cosh κ * d := by ring
      have hquot : B * Real.cosh κ / (Real.cos θ * d) ≤ K₁ * Cextra :=
        (div_le_iff₀ hden).mpr hnum
      calc B / Real.cos θ * (Real.cosh κ / d)
          = B * Real.cosh κ / (Real.cos θ * d) := by
            field_simp [hcos.ne', hdpos.ne']
        _ ≤ K₁ * Cextra := hquot
    have hhz : ‖h z‖ ≤ Real.exp (Ab + K₁ * Cextra) :=
      hbarrier.trans (Real.exp_le_exp.mpr (by linarith))
    have hRe1 : 1 ≤ (M.scale i r z).re := hrealw z hzcl
    have hRe0 : 0 ≤ (M.scale i r z).re := le_trans zero_le_one hRe1
    have hGeq : fullCoupledValue G i z =
        (h z + T z) * Complex.exp ((K₁ : ℂ) * M.scale i r z) := by
      simp only [hhdef, sub_add_cancel, mul_assoc, ← Complex.exp_add]
      rw [show -(K₁ : ℂ) * M.scale i r z + (K₁ : ℂ) * M.scale i r z = 0 by ring,
        Complex.exp_zero, mul_one]
    have hnn : 0 ≤ Ab + K₁ * Cextra := by
      dsimp [Ab]
      exact add_nonneg (add_nonneg hK₁.le zero_le_one) (mul_nonneg hK₁.le hCextra.le)
    have hnormG : ‖fullCoupledValue G i z‖ ≤
        Real.exp (Ab + K₁ * Cextra + 1 + K₁ * (M.scale i r z).re) := by
      rw [hGeq, norm_mul, Complex.norm_exp]
      have hre' : ((K₁ : ℂ) * M.scale i r z).re = K₁ * (M.scale i r z).re := by
        simp [Complex.mul_re]
      rw [hre', Real.exp_add]
      gcongr
      calc ‖h z + T z‖ ≤ ‖h z‖ + ‖T z‖ := norm_add_le _ _
        _ ≤ Real.exp (Ab + K₁ * Cextra) + 1 := by linarith [hTb z]
        _ ≤ Real.exp (Ab + K₁ * Cextra + 1) := exp_add_one_le_exp_add_one hnn
    have hlog := logPlusNorm_le_of_norm_le_exp (by nlinarith [hnn, hRe0, hK₁.le]) hnormG
    have hKbig : K₁ * (2 + Cextra) + 2 ≤ K := le_max_right _ _
    have hbase : K₁ * (1 + Cextra) + 2 ≤ (K₁ * (1 + Cextra) + 2) * (M.scale i r z).re := by
      have hnn' : 0 ≤ K₁ * (1 + Cextra) + 2 := by linarith
      have := mul_le_mul_of_nonneg_left hRe1 hnn'
      simpa using this
    calc logPlusNorm (fullCoupledValue G i z)
        ≤ Ab + K₁ * Cextra + 1 + K₁ * (M.scale i r z).re := hlog
      _ = K₁ * (M.scale i r z).re + K₁ * (1 + Cextra) + 2 := by
          dsimp [Ab]; ring
      _ ≤ (K₁ * (2 + Cextra) + 2) * (M.scale i r z).re := by
          calc K₁ * (M.scale i r z).re + K₁ * (1 + Cextra) + 2
              = K₁ * (M.scale i r z).re + (K₁ * (1 + Cextra) + 2) := by ring
            _ ≤ K₁ * (M.scale i r z).re +
                (K₁ * (1 + Cextra) + 2) * (M.scale i r z).re := add_le_add le_rfl hbase
            _ = (K₁ + (K₁ * (1 + Cextra) + 2)) * (M.scale i r z).re := by ring
            _ = (K₁ * (2 + Cextra) + 2) * (M.scale i r z).re := by ring
      _ ≤ K * (M.scale i r z).re := mul_le_mul_of_nonneg_right hKbig hRe0

#print axioms innerLevelGrowth_within_of_prior_clockWithin
#print axioms innerLevelSafe_box_within_clockWithin

end Hilbert16.CleanRoom
