import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalEnvelopeClock
import Hilbert16.CleanRoom.Calculus.TerminalGrowthGeometryClock
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.DefectCorrection
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerFinal
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.InnerMaximum
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.Pending.CoupledValueNearBand
import Hilbert16.Separation.Pending.InnerGoodBandPiece
import Hilbert16.Separation.Pending.InnerGoodImBound
import Hilbert16.Separation.Pending.InnerGoodProxyDomain
import Hilbert16.Separation.Pending.InnerLateralGrowth
import Hilbert16.Separation.Pending.InnerLateralSafe
import Hilbert16.Separation.Pending.InnerSafeAbsorbed
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.UniformFamilies
import Hilbert16.Separation.ValueCorrection
/-! # The correction and lateral estimates with clock allowances

The Cauchy correction uses the actual source envelope and readiness gates
on a forward ray. On the safe lateral boundary the proxy clock alone
suffices. The small exceptional term is absorbed using the reference
scales and rates.
Source: `03-separation.tex:379–411,450–500,1376–1394`; `04-calculus.tex:59–72`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology BigOperators

open private inner_lateral_geometry inner_lateral_piece_entering
  from Hilbert16.Separation.Pending.InnerLateralSafe
open private exists_inner_absorption_threshold inner_scale_re_lower_of_collar
  from Hilbert16.Separation.Pending.InnerSafeAbsorbed

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}

/-- The Cauchy correction uses the clock bounds of the control, bounds and proxies. -/
theorem inner_cauchy_correction_within_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p)
    (c : ℝ) (hc : 0 ≤ c) {vProxy vControl vBounds : ℝ}
    (proxyClock : ClockValuesAtMost (Q.inner_proxies hp).far.threshold vProxy)
    (controlClock : ClockValuesAtMost Q.far.threshold vControl)
    (boundsClock : ClockValuesAtMost G.bounds.threshold vBounds) :
    ∃ (s : ℝ) (H : RateThreshold m), 0 ≤ s ∧ s ≤ (Q.inner_proxies hp).offset + 1 ∧
      ClockValuesAtMost H (max vProxy (max vControl (max vBounds 0))) ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (a : ℝ), (A.test i).workingAnchor - R.backstep + s ≤ a → H.Ready (A.test i).path a →
      ∃ T : ℂ → ℂ, Continuous T ∧ (∀ z, ‖T z‖ ≤ 1) ∧
        DifferentiableOn ℂ (fun z => fullCoupledValue G i z *
            Complex.exp (-(c : ℂ) * (Q.inner_proxies hp).scale i (innerNext p q hq) z) - T z)
          (innerGoodDomain (A.test i).geometry q ∩ {z | a < z.re}) := by
  set M := Q.inner_proxies hp with hMdef
  set r := innerNext p q hq with hrdef
  obtain ⟨S, sourceClock⟩ := exists_coupledSourceEnvelope_clockWithin G Q controlClock
  obtain ⟨Hr, realClock, hHr, hreal⟩ := inner_proxy_real_parts_clockWithin G Q hp q hq proxyClock
  -- every threshold read on the half-plane past the column, from the column on
  obtain ⟨Hr', clockR, hHr', hrayR⟩ := exists_ray_threshold_clockWithin Q hp Hr hHr 0 realClock
  obtain ⟨HS', clockS, hHS', hrayS⟩ := exists_ray_threshold_clockWithin Q hp S.far.threshold S.far.expressions 0 sourceClock
  obtain ⟨HG', clockG, hHG', hrayG⟩ := exists_ray_threshold_clockWithin Q hp G.bounds.threshold
    G.bounds.threshold_expressions 0 boundsClock
  obtain ⟨C₀, hC₀, hcorrection⟩ := exists_zeroExtendedPathDefect_correction_bound
  set Mv := (G.sourceCount : ℝ) * G.commonBound * S.amplitude with hMvdef
  have hMv : 0 ≤ Mv := by
    simp only [hMvdef]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) G.commonBound_positive.le)
      S.amplitude_positive.le
  set W := A.commonBound ^ 2 with hWdef
  have hW : 0 ≤ W := by positivity
  have hKprod : 0 ≤ C₀ * (1 + (W - -W)) * Mv :=
    mul_nonneg (mul_nonneg hC₀.le (by linarith)) hMv
  set Kc := C₀ * (1 + (W - -W)) * Mv + 1 with hKcdef
  have hKc : 0 < Kc := by simp only [hKcdef]; linarith
  have hoff := M.offset_nonnegative
  have hlogKc : 0 ≤ Real.log Kc := Real.log_nonneg (by simp only [hKcdef]; linarith)
  set s := M.offset + 1 with hsdef
  -- the column is past the far position `log Kc` of the Cauchy constant
  let Hpos : RateThreshold m := farAt p (⟨[]⟩ : RateThreshold m) (Real.log Kc) 0
  have hHpos : ∀ e ∈ Hpos.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 :=
    farAt_gate p (by simp) _ _
  -- the cut of the proxies: their far position and the clock positions of their far threshold
  let Hm : RateThreshold m := farAt p M.far.threshold M.position 0
  have hHm : ∀ e ∈ Hm.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 :=
    farAt_gate p M.far.expressions _ _
  let v := max vProxy (max vControl (max vBounds 0))
  have proxyLe : vProxy ≤ v := le_max_left _ _
  have sourceLe : vControl ≤ v := (le_max_left _ _).trans (le_max_right _ _)
  have boundLe : vBounds ≤ v := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have zeroLe : 0 ≤ v := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have clockPos : ClockValuesAtMost Hpos v :=
    (clockValuesAtMost_farAt (clockValuesAtMost_of_clockFree clockFree_nil 0)).mono (by linarith)
  have clockM : ClockValuesAtMost Hm v :=
    (clockValuesAtMost_farAt proxyClock).mono (by linarith)
  have clock₁ := clockValuesAtMost_append_same
    (clockR.mono (by linarith : vProxy + 0 ≤ v)) (clockS.mono (by linarith : vControl + 0 ≤ v))
  have clock₂ := clockValuesAtMost_append_same clock₁ (clockG.mono (by linarith : vBounds + 0 ≤ v))
  have clockAll := clockValuesAtMost_append_same (clockValuesAtMost_append_same clock₂ clockPos) clockM
  refine ⟨s, ⟨Hr'.comparisons ++ HS'.comparisons ++ HG'.comparisons ++ Hpos.comparisons ++
      Hm.comparisons⟩,
    by positivity, le_rfl, clockAll, gate_append (gate_append (gate_append (gate_append hHr' hHS') hHG') hHpos) hHm, ?_⟩
  intro i a ha hca
  set geom := (A.test i).geometry with hgeom
  have hcw : geom.commonStart = (A.test i).workingAnchor - R.backstep :=
    (A.test i).geometry_backstep
  have hca_start : geom.commonStart < a := by linarith
  have hstartA : (A.test i).path.start < a := geom.path_start.trans_lt hca_start
  have hr' : Hr'.Ready (A.test i).path a := ready_of_subset (fun e he => by simp [he]) hca
  have hS' : HS'.Ready (A.test i).path a := ready_of_subset (fun e he => by simp [he]) hca
  have hG' : HG'.Ready (A.test i).path a := ready_of_subset (fun e he => by simp [he]) hca
  have hposA : Real.log Kc ≤ a := by
    have h := (farAt_ready (ready_of_subset (H₁ := Hpos) (fun e he => by simp [he]) hca) hstartA).1
    linarith
  have hcutA : Hm.Ready (A.test i).path a := ready_of_subset (fun e he => by simp [he]) hca
  set U := innerGoodDomain geom q ∩ {z : ℂ | a < z.re} with hUdef
  have hUopen : IsOpen U :=
    (innerGoodDomain_isOpen geom q).inter (isOpen_lt continuous_const Complex.continuous_re)
  set V := innerProxyDomain geom q ∩
    {w : ℂ | (A.test i).workingAnchor - R.backstep + M.offset < w.re ∧ M.position < w.re ∧
      ∀ e ∈ M.far.threshold.comparisons, e.1 = RateExpression.sinceAnchor →
        (A.test i).path.anchor + e.2 < w.re} with hVdef
  have hVopen : IsOpen V :=
    (innerProxyDomain_isOpen geom q).inter (isOpen_proxyCut _ _ _ _)
  have hUfacts : ∀ z ∈ U, (∀ sign, signedHeight sign z ≤ (geom.room sign q).good z.re) ∧
      z ∈ V ∧ z ∈ fullCoupledDomain geom p ∧
        (A.test i).workingAnchor - R.backstep + s ≤ z.re := by
    intro z hz
    have hh : ∀ sign, signedHeight sign z ≤ (geom.room sign q).good z.re :=
      fun sign => (hz.1.2 sign).le
    obtain ⟨hprox, -⟩ := innerGood_mem_proxyDomain geom q hz.1.1 hh
    obtain ⟨sign, j, -, -, -, -, hcd⟩ := innerGood_band_piece geom q p hq hz.1.1 hh
    have hzre : a < z.re := hz.2
    have hcut := farAt_lt hcutA hstartA (show a - 0 < z.re by linarith)
    exact ⟨hh, ⟨hprox, by
      show (A.test i).workingAnchor - R.backstep + M.offset < z.re; linarith, hcut.1, hcut.2⟩,
      ⟨sign, hcd⟩, by linarith⟩
  have hwinU : ∀ z ∈ U, (A.test i).InWindow G.bounds.threshold z.re := fun z hz =>
    ⟨by linarith [(hUfacts z hz).2.2.2],
      hrayG i a hG' hstartA z.re (by linarith [(show a < z.re from hz.2)]) (by linarith [(show a < z.re from hz.2)])⟩
  have hdr : DifferentiableOn ℂ (M.scale i r) V := M.scale_holomorphic i q r hq (Or.inr rfl)
  set g : ℂ → ℂ := fun z => Complex.exp (-(c : ℂ) * M.scale i r z) with hgdef
  have hgd : DifferentiableOn ℂ g V :=
    (Complex.differentiable_exp.comp_differentiableOn ((differentiableOn_const _).mul hdr))
  set Fv : ℂ → ℂ := fun z => fullCoupledValue G i z * g z with hFdef
  have hGsmooth : ContDiffOn ℝ 1 (fullCoupledValue G i) U := fun z hz =>
    (contDiffOn_fullCoupledValue Q i z (hUfacts z hz).2.2.1 (hwinU z hz)).contDiffWithinAt
  have hgsmooth : ContDiffOn ℝ 1 g U :=
    ((hgd.contDiffOn hVopen).restrict_scalars ℝ).mono fun z hz => (hUfacts z hz).2.1
  have hFsmooth : ContDiffOn ℝ 1 Fv U := hGsmooth.mul hgsmooth
  have hstrip : ∀ z ∈ U, a < z.re ∧ z.im ∈ Icc (-W) W := by
    intro z hz
    refine ⟨hz.2, abs_le.mp ?_⟩
    have him := innerGood_im_bound geom q hz.1.1 (hUfacts z hz).1
    have hc := (A.test i).geometry.constant_positive
    have hcb := A.geometry_bound i
    calc |z.im| ≤ geom.constant ^ 2 := him
      _ ≤ W := by simp only [hWdef]; gcongr
  have hbound : ∀ z ∈ U, ‖pathDefect Fv z‖ ≤ Mv * Real.exp (-z.re) := by
    intro z hz
    obtain ⟨hh, hzV, ⟨sign, hcd⟩, hzs⟩ := hUfacts z hz
    have hGd : DifferentiableAt ℝ (fullCoupledValue G i) z :=
      (contDiffOn_fullCoupledValue Q i z ⟨sign, hcd⟩ (hwinU z hz)).differentiableAt (by norm_num)
    have hgdz : DifferentiableAt ℂ g z := (hgd z hzV).differentiableAt (hVopen.mem_nhds hzV)
    have hdef : pathDefect Fv z = g z * pathDefect (fullCoupledValue G i) z := by
      rw [show Fv = fun w => fullCoupledValue G i w * g w from rfl,
        pathDefect_mul hGd (hgdz.restrictScalars ℝ), pathDefect_eq_zero_of_differentiableAt hgdz]
      ring
    have hgn : ‖g z‖ ≤ 1 := by
      have h1 := (hreal i z (by linarith [(show a < z.re from hz.2)])
        (hrayR i a hr' hstartA z.re (by linarith [(show a < z.re from hz.2)]) (by linarith [(show a < z.re from hz.2)])) hh).2
      simp only [hgdef, Complex.norm_exp]
      apply Real.exp_le_one_iff.mpr
      simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      nlinarith
    have hS := norm_fullCoupledValue_defect_le Q S hcd (by linarith)
      (hrayS i a hS' hstartA z.re (by linarith [(show a < z.re from hz.2)]) (by linarith [(show a < z.re from hz.2)]))
    rw [hdef, norm_mul]
    exact (mul_le_mul hgn hS (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  obtain ⟨_, hhol, hcont, hnorm, _⟩ := hcorrection U Fv (-W) W a Mv hUopen hFsmooth
    (by linarith) hMv hstrip hbound
  refine ⟨fun z => (Complex.I / 2) * areaCauchyTransform (zeroExtendedPathDefect U Fv) z,
    hcont, ?_, hhol⟩
  intro z
  calc _ ≤ C₀ * (1 + (W - -W)) * Mv * Real.exp (-a) := hnorm z
    _ ≤ Kc * Real.exp (-a) := by
        gcongr; simp only [hKcdef]; linarith
    _ ≤ Kc * Real.exp (-Real.log Kc) := by
        gcongr
    _ = 1 := by rw [Real.exp_neg, Real.exp_log hKc]; field_simp

/-- At the safe lateral boundary the only clocks are those of the proxies. -/
theorem inner_lateral_safe_within_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p) {v : ℝ}
    (clock : ClockValuesAtMost (Q.inner_proxies hp).far.threshold v) :
    ∃ (K s : ℝ) (Hl : RateThreshold m), 0 < K ∧ 0 ≤ s ∧ s ≤ 1 ∧
      ClockValuesAtMost Hl v ∧
      (∀ e ∈ Hl.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧ ∀ i u sign z,
      (A.test i).workingAnchor - R.backstep + s ≤ z.re → Hl.Ready (A.test i).path z.re →
      SafeColumn (E i) G.bounds.threshold G.bounds.constant u →
      (A.test i).path.scale (innerNext p q hq) u /
          Real.rpow ((A.test i).path.referenceLog (innerNext p q hq) u)
            ((A.test i).geometry.sidePower + 3) < (A.test i).path.exceptional q →
      |(A.test i).path.referenceLog q z.re - (A.test i).path.referenceLog q u| ≤
        R.collarWindowConstant * Real.log (2 + (A.test i).path.exceptional q) →
      signedHeight sign z = ((A.test i).geometry.room sign q).good z.re →
      logPlusNorm (fullCoupledValue G i z) ≤
        K * ((Q.inner_proxies hp).scale i (innerNext p q hq) z).re + K := by
  let M := Q.inner_proxies hp
  let r := innerNext p q hq
  let A₀ := G.bounds.constant + ∑ l, |ell l|
  let K := 2 * A₀ + G.commonBound + 2
  obtain ⟨s, Hl, hsone, hsle, lateralClock, hHl, hsdata⟩ := inner_lateral_proxy_nonneg_clockWithin G Q hp q hq clock
  have hs0 : 0 ≤ s := by linarith
  have hA₀ : 0 ≤ A₀ := by
    dsimp [A₀]
    exact add_nonneg G.bounds.constant_positive.le
      (Finset.sum_nonneg fun l _ => abs_nonneg (ell l))
  have hKpos : 0 < K := by
    dsimp [K]
    linarith [hA₀, G.bounds.constant_positive, G.commonBound_positive]
  have hA₀K : A₀ ≤ K := by
    dsimp [K]
    linarith [hA₀, G.commonBound_positive.le]
  have hA₀C : A₀ + G.commonBound ≤ K := by
    dsimp [K]
    linarith [hA₀, G.commonBound_positive.le]
  refine ⟨K, s, Hl, hKpos, hs0, hsle, lateralClock, hHl, ?_⟩
  intro i u sign z hwstart hreadyHl hsafe hentering hwindow hheight
  have hstart : (A.test i).geometry.commonStart + s ≤ z.re := by
    linarith [(A.test i).geometry_backstep]
  have hanchor : (A.test i).workingAnchor - R.backstep ≤ z.re := by linarith
  have hcommon : (A.test i).geometry.commonStart < z.re := by
    have hone : (A.test i).geometry.commonStart + 1 ≤ z.re := by
      calc
        (A.test i).geometry.commonStart + 1 ≤
            (A.test i).geometry.commonStart + s := by linarith [hsone]
        _ ≤ z.re := hstart
    linarith
  rcases hsdata i sign z hstart hreadyHl with ⟨hfar, herr, hproxyFn⟩
  have hproxy : 0 ≤ (M.scale i r z).re := hproxyFn hheight
  have hgeometry := inner_lateral_geometry (A.test i).geometry p q hq sign hcommon hheight
  rcases hgeometry with
    ⟨hheightNonneg, hqtop, hcoupled, hcollarq, hroomr, htopr, hproxyDomain⟩
  have hready : (A.test i).InWindow G.bounds.threshold z.re :=
    ⟨hanchor, M.far.packet_ready i z.re hfar⟩
  have hroomStartR : ((A.test i).geometry.room sign r).start < z.re := by
    rw [(A.test i).geometry.common_start sign r]
    exact hcommon
  have hside : signedHeight sign z ≤ ((A.test i).geometry.room sign r).side z.re := by
    have ho := ((A.test i).geometry.room sign r).ordered z.re hroomStartR
    have hsw := ((A.test i).geometry.room sign r).side_positive z.re hroomStartR
    linarith
  have hrp : r ≤ p := by
    change r.val ≤ p.val
    dsimp [r, innerNext]
    omega
  have hstop : r < p → signedHeight sign z <
      ((A.test i).geometry.room sign r).good z.re +
        ((A.test i).geometry.room sign r).collarWidth z.re := fun _ => htopr
  have hnear := coupled_value_near_band G i sign r hrp hcoupled hroomr hcommon hstop hready
  let bandValue := ((G.packet i sign).piece r hrp).jet [] z
  have hclose : ‖fullCoupledValue G i z - bandValue‖ ≤ G.commonBound := by
    rw [fullCoupledValue_eqOn Q i sign hcoupled]
    exact hnear
  have hlogerror : Real.log (1 + ‖fullCoupledValue G i z - bandValue‖) ≤ G.commonBound := by
    have hlog := Real.log_le_sub_one_of_pos
      (show 0 < 1 + ‖fullCoupledValue G i z - bandValue‖ by positivity)
    have hnorm := hclose
    linarith
  have hvalue : logPlusNorm (fullCoupledValue G i z) ≤
      logPlusNorm bandValue + G.commonBound := by
    calc
      logPlusNorm (fullCoupledValue G i z) =
          logPlusNorm (bandValue + (fullCoupledValue G i z - bandValue)) := by
        congr 1 <;> ring
      _ ≤ logPlusNorm bandValue +
          Real.log (1 + ‖fullCoupledValue G i z - bandValue‖) := logPlusNorm_add_le _ _
      _ ≤ logPlusNorm bandValue + G.commonBound := by linarith [hlogerror]
  have happrox := M.scale_approximation i q r sign r z hq
    (Or.inr (by simp [r, innerNext])) (by simp [r, innerNext])
    hproxyDomain hheightNonneg hqtop hroomr htopr hfar
  have habs : |(M.scale i r z -
      ((A.test i).geometry.determination sign r).scale r z).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (happrox.trans herr)
  have hscale : (((A.test i).geometry.determination sign r).scale r z).re ≤
      (M.scale i r z).re + 1 := by
    have hlow := (abs_le.mp habs).1
    rw [Complex.sub_re] at hlow
    linarith
  have hrpositive : 0 < r.val := by dsimp [r, innerNext]; omega
  have hpred : (⟨r.val - 1, by omega⟩ : Fin m) = q := by
    apply Fin.ext
    change q.val + 1 - 1 = q.val
    omega
  have hexceptional : (A.test i).path.enteringExceptional r =
      (A.test i).path.exceptional q := by
    unfold FreePath.enteringExceptional
    simp only [dif_pos hrpositive]
    exact congrArg (A.test i).path.exceptional hpred
  have hentering' :
      (A.test i).path.scale r u /
          Real.rpow ((A.test i).path.referenceLog r u)
            ((A.test i).geometry.sidePower + 3) <
        (A.test i).path.enteringExceptional r := by
    rw [hexceptional]
    simpa [r] using hentering
  have hwindow' :
      |(A.test i).path.referenceLog ⟨r.val - 1, by omega⟩ z.re -
          (A.test i).path.referenceLog ⟨r.val - 1, by omega⟩ u| ≤
        R.collarWindowConstant * Real.log (2 + (A.test i).path.enteringExceptional r) := by
    rw [hexceptional]
    simpa only [hpred] using hwindow
  have hpiece := inner_lateral_piece_entering G Q i sign r hrp hrpositive hsafe
    hentering' hcollarq hroomr hready hwindow'
  have hraw : logPlusNorm bandValue ≤
      A₀ * (((A.test i).geometry.determination sign r).scale r z).re :=
    hpiece
  have hrawProxy : logPlusNorm bandValue ≤ A₀ * (M.scale i r z).re + A₀ := by
    calc
      logPlusNorm bandValue ≤
          A₀ * (((A.test i).geometry.determination sign r).scale r z).re := hraw
      _ ≤ A₀ * ((M.scale i r z).re + 1) :=
        mul_le_mul_of_nonneg_left hscale hA₀
      _ = A₀ * (M.scale i r z).re + A₀ := by ring
  have hbase : logPlusNorm (fullCoupledValue G i z) ≤
      A₀ * (M.scale i r z).re + (A₀ + G.commonBound) := by
    have := hvalue
    linarith [hrawProxy]
  have hmulScale : A₀ * (M.scale i r z).re ≤ K * (M.scale i r z).re :=
    mul_le_mul_of_nonneg_right hA₀K hproxy
  calc
    logPlusNorm (fullCoupledValue G i z) ≤
        A₀ * (M.scale i r z).re + (A₀ + G.commonBound) := hbase
    _ ≤ K * (M.scale i r z).re + K := add_le_add hmulScale hA₀C
    _ = K * ((Q.inner_proxies hp).scale i r z).re + K := by rfl
    _ = K * ((Q.inner_proxies hp).scale i (innerNext p q hq) z).re + K := by
      simp [r]

/-- The exceptional term in the small case is absorbed on the same permitted clock range. -/
theorem innerLevel_exceptional_absorbed_within_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p) {v : ℝ}
    (clock : ClockValuesAtMost (Q.inner_proxies hp).far.threshold v) :
    ∃ (s : ℝ) (Hz : RateThreshold m), 0 ≤ s ∧ s ≤ 1 ∧
      ClockValuesAtMost Hz v ∧
      (∀ e ∈ Hz.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i u, (A.test i).geometry.commonStart + s ≤ u → Hz.Ready (A.test i).path u →
      (A.test i).path.exceptional q ≤
        (A.test i).path.scale (innerNext p q hq) u /
          Real.rpow ((A.test i).path.referenceLog (innerNext p q hq) u)
            ((A.test i).geometry.sidePower + 3) →
      ∀ z ∈ innerGoodDomain (A.test i).geometry q, z.re = u →
        (A.test i).path.exceptional q ≤
          ((Q.inner_proxies hp).scale i (innerNext p q hq) z).re := by
  let M := Q.inner_proxies hp
  let r := innerNext p q hq
  let Cb := max A.commonBound 1
  have hCb : 1 ≤ Cb := le_max_right _ _
  have hCbpos : 0 < Cb := by linarith
  have hCbA : A.commonBound ≤ Cb := le_max_left _ _
  have hindices : (Finset.univ : Finset (Fin m)).Nonempty := by
    refine ⟨⟨0, by have := p.isLt; have := hp; omega⟩, Finset.mem_univ _⟩
  let epsilonValues : Finset ℝ := Finset.univ.image Q.epsilon
  have hEpsValues : epsilonValues.Nonempty :=
    Finset.image_nonempty.mpr hindices
  let epsilonMin := epsilonValues.min' hEpsValues
  have hEpsMinMem : epsilonMin ∈ epsilonValues :=
    Finset.min'_mem epsilonValues hEpsValues
  obtain ⟨jMin, -, hjMinEq⟩ := Finset.mem_image.mp hEpsMinMem
  have hEpsilonMin : 0 < epsilonMin := by
    rw [← hjMinEq]
    exact Q.epsilon_positive jMin
  have hEpsilonMinLe (j : Fin m) : epsilonMin ≤ Q.epsilon j := by
    dsimp only [epsilonMin, epsilonValues]
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  let a := epsilonMin / (2 * Real.pi * Cb)
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  obtain ⟨X₀, hX₀, hX₀large, hAbsorb⟩ :=
    exists_inner_absorption_threshold a Q.polylogPower ha
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    ((M.error.tends_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).and
      (A.geometry_error.tends_zero.eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))))
  let speedRequests : List (RateExpression m × ℝ) :=
    (Finset.univ : Finset (Fin m)).toList.map
      (fun j => (RateExpression.speed j, 4 * Q.epsilon j))
  let extraRequests : List (RateExpression m × ℝ) :=
    [(RateExpression.logarithm r, X₀)] ++ speedRequests
  let H : RateThreshold m := ⟨M.far.threshold.comparisons ++ extraRequests⟩
  have hmap : ∀ e ∈ H.comparisons,
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    change e ∈ M.far.threshold.comparisons ++
      ([(RateExpression.logarithm r, X₀)] ++ speedRequests) at he
    rcases List.mem_append.mp he with hfar | hextra
    · exact M.far.expressions e hfar
    · rcases List.mem_append.mp hextra with hlog | hspeed
      · simp only [List.mem_singleton] at hlog
        rcases hlog with rfl
        obtain ⟨t, ht, heq⟩ := A.logarithm_comparisons r
        exact ⟨t, ht, heq.symm⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hspeed
        obtain ⟨t, ht, heqSpeed⟩ := A.speed_comparisons j
        exact ⟨t, ht, heqSpeed.symm⟩
  -- the threshold and the far position `U` of the two errors, read at the point
  let Hpos : RateThreshold m := farAt p (⟨[]⟩ : RateThreshold m) U 0
  have hHpos : ∀ e ∈ Hpos.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 :=
    farAt_gate p (by simp) _ _
  let s : ℝ := 1
  have extraFree : (⟨extraRequests⟩ : RateThreshold m).ClockFree := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain rfl := List.mem_singleton.mp he
      trivial
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
      trivial
  have clockH : ClockValuesAtMost H v :=
    clockValuesAtMost_append_same clock (clockValuesAtMost_of_clockFree extraFree v)
  have clockPos : ClockValuesAtMost Hpos v := by
    simpa only [add_zero] using clockValuesAtMost_farAt (band := p) (T := U) (w := 0)
      (clockValuesAtMost_of_clockFree clockFree_nil v)
  refine ⟨s, ⟨H.comparisons ++ Hpos.comparisons⟩, by dsimp [s]; norm_num, le_rfl,
    clockValuesAtMost_append_same clockH clockPos, gate_append hmap hHpos, ?_⟩
  intro i u hu hzr hsmall z hz hzu
  let geom := (A.test i).geometry
  let P := (A.test i).path
  have hcu : geom.commonStart < u := by dsimp only [s] at hu; linarith
  have hstartU : P.start < u := geom.path_start.trans_lt hcu
  have hreadyAt : H.Ready P u := (ready_append.mp hzr).1
  have huU : U ≤ u := by
    have h := (farAt_ready (ready_append.mp hzr).2 hstartU).1
    linarith
  have hfar : M.far.threshold.Ready P u := by
    intro e he
    exact hreadyAt e (List.mem_append_left _ he)
  have hlogReady : X₀ ≤ P.referenceLog r u := by
    have hmem : (RateExpression.logarithm r, X₀) ∈ H.comparisons := by
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _))
    have h := hreadyAt (RateExpression.logarithm r, X₀) hmem
    simpa [RateExpression.eval] using h
  have hspeedReady (j : Fin m) : 4 * Q.epsilon j ≤ P.rate j u := by
    have hmem : (RateExpression.speed j, 4 * Q.epsilon j) ∈ H.comparisons := by
      apply List.mem_append_right
      apply List.mem_append_right
      apply List.mem_map.mpr
      exact ⟨j, Finset.mem_toList.mpr (Finset.mem_univ j), rfl⟩
    have h := hreadyAt (RateExpression.speed j, 4 * Q.epsilon j) hmem
    simpa [RateExpression.eval] using h
  have herrors := hU u huU
  have hMerror : M.error.value u ≤ 1 / 8 := herrors.1.le
  have hstart : geom.commonStart < u := by
    have hzStart := hz.1
    rw [hzu] at hzStart
    exact hzStart
  have hgeomError : geom.error.value u ≤ 1 / 8 :=
    (A.geometry_error_bound i u ((A.test i).geometry_backstep.ge.trans hstart.le)).trans herrors.2.le
  have hstartZ : geom.commonStart < z.re := by
    rw [hzu]
    exact hstart
  have hgoodZ : ∀ sign, signedHeight sign z ≤ (geom.room sign q).good z.re := by
    intro sign
    exact (hz.2 sign).le
  have hgood : ∀ sign, signedHeight sign z ≤ (geom.room sign q).good u := by
    intro sign
    have h := (hz.2 sign).le
    simpa [hzu] using h
  have hproxyData := innerGood_mem_proxyDomain geom q hstartZ hgoodZ
  have hproxyDomain : z ∈ innerProxyDomain geom q := hproxyData.1
  obtain ⟨sign, j, hh, hjq, hroom, htopj, -⟩ :=
    innerGood_band_piece geom q p hq hstartZ hgoodZ
  have htopq (sign : Bool) : signedHeight sign z <
      (geom.room sign q).good z.re + (geom.room sign q).collarWidth z.re :=
    hproxyData.2 sign
  have hAtRoom : atHeight sign u (signedHeight sign z) ∈ (geom.room sign j).domain := by
    rw [← hzu, atHeight_signedHeight]
    exact hroom
  have htopjU : signedHeight sign z <
      (geom.room sign j).good u + (geom.room sign j).collarWidth u := by
    simpa [hzu] using htopj
  have hjStart : (geom.room sign j).start < u := by
    rw [geom.common_start]
    exact hstart
  have hcollar := Q.collar_upper hp i sign j u hjStart
  rw [← Q.epsilon_fixed i j] at hcollar
  have hratej : 4 * geom.epsilon j ≤ P.rate j u := by
    rw [Q.epsilon_fixed i j]
    exact hspeedReady j
  have hqr : q < r := by
    change q.val < r.val
    simp [r, innerNext]
  have hjr : j < r := lt_of_le_of_lt hjq hqr
  have hscaleRaw := inner_scale_re_lower_of_collar geom hjr hstart hAtRoom hh
    htopjU hgeomError hcollar hratej
  let f := P.referenceLog r u
  have hlogReadyF : X₀ ≤ f := by simpa [f] using hlogReady
  have hf1 : 1 ≤ f := hX₀.trans hlogReadyF
  have hfpos : 0 < f := by linarith
  have hpow : f ^ 5 ≤ Real.rpow f (geom.sidePower + 3) := by
    calc
      f ^ 5 = Real.rpow f (5 : ℝ) := by norm_num
      _ ≤ Real.rpow f (geom.sidePower + 3) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [geom.sidePower_lower])
  have hscaleEq : P.scale r u = Real.exp f := by
    simp [P, f, FreePath.scale]
  have hsmall' : P.exceptional q ≤
      P.scale r u / Real.rpow f (geom.sidePower + 3) := by
    simpa [P, r, f] using hsmall
  have hDexp : P.exceptional q ≤ Real.exp f / f ^ 5 := by
    have hfrac := div_le_div_of_nonneg_left (Real.exp_pos f).le (pow_pos hfpos 5) hpow
    calc
      P.exceptional q ≤ P.scale r u / Real.rpow f (geom.sidePower + 3) := hsmall'
      _ ≤ P.scale r u / f ^ 5 := by
        rw [hscaleEq]
        exact hfrac
      _ = Real.exp f / f ^ 5 := by rw [hscaleEq]
  have hroomU : (geom.room sign j).start < u := by
    simpa [hzu] using hroom.1
  have hrateBound : P.rate r u ≤ Cb * f * (1 + Real.log f) ^ Q.polylogPower := by
    have hrate := (geom.real_rate_bounds sign j r u hroomU).2
    have hC : geom.constant ≤ Cb := (A.geometry_bound i).trans hCbA
    have hpowLog : (1 + Real.log f) ^ geom.polylogPower ≤
        (1 + Real.log f) ^ Q.polylogPower :=
      pow_le_pow_right₀ (by linarith [Real.log_nonneg hf1]) (Q.polylog_bound i)
    calc
      P.rate r u ≤ geom.constant * f * (1 + Real.log f) ^ geom.polylogPower := by
        simpa [P, f] using hrate
      _ ≤ Cb * f * (1 + Real.log f) ^ geom.polylogPower := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC hfpos.le)
          (pow_nonneg (by linarith [Real.log_nonneg hf1]) _)
      _ ≤ Cb * f * (1 + Real.log f) ^ Q.polylogPower :=
        mul_le_mul_of_nonneg_left hpowLog (mul_nonneg hCbpos.le hfpos.le)
  let x := a / (f * (1 + Real.log f) ^ Q.polylogPower)
  have hrateR : 0 < P.rate r u := by
    have hstartR : (geom.room sign r).start < u := by
      rw [geom.common_start sign r]
      exact hstart
    exact geom.rates_positive sign r u hstartR
  have hxsmall : x ≤ 1 / 3 := by
    have hlog0 : 0 ≤ Real.log f := Real.log_nonneg hf1
    have hpowLog : 1 ≤ (1 + Real.log f) ^ Q.polylogPower :=
      one_le_pow₀ (by linarith)
    have hden : 3 * a ≤ f * (1 + Real.log f) ^ Q.polylogPower := by
      have h1 := mul_le_mul_of_nonneg_left hpowLog hfpos.le
      have h2 : 3 * a ≤ f := by
        have hX : 3 * a ≤ X₀ := by
          exact hX₀large
        exact hX.trans hlogReadyF
      linarith only [h1, h2]
    dsimp only [x]
    rw [div_le_iff₀ (mul_pos hfpos (by positivity))]
    nlinarith only [hden]
  have hxRate : x ≤ Q.epsilon j / (2 * Real.pi * P.rate r u) := by
    have hbase : 0 < 1 + Real.log f := by linarith [Real.log_nonneg hf1]
    have hpoly0 : 0 < (1 + Real.log f) ^ Q.polylogPower := pow_pos hbase _
    have hdenBase : 0 < 2 * Real.pi * Cb * f * (1 + Real.log f) ^ Q.polylogPower := by
      positivity
    have hdenRate : 0 < 2 * Real.pi * P.rate r u :=
      mul_pos (mul_pos (by norm_num) Real.pi_pos) hrateR
    have hrateScaled := mul_le_mul_of_nonneg_left hrateBound
      (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    have hdenOrder : 2 * Real.pi * P.rate r u ≤
        2 * Real.pi * Cb * f * (1 + Real.log f) ^ Q.polylogPower := by
      calc
        _ ≤ (2 * Real.pi) * (Cb * f * (1 + Real.log f) ^ Q.polylogPower) :=
          hrateScaled
        _ = 2 * Real.pi * Cb * f * (1 + Real.log f) ^ Q.polylogPower := by ring
    have hnumer : epsilonMin / (2 * Real.pi * Cb * f *
        (1 + Real.log f) ^ Q.polylogPower) ≤
        Q.epsilon j / (2 * Real.pi * Cb * f *
          (1 + Real.log f) ^ Q.polylogPower) :=
      div_le_div_of_nonneg_right (hEpsilonMinLe j) hdenBase.le
    have hdenom : Q.epsilon j / (2 * Real.pi * Cb * f *
        (1 + Real.log f) ^ Q.polylogPower) ≤
        Q.epsilon j / (2 * Real.pi * P.rate r u) :=
      div_le_div_of_nonneg_left (Q.epsilon_positive j).le hdenRate hdenOrder
    have hxEq : x = epsilonMin / (2 * Real.pi * Cb * f *
        (1 + Real.log f) ^ Q.polylogPower) := by
      dsimp [x, a]
      rw [div_div]
      congr 1
      ring
    rw [hxEq]
    exact hnumer.trans hdenom
  have hminLower : x ≤ min (1 / 3)
      (Q.epsilon j / (2 * Real.pi * P.rate r u)) := le_min hxsmall hxRate
  have hAbsorbAt := hAbsorb f hlogReadyF
  have hAbsorbAtX : Real.exp f / f ^ 5 + 1 / 8 ≤
      Real.exp (f - 1 / 8) * x := by
    change Real.exp f / f ^ 5 + 1 / 8 ≤
      Real.exp (f - 1 / 8) * (a / (f * (1 + Real.log f) ^ Q.polylogPower))
    exact hAbsorbAt
  have hDplusBase : P.exceptional q + 1 / 8 ≤ Real.exp f / f ^ 5 + 1 / 8 :=
    add_le_add hDexp (le_rfl : (1 / 8 : ℝ) ≤ 1 / 8)
  have hDplus : P.exceptional q + 1 / 8 ≤
      Real.exp (f - 1 / 8) * x := by
    calc
      _ ≤ Real.exp f / f ^ 5 + 1 / 8 := hDplusBase
      _ ≤ Real.exp (f - 1 / 8) * x := hAbsorbAtX
  have hlogNonneg : 0 ≤ Real.log f := Real.log_nonneg hf1
  have hpolyNonneg : 0 ≤ (1 + Real.log f) ^ Q.polylogPower :=
    pow_nonneg (by linarith) _
  have hxNonneg : 0 ≤ x := by
    dsimp only [x]
    exact div_nonneg ha.le (mul_nonneg hfpos.le hpolyNonneg)
  have hproduct : Real.exp (f - 1 / 8) * x ≤
      Real.exp (f - geom.error.value u) *
        min (1 / 3) (Q.epsilon j / (2 * Real.pi * P.rate r u)) := by
    apply mul_le_mul
    · exact Real.exp_le_exp.mpr (by linarith [hgeomError])
    · exact hminLower
    · exact hxNonneg
    · exact (Real.exp_pos _).le
  have hscaleRawQ : Real.exp (f - geom.error.value u) *
      min (1 / 3) (Q.epsilon j / (2 * Real.pi * P.rate r u)) ≤
        ((geom.determination sign j).scale r (atHeight sign u (signedHeight sign z))).re := by
    rw [← Q.epsilon_fixed i j]
    simpa [P, geom, f] using hscaleRaw
  have hrawBound : P.exceptional q + 1 / 8 ≤
      ((geom.determination sign j).scale r (atHeight sign u (signedHeight sign z))).re :=
    hDplus.trans (hproduct.trans hscaleRawQ)
  have happrox := M.scale_approximation i q r sign j z hq
    (Or.inr (by simp [r, innerNext])) (by
      have hjqval := Fin.le_iff_val_le_val.mp hjq
      omega) hproxyDomain hh (htopq sign) hroom htopj
    (by rw [hzu]; exact hfar)
  have hrealApprox : |(M.scale i r z).re -
      ((geom.determination sign j).scale r z).re| ≤ M.error.value u := by
    have h := (Complex.abs_re_le_norm (M.scale i r z -
      (geom.determination sign j).scale r z)).trans happrox
    simpa only [Complex.sub_re, hzu] using h
  have happroxLower := (abs_le.mp hrealApprox).1
  have hresult : P.exceptional q ≤ (M.scale i r z).re := by
    have hrealEq : atHeight sign u (signedHeight sign z) = z := by
      rw [← hzu, atHeight_signedHeight]
    rw [hrealEq] at hrawBound
    linarith [hrawBound, happroxLower, hMerror]
  simpa [M, r] using hresult

#print axioms inner_cauchy_correction_within_clockWithin
#print axioms inner_lateral_safe_within_clockWithin
#print axioms innerLevel_exceptional_absorbed_within_clockWithin

end Hilbert16.CleanRoom
