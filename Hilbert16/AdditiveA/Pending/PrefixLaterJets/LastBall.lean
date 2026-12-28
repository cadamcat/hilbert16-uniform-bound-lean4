import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixBallPointMotion
import Hilbert16.AdditiveA.Pending.PrefixBallRoomStable
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.BandModuli
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.ExtractCoverage
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FactorBound
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LaterBall
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.ShiftNorm
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.Retest.PrefixSupport
/-! # Complex balls about the fringe test inputs of the band before the last -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- At the last band every slot is early: the evaluation point (zero small arguments) lies in the room as soon
as the evaluation point of some band of the same input does (the small arguments at zero slots are zero, apart from
the slot-free argument of a bounded inner clock). Source: `07-regular.tex:478–509`. -/
theorem additiveGeom_lastPoint_mem_room (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (j j' : ℕ) (hj : m ≤ j)
    (x : ComplexSpace (n + k))
    (hx : (additiveGeomPresentation hmodel X G).pointAt j' x ∈ (additiveGeomPresentation hmodel X G).room) :
    (additiveGeomPresentation hmodel X G).pointAt j x ∈ (additiveGeomPresentation hmodel X G).room := by
  classical
  have hzero : ((additiveGeomPresentation hmodel X G).pointAt j x).1 = 0 := by
    funext t
    have ht : (additiveGeomPresentation hmodel X G).Early j t :=
      lt_of_lt_of_le (flagFirstIndex_lt_of_pos_local
        ((additiveGeomPresentation hmodel X G).exponent_positive t)) hj
    simp only [FlagPresentation.pointAt, if_pos ht, Pi.zero_apply]
  have hpt : (additiveGeomPresentation hmodel X G).pointAt j x = (0, complexOrdinaryPart x) := by
    ext1
    · exact hzero
    · rfl
  obtain ⟨hx1, -, -, hx4⟩ := hx
  rw [hpt]
  have hQ : additiveThetaQ hmodel G ((0 : Fin (5 + 6 * m) → ℂ), complexOrdinaryPart x) = 0 := by
    simp [additiveThetaQ]
  have hq : additiveThetaInner G ((0 : Fin (5 + 6 * m) → ℂ), complexOrdinaryPart x) = 0 := by
    unfold additiveThetaInner
    split <;> simp
  have hk : ∀ i : Fin 5,
      additiveSmallArgs hmodel X G ((0 : Fin (5 + 6 * m) → ℂ), complexOrdinaryPart x) i = 0 ∨
      additiveSmallArgs hmodel X G ((0 : Fin (5 + 6 * m) → ℂ), complexOrdinaryPart x) i =
        additiveSmallArgs hmodel X G ((additiveGeomPresentation hmodel X G).pointAt j' x) i := by
    intro i
    cases hce : G.clockExpression 0 with
    | primary r0 =>
      left
      fin_cases i <;> simp [additiveSmallArgs, hce]
    | ordinary v =>
      fin_cases i
      · left; simp [additiveSmallArgs, hce]
      · left; simp [additiveSmallArgs, hce]
      · left; simp [additiveSmallArgs, hce]
      · left; simp [additiveSmallArgs, hce]
      · right; simp only [additiveSmallArgs, hce]; rfl
  refine ⟨hx1, ?_, ?_, ?_⟩
  · show ‖additiveThetaQ hmodel G ((0 : Fin (5 + 6 * m) → ℂ), complexOrdinaryPart x)‖ < 1 / 16
    rw [hQ, norm_zero]; norm_num
  · show ‖additiveThetaInner G ((0 : Fin (5 + 6 * m) → ℂ), complexOrdinaryPart x)‖ < 1 / 16
    rw [hq, norm_zero]; norm_num
  · show additiveSmallArgs hmodel X G ((0 : Fin (5 + 6 * m) → ℂ), complexOrdinaryPart x) ∈
      Metric.ball 0 (X.radius / 2)
    have hx4' : ‖additiveSmallArgs hmodel X G ((additiveGeomPresentation hmodel X G).pointAt j' x)‖ <
        X.radius / 2 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx4
    rw [Metric.mem_ball, dist_zero_right]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_) hx4'
    rcases hk i with h | h
    · rw [h, norm_zero]; exact norm_nonneg _
    · rw [h]; exact norm_le_pi_norm _ i

set_option maxHeartbeats 8000000 in
/-- As `additive_laterFringe_ball`, at the band `j` before the last (`j + 1 = m`): on the fringe of every test of a controlled family of the plan,
beyond one threshold of the family: the own real part `r` is at least `M`, and on a complex ball of
radius `ρx ≥ (Cp (1 + r)^P)⁻¹` about the test input the ordinary part stays in the ball of radius
`3/2` times the ordinary radius, the polydisc of the fixed radius `ρ` about the evaluation point of
band `j + 1` lies in the wide room, the arguments of first index `j` are at most `ρ/4`, the later
real parts are at most `r / sw + 1` in modulus, the own real part is at least `r - 1`, and the
factors are bounded by `Kf`. Source: `02-flags.tex:581–634`; `07-regular.tex:478–509,528–557`. -/
theorem additive_lastFringe_ball (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (sign : Bool) (j : Fin m) (hj1 : j.val + 1 = m) (M ε₁ : ℝ) (hε₁ : 0 < ε₁) :
    ∃ (ρ Kf Cp : ℝ) (P : ℕ) (H₀ : RateThreshold m), 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ Kf ∧
      (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i' z, z ∈ ((T.test i').geometry.room sign j).fringe → H₀.Ready (T.test i').path z.re →
        (∀ l, flagScales (additiveChartExtension G) ((T.test i').input z) l =
          ((T.test i').geometry.determination sign j).scale l z) ∧
        M ≤ (((T.test i').geometry.determination sign j).scale j z).re ∧
        ∃ ρx : ℝ, 0 < ρx ∧ ρx ≤ 1 ∧
          1 / ρx ≤ Cp * (1 + (((T.test i').geometry.determination sign j).scale j z).re) ^ P ∧
          ∀ y ∈ Metric.ball ((T.test i').input z) ρx,
            complexOrdinaryPart y ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) ∧
            (∀ y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n, y'.2 = complexOrdinaryPart y →
              (∀ t, ‖y'.1 t - ((additiveGeomPresentation hmodel X G).pointAt (j.val + 1) y).1 t‖ ≤ ρ) →
              y' ∈ additiveGeomMidRoom hmodel X G ∧ ‖y'.1‖ ≤ Kf + 2) ∧
            (∀ t, (additiveGeomPresentation hmodel X G).Current j.val t →
              ‖(additiveGeomPresentation hmodel X G).argument t y‖ ≤ ρ / 4) ∧
            (∀ l : Fin m, j < l → |(flagScales (additiveChartExtension G) y l).re| ≤
              (((T.test i').geometry.determination sign j).scale j z).re /
                (T.test i').geometry.sideWeight + 1) ∧
            (((T.test i').geometry.determination sign j).scale j z).re - 1 ≤
              (flagScales (additiveChartExtension G) y j).re ∧
            (∀ t, ‖additiveGeomFactor hmodel X G t (complexOrdinaryPart y)‖ ≤ Kf) ∧
            ‖complexOrdinaryPart y - complexOrdinaryPart ((T.test i').input z)‖ +
                ∑ l : Fin m, (if j.val ≤ l.val then ‖flagScales (additiveChartExtension G) y l -
                  flagScales (additiveChartExtension G) ((T.test i').input z) l‖ else 0) ≤ ε₁ := by
  classical
  set P := additiveGeomPresentation hmodel X G with hPdef
  have hρo : 0 < additiveOrdRadius X G := additiveOrdRadius_pos X G
  -- fixed constants
  obtain ⟨Kf, hKf1, hKf⟩ := additiveGeomFactor_bound hmodel X G
  obtain ⟨η₀, hη₀, hstab⟩ := additiveGeom_room_stability hmodel X G
  set η₁ : ℝ := min η₀ 1 with hη₁def
  have hη₁ : 0 < η₁ := lt_min hη₀ one_pos
  have hη₁le : η₁ ≤ η₀ := min_le_left _ _
  have hη₁1 : η₁ ≤ 1 := min_le_right _ _
  set Y : ℝ := Kf with hYdef
  have hY1 : 1 ≤ Y := hKf1
  have hY3 : 0 < Y ^ 3 := by positivity
  set ρ : ℝ := min 1 (η₁ / (2 * Y ^ 3)) with hρdef
  have hρ : 0 < ρ := lt_min one_pos (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρη : ρ ≤ η₁ / (2 * Y ^ 3) := min_le_right _ _
  set mass : Fin P.count → ℝ := fun t => ∑ l, |P.exponent t l| with hmassdef
  have hmass0 : ∀ t, 0 ≤ mass t := fun t => Finset.sum_nonneg fun l _ => abs_nonneg _
  set massAll : ℝ := ∑ t, mass t with hmassAlldef
  have hmassAll0 : 0 ≤ massAll := Finset.sum_nonneg fun t _ => hmass0 t
  have hmass_le : ∀ t, mass t ≤ massAll := fun t =>
    Finset.single_le_sum (f := mass) (fun t _ => hmass0 t) (Finset.mem_univ t)
  set fi : Fin P.count → Fin m := fun t =>
    ⟨flagFirstIndex (P.exponent t), flagFirstIndex_lt_of_pos_local (P.exponent_positive t)⟩ with hfidef
  have hνfi : ∀ t, 0 < P.exponent t (fi t) := fun t => flagFirstIndex_pos_local (P.exponent_positive t)
  have hνlow : ∀ t (l : Fin m), l < fi t → P.exponent t l = 0 := fun t l hl =>
    flagFirstIndex_zero_of_lt_local l.isLt hl
  have hcne : (Finset.univ : Finset (Fin P.count)).Nonempty := ⟨⟨0, by rw [hPdef]; change 0 < 5 + 6 * m; omega⟩, Finset.mem_univ _⟩
  set εr : ℝ := Finset.univ.inf' hcne (fun t => P.exponent t (fi t) / (mass t + 1)) with hεrdef
  have hεr : 0 < εr := by
    rw [hεrdef, Finset.lt_inf'_iff]
    intro t _
    exact div_pos (hνfi t) (by linarith [hmass0 t])
  have hεrν : ∀ t, εr * mass t ≤ P.exponent t (fi t) := by
    intro t
    have h1 : εr ≤ P.exponent t (fi t) / (mass t + 1) := Finset.inf'_le _ (Finset.mem_univ t)
    have h2 : εr * (mass t + 1) ≤ P.exponent t (fi t) := by
      rwa [le_div_iff₀ (by linarith [hmass0 t])] at h1
    nlinarith [hεr]
  set Lρ : ℝ := |Real.log (4 * Kf / ρ)| with hLρdef
  set Mcur : ℝ := ∑ t, (4 / (3 * P.exponent t (fi t))) * (P.exponent t (fi t) + mass t + Lρ)
    with hMcurdef
  have hMcur : ∀ t, (4 / (3 * P.exponent t (fi t))) * (P.exponent t (fi t) + mass t + Lρ) ≤ Mcur := by
    intro t
    refine Finset.single_le_sum (f := fun t => (4 / (3 * P.exponent t (fi t))) *
      (P.exponent t (fi t) + mass t + Lρ)) (fun t _ => ?_) (Finset.mem_univ t)
    have := hνfi t
    have := hmass0 t
    have : 0 ≤ Lρ := abs_nonneg _
    positivity
  set M'' : ℝ := max (max M 2) Mcur with hM''def
  set εmot : ℝ := min (min (min 1 (1 / (massAll + 1))) (η₁ / (4 * Y ^ 3 * (2 * massAll * Kf + 1))))
      (ε₁ / ((m : ℝ) + 1))
    with hεmotdef
  have hεmot : 0 < εmot := lt_min (lt_min (lt_min one_pos (by positivity)) (by positivity)) (by positivity)
  have hεmot1 : εmot ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεmotε : ((m : ℝ) + 1) * εmot ≤ ε₁ := by
    have h : εmot ≤ ε₁ / ((m : ℝ) + 1) := by rw [hεmotdef]; exact min_le_right _ _
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    calc ((m : ℝ) + 1) * εmot ≤ ((m : ℝ) + 1) * (ε₁ / ((m : ℝ) + 1)) := mul_le_mul_of_nonneg_left h hm1.le
      _ = ε₁ := by field_simp
  have hεmotm : massAll * εmot ≤ 1 := by
    have h : εmot ≤ 1 / (massAll + 1) := by
      rw [hεmotdef]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : massAll * εmot ≤ massAll * (1 / (massAll + 1)) :=
      mul_le_mul_of_nonneg_left h hmassAll0
    have h3 : massAll * (1 / (massAll + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]; linarith
    linarith
  have hεmotη : (2 * massAll * Kf + 1) * εmot ≤ η₁ / (4 * Y ^ 3) := by
    have h : εmot ≤ η₁ / (4 * Y ^ 3 * (2 * massAll * Kf + 1)) := by
      rw [hεmotdef]; exact (min_le_left _ _).trans (min_le_right _ _)
    have hpos : 0 < 2 * massAll * Kf + 1 := by positivity
    calc (2 * massAll * Kf + 1) * εmot
        ≤ (2 * massAll * Kf + 1) * (η₁ / (4 * Y ^ 3 * (2 * massAll * Kf + 1))) :=
          mul_le_mul_of_nonneg_left h hpos.le
      _ = η₁ / (4 * Y ^ 3) := by field_simp
  obtain ⟨C₀, hC₀, hmot⟩ := additiveGeom_point_motion hmodel X G
  -- thresholds
  obtain ⟨Hm, hHm, hmod⟩ := additive_bandFringe_moduli hmodel X G word R' T hrooms sign j M'' 1 εr hεr
  obtain ⟨Hc, hHc, hcov⟩ := additive_band_extractDomain_coverage hmodel X G word R' T hrooms sign j
  refine ⟨ρ, Kf, C₀ ^ (m + 1) / εmot, 2 * (m + 1), ⟨Hm.comparisons ++ Hc.comparisons⟩, hρ, hρ1, hKf1,
    ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHm e he
    · exact hHc e he
  intro i' z hz hready
  have hrm : Hm.Ready (T.test i').path z.re := fun e he => hready e (List.mem_append_left _ he)
  have hrc : Hc.Ready (T.test i').path z.re := fun e he => hready e (List.mem_append_right _ he)
  obtain ⟨hscale, hrM, hZj2, hratio, -, hpos, hside, hlater⟩ := hmod i' z hz hrm
  obtain ⟨hext0, hord0⟩ := hcov i' z hz.1 hrc
  have hext2 : P.pointAt (j.val + 1) ((T.test i').input z) ∈ P.room :=
    additiveGeom_lastPoint_mem_room hmodel X G (j.val + 1) j.val (by omega) _ hext0.2
  set x₀ := (T.test i').input z with hx₀
  set r : ℝ := (((T.test i').geometry.determination sign j).scale j z).re with hrdef
  have hrx : (flagScales (additiveChartExtension G) x₀ j).re = r := by rw [hscale j]
  rw [hrx] at hrM hZj2 hside
  have hr2 : 2 ≤ r := (le_max_right M 2).trans ((le_max_left _ _).trans hrM)
  have hrMcur : Mcur ≤ r := (le_max_right _ _).trans hrM
  refine ⟨hscale, (le_max_left M 2).trans ((le_max_left _ _).trans hrM), ?_⟩
  set sw : ℝ := (T.test i').geometry.sideWeight with hswdef
  have hsw : 0 < sw := (T.test i').geometry.sideWeight_positive
  -- later real parts at the test input
  have hlater_le : ∀ l : Fin m, j < l → (flagScales (additiveChartExtension G) x₀ l).re ≤ r / sw := by
    intro l hl
    have hmem : l ∈ Finset.univ.filter (fun l : Fin m => j < l) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
    have h1 : (flagScales (additiveChartExtension G) x₀ l).re ≤
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => j < l), (flagScales (additiveChartExtension G) x₀ l).re :=
      Finset.single_le_sum (f := fun l => (flagScales (additiveChartExtension G) x₀ l).re)
        (fun l hl' => (hpos l (Finset.mem_filter.mp hl').2).le) hmem
    rw [le_div_iff₀ hsw]
    nlinarith
  -- the scales from `j` on are at most `(1 + r)^2`
  set W : ℝ := (1 + r) ^ 2 with hWdef
  have hW1 : 1 ≤ W := one_le_pow₀ (by linarith)
  have hZW : ∀ l : Fin m, j.val ≤ l.val → ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ W := by
    intro l hl
    rcases eq_or_lt_of_le (Fin.le_iff_val_le_val.mpr hl) with h | h
    · rw [← h]; exact hZj2
    · have := hratio j l le_rfl h
      linarith
  -- the shifts of the late slots at the test input have modulus at most one
  have hshift0 : ∀ t, ¬ P.Early (j.val + 1) t →
      ‖flagShiftFrom (additiveChartExtension G) 0 (P.exponent t) x₀‖ ≤ 1 := by
    intro t ht
    have hfj : j < fi t := by
      have : j.val + 1 ≤ flagFirstIndex (P.exponent t) := not_lt.mp ht
      exact Fin.lt_def.mpr (by simp only [hfidef]; omega)
    rw [norm_flagShiftFrom]
    have hsum : 0 ≤ ∑ l : Fin m, P.exponent t l * (flagScales (additiveChartExtension G) x₀ l).re :=
      later_weighted_sum_nonneg (P.exponent t) (fun l => (flagScales (additiveChartExtension G) x₀ l).re)
        (fi t) εr hεr.le (hνlow t) (hpos (fi t) hfj).le
        (fun l hl => ⟨(hpos l (hfj.trans hl)).le, hlater (fi t) l hfj hl⟩) (hεrν t)
    have heq : (∑ l : Fin m, if 0 ≤ l.val then P.exponent t l *
        (flagScales (additiveChartExtension G) x₀ l).re else 0) =
        ∑ l : Fin m, P.exponent t l * (flagScales (additiveChartExtension G) x₀ l).re :=
      Finset.sum_congr rfl fun l _ => if_pos (Nat.zero_le _)
    rw [heq, Real.exp_le_one_iff]
    linarith
  have hslot0 : ∀ t, ‖(P.pointAt (j.val + 1) x₀).1 t‖ ≤ Y := by
    intro t
    by_cases ht : P.Early (j.val + 1) t
    · simp only [FlagPresentation.pointAt, if_pos ht, norm_zero]; linarith
    · simp only [FlagPresentation.pointAt, if_neg ht, FlagPresentation.argument, norm_mul]
      have h1 := hshift0 t ht
      have h2 := hKf (complexOrdinaryPart x₀) (Metric.ball_subset_ball (by linarith) hord0) t
      calc ‖flagShiftFrom (additiveChartExtension G) 0 (P.exponent t) x₀‖ *
            ‖P.factor t (complexOrdinaryPart x₀)‖ ≤ 1 * Kf :=
            mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = Y := by rw [one_mul]
  have hpt0 : ‖(P.pointAt (j.val + 1) x₀).1‖ ≤ Y :=
    (pi_norm_le_iff_of_nonneg (by linarith)).mpr hslot0
  -- the radius
  set ρx : ℝ := εmot / (C₀ * W) ^ (m + 1) with hρxdef
  have hCW : 1 ≤ C₀ * W := one_le_mul_of_one_le_of_one_le hC₀ hW1
  have hpowpos : 0 < (C₀ * W) ^ (m + 1) := pow_pos (by linarith) _
  refine ⟨ρx, div_pos hεmot hpowpos, ?_, ?_, ?_⟩
  · rw [hρxdef, div_le_one hpowpos]
    exact hεmot1.trans (one_le_pow₀ hCW)
  · have h1 : 1 / ρx = C₀ ^ (m + 1) / εmot * W ^ (m + 1) := by
      rw [hρxdef, one_div_div, mul_pow]; ring
    rw [h1, hWdef, ← pow_mul]
  intro y hy
  have hdist : ‖y - x₀‖ < εmot / (C₀ * W) ^ (m + 1) := by
    rw [← dist_eq_norm]; exact Metric.mem_ball.mp hy
  obtain ⟨hy32, hyord, hyZ, hyF⟩ := hmot j.val W εmot hW1 hεmot hεmot1 x₀ y hord0 hZW hdist
  have hZre : ∀ l : Fin m, j.val ≤ l.val →
      |(flagScales (additiveChartExtension G) y l).re - (flagScales (additiveChartExtension G) x₀ l).re| ≤ εmot := by
    intro l hl
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hyZ l hl)
  have hB4 : ∀ l : Fin m, j < l → |(flagScales (additiveChartExtension G) y l).re| ≤ r / sw + 1 := by
    intro l hl
    have h1 := hZre l (Fin.lt_def.mp hl).le
    have h2 := hlater_le l hl
    have h3 := hpos l hl
    have h4 := abs_sub_abs_le_abs_sub (flagScales (additiveChartExtension G) y l).re
      (flagScales (additiveChartExtension G) x₀ l).re
    rw [abs_of_pos h3] at h4
    linarith
  have hB5 : r - 1 ≤ (flagScales (additiveChartExtension G) y j).re := by
    have h1 := (abs_le.mp (hZre j le_rfl)).1
    linarith
  have hB6 : ∀ t, ‖additiveGeomFactor hmodel X G t (complexOrdinaryPart y)‖ ≤ Kf :=
    fun t => hKf _ hy32 t
  have hB7 : ‖complexOrdinaryPart y - complexOrdinaryPart x₀‖ +
      ∑ l : Fin m, (if j.val ≤ l.val then ‖flagScales (additiveChartExtension G) y l -
        flagScales (additiveChartExtension G) x₀ l‖ else 0) ≤ ε₁ := by
    have h1 : ∑ l : Fin m, (if j.val ≤ l.val then ‖flagScales (additiveChartExtension G) y l -
        flagScales (additiveChartExtension G) x₀ l‖ else 0) ≤ ∑ _l : Fin m, εmot :=
      Finset.sum_le_sum fun l _ => by
        split_ifs with h
        · exact hyZ l h
        · exact hεmot.le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    nlinarith
  refine ⟨hy32, ?_, ?_, hB4, hB5, hB6, hB7⟩
  · -- the polydisc about the band-(j+1) point lies in the wide room
    intro y' hy'2 hy'
    have hmove : ∀ t, ‖(P.pointAt (j.val + 1) y).1 t - (P.pointAt (j.val + 1) x₀).1 t‖ ≤
        η₁ / (4 * Y ^ 3) := by
      intro t
      by_cases ht : P.Early (j.val + 1) t
      · simp only [FlagPresentation.pointAt, if_pos ht, sub_zero, norm_zero]; positivity
      · simp only [FlagPresentation.pointAt, if_neg ht, FlagPresentation.argument]
        have hfj : j.val ≤ flagFirstIndex (P.exponent t) := by
          have : j.val + 1 ≤ flagFirstIndex (P.exponent t) := not_lt.mp ht; omega
        -- exponents of the two points
        set a₀ : ℂ := -∑ l : Fin m, if 0 ≤ l.val then ((P.exponent t l : ℝ) : ℂ) *
          flagScales (additiveChartExtension G) x₀ l else 0 with ha₀
        set a₁ : ℂ := -∑ l : Fin m, if 0 ≤ l.val then ((P.exponent t l : ℝ) : ℂ) *
          flagScales (additiveChartExtension G) y l else 0 with ha₁
        have hs0 : flagShiftFrom (additiveChartExtension G) 0 (P.exponent t) x₀ = Complex.exp a₀ := rfl
        have hs1 : flagShiftFrom (additiveChartExtension G) 0 (P.exponent t) y = Complex.exp a₁ := rfl
        have hΔ : ‖a₁ - a₀‖ ≤ mass t * εmot := by
          have heq : a₁ - a₀ = -∑ l : Fin m, ((P.exponent t l : ℝ) : ℂ) *
              (flagScales (additiveChartExtension G) y l - flagScales (additiveChartExtension G) x₀ l) := by
            rw [ha₀, ha₁]
            simp only [if_pos (Nat.zero_le _), mul_sub, Finset.sum_sub_distrib]
            ring
          rw [heq, norm_neg]
          refine (norm_sum_le _ _).trans ?_
          rw [hmassdef, Finset.sum_mul]
          refine Finset.sum_le_sum fun l _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          by_cases hl : l < fi t
          · rw [hνlow t l hl]; simp
          · have hl' : j.val ≤ l.val := le_trans hfj (by
              have := not_lt.mp hl; exact Fin.le_iff_val_le_val.mp this)
            exact mul_le_mul_of_nonneg_left (hyZ l hl') (abs_nonneg _)
        have hΔ1 : ‖a₁ - a₀‖ ≤ 1 := hΔ.trans ((mul_le_mul_of_nonneg_right (hmass_le t) hεmot.le).trans hεmotm)
        have hexp0 : ‖Complex.exp a₀‖ ≤ 1 := by rw [← hs0]; exact hshift0 t ht
        have hF0 := hKf _ hy32 t
        have hFd := hyF t
        have hsplit : Complex.exp a₁ * P.factor t (complexOrdinaryPart y) -
            Complex.exp a₀ * P.factor t (complexOrdinaryPart x₀) =
            Complex.exp a₀ * ((Complex.exp (a₁ - a₀) - 1) * P.factor t (complexOrdinaryPart y) +
              (P.factor t (complexOrdinaryPart y) - P.factor t (complexOrdinaryPart x₀))) := by
          rw [show a₁ = a₀ + (a₁ - a₀) by ring, Complex.exp_add]; ring
        rw [hs1, hs0, hsplit, norm_mul]
        have hE1 := Complex.norm_exp_sub_one_le hΔ1
        have hinner : ‖(Complex.exp (a₁ - a₀) - 1) * P.factor t (complexOrdinaryPart y) +
            (P.factor t (complexOrdinaryPart y) - P.factor t (complexOrdinaryPart x₀))‖ ≤
            (2 * massAll * Kf + 1) * εmot := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
          have h1 : ‖Complex.exp (a₁ - a₀) - 1‖ * ‖P.factor t (complexOrdinaryPart y)‖ ≤
              (2 * (mass t * εmot)) * Kf :=
            mul_le_mul (hE1.trans (by linarith)) hF0 (norm_nonneg _) (by positivity)
          have h2 : (2 * (mass t * εmot)) * Kf ≤ 2 * massAll * Kf * εmot := by
            have := mul_le_mul_of_nonneg_right (hmass_le t) (by positivity : (0:ℝ) ≤ 2 * εmot * Kf)
            nlinarith
          have h3 : ‖P.factor t (complexOrdinaryPart y) - P.factor t (complexOrdinaryPart x₀)‖ ≤ εmot := hFd
          nlinarith
        calc ‖Complex.exp a₀‖ * ‖(Complex.exp (a₁ - a₀) - 1) * P.factor t (complexOrdinaryPart y) +
              (P.factor t (complexOrdinaryPart y) - P.factor t (complexOrdinaryPart x₀))‖
            ≤ 1 * ((2 * massAll * Kf + 1) * εmot) :=
              mul_le_mul hexp0 hinner (norm_nonneg _) zero_le_one
          _ ≤ η₁ / (4 * Y ^ 3) := by rw [one_mul]; exact hεmotη
    have hclose1 : ‖y'.1 - (P.pointAt (j.val + 1) x₀).1‖ ≤ η₁ / Y ^ 3 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun t => ?_
      have h1 : ‖y'.1 t - (P.pointAt (j.val + 1) y).1 t‖ ≤ ρ := hy' t
      have h2 := hmove t
      have h3 : ‖y'.1 t - (P.pointAt (j.val + 1) x₀).1 t‖ ≤
          ‖y'.1 t - (P.pointAt (j.val + 1) y).1 t‖ +
            ‖(P.pointAt (j.val + 1) y).1 t - (P.pointAt (j.val + 1) x₀).1 t‖ := by
        rw [← sub_add_sub_cancel (y'.1 t) ((P.pointAt (j.val + 1) y).1 t)]; exact norm_add_le _ _
      have h4 : η₁ / (2 * Y ^ 3) + η₁ / (4 * Y ^ 3) ≤ η₁ / Y ^ 3 := by
        have he : η₁ / (2 * Y ^ 3) + η₁ / (4 * Y ^ 3) = (3 / 4) * (η₁ / Y ^ 3) := by
          field_simp; ring
        have hnn : 0 ≤ η₁ / Y ^ 3 := by positivity
        rw [he]; linarith
      change ‖y'.1 t - (P.pointAt (j.val + 1) x₀).1 t‖ ≤ η₁ / Y ^ 3
      linarith [hρη]
    have hclose2 : ‖y'.2 - (P.pointAt (j.val + 1) x₀).2‖ ≤ η₁ / Y ^ 3 := by
      have h0 : (P.pointAt (j.val + 1) x₀).2 = complexOrdinaryPart x₀ := rfl
      rw [hy'2, h0]
      have h1 : εmot ≤ η₁ / (4 * Y ^ 3) := by
        have hpos : (1 : ℝ) ≤ 2 * massAll * Kf + 1 := by nlinarith
        nlinarith [hεmotη]
      have h2 : η₁ / (4 * Y ^ 3) ≤ η₁ / Y ^ 3 :=
        div_le_div_of_nonneg_left hη₁.le hY3 (by linarith)
      linarith
    have hy'mem : y'.2 ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) := by
      rw [hy'2]; exact hy32
    have hmid := hstab Y hY1 (P.pointAt (j.val + 1) x₀) y' hext2 hpt0 hy'mem
      (hclose1.trans (div_le_div_of_nonneg_right hη₁le hY3.le))
      (hclose2.trans (div_le_div_of_nonneg_right hη₁le hY3.le))
    refine ⟨hmid, ?_⟩
    have hηY : η₁ / Y ^ 3 ≤ 1 :=
      (div_le_one hY3).mpr (hη₁1.trans (one_le_pow₀ hY1))
    have h1 : ‖y'.1‖ ≤ ‖(P.pointAt (j.val + 1) x₀).1‖ + ‖y'.1 - (P.pointAt (j.val + 1) x₀).1‖ := by
      have := norm_add_le (P.pointAt (j.val + 1) x₀).1 (y'.1 - (P.pointAt (j.val + 1) x₀).1)
      rwa [add_sub_cancel] at this
    linarith
  · -- the arguments of first index `j` are small
    intro t ht
    have hfij : fi t = j := Fin.ext ht
    simp only [FlagPresentation.argument, norm_mul]
    rw [norm_flagShiftFrom]
    have heq : (∑ l : Fin m, if 0 ≤ l.val then P.exponent t l *
        (flagScales (additiveChartExtension G) y l).re else 0) =
        ∑ l : Fin m, P.exponent t l * (flagScales (additiveChartExtension G) y l).re :=
      Finset.sum_congr rfl fun l _ => if_pos (Nat.zero_le _)
    rw [heq]
    have hνj : 0 < P.exponent t j := by rw [← hfij]; exact hνfi t
    have hlow' : ∀ l, l < j → P.exponent t l = 0 := fun l hl => hνlow t l (hfij ▸ hl)
    -- the dominance of the current exponent in the side weight
    have hdomsw : dominanceSideWeight (P.exponent t) (fi t) ≤ sw := by
      let Pinit := buildInitialPlan_local
        ((additivePrefixJet hmodel X G word (additivePrefixData_mk hmodel X G word)).toCore
          (additiveMap_nodes_pos hmodel G)) R'
      have hwplan : additivePrefixSideWeight hmodel X G word Pinit.working ≤
          (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working.minimumSideWeight :=
        le_max_right _ _
      have hw := hwplan.trans (T.test i').side_weight_guard
      exact (additivePrefixSideWeight_bounds hmodel X G word Pinit.working hw).2.1 t
    have hdom : 4 * ∑ l, |if l = j then 0 else P.exponent t l| ≤ sw * P.exponent t j := by
      have h1 : dominanceSideWeight (P.exponent t) j ≤ sw := by rw [← hfij]; exact hdomsw
      unfold dominanceSideWeight at h1
      have h2 : ∑ l, |if l = j then 0 else P.exponent t l| =
          P.exponent t j * ∑ l, |if l = j then 0 else P.exponent t l / P.exponent t j| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs
        · simp
        · rw [abs_div, abs_of_pos hνj]; field_simp
      rw [h2]
      have h3 : 0 ≤ ∑ l, |if l = j then 0 else P.exponent t l / P.exponent t j| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      nlinarith
    have hlow_sum := current_weighted_sum_lower (P.exponent t)
      (fun l => (flagScales (additiveChartExtension G) y l).re) j r sw hsw (by linarith)
      hlow' hνj hB5 hB4 hdom
    have hcur : (4 / (3 * P.exponent t (fi t))) * (P.exponent t (fi t) + mass t + Lρ) ≤ r :=
      (hMcur t).trans hrMcur
    rw [hfij] at hcur
    have hkey : -(∑ l, P.exponent t l * (flagScales (additiveChartExtension G) y l).re) ≤
        -Real.log (4 * Kf / ρ) := by
      have h1 : P.exponent t j + mass t + Lρ ≤ 3 * P.exponent t j / 4 * r := by
        have h2 := mul_le_mul_of_nonneg_left hcur (by positivity : (0:ℝ) ≤ 3 * P.exponent t j / 4)
        have h3 : 3 * P.exponent t j / 4 * ((4 / (3 * P.exponent t j)) *
            (P.exponent t j + mass t + Lρ)) = P.exponent t j + mass t + Lρ := by
          field_simp
        linarith
      have h4 : Real.log (4 * Kf / ρ) ≤ Lρ := le_abs_self _
      have h5 : (∑ l : Fin m, |P.exponent t l|) = mass t := rfl
      linarith
    have hexp : Real.exp (-(∑ l, P.exponent t l * (flagScales (additiveChartExtension G) y l).re)) ≤
        ρ / (4 * Kf) := by
      calc Real.exp (-(∑ l, P.exponent t l * (flagScales (additiveChartExtension G) y l).re))
          ≤ Real.exp (-Real.log (4 * Kf / ρ)) := Real.exp_le_exp.mpr hkey
        _ = ρ / (4 * Kf) := by
            rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
    have hF := hB6 t
    calc Real.exp (-(∑ l, P.exponent t l * (flagScales (additiveChartExtension G) y l).re)) *
          ‖P.factor t (complexOrdinaryPart y)‖ ≤ ρ / (4 * Kf) * Kf :=
          mul_le_mul hexp hF (norm_nonneg _) (by positivity)
      _ = ρ / 4 := by
          have hK0 : Kf ≠ 0 := by linarith
          field_simp

/-- `additive_laterFringe_ball` and `additive_lastFringe_ball` together, for every band `j` with `j + 1 ≤ m`. -/
theorem additive_fringe_ball_le (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b
      (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R').working ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (sign : Bool) (j : Fin m) (hj1 : j.val + 1 ≤ m) (M ε₁ : ℝ) (hε₁ : 0 < ε₁) :
    ∃ (ρ Kf Cp : ℝ) (P : ℕ) (H₀ : RateThreshold m), 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ Kf ∧
      (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i' z, z ∈ ((T.test i').geometry.room sign j).fringe → H₀.Ready (T.test i').path z.re →
        (∀ l, flagScales (additiveChartExtension G) ((T.test i').input z) l =
          ((T.test i').geometry.determination sign j).scale l z) ∧
        M ≤ (((T.test i').geometry.determination sign j).scale j z).re ∧
        ∃ ρx : ℝ, 0 < ρx ∧ ρx ≤ 1 ∧
          1 / ρx ≤ Cp * (1 + (((T.test i').geometry.determination sign j).scale j z).re) ^ P ∧
          ∀ y ∈ Metric.ball ((T.test i').input z) ρx,
            complexOrdinaryPart y ∈ Metric.ball (complexify b) (3 / 2 * additiveOrdRadius X G) ∧
            (∀ y' : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n, y'.2 = complexOrdinaryPart y →
              (∀ t, ‖y'.1 t - ((additiveGeomPresentation hmodel X G).pointAt (j.val + 1) y).1 t‖ ≤ ρ) →
              y' ∈ additiveGeomMidRoom hmodel X G ∧ ‖y'.1‖ ≤ Kf + 2) ∧
            (∀ t, (additiveGeomPresentation hmodel X G).Current j.val t →
              ‖(additiveGeomPresentation hmodel X G).argument t y‖ ≤ ρ / 4) ∧
            (∀ l : Fin m, j < l → |(flagScales (additiveChartExtension G) y l).re| ≤
              (((T.test i').geometry.determination sign j).scale j z).re /
                (T.test i').geometry.sideWeight + 1) ∧
            (((T.test i').geometry.determination sign j).scale j z).re - 1 ≤
              (flagScales (additiveChartExtension G) y j).re ∧
            (∀ t, ‖additiveGeomFactor hmodel X G t (complexOrdinaryPart y)‖ ≤ Kf) ∧
            ‖complexOrdinaryPart y - complexOrdinaryPart ((T.test i').input z)‖ +
                ∑ l : Fin m, (if j.val ≤ l.val then ‖flagScales (additiveChartExtension G) y l -
                  flagScales (additiveChartExtension G) ((T.test i').input z) l‖ else 0) ≤ ε₁ := by
  rcases Nat.lt_or_eq_of_le hj1 with h | h
  · exact additive_laterFringe_ball hmodel X G word R' T hrooms sign j h M ε₁ hε₁
  · exact additive_lastFringe_ball hmodel X G word R' T hrooms sign j h M ε₁ hε₁

end Hilbert16.AdditiveA
