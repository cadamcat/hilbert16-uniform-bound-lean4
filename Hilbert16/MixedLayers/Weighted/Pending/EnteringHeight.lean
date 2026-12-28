import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- On an entering band room the angular height is at least half the reciprocal of the previous
angular speed, beyond common thresholds. Source: `02-flags.tex:581–634`; `08-mixed.tex:599–606`. -/
private lemma enteringHeight_atHeight_re (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).re = u := by
  simp [atHeight]

private lemma enteringHeight_atHeight_im (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).im = lateralSign sign * v := by
  simp [atHeight]

private lemma enteringHeight_signedHeight_atHeight (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

theorem entering_height_lower (j : Fin m) (hj : 0 < j.val) (W : PacketRequest m n k b) (M : ℝ)
    (pw : ℕ) (εm : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W, TestControls M pw εm T →
      ∀ sign z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
        1 ≤ 2 * |z.im| * T.path.rate ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ z.re := by
  have hm : 0 < m := by omega
  let p : Fin m := ⟨j.val - 1, by omega⟩
  have hpval : p.val + 1 = j.val := by
    dsimp [p]
    omega
  let last : Fin m := ⟨m - 1, by omega⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ u ≥ U, εm.value u ≤ (1 / 3 : ℝ) :=
    Filter.mem_atTop_sets.mp (εm.tends_zero (Iic_mem_nhds (by norm_num)))
  let thresholdLog : ℝ := max 1 (2 * M * W.maximumJoinEpsilon p)
  let H : RateThreshold m := ⟨[
    (RateExpression.logarithm p, thresholdLog),
    (RateExpression.logarithm last, Real.exp U)]⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    simp [H] at he
    rcases he with rfl | rfl
    · exact Or.inl ⟨p, rfl⟩
    · exact Or.inl ⟨last, rfl⟩
  intro T hT sign z hz hready
  let G := T.geometry
  let u := z.re
  have hroomStart : (G.room sign j).start < u := hz.1
  have hcommon : G.commonStart < u := by
    rw [← G.common_start sign j]
    exact hroomStart
  have hpathStart : T.path.start < u := lt_of_le_of_lt G.path_start hcommon
  have hpstart : (G.room sign p).start < u := by
    rw [G.common_start sign p]
    exact hcommon
  have hreadyP : thresholdLog ≤ T.path.referenceLog p u := by
    have h := hready (RateExpression.logarithm p, thresholdLog) (by simp [H])
    simpa [RateExpression.eval] using h
  have hreadyLast : Real.exp U ≤ T.path.referenceLog last u := by
    have h := hready (RateExpression.logarithm last, Real.exp U) (by simp [H])
    simpa [RateExpression.eval] using h
  have hsmallest : T.path.smallestNode = last := by
    apply Fin.ext
    dsimp [last]
    have h := T.path.smallest_last
    omega
  have hUu : U ≤ u := by
    rw [← hsmallest, T.path.smallest_log u hpathStart, Real.exp_le_exp] at hreadyLast
    exact hreadyLast
  have herr : G.error.value u ≤ (1 / 3 : ℝ) :=
    (hT.2.2.2 u hcommon.le).trans (hU u hUu)
  have hMpos : 0 < M := lt_of_lt_of_le G.constant_positive hT.1
  have hepsMax : 0 < W.maximumJoinEpsilon p := W.maximumJoinEpsilon_positive p
  have heps : 0 < G.epsilon p := G.epsilon_positive p
  have hepsBound : G.epsilon p ≤ W.maximumJoinEpsilon p := T.join_epsilon_guard p
  have hlogOne : (1 : ℝ) ≤ thresholdLog := le_max_left _ _
  have hlogNonneg : 0 ≤ T.path.referenceLog p u := by
    exact le_trans (by linarith) hreadyP
  have hdiv : T.path.referenceLog p u / M ≤ T.path.referenceLog p u / G.constant :=
    div_le_div_of_nonneg_left hlogNonneg G.constant_positive hT.1
  have hlarge : 2 * M * W.maximumJoinEpsilon p ≤ T.path.referenceLog p u := by
    have hbase : 2 * M * W.maximumJoinEpsilon p ≤ thresholdLog := by
      dsimp [thresholdLog]
      exact le_max_right _ _
    exact hbase.trans hreadyP
  have hrateLower : 2 * W.maximumJoinEpsilon p ≤ T.path.rate p u := by
    have hratio : 2 * W.maximumJoinEpsilon p ≤ T.path.referenceLog p u / M := by
      rw [le_div_iff₀ hMpos]
      nlinarith [hlarge]
    exact hratio.trans (hdiv.trans (G.real_rate_bounds sign p p u hpstart).1)
  have hratePos : 0 < T.path.rate p u := G.rates_positive sign p u hpstart
  have hepsRatio : G.epsilon p / T.path.rate p u ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ hratePos).2
    linarith
  let w : ℂ := atHeight sign u ((G.room sign p).good u)
  have hwdom : w ∈ (G.room sign p).domain := by
    have hord := (G.room sign p).ordered u hpstart
    have hcollar := (G.room sign p).collar_positive u hpstart
    have hside := (G.room sign p).side_positive u hpstart
    simp only [w, BandRoom.domain, Set.mem_setOf_eq, enteringHeight_atHeight_re,
      enteringHeight_signedHeight_atHeight]
    exact ⟨hpstart, by linarith [hord.1], by linarith [hord.2.1, hord.2.2, hside]⟩
  have hwre : w.re = u := by
    dsimp [w]
    exact enteringHeight_atHeight_re sign u _
  have hwim : w.im = lateralSign sign * (G.room sign p).good u := by
    dsimp [w]
    exact enteringHeight_atHeight_im sign u _
  let theta : ℝ := ((G.determination sign p).logarithm p w).im
  have hphase := G.good_phase sign p u hpstart
  have hphaseTheta :
      0 < lateralSign sign * theta ∧ lateralSign sign * theta < Real.pi / 2 := by
    simpa [theta, w] using hphase
  have hthetaCos : Real.cos theta = G.epsilon p / T.path.rate p u := by
    simpa [theta, w] using G.good_equation sign p u hpstart
  have hthetaCosUpper : Real.cos theta ≤ (1 / 2 : ℝ) := by
    rw [hthetaCos]
    exact hepsRatio
  have hsignAbs : |lateralSign sign| = 1 := by
    cases sign <;> simp [lateralSign]
  have hcosSign : Real.cos (lateralSign sign * theta) = Real.cos theta := by
    cases sign <;> simp [lateralSign]
  have hphaseLower : Real.pi / 3 ≤ lateralSign sign * theta := by
    by_contra hnot
    have hlt : lateralSign sign * theta < Real.pi / 3 := lt_of_not_ge hnot
    have hzero : 0 ≤ lateralSign sign * theta := le_of_lt hphaseTheta.1
    have hthirdPos : 0 ≤ Real.pi / 3 := by positivity
    have hthirdLe : Real.pi / 3 ≤ Real.pi := by nlinarith [Real.pi_pos]
    have hangleMem : lateralSign sign * theta ∈ Set.Icc 0 Real.pi :=
      ⟨hzero, hlt.le.trans hthirdLe⟩
    have hthirdMem : Real.pi / 3 ∈ Set.Icc 0 Real.pi := ⟨hthirdPos, hthirdLe⟩
    have hcosStrict := Real.strictAntiOn_cos hangleMem hthirdMem hlt
    rw [Real.cos_pi_div_three, hcosSign] at hcosStrict
    linarith
  have hthetaAbsLower : Real.pi / 3 ≤ |theta| := by
    calc
      Real.pi / 3 ≤ lateralSign sign * theta := hphaseLower
      _ = |lateralSign sign * theta| := (abs_of_pos hphaseTheta.1).symm
      _ = |theta| := by rw [abs_mul, hsignAbs]; simp
  have hgoodPos : 0 < (G.room sign p).good u := (G.room sign p).collar_small u hpstart |>.1
  have hangular0 := G.angular_imaginary sign p p w le_rfl hwdom
  change |theta - w.im * T.path.rate p w.re| ≤
    G.error.value w.re * |w.im| * T.path.rate p w.re at hangular0
  rw [hwre] at hangular0
  have himAbs : |w.im| = (G.room sign p).good u := by
    rw [hwim, abs_mul, hsignAbs, abs_of_pos hgoodPos]
    simp
  rw [himAbs] at hangular0
  have hqPos : 0 ≤ (G.room sign p).good u * T.path.rate p u :=
    mul_nonneg hgoodPos.le hratePos.le
  have hqAbs : |w.im * T.path.rate p u| =
      (G.room sign p).good u * T.path.rate p u := by
    rw [abs_mul, himAbs, abs_of_pos hratePos]
  have hangular :
      |theta - w.im * T.path.rate p u| ≤
        (1 / 3 : ℝ) * ((G.room sign p).good u * T.path.rate p u) := by
    calc
      |theta - w.im * T.path.rate p u| ≤
          G.error.value u * (G.room sign p).good u * T.path.rate p u := by
            simpa [mul_assoc] using hangular0
      _ ≤ (1 / 3 : ℝ) * ((G.room sign p).good u * T.path.rate p u) := by
            simpa [mul_assoc] using (mul_le_mul_of_nonneg_right herr hqPos)
  have hthetaAbsUpper : |theta| ≤
      (4 / 3 : ℝ) * ((G.room sign p).good u * T.path.rate p u) := by
    apply abs_le.mpr
    have hdiff := abs_le.mp hangular
    have hqBound :
        -((G.room sign p).good u * T.path.rate p u) ≤ w.im * T.path.rate p u ∧
          w.im * T.path.rate p u ≤ (G.room sign p).good u * T.path.rate p u := by
      have hq : |w.im * T.path.rate p u| ≤
          (G.room sign p).good u * T.path.rate p u := by rw [hqAbs]
      exact abs_le.mp hq
    constructor <;> linarith [hdiff.1, hdiff.2, hqBound.1, hqBound.2]
  have hgoodRate : Real.pi / 4 ≤
      (G.room sign p).good u * T.path.rate p u := by
    linarith [hthetaAbsLower, hthetaAbsUpper]
  have henter := G.entering_boundary sign j hj u hcommon
  have hboundaryLower :
      (3 / 4 : ℝ) * (G.room sign p).good u ≤ (G.room sign j).lower u := by
    rw [henter]
    have hcollar := (G.room sign p).collar_small u hpstart
    linarith
  have hheightPos : 0 < signedHeight sign z := by
    have hzLower := hz.2.1
    linarith [hboundaryLower, hgoodPos]
  have himZ : |z.im| = signedHeight sign z := by
    cases sign with
    | false =>
        have hzneg : z.im < 0 := by
          have h := hheightPos
          simpa [signedHeight, lateralSign] using h
        calc
          |z.im| = -z.im := abs_of_neg hzneg
          _ = signedHeight false z := by simp [signedHeight, lateralSign]
    | true =>
        have hzpos : 0 < z.im := by
          have h := hheightPos
          simpa [signedHeight, lateralSign] using h
        calc
          |z.im| = z.im := abs_of_pos hzpos
          _ = signedHeight true z := by simp [signedHeight, lateralSign]
  have hheightLower :
      (3 / 4 : ℝ) * (G.room sign p).good u < |z.im| := by
    rw [himZ]
    exact lt_of_le_of_lt hboundaryLower hz.2.1
  have hproductLower :
      (3 / 4 : ℝ) * (G.room sign p).good u * T.path.rate p u <
        |z.im| * T.path.rate p u :=
    mul_lt_mul_of_pos_right hheightLower hratePos
  have hpiThird : (1 : ℝ) ≤ Real.pi / 3 := by
    have hcosBound : 1 - (Real.pi / 3) ^ 2 / 2 ≤ Real.cos (Real.pi / 3) :=
      Real.one_sub_sq_div_two_le_cos
    rw [Real.cos_pi_div_three] at hcosBound
    have hnonneg : 0 ≤ Real.pi / 3 := by positivity
    nlinarith only [hcosBound, hnonneg, sq_nonneg (Real.pi / 3 - 1)]
  have hpiLower : (3 : ℝ) ≤ Real.pi := by linarith
  change 1 ≤ 2 * |z.im| * T.path.rate p u
  linarith [hproductLower, hgoodRate, hpiLower]

end Hilbert16.MixedLayers
