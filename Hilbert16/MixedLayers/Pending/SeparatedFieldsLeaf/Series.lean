import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Pending.MixedChargeRoomsBound
import Hilbert16.MixedLayers.Pending.MixedLeafBridge
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.Private
import Hilbert16.MixedLayers.Pending.SeparatedFieldsLeaf.SeriesBounds
import Hilbert16.OneRateLayers.FlagEvaluation
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagEvaluationCoeff
import Hilbert16.Retest.FormalArray
noncomputable section

namespace Hilbert16.MixedLayers.SeparatedFieldsLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

private abbrev mlbCoeffFun := @(existing% Hilbert16.MixedLayers.mlbCoeffFun from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev mlb_coeffFun_analyticAt := @(existing% Hilbert16.MixedLayers.mlb_coeffFun_analyticAt from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev mlb_coeffFun_tsum := @(existing% Hilbert16.MixedLayers.mlb_coeffFun_tsum from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev mlb_complexify_continuous := @(existing% Hilbert16.MixedLayers.mlb_complexify_continuous from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev mlb_eq_zero_on_ball := @(existing% Hilbert16.MixedLayers.mlb_eq_zero_on_ball from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev mlb_eventually_zero_of_germ := @(existing% Hilbert16.MixedLayers.mlb_eventually_zero_of_germ from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev mlb_germ_congr := @(existing% Hilbert16.MixedLayers.mlb_germ_congr from Hilbert16.MixedLayers.Pending.MixedLeafBridge)
private abbrev mlb_germ_sum := @(existing% Hilbert16.MixedLayers.mlb_germ_sum from Hilbert16.MixedLayers.Pending.MixedLeafBridge)

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {E : FlagChartExtension D}

theorem evaluation_tsum (P : FlagPresentation E) (e : Space m)
    (f : ℕ → (Fin P.count → ℂ) × ComplexSpace n → ℂ)
    {r : ℝ} (hr : 0 < r) {W : ℕ → ℝ} (hWs : Summable W) (hW0 : ∀ q, 0 ≤ W q)
    (hdat : ∀ z ∈ Metric.ball (0 : Fin P.count → ℂ) r ×ˢ Metric.ball (complexify b) r,
      z.2 ∈ P.ordinaryDomain)
    (hU : ∀ q z, z ∈ Metric.ball (0 : Fin P.count → ℂ) r ×ˢ Metric.ball (complexify b) r →
      AnalyticAt ℂ (f q) z ∧ ‖f q z‖ ≤ W q)
    (hfin : {p : ℕ | (P.flagEvaluation (f p)).coeff (exponentOfCoordinates m e) ≠ 0}.Finite) :
    ∑ᶠ p : ℕ, (P.flagEvaluation (f p)).coeff (exponentOfCoordinates m e) =
      (P.flagEvaluation (fun z => ∑' q, f q z)).coeff (exponentOfCoordinates m e) := by
  classical
  set U0 := Metric.ball (0 : Fin (P.count) → ℂ) r ×ˢ
    Metric.ball (complexify b : ComplexSpace n) r with hU0
  have hU0open : IsOpen U0 := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hb0 : ((0 : Fin (P.count) → ℂ), complexify b) ∈ U0 :=
    ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
  have hUsetO : IsOpen {t : Space n | ((0 : Fin (P.count) → ℂ), complexify t) ∈ U0} :=
    hU0open.preimage (continuous_const.prodMk mlb_complexify_continuous)
  obtain ⟨R2, hR2, hballR2⟩ := Metric.isOpen_iff.mp hUsetO b hb0
  have hdom : ∀ t : Space n, ((0 : Fin (P.count) → ℂ), complexify t) ∈ U0 →
      complexify t ∈ P.ordinaryDomain := fun t ht => hdat _ ht
  have hb : complexify b ∈ P.ordinaryDomain := hdom b hb0
  have hTS : AnalyticOnNhd ℂ (fun z => ∑' q, f q z) U0 :=
    analyticOnNhd_tsum_countable_local hU0open (fun q z hz => (hU q z hz).1) hWs
      (fun q z hz => (hU q z hz).2)
  have hSA : ∀ q : ℕ, P.SmallAnalytic
      (fun y : (Fin P.count → ℂ) × ComplexSpace n => f q y) :=
    fun q => ⟨r, Metric.ball (complexify b : ComplexSpace n) r, hr, Metric.isOpen_ball, Metric.mem_ball_self hr,
      fun z hz => (hU q z hz).1⟩
  have hSAV : P.SmallAnalytic (fun z => ∑' q, f q z) := by
    exact ⟨r, Metric.ball (complexify b : ComplexSpace n) r, hr, Metric.isOpen_ball,
      Metric.mem_ball_self hr, hTS⟩
  have G1 : ∀ q : ℕ, (P.flagEvaluation
      (fun y : (Fin P.count → ℂ) × ComplexSpace n => f q y)).coeff (exponentOfCoordinates m e) =
      ordinaryGermAt b (mlbCoeffFun P e (fun y => f q y)) :=
    fun q => FlagPresentation.flagEvaluation_coeff _ (hSA q) hb e
  have G2 : (P.flagEvaluation (fun z => ∑' q, f q z)).coeff
      (exponentOfCoordinates m e) =
      ordinaryGermAt b (mlbCoeffFun P e (fun z => ∑' q, f q z)) :=
    FlagPresentation.flagEvaluation_coeff _ hSAV hb e
  have hgerm0 : ∀ q ∉ hfin.toFinset,
      ordinaryGermAt b (mlbCoeffFun P e (fun y => f q y)) = 0 := by
    intro q hq
    rw [← G1 q]
    by_contra h
    exact hq (hfin.mem_toFinset.mpr h)
  have hzero : ∀ q ∉ hfin.toFinset, ∀ t ∈ Metric.ball b R2,
      mlbCoeffFun P e (fun y => f q y) t = 0 := by
    intro q hq t ht
    have hG : ∀ t' ∈ Metric.ball b R2, AnalyticAt ℝ (mlbCoeffFun P e
        (fun y => f q y)) t' := fun t' ht' =>
      mlb_coeffFun_analyticAt _ e _ (fun z hz => (hU q z hz).1) hdom t' (hballR2 ht')
    exact mlb_eq_zero_on_ball hR2 hG
      (mlb_eventually_zero_of_germ (mlb_coeffFun_analyticAt _ e _ (fun z hz => (hU q z hz).1) hdom b hb0)
        (hgerm0 q hq)) ht
  have hmain : ∀ t ∈ Metric.ball b R2, mlbCoeffFun P e
      (fun z => ∑' q, f q z) t =
      ∑ q ∈ hfin.toFinset, mlbCoeffFun P e (fun y => f q y) t := by
    intro t ht
    have hct : ((0 : Fin (P.count) → ℂ), complexify t) ∈ U0 := hballR2 ht
    have hball : ∀ y : (Fin (P.count) → ℂ) × ComplexSpace n, y.2 = complexify t →
        (∀ s, ‖y.1 s - (0 : Fin (P.count) → ℂ) s‖ ≤ r / 2) → y ∈ U0 := by
      intro y hy2 hy1
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        have hn : ‖y.1‖ ≤ r / 2 := (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun s => by simpa using hy1 s
        linarith
      · rw [hy2]
        exact hct.2
    refine (mlb_coeffFun_tsum P e (fun q y => f q y)
      hU0open hWs hW0 (fun q => ⟨fun z hz => (hU q z hz).1, fun z hz => (hU q z hz).2⟩) t (half_pos hr)
      hball).trans ?_
    exact tsum_eq_sum fun q hq => hzero q hq t ht
  have hL : ∑ᶠ p : ℕ, (P.flagEvaluation
      (fun y : (Fin P.count → ℂ) × ComplexSpace n => f p y)).coeff (exponentOfCoordinates m e) =
      ∑ q ∈ hfin.toFinset, ordinaryGermAt b (mlbCoeffFun P e
        (fun y => f q y)) := by
    rw [finsum_congr G1]
    apply finsum_eq_sum_of_support_subset
    intro p hp
    rw [Function.mem_support] at hp
    rw [Finset.mem_coe]
    by_contra h
    exact hp (hgerm0 p h)
  have hR : (P.flagEvaluation (fun z => ∑' q, f q z)).coeff
      (exponentOfCoordinates m e) = ordinaryGermAt b (fun t => ∑ q ∈ hfin.toFinset,
        mlbCoeffFun P e (fun y => f q y) t) := by
    rw [G2]
    exact mlb_germ_congr (Filter.eventually_of_mem (Metric.ball_mem_nhds b hR2) hmain)
  rw [hL, hR, mlb_germ_sum hfin.toFinset (fun q => mlbCoeffFun P e
    (fun y => f q y)) (fun q _ => mlb_coeffFun_analyticAt _ e _ (fun z hz => (hU q z hz).1) hdom b hb0)]

end Hilbert16.MixedLayers.SeparatedFieldsLeaf
