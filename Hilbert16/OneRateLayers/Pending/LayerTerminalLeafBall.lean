import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerLeafBridge
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.BoxNear
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.LayerExponentPos
import Hilbert16.OneRateLayers.Pending.LayerFactorAnalytic
import Hilbert16.OneRateLayers.Pending.LayerJetGevreyWide
import Hilbert16.OneRateLayers.Pending.LayerLeafDegree
import Hilbert16.OneRateLayers.Pending.LayerValueWide
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.Retest.PrefixSupport
/-! # Uniform balls of the terminal layer values -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- A lexicographically positive exponent tuple has a nonzero coordinate, so its first nonzero
coordinate lies below its length. -/
private theorem flagFirstIndex_lt_of_exponent_pos {p : ℕ} {ν : Space p}
    (hpos : 0 < exponentOfCoordinates p ν) : flagFirstIndex ν < p := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < p, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push_neg at h
    have hν : ν = 0 := funext fun i => h i.val i.isLt
    rw [hν, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hfi : flagFirstIndex ν = Nat.find hex := by
    simp only [flagFirstIndex]
    exact dif_pos hex
  rw [hfi]
  exact (Nat.find_spec hex).1

/-- The shift of an exponent from the first node at or after the band `m` is trivial. -/
private theorem flagShiftFrom_top {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    (ν : Space m) (x : ComplexSpace (n + k)) : flagShiftFrom E m ν x = 1 := by
  unfold flagShiftFrom
  have h0 : ∀ l : Fin m, (if m ≤ l.val then (ν l : ℂ) * flagScales E x l else 0) = 0 :=
    fun l => if_neg (not_le.mpr l.isLt)
  simp [h0]

/-- The ordinary point of the extended argument `(w, 0)` is `w`. -/
private theorem complexOrdinaryPart_append_zero {v : ComplexSpace n} :
    complexOrdinaryPart (Fin.append v 0 : ComplexSpace (n + k)) = v := by
  funext j
  simp [complexOrdinaryPart]

/-- At the band `m` with every small argument early, the evaluation point is `(0, v)`. -/
private theorem flagPresentation_pointAt_top {C : RealFlagCoordinates F n b}
    {E : FlagChartExtension C} (P : FlagPresentation E) (hE : ∀ t, P.Early m t)
    (v : ComplexSpace n) : P.pointAt m (Fin.append v 0) = ((0 : Fin P.count → ℂ), v) := by
  unfold FlagPresentation.pointAt
  refine Prod.ext ?_ ?_
  · funext t
    simp [hE t]
  · funext j
    simp [complexOrdinaryPart]

/-- Taylor coefficients of a function holomorphic on an open set are holomorphic in the point. -/
private theorem layerLeaf_smallTaylorCoeff_analyticAt {p : ℕ}
    (g : (Fin p → ℂ) × ComplexSpace n → ℂ) {U : Set ((Fin p → ℂ) × ComplexSpace n)}
    (hg : AnalyticOnNhd ℂ g U) (β : Fin p → ℕ) {y : (Fin p → ℂ) × ComplexSpace n}
    (hy : y ∈ U) :
    AnalyticAt ℂ (fun z => smallTaylorCoeff g z β) y := by
  have hD : AnalyticAt ℂ (iteratedFDeriv ℂ (multiIndexList β).length g) y :=
    hg.iteratedFDeriv (multiIndexList β).length y hy
  let v : Fin (multiIndexList β).length → (Fin p → ℂ) × ComplexSpace n :=
    fun r => ((Pi.single ((multiIndexList β).get r) 1 : Fin p → ℂ), (0 : ComplexSpace n))
  let L : ContinuousMultilinearMap ℂ
      (fun _ : Fin (multiIndexList β).length => (Fin p → ℂ) × ComplexSpace n) ℂ →L[ℂ] ℂ :=
    ContinuousMultilinearMap.apply ℂ _ ℂ v
  have hmul : AnalyticAt ℂ (fun z => L (iteratedFDeriv ℂ (multiIndexList β).length g z) *
      (∏ t, ((β t).factorial : ℂ))⁻¹) y :=
    ((L.analyticAt (iteratedFDeriv ℂ (multiIndexList β).length g y)).comp hD).mul
      (analyticAt_const (v := (∏ t, ((β t).factorial : ℂ))⁻¹) (x := y))
  have hfun : (fun z => smallTaylorCoeff g z β) = fun z =>
      L (iteratedFDeriv ℂ (multiIndexList β).length g z) * (∏ t, ((β t).factorial : ℂ))⁻¹ := by
    funext z
    rw [smallTaylorCoeff, div_eq_mul_inv]
    rfl
  rw [hfun]
  exact hmul

/-- The bounded arguments of a layer chart are continuous on its ordinary domain. -/
private theorem continuousOn_layerBoundedPointAt' {C : LayerCertificate K S}
    {A : PrimitiveFlagMap (.layer S C) D} {E : FlagChartExtension D} (Y : LayerChartData A E) :
    ContinuousOn (layerBoundedPointAt Y) Y.ordinaryDomain := by
  have hbounded (j : Fin a) : ContinuousOn (Y.bounded j).value Y.ordinaryDomain := by
    refine (Y.bounded j).analytic.continuousOn.mono fun w hw => ?_
    unfold LayerChartData.ordinaryDomain at hw
    exact Set.mem_iInter.mp hw.2 j
  have hlayout : ContinuousOn
      (fun w => layerComplexLayout C (fun j => (Y.bounded j).value w)) Y.ordinaryDomain := by
    unfold layerComplexLayout
    refine continuousOn_finsetSum Finset.univ fun j _ => ?_
    exact (hbounded j).smul
      (continuousOn_const : ContinuousOn
        (fun _ : ComplexSpace n => layerDirection (C.layout (Pi.single j (1 : ℝ)))) Y.ordinaryDomain)
  unfold layerBoundedPointAt
  exact continuous_snd.comp_continuousOn hlayout

/-- The layer box margin is nonnegative and at most half the smallest library radius. -/
private theorem layerBoxMargin_bounds {C : LayerCertificate K S} (B' : LayerLibrarySize N)
    (A : PrimitiveFlagMap (.layer S C) D) :
    0 ≤ layerBoxMargin B' A ∧
      layerBoxMargin B' A ≤ min B'.amplitude (min B'.inputRadius B'.parameterRadius) / 2 := by
  have hP : 0 ≤ min B'.amplitude (min B'.inputRadius B'.parameterRadius) / 2 :=
    div_nonneg (le_min B'.amplitude_positive.le
      (le_min B'.input_positive.le B'.parameter_positive.le)) (by norm_num)
  unfold layerBoxMargin
  dsimp only
  refine ⟨le_max_left _ _, max_le hP ?_⟩
  have key : ∀ x y : ℝ, min x y / 2 ≤ x / 2 := fun x y => by
    have := min_le_left x y
    linarith
  exact (key _ _).trans (by linarith)

/-- The shrunken box radii keep a uniform slack of a quarter of the smallest library radius. -/
private theorem layerBoxMargin_fits {C : LayerCertificate K S} (B' : LayerLibrarySize N)
    (A : PrimitiveFlagMap (.layer S C) D) :
    min B'.amplitude (min B'.inputRadius B'.parameterRadius) / 4 ≤
      min (B'.amplitude - layerBoxMargin B' A)
        (min (B'.inputRadius - layerBoxMargin B' A) (B'.parameterRadius - layerBoxMargin B' A)) / 2 := by
  obtain ⟨-, hm⟩ := layerBoxMargin_bounds B' A
  have h1 := min_le_left B'.amplitude (min B'.inputRadius B'.parameterRadius)
  have h2 := min_le_right B'.amplitude (min B'.inputRadius B'.parameterRadius)
  have h3 := min_le_left B'.inputRadius B'.parameterRadius
  have h4 := min_le_right B'.inputRadius B'.parameterRadius
  have hA : min B'.amplitude (min B'.inputRadius B'.parameterRadius) / 2 ≤
      B'.amplitude - layerBoxMargin B' A := by linarith
  have hI : min B'.amplitude (min B'.inputRadius B'.parameterRadius) / 2 ≤
      B'.inputRadius - layerBoxMargin B' A := by linarith
  have hP : min B'.amplitude (min B'.inputRadius B'.parameterRadius) / 2 ≤
      B'.parameterRadius - layerBoxMargin B' A := by linarith
  have hmin := le_min hA (le_min hI hP)
  linarith

/-- **Uniform balls of the terminal layer values**: for every exponent tuple there are a radius and a
bound such that the terminal function `layerLeafValue` is analytic and bounded on the ball of that radius
about every point of the layer box room.
Source: `07-regular.tex:478–509`; `08-mixed.tex:1240–1246`. -/
theorem layerLeafValue_ball_bound (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D) (ν : Space m) :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ w ∈ layerBoxRoom B (layerChartData A),
      AnalyticOnNhd ℂ (layerLeafValue X C word A ν) (Metric.ball w r) ∧
        ∀ w' ∈ Metric.ball w r, ‖layerLeafValue X C word A ν w'‖ ≤ M := by
  classical
  obtain ⟨Dd, hDd⟩ := layerLeafExtract_degree_zero X C word A ν
  have hρ : 0 < layerChartRadius A := layerChartRadius_pos A
  have hpos_amp : 0 < B.amplitude := B.amplitude_positive
  have hpos_inp : 0 < B.inputRadius := B.input_positive
  have hpos_par : 0 < B.parameterRadius := B.parameter_positive
  have hP3 : 0 < min B.amplitude (min B.inputRadius B.parameterRadius) :=
    lt_min hpos_amp (lt_min hpos_inp hpos_par)
  have hR0 : Metric.closedBall (complexify b) (2 * layerChartRadius A) ⊆
      (layerBaseChartData A).ordinaryDomain :=
    (Metric.closedBall_subset_ball (by linarith)).trans (ball_layerChartRadius A)
  have hcont : ContinuousOn (layerBoundedPointAt (layerBaseChartData A))
      (Metric.closedBall (complexify b) (2 * layerChartRadius A)) :=
    (continuousOn_layerBoundedPointAt' (layerBaseChartData A)).mono hR0
  -- the compact set of base points whose bounded arguments lie in the closed 3/2 box
  obtain ⟨Q, hQdef⟩ : ∃ Q : Set (ComplexSpace n),
      Q = Metric.closedBall (complexify b) (2 * layerChartRadius A) ∩
        {v : ComplexSpace n |
          ‖(layerBoundedPointAt (layerBaseChartData A) v).1‖ ≤ 3 / 2 * B.amplitude ∧
          ‖(layerBoundedPointAt (layerBaseChartData A) v).2.1‖ ≤ 3 / 2 * B.amplitude ∧
          ‖(layerBoundedPointAt (layerBaseChartData A) v).2.2.1 - (S.base.stateCenter : ℂ)‖ ≤
            3 / 2 * B.inputRadius ∧
          ‖(layerBoundedPointAt (layerBaseChartData A) v).2.2.2 -
            complexify S.base.parameterCenter‖ ≤ 3 / 2 * B.parameterRadius} := ⟨_, rfl⟩
  have hQR0 : ∀ v ∈ Q, v ∈ Metric.closedBall (complexify b) (2 * layerChartRadius A) := by
    intro v hv
    rw [hQdef] at hv
    exact hv.1
  have hQwide : ∀ v ∈ Q,
      ((0 : Fin (m + 3) → ℂ), v) ∈ layerWideRoom (B := B) (layerBaseChartData A) := by
    intro v hv
    rw [hQdef] at hv
    obtain ⟨hvR, h1, h2, h3, h4⟩ := hv
    refine ⟨hR0 hvR, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact lt_of_le_of_lt h1 (by linarith)
    · exact lt_of_le_of_lt h2 (by linarith)
    · exact lt_of_le_of_lt h3 (by linarith)
    · exact lt_of_le_of_lt h4 (by linarith)
    · norm_num [layerTheta]
  have hQclosed : IsClosed Q := by
    rw [hQdef]
    have hT : IsClosed {p : LayerBoundedPoint S |
        ‖p.1‖ ≤ 3 / 2 * B.amplitude ∧ ‖p.2.1‖ ≤ 3 / 2 * B.amplitude ∧
        ‖p.2.2.1 - (S.base.stateCenter : ℂ)‖ ≤ 3 / 2 * B.inputRadius ∧
        ‖p.2.2.2 - complexify S.base.parameterCenter‖ ≤ 3 / 2 * B.parameterRadius} := by
      refine (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
        ((isClosed_le (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
          ((isClosed_le ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub
              continuous_const).norm continuous_const).inter
            (isClosed_le ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub
              continuous_const).norm continuous_const)))
    exact hcont.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hT
  have hQcpt : IsCompact Q :=
    (isCompact_closedBall (complexify b) (2 * layerChartRadius A)).of_isClosed_subset hQclosed
      (by rw [hQdef]; exact Set.inter_subset_left)
  -- uniform continuity of the bounded arguments on the closed ball of radius `2 ρc`
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (complexify b) (2 * layerChartRadius A)).uniformContinuousOn_of_continuous
      hcont)
    (min B.amplitude (min B.inputRadius B.parameterRadius) / 4) (div_pos hP3 (by norm_num))
  have hball : ∀ w ∈ layerBoxRoom B (layerChartData A),
      ∀ v ∈ Metric.ball w (min (layerChartRadius A) δ), v ∈ Q := by
    intro w hw v hv
    obtain ⟨hwY, hwB⟩ := hw
    have hwcb : dist w (complexify b) < layerChartRadius A :=
      Metric.mem_ball.mp
        ((LayerChartData.restrict_ordinaryDomain (layerBaseChartData A) (layerChartRadius A) hρ hwY).2)
    have hvw : dist v w < min (layerChartRadius A) δ := Metric.mem_ball.mp hv
    have hr1 : min (layerChartRadius A) δ ≤ layerChartRadius A := min_le_left _ _
    have hr2 : min (layerChartRadius A) δ ≤ δ := min_le_right _ _
    have hvR : v ∈ Metric.closedBall (complexify b) (2 * layerChartRadius A) := by
      rw [Metric.mem_closedBall]
      have := dist_triangle v w (complexify b)
      linarith
    have hwR : w ∈ Metric.closedBall (complexify b) (2 * layerChartRadius A) := by
      rw [Metric.mem_closedBall]
      linarith
    have hclose : ‖layerBoundedPointAt (layerBaseChartData A) v -
        layerBoundedPointAt (layerBaseChartData A) w‖ <
          min B.amplitude (min B.inputRadius B.parameterRadius) / 4 := by
      rw [← dist_eq_norm]
      exact hδ v hvR w hwR (lt_of_lt_of_le hvw hr2)
    have hmem : layerBoundedPointAt (layerBaseChartData A) v ∈
        layerBoundedBox S (3 / 2 * (B.amplitude - layerBoxMargin B A))
          (3 / 2 * (B.inputRadius - layerBoxMargin B A))
          (3 / 2 * (B.parameterRadius - layerBoxMargin B A)) :=
      mem_layerBoundedBox_of_near hwB (hclose.le.trans (layerBoxMargin_fits B A))
    obtain ⟨hm0, -⟩ := layerBoxMargin_bounds B A
    have hmono : layerBoundedPointAt (layerBaseChartData A) v ∈
        layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) :=
      layerBoundedBox_mono (by linarith) (by linarith) (by linarith) hmem
    rw [hQdef]
    refine ⟨hvR, ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hmono
    exact ⟨h1.le, h2.le, h3.le, h4.le⟩
  -- analyticity and bounds of the terms, uniformly on the compact set
  have hAnDeg : ∀ v ∈ Q, ∀ d : ℕ,
      AnalyticAt ℂ (layerValue X C word (layerChartData A) (layerCharge A ν) d) ((0 : Fin (m + 3) → ℂ), v) :=
    fun v hv d => analyticOnNhd_layerValue_wide X C word (layerBaseChartData A) (layerCharge A ν) d _
      (hQwide v hv)
  have hterm_an : ∀ v ∈ Q, ∀ (d : ℕ) (β : Fin (m + 3) → ℕ),
      AnalyticAt ℂ (fun w : ComplexSpace n =>
        smallTaylorCoeff (layerValue X C word (layerChartData A) (layerCharge A ν) d)
          ((0 : Fin (m + 3) → ℂ), w) β) v := by
    intro v hv d β
    have h1 := layerLeaf_smallTaylorCoeff_analyticAt
      (layerValue X C word (layerBaseChartData A) (layerCharge A ν) d)
      (analyticOnNhd_layerValue_wide X C word (layerBaseChartData A) (layerCharge A ν) d) β
      (hQwide v hv)
    have h2 : AnalyticAt ℂ (fun w : ComplexSpace n => ((0 : Fin (m + 3) → ℂ), w)) v :=
      (ContinuousLinearMap.inr ℂ (Fin (m + 3) → ℂ) (ComplexSpace n)).analyticAt v
    exact h1.comp h2
  have hfac_an : ∀ v ∈ Q, ∀ t : Fin (m + 3),
      AnalyticAt ℂ (fun w : ComplexSpace n => layerFactor (layerChartData A) t w) v :=
    fun v hv t => analyticOnNhd_layerFactor (layerBaseChartData A) t v (hR0 (hQR0 v hv))
  have hTay : ∀ (d : ℕ) (β : Fin (m + 3) → ℕ), ∃ c : ℝ, 0 ≤ c ∧ ∀ v ∈ Q,
      ‖smallTaylorCoeff (layerValue X C word (layerChartData A) (layerCharge A ν) d)
        ((0 : Fin (m + 3) → ℂ), v) β‖ ≤ c := by
    intro d β
    have hc : ContinuousOn (fun w : ComplexSpace n =>
        smallTaylorCoeff (layerValue X C word (layerChartData A) (layerCharge A ν) d)
          ((0 : Fin (m + 3) → ℂ), w) β) Q :=
      fun v hv => (hterm_an v hv d β).continuousAt.continuousWithinAt
    obtain ⟨c, hc'⟩ := hQcpt.exists_bound_of_continuousOn hc
    exact ⟨max c 0, le_max_right _ _, fun v hv => (hc' v hv).trans (le_max_left _ _)⟩
  choose Cc hCc0 hCc using hTay
  have hFac : ∀ t : Fin (m + 3), ∃ c : ℝ, 0 ≤ c ∧ ∀ v ∈ Q,
      ‖layerFactor (layerChartData A) t v‖ ≤ c := by
    intro t
    have hc : ContinuousOn (fun w : ComplexSpace n => layerFactor (layerChartData A) t w) Q :=
      fun v hv => (hfac_an v hv t).continuousAt.continuousWithinAt
    obtain ⟨c, hc'⟩ := hQcpt.exists_bound_of_continuousOn hc
    exact ⟨max c 0, le_max_right _ _, fun v hv => (hc' v hv).trans (le_max_left _ _)⟩
  choose Kf hKf0 hKf using hFac
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = ∑ t, Kf t := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hKdef]
    exact Finset.sum_nonneg fun t _ => hKf0 t
  have hKt : ∀ t, Kf t ≤ K := fun t => by
    rw [hKdef]
    exact Finset.single_le_sum (f := Kf) (fun s _ => hKf0 s) (Finset.mem_univ t)
  -- the finite matching sets of the band-`m` extraction, one for each degree
  obtain ⟨Fd, hFd⟩ : ∃ Fd : ℕ → Finset (Fin (m + 3) → ℕ),
      ∀ d, Fd d = ((layerPresentation X C word (layerChartData A) (layerCharge A ν) d).matches_finite
        m le_rfl ν).toFinset := ⟨_, fun d => rfl⟩
  have hpt : ∀ (d : ℕ) (v : ComplexSpace n),
      (layerPresentation X C word (layerChartData A) (layerCharge A ν) d).pointAt m
        (Fin.append v 0) = ((0 : Fin (layerPresentation X C word (layerChartData A) (layerCharge A ν) d).count → ℂ), v) := by
    intro d v
    exact flagPresentation_pointAt_top _
      (fun t => flagFirstIndex_lt_of_exponent_pos (layerExponent_positive A t)) v
  have hsh : ∀ (d : ℕ) (v : ComplexSpace n) (t : Fin (m + 3)),
      (layerPresentation X C word (layerChartData A) (layerCharge A ν) d).shifted m t
        (Fin.append v 0) = layerFactor (layerChartData A) t v := by
    intro d v t
    unfold FlagPresentation.shifted
    rw [flagShiftFrom_top, one_mul, complexOrdinaryPart_append_zero]
    rfl
  have hextract : ∀ (d : ℕ) (v : ComplexSpace n),
      (layerPresentation X C word (layerChartData A) (layerCharge A ν) d).extract m le_rfl ν
        (Fin.append v 0) = ∑ β ∈ Fd d, smallTaylorCoeff
          (layerValue X C word (layerChartData A) (layerCharge A ν) d)
          ((0 : Fin (m + 3) → ℂ), v) β * ∏ t, layerFactor (layerChartData A) t v ^ β t := by
    intro d v
    rw [hFd d, FlagPresentation.extract_eq_sum _ m le_rfl ν
      ((layerPresentation X C word (layerChartData A) (layerCharge A ν) d).matches_finite m le_rfl ν)
      (Fin.append v 0)]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hpt d v]
    exact congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun t _ => by rw [hsh d v t])
  have hGeq : ∀ v ∈ Q, layerLeafValue X C word A ν v =
      ∑ d ∈ Finset.range (Dd + 1), ∑ β ∈ Fd d, smallTaylorCoeff
        (layerValue X C word (layerChartData A) (layerCharge A ν) d)
        ((0 : Fin (m + 3) → ℂ), v) β * ∏ t, layerFactor (layerChartData A) t v ^ β t := by
    intro v hv
    unfold layerLeafValue
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (Dd + 1)) ?_]
    · exact Finset.sum_congr rfl fun d _ => hextract d v
    · intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hlt
      exact hd (hDd d (by omega) v (hAnDeg v hv d))
  have hG_an : ∀ v ∈ Q, AnalyticAt ℂ (fun w : ComplexSpace n =>
      ∑ d ∈ Finset.range (Dd + 1), ∑ β ∈ Fd d, smallTaylorCoeff
        (layerValue X C word (layerChartData A) (layerCharge A ν) d)
        ((0 : Fin (m + 3) → ℂ), w) β * ∏ t, layerFactor (layerChartData A) t w ^ β t) v := by
    intro v hv
    refine Finset.analyticAt_fun_sum _ fun d _ => Finset.analyticAt_fun_sum _ fun β _ => ?_
    exact (hterm_an v hv d β).mul
      (Finset.analyticAt_fun_prod _ fun t _ => (hfac_an v hv t).pow (β t))
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ∑ d ∈ Finset.range (Dd + 1), ∑ β ∈ Fd d,
      Cc d β * K ^ (∑ t, β t) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hMdef]
    exact Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun β _ =>
      mul_nonneg (hCc0 d β) (pow_nonneg hK0 _)
  refine ⟨min (layerChartRadius A) δ, M, lt_min hρ hδpos, hM0, fun w hw => ⟨?_, ?_⟩⟩
  · intro v₀ hv₀
    refine AnalyticAt.congr (hG_an v₀ (hball w hw v₀ hv₀)) ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hv₀] with v hv
    exact (hGeq v (hball w hw v hv)).symm
  · intro v hv
    have hvQ := hball w hw v hv
    rw [hGeq v hvQ, hMdef]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_))
    rw [norm_mul]
    refine mul_le_mul (hCc d β v hvQ) ?_ (norm_nonneg _) (hCc0 d β)
    rw [norm_prod]
    calc ∏ t, ‖layerFactor (layerChartData A) t v ^ β t‖ ≤ ∏ t : Fin (m + 3), K ^ (β t) := by
          gcongr with t
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) ((hKf t v hvQ).trans (hKt t)) _
      _ = K ^ (∑ t, β t) := by rw [Finset.prod_pow_eq_pow_sum]

end Hilbert16.OneRateLayers
