import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagCalculus.BackgroundReevaluation
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagSequences.BackgroundStability
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.MixedChartPieces
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ComplexifyBall
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- A single-valued solution of the triangular scale relations is the flag scale vector. -/
private lemma fcRef_flagScaleVector_eq {m k : ℕ} {F : FlagSignature m k} (B : ComplexSpace m)
    (X : ComplexSpace k) (Z : Fin m → ℂ)
    (hfree : ∀ l, Z (F.freeNode l) = X l)
    (hdep : ∀ i, i ∉ Set.range F.freeNode →
      Z i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * Z j + B i)) :
    flagScaleVector F B X = Z := by
  have hstepFree : ∀ (v : Fin m → ℂ) (i : Fin m) (h : i ∈ Set.range F.freeNode),
      flagScaleStep F B X v i = X (Classical.choose h) := by
    intro v i h
    unfold flagScaleStep
    rw [dif_pos h]
  have hstepDep : ∀ (v : Fin m → ℂ) (i : Fin m), i ∉ Set.range F.freeNode →
      flagScaleStep F B X v i = Complex.exp (∑ j, (F.coefficient i j : ℂ) * v j + B i) := by
    intro v i h
    unfold flagScaleStep
    rw [dif_neg h]
  have key : ∀ r : ℕ, ∀ i : Fin m, m - r ≤ i.val →
      (flagScaleStep F B X)^[r] 0 i = Z i := by
    intro r
    induction r with
    | zero =>
      intro i hi
      exact absurd hi (by have := i.isLt; omega)
    | succ r ih =>
      intro i hi
      rw [Function.iterate_succ_apply']
      by_cases h : i ∈ Set.range F.freeNode
      · rw [hstepFree _ i h]
        have hc : F.freeNode (Classical.choose h) = i := Classical.choose_spec h
        exact (hfree _).symm.trans (congrArg Z hc)
      · rw [hstepDep _ i h, hdep i h]
        congr 2
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i < j
        · rw [ih j (by have := j.isLt; have := hij; simp only [Fin.lt_def] at hij; omega)]
        · rw [F.triangular i j (le_of_not_gt hij)]
          simp
  funext i
  exact key m i (by rw [Nat.sub_self]; exact Nat.zero_le _)

/-- At a real independent point whose ordinary part lies in the chart ball, the complex flag scales are
the real flag scales. -/
private lemma fcRef_flagScales_real {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (E : FlagChartExtension D)
    {t : Space n} (ht : t ∈ Metric.ball b E.radius) {s : Space k} (hs : s ∈ D.freeDomain) :
    flagScales E (complexify (Fin.append t s)) = fun i => ((D.scale (Fin.append t s) i : ℝ) : ℂ) := by
  have ht' : t ∈ D.ordinaryDomain := E.ball_inside (Metric.ball_subset_closedBall ht)
  have hord : complexOrdinaryPart (complexify (Fin.append t s)) = complexify t := by
    funext j
    simp [complexOrdinaryPart, complexify, Fin.append_left]
  have hfreePart : complexFreePart (complexify (Fin.append t s)) = fun l => (s l : ℂ) := by
    funext l
    simp [complexFreePart, complexify, Fin.append_right]
  unfold flagScales
  rw [hord, hfreePart]
  have hB : E.background (complexify t) = fun i => (D.background t i : ℂ) := by
    funext i
    exact E.real_agreement t ht i
  rw [hB]
  apply fcRef_flagScaleVector_eq
  · intro l
    simp only [D.free_identity t ht' s hs]
  · intro i hi
    have hlog := D.dependency t ht' s hs i hi
    have hexp : D.scale (Fin.append t s) i =
        Real.exp (∑ j, F.coefficient i j * D.scale (Fin.append t s) j + D.background t i) := by
      rw [← hlog, Real.exp_log (D.positive t ht' s hs i)]
    rw [hexp, Complex.ofReal_exp]
    congr 1
    push_cast
    rfl

/-- The ordinary part of the complexified concatenation is the complexified ordinary part. -/
private lemma fcRef_complexOrdinaryPart_append {n k : ℕ} (t : Space n) (s : Space k) :
    complexOrdinaryPart (complexify (Fin.append t s)) = complexify t := by
  funext j
  simp [complexOrdinaryPart, complexify, Fin.append_left]

/-- At a real independent point over the chart ball, a complex clock is the real clock. -/
private lemma fcRef_flagComplexClock_real {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    {D : RealFlagCoordinates F n b} (E : FlagChartExtension D) {r : ℕ}
    {primary : Fin r → PrimaryCombination D} (c : ClockExpression D r primary)
    (o : FlagOrdinaryExtension E (clockOrdinaryPart c))
    {t : Space n} (ht : t ∈ Metric.ball b E.radius) {s : Space k} (hs : s ∈ D.freeDomain) :
    flagComplexClock E c o (complexify (Fin.append t s)) =
      ((∑ l, clockCoefficients c l * D.scale (Fin.append t s) l + clockOrdinaryPart c t : ℝ) : ℂ) := by
  unfold flagComplexClock
  rw [fcRef_complexOrdinaryPart_append, fcRef_flagScales_real E ht hs, o.real_agreement t ht]
  push_cast
  rfl

/-- Along a saturated flag, a clock with leading index `ℓ` and positive leading coefficient diverges, uniformly on
every fixed background box. -/
private lemma fcRef_flag_clock_tendsto {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    (hA : Saturated A) (V : RealBackgroundVariation A) (M : ℝ) (hM : 0 ≤ M) (c : Fin m → ℝ)
    (ℓ : Fin m) (hℓ : 0 < c ℓ) (hbefore : ∀ j, j < ℓ → c j = 0) :
    Tendsto (fun p : ℕ × Space m => ∑ l, c l * V.scale p.1 p.2 l)
      (backgroundVariationFilter m M) atTop := by
  have hZ := (Hilbert16.FlagSequences.background_uniform_hierarchy A V hA M hM ℓ).1
  have hR := fun j (hj : ℓ < j) =>
    (Hilbert16.FlagSequences.background_uniform_hierarchy A V hA M hM ℓ).2 j hj
  have hterm : ∀ l : Fin m, Tendsto (fun p : ℕ × Space m => c l * (V.scale p.1 p.2 l / V.scale p.1 p.2 ℓ))
      (backgroundVariationFilter m M) (nhds (if l = ℓ then c ℓ else 0)) := by
    intro l
    rcases lt_trichotomy l ℓ with hlt | heq | hgt
    · have hc := hbefore l hlt
      have hfun : (fun p : ℕ × Space m => c l * (V.scale p.1 p.2 l / V.scale p.1 p.2 ℓ)) = fun _ => 0 :=
        funext fun p => by rw [hc, zero_mul]
      rw [hfun, if_neg hlt.ne]
      exact tendsto_const_nhds
    · subst heq
      have hfun : (fun p : ℕ × Space m => c l * (V.scale p.1 p.2 l / V.scale p.1 p.2 l)) = fun _ => c l :=
        funext fun p => by rw [div_self (V.positive p.1 p.2 l).ne', mul_one]
      rw [hfun, if_pos rfl]
      exact tendsto_const_nhds
    · have h := (hR l hgt).const_mul (c l)
      rw [mul_zero] at h
      rw [if_neg hgt.ne']
      exact h
  have hG : Tendsto (fun p : ℕ × Space m => ∑ l, c l * (V.scale p.1 p.2 l / V.scale p.1 p.2 ℓ))
      (backgroundVariationFilter m M) (nhds (c ℓ)) := by
    have h := tendsto_finsetSum Finset.univ (fun l _ => hterm l)
    have hval : ∑ l : Fin m, (if l = ℓ then c ℓ else 0) = c ℓ := by simp
    rw [hval] at h
    exact h
  have hprod := Filter.Tendsto.pos_mul_atTop hℓ hG hZ
  refine Filter.Tendsto.congr (fun p => ?_) hprod
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, div_mul_cancel₀ _ (V.positive p.1 p.2 ℓ).ne']

/-- At a point of the reference sequence, the real dependent scales are the reevaluated scales with the actual
background. -/
private lemma fcRef_reference_scale_eq {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (D : RealFlagCoordinates F n b) (q : ℕ) {t : Space n} (ht : t ∈ D.ordinaryDomain) :
    D.scale (Fin.append t (fun j => D.reference q (Fin.natAdd n j))) =
      D.flag.backgroundVariation.scale q (D.background t) := by
  have hfree : (fun j => D.reference q (Fin.natAdd n j)) ∈ D.freeDomain := D.reference_free q
  have hsplit : Fin.append (fun j => D.reference q (Fin.castAdd k j))
      (fun j => D.reference q (Fin.natAdd n j)) = D.reference q := Fin.append_castAdd_natAdd
  have hfreeId := D.free_identity (fun j => D.reference q (Fin.castAdd k j)) (D.reference_ordinary q)
    (fun j => D.reference q (Fin.natAdd n j)) hfree
  rw [hsplit] at hfreeId
  refine RealBackgroundVariation.unique_scales D.flag.backgroundVariation q (D.background t) _
    (fun i => D.positive t ht _ hfree i) (fun l => ?_) (fun i hi => D.dependency t ht _ hfree i hi)
  rw [D.free_identity t ht _ hfree l, D.reference_scale q, hfreeId l]

/-- Along the reference sequence, the reference clock exceeds any fixed level, eventually in the sequence index and
uniformly over all ordinary points of the chart. -/
private lemma fcRef_reference_clock_eventually {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (D : RealFlagCoordinates F n b) (c : Fin m → ℝ) (ℓ : Fin m) (hℓ : 0 < c ℓ)
    (hbefore : ∀ j, j < ℓ → c j = 0) (Λ : ℝ) :
    ∀ᶠ q in atTop, ∀ t ∈ D.ordinaryDomain,
      Λ < ∑ l, c l * D.scale (Fin.append t (fun j => D.reference q (Fin.natAdd n j))) l := by
  have hT := fcRef_flag_clock_tendsto D.flag D.flag_saturated D.flag.backgroundVariation D.backgroundBound
    D.backgroundBound_positive.le c ℓ hℓ hbefore
  have hev := hT.eventually_gt_atTop Λ
  unfold backgroundVariationFilter at hev
  rw [Filter.eventually_prod_principal_iff] at hev
  filter_upwards [hev] with q hq t ht
  rw [fcRef_reference_scale_eq D q ht]
  refine hq (D.background t) fun i => ?_
  have hb : ‖D.background t‖ ≤ D.backgroundBound := D.background_bounded t ht
  have hi : |D.background t i| ≤ ‖D.background t‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm _ i
  exact hi.trans hb

/-- The scale-clock functional of a real chart is continuous jointly in the free and ordinary variables, at a
point of the reference domain. -/
private lemma fcRef_continuousAt_scaleClock {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (D : RealFlagCoordinates F n b) (c : Fin m → ℝ) (g : Space n → ℝ) {s : Space k} {t : Space n}
    (hs : s ∈ D.freeDomain) (ht : t ∈ D.ordinaryDomain) (hg : ContinuousAt g t) :
    ContinuousAt (fun z : Space k × Space n => ∑ l, c l * D.scale (Fin.append z.2 z.1) l + g z.2) (s, t) := by
  have happend : Continuous (fun z : Space k × Space n => Fin.append z.2 z.1) := by
    apply continuous_pi
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
      exact (continuous_apply j).comp continuous_snd
    · simp only [Fin.append_right]
      exact (continuous_apply j).comp continuous_fst
  have hmem : Fin.append t s ∈ {x : Space (n + k) |
      (fun j => x (Fin.castAdd k j)) ∈ D.ordinaryDomain ∧ (fun j => x (Fin.natAdd n j)) ∈ D.freeDomain} := by
    simp only [Set.mem_setOf_eq, Fin.append_left, Fin.append_right]
    exact ⟨ht, hs⟩
  have hscale : ContinuousAt D.scale (Fin.append t s) := (D.scale_analytic _ hmem).continuousAt
  have hcomp : ContinuousAt (fun z : Space k × Space n => D.scale (Fin.append z.2 z.1)) (s, t) :=
    ContinuousAt.comp (f := fun z : Space k × Space n => Fin.append z.2 z.1) (x := (s, t)) hscale
      happend.continuousAt
  have hl : ∀ l : Fin m, ContinuousAt (fun z : Space k × Space n => c l * D.scale (Fin.append z.2 z.1) l)
      (s, t) := fun l =>
    continuousAt_const.mul ((continuous_apply l).continuousAt.comp hcomp)
  have hsum : ContinuousAt (fun z : Space k × Space n => ∑ l, c l * D.scale (Fin.append z.2 z.1) l) (s, t) :=
    tendsto_finsetSum Finset.univ fun l _ => hl l
  exact hsum.add (hg.comp continuous_snd.continuousAt)

/-- A straight clock pair of real values above the threshold is a central clock pair. -/
private lemma fcRef_straight_mem {T L₀ L₁ : ℝ} (hT : 0 < T) (h₀ : T < L₀) (h₁ : T < L₁) :
    ((L₀ : ℂ), (L₁ : ℂ)) ∈ mixedFastStraightClocks T 1 := by
  have hL₀ : 0 < L₀ := hT.trans h₀
  simp only [mixedFastStraightClocks, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_⟩
  · simpa using h₀
  · rw [Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL₀]
    linarith
  · simpa using h₁

/- Proof sketch. Real points `complexify (Fin.append t s)` (`t` in the real ball of the restricted extension, `s ∈ D.freeDomain`)
have ordinary part in the complex ball of radius `κ.radius` and real clocks; real clocks `L, W` lie in the straight inner
clocks `mixedFastStraightClocks P.threshold 1` as soon as `L > P.threshold` and `W > P.threshold` (`‖L‖ = L < 3 L`). The clock
expressions are the primaries of `g` with positive leading coefficient (`g.leading_pos`), and along the reference both clocks
tend to infinity (`A.large_clock_regime`). Uniformly for `t` in the closed ball of radius `κ.radius` (backgrounds bounded:
`κ.ball_background`; clock remainders bounded on the compact closed ball), the clock at `(t, s)` is at least
`A_j / 2 · Z_{i_j}(t, s) - K` for `s` near the reference free point at large `q` (leading-scale dominance of a primary
combination, as in the reference fields of the comparable producers), and `Z_{i_j}` tends to infinity there. The set of
such `s` (with `s ∈ D.freeDomain`, open) is a neighbourhood of the reference free point, hence it lies in the interior
defining `fastFreeDomain P κ` for large `q`. -/
/-- The free parts of the reference eventually lie in the free domain. Source: `08-mixed.tex:209–305,1138–1155`. -/
theorem fastCentral_reference (P : MixedFastPassage S) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ) :
    ∀ᶠ (q : ℕ) in Filter.atTop, (fun (j : Fin k) => D.reference q (Fin.natAdd n j)) ∈ fastFreeDomain P κ := by
  classical
  have hradius : ((fastExtension D).restrict κ.radius κ.radius_pos).radius =
      min (fastExtension D).radius (κ.radius / 2) := rfl
  have hrE : ((fastExtension D).restrict κ.radius κ.radius_pos).radius ≤ (fastExtension D).radius := by
    rw [hradius]
    exact min_le_left _ _
  have hrκ : ((fastExtension D).restrict κ.radius κ.radius_pos).radius < κ.radius := by
    rw [hradius]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self κ.radius_pos)
  have hKD : Metric.closedBall b ((fastExtension D).restrict κ.radius κ.radius_pos).radius ⊆
      D.ordinaryDomain :=
    (Metric.closedBall_subset_closedBall hrE).trans (fastExtension D).ball_inside
  -- the two clocks are primary combinations with a positive leading coefficient
  have hcoef : ∀ j : Fin 2, clockCoefficients (A.clockExpression j) =
      (A.primary (g.primaryIndex j)).coefficient := fun j => by
    rw [g.primary_eq j]
    rfl
  have hord : ∀ j : Fin 2, clockOrdinaryPart (A.clockExpression j) =
      (A.primary (g.primaryIndex j)).ordinary.value := fun j => by
    rw [g.primary_eq j]
    rfl
  have hlead : ∀ j : Fin 2, 0 < clockCoefficients (A.clockExpression j) (g.leadingNode j) := fun j => by
    rw [hcoef j]
    exact g.leading_pos j
  have hbefore : ∀ j : Fin 2, ∀ l, l < g.leadingNode j →
      clockCoefficients (A.clockExpression j) l = 0 := fun j l hl => by
    rw [hcoef j]
    exact g.leading_before j l hl
  have hbound : ∀ j : Fin 2, ∃ B : ℝ, ∀ t ∈ D.ordinaryDomain,
      |clockOrdinaryPart (A.clockExpression j) t| ≤ B := fun j =>
    ⟨(A.primary (g.primaryIndex j)).ordinary.bound, fun t ht => by
      rw [hord j]
      exact (A.primary (g.primaryIndex j)).ordinary.bounded t ht⟩
  have hcont : ∀ j : Fin 2, ∀ t ∈ D.ordinaryDomain,
      ContinuousAt (clockOrdinaryPart (A.clockExpression j)) t := fun j t ht => by
    rw [hord j]
    exact ((A.primary (g.primaryIndex j)).ordinary.analytic t ht).continuousAt
  obtain ⟨B0, hB0⟩ := hbound 0
  obtain ⟨B1, hB1⟩ := hbound 1
  -- along the reference the clocks exceed the threshold, uniformly over the ordinary domain
  have hev0 := fcRef_reference_clock_eventually D (clockCoefficients (A.clockExpression 0))
    (g.leadingNode 0) (hlead 0) (hbefore 0) (P.threshold + B0)
  have hev1 := fcRef_reference_clock_eventually D (clockCoefficients (A.clockExpression 1))
    (g.leadingNode 1) (hlead 1) (hbefore 1) (P.threshold + B1)
  filter_upwards [hev0, hev1] with q hq0 hq1
  have hsq : (fun j => D.reference q (Fin.natAdd n j)) ∈ D.freeDomain := D.reference_free q
  -- the clocks stay above the threshold on a neighbourhood of the reference free input
  have hgood : ∀ᶠ s in nhds (fun j => D.reference q (Fin.natAdd n j)),
      ∀ t ∈ Metric.closedBall b ((fastExtension D).restrict κ.radius κ.radius_pos).radius,
        P.threshold < ∑ l, clockCoefficients (A.clockExpression 0) l * D.scale (Fin.append t s) l +
          clockOrdinaryPart (A.clockExpression 0) t ∧
        P.threshold < ∑ l, clockCoefficients (A.clockExpression 1) l * D.scale (Fin.append t s) l +
          clockOrdinaryPart (A.clockExpression 1) t := by
    refine (isCompact_closedBall b _).eventually_forall_of_forall_eventually (fun t ht => ?_)
    have htD : t ∈ D.ordinaryDomain := hKD ht
    have hv0 : P.threshold < ∑ l, clockCoefficients (A.clockExpression 0) l *
        D.scale (Fin.append t (fun j => D.reference q (Fin.natAdd n j))) l +
        clockOrdinaryPart (A.clockExpression 0) t := by
      have h1 := hq0 t htD
      have h2 := neg_abs_le (clockOrdinaryPart (A.clockExpression 0) t)
      have h3 := hB0 t htD
      linarith
    have hv1 : P.threshold < ∑ l, clockCoefficients (A.clockExpression 1) l *
        D.scale (Fin.append t (fun j => D.reference q (Fin.natAdd n j))) l +
        clockOrdinaryPart (A.clockExpression 1) t := by
      have h1 := hq1 t htD
      have h2 := neg_abs_le (clockOrdinaryPart (A.clockExpression 1) t)
      have h3 := hB1 t htD
      linarith
    exact ((fcRef_continuousAt_scaleClock D (clockCoefficients (A.clockExpression 0))
      (clockOrdinaryPart (A.clockExpression 0)) hsq htD (hcont 0 t htD)).tendsto.eventually_const_lt hv0).and
      ((fcRef_continuousAt_scaleClock D (clockCoefficients (A.clockExpression 1))
      (clockOrdinaryPart (A.clockExpression 1)) hsq htD (hcont 1 t htD)).tendsto.eventually_const_lt hv1)
  have hfree : ∀ᶠ s in nhds (fun j => D.reference q (Fin.natAdd n j)), s ∈ D.freeDomain :=
    D.free_open.mem_nhds hsq
  have hnhds := hfree.and hgood
  have hT : 0 < P.threshold := by linarith [P.offset_large, P.threshold_large]
  unfold fastFreeDomain
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hnhds] with s hs
  refine ⟨hs.1, fun t ht => ?_⟩
  have htK : t ∈ Metric.closedBall b ((fastExtension D).restrict κ.radius κ.radius_pos).radius :=
    Metric.ball_subset_closedBall ht
  have htE : t ∈ Metric.ball b (fastExtension D).radius := Metric.ball_subset_ball hrE ht
  have hsD : s ∈ D.freeDomain := hs.1
  obtain ⟨hL0, hL1⟩ := hs.2 t htK
  have hball : complexOrdinaryPart (complexify (Fin.append t s)) ∈
      Metric.ball (fun j => (b j : ℂ)) κ.radius := by
    rw [fcRef_complexOrdinaryPart_append]
    exact complexify_mem_ball.mpr (Metric.ball_subset_ball hrκ.le ht)
  show complexOrdinaryPart (complexify (Fin.append t s)) ∈ Metric.ball (fun j => (b j : ℂ)) κ.radius ∧
    ((fastChartData A).point (complexify (Fin.append t s))).1 ∈ mixedFastClocks P.threshold P.offset 1
  refine ⟨hball, ?_⟩
  rw [MixedChartData.point, fcRef_flagComplexClock_real (fastExtension D) (A.clockExpression 0)
    ((fastChartData A).clock 0) htE hsD, fcRef_flagComplexClock_real (fastExtension D)
    (A.clockExpression 1) ((fastChartData A).clock 1) htE hsD]
  exact Set.mem_union_left _ (fcRef_straight_mem hT hL0 hL1)

end Hilbert16.MixedLayers
