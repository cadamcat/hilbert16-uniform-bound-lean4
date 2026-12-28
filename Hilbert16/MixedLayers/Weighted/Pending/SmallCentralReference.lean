import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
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
import Hilbert16.MixedLayers.SmallCentralDefs
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallPreChartData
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

/-- `K (log x + 1)` is eventually smaller than `x`. -/
private lemma scRef_log_eventually {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ x : ℝ in atTop, K * (Real.log x + 1) < x := by
  by_cases hK0 : K = 0
  · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    simp [hK0, hx]
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    have hc : (0 : ℝ) < 1 / (2 * (K + 1)) := by positivity
    have hbound := Real.isLittleO_log_id_atTop.def hc
    filter_upwards [hbound, Filter.eventually_gt_atTop (1 : ℝ),
      Filter.eventually_gt_atTop (2 * (K + 1))] with x hx h1 hden
    have hxpos : 0 < x := lt_trans zero_lt_one h1
    have hlognn : 0 ≤ Real.log x := Real.log_nonneg h1.le
    have hxle : Real.log x ≤ (1 / (2 * (K + 1))) * x := by
      simpa [Real.norm_eq_abs, id_eq, abs_of_nonneg hlognn, abs_of_pos hxpos] using hx
    have hone : (1 : ℝ) < (1 / (2 * (K + 1))) * x := by
      rw [one_div_mul_eq_div, one_lt_div (by positivity : 0 < 2 * (K + 1))]
      exact hden
    have hsum : Real.log x + 1 < (1 / (K + 1)) * x := by
      have hlt : Real.log x + 1 <
          (1 / (2 * (K + 1))) * x + (1 / (2 * (K + 1))) * x := by
        linarith [hxle, hone]
      have heq : (1 / (2 * (K + 1))) * x + (1 / (2 * (K + 1))) * x =
          (1 / (K + 1)) * x := by
        rw [← two_mul, ← mul_assoc]
        congr 1
        rw [one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
      linarith
    have hmul : K * (Real.log x + 1) < K * ((1 / (K + 1)) * x) :=
      mul_lt_mul_of_pos_left hsum hKpos
    have heqK : K * ((1 / (K + 1)) * x) = (K / (K + 1)) * x := by ring
    have hfrac : K / (K + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hltx : (K / (K + 1)) * x < x := by
      simpa [one_mul] using mul_lt_mul_of_pos_right hfrac hxpos
    linarith

/-- The slope fraction is positive. -/
private lemma scRef_slope_pos (S : MixedSpec) : 0 < mixedSmallSlope S := by
  unfold mixedSmallSlope
  have hL : 0 ≤ ∑ j, |(S.left.slope j : ℝ)| / |smallPositiveIntercept (S.left.intercept j)| :=
    Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hR : 0 ≤ ∑ j, |(S.right.slope j : ℝ)| / |smallPositiveIntercept (S.right.intercept j)| :=
    Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (abs_nonneg _)
  positivity

/-- A straight pair of real clocks above the threshold, with the polygon offset inside `L` and with
`W` a small fraction of `L`, is a small-slope clock pair. -/
private lemma scRef_real_mem {T K L W : ℝ} (hT : 0 < T) (hL : T < L) (hW : T < W)
    (hlog : K * (Real.log L + 1) < L) (hslope : W < mixedSmallSlope S * L) :
    ((L : ℂ), (W : ℂ)) ∈ mixedSmallClocks S T K 1 := by
  have hLpos : 0 < L := hT.trans hL
  have hWpos : 0 < W := hT.trans hW
  have hnormL : ‖(L : ℂ)‖ = L := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
  have hnormW : ‖(W : ℂ)‖ = W := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hWpos]
  have hreL : (L : ℂ).re = L := Complex.ofReal_re L
  have hreW : (W : ℂ).re = W := Complex.ofReal_re W
  have hprod : ((W : ℂ) * starRingEnd ℂ (L : ℂ)).re = W * L := by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [mixedSmallClocks, mixedFastPolygonClocks, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hreL]; exact hL
    · rw [hreW]; exact hW
    · rw [hnormL, hreL]; exact hlog
    · rw [hnormL, hnormW, hprod]
      have hneg : -(L + W) < 0 := by linarith
      have hpos : 0 < W * L := mul_pos hWpos hLpos
      linarith
    · rw [hnormL, hnormW, hreW]
      have hmid : K * (Real.log L + 1) * W < L * W := mul_lt_mul_of_pos_right hlog hWpos
      have hrest : L * W < L * W + 1 * (L + W) := by
        have : 0 < L + W := by linarith
        linarith
      linarith
  · rw [hnormL, hnormW]
    simpa [one_mul] using hslope
  · rw [hreL, hreW]
    simpa [one_mul] using hslope

/-- The later scale-clock is a vanishing fraction of the earlier one, uniformly on a background box.
The earlier clock has a positive leading coefficient and vanishes before its leading node; the later
clock vanishes before a strictly later node. -/
private lemma scRef_flag_clock_ratio_tendsto {m k : ℕ} {F : FlagSignature m k} (A : FlagSequence F)
    (hA : Saturated A) (V : RealBackgroundVariation A) (M : ℝ) (hM : 0 ≤ M)
    (cL cW : Fin m → ℝ) (iL iW : Fin m) (hLpos : 0 < cL iL)
    (hLbefore : ∀ j, j < iL → cL j = 0) (hWbefore : ∀ j, j < iW → cW j = 0) (hdom : iL < iW) :
    Tendsto (fun p : ℕ × Space m =>
        (∑ l, cW l * V.scale p.1 p.2 l) / (∑ l, cL l * V.scale p.1 p.2 l))
      (backgroundVariationFilter m M) (nhds 0) := by
  have hR := fun j (hj : iL < j) =>
    (Hilbert16.FlagSequences.background_uniform_hierarchy A V hA M hM iL).2 j hj
  have htermL : ∀ l : Fin m,
      Tendsto (fun p : ℕ × Space m => cL l * (V.scale p.1 p.2 l / V.scale p.1 p.2 iL))
        (backgroundVariationFilter m M) (nhds (if l = iL then cL iL else 0)) := by
    intro l
    rcases lt_trichotomy l iL with hlt | heq | hgt
    · have hc := hLbefore l hlt
      have hfun : (fun p : ℕ × Space m => cL l * (V.scale p.1 p.2 l / V.scale p.1 p.2 iL)) =
          fun _ => 0 := funext fun p => by rw [hc, zero_mul]
      rw [hfun, if_neg hlt.ne]
      exact tendsto_const_nhds
    · subst heq
      have hfun : (fun p : ℕ × Space m => cL l * (V.scale p.1 p.2 l / V.scale p.1 p.2 l)) =
          fun _ => cL l := funext fun p => by rw [div_self (V.positive p.1 p.2 l).ne', mul_one]
      rw [hfun, if_pos rfl]
      exact tendsto_const_nhds
    · have h := (hR l hgt).const_mul (cL l)
      rw [mul_zero] at h
      rw [if_neg hgt.ne']
      exact h
  have htermW : ∀ l : Fin m,
      Tendsto (fun p : ℕ × Space m => cW l * (V.scale p.1 p.2 l / V.scale p.1 p.2 iL))
        (backgroundVariationFilter m M) (nhds 0) := by
    intro l
    by_cases hlt : l < iW
    · have hc := hWbefore l hlt
      have hfun : (fun p : ℕ × Space m => cW l * (V.scale p.1 p.2 l / V.scale p.1 p.2 iL)) =
          fun _ => 0 := funext fun p => by rw [hc, zero_mul]
      rw [hfun]
      exact tendsto_const_nhds
    · have hgt : iL < l := lt_of_lt_of_le hdom (not_lt.mp hlt)
      have h := (hR l hgt).const_mul (cW l)
      rw [mul_zero] at h
      exact h
  have hLlim : Tendsto (fun p : ℕ × Space m =>
      ∑ l, cL l * (V.scale p.1 p.2 l / V.scale p.1 p.2 iL))
      (backgroundVariationFilter m M) (nhds (cL iL)) := by
    have h := tendsto_finsetSum Finset.univ (fun l _ => htermL l)
    have hval : ∑ l : Fin m, (if l = iL then cL iL else 0) = cL iL := by simp
    rw [hval] at h
    exact h
  have hWlim : Tendsto (fun p : ℕ × Space m =>
      ∑ l, cW l * (V.scale p.1 p.2 l / V.scale p.1 p.2 iL))
      (backgroundVariationFilter m M) (nhds 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun l _ => htermW l)
  have hdiv := hWlim.div hLlim hLpos.ne'
  simp only [zero_div] at hdiv
  refine hdiv.congr fun p => ?_
  have hZne : V.scale p.1 p.2 iL ≠ 0 := (V.positive p.1 p.2 iL).ne'
  have hfac : ∀ c : Fin m → ℝ,
      (∑ l, c l * (V.scale p.1 p.2 l / V.scale p.1 p.2 iL)) =
        (∑ l, c l * V.scale p.1 p.2 l) / V.scale p.1 p.2 iL := by
    intro c
    calc ∑ l, c l * (V.scale p.1 p.2 l / V.scale p.1 p.2 iL)
        = ∑ l, (c l * V.scale p.1 p.2 l) / V.scale p.1 p.2 iL := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [mul_div_assoc']
      _ = (∑ l, c l * V.scale p.1 p.2 l) / V.scale p.1 p.2 iL := by
          rw [← Finset.sum_div]
  rw [Pi.div_apply, hfac cW, hfac cL, div_div_div_cancel_right₀ hZne]

/-- Along the reference, the later scale-clock is eventually a small fraction of the earlier one,
uniformly over the ordinary domain. -/
private lemma scRef_reference_ratio_eventually {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    (D : RealFlagCoordinates F n b) (cL cW : Fin m → ℝ) (iL iW : Fin m) (hLpos : 0 < cL iL)
    (hLbefore : ∀ j, j < iL → cL j = 0) (hWbefore : ∀ j, j < iW → cW j = 0) (hdom : iL < iW)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in atTop, ∀ t ∈ D.ordinaryDomain,
      ∑ l, cW l * D.scale (Fin.append t (fun j => D.reference q (Fin.natAdd n j))) l <
        ε * ∑ l, cL l * D.scale (Fin.append t (fun j => D.reference q (Fin.natAdd n j))) l := by
  have hR := scRef_flag_clock_ratio_tendsto D.flag D.flag_saturated D.flag.backgroundVariation
    D.backgroundBound D.backgroundBound_positive.le cL cW iL iW hLpos hLbefore hWbefore hdom
  have hL := (fcRef_flag_clock_tendsto D.flag D.flag_saturated D.flag.backgroundVariation
    D.backgroundBound D.backgroundBound_positive.le cL iL hLpos hLbefore).eventually_gt_atTop 0
  have hsmall := hR.eventually (Iio_mem_nhds hε)
  have hev := hsmall.and hL
  unfold backgroundVariationFilter at hev
  rw [Filter.eventually_prod_principal_iff] at hev
  filter_upwards [hev] with q hq t ht
  rw [fcRef_reference_scale_eq D q ht]
  suffices hbg : ∀ i, |D.background t i| ≤ D.backgroundBound by
    have hp := hq (D.background t) hbg
    exact (div_lt_iff₀ hp.2).mp hp.1
  intro i
  have hb : ‖D.background t‖ ≤ D.backgroundBound := D.background_bounded t ht
  have hi : |D.background t i| ≤ ‖D.background t‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm _ i
  exact hi.trans hb

/- Proof sketch. As `fastCentral_reference` (`FastCentralReference.lean`). Real clocks `L, W > 0` lie in
`mixedSmallClocks S P.threshold P.offset 1` as soon as `L, W > P.threshold`, `P.offset (log L + 1) < L`,
`W < σ L` (`σ = mixedSmallSlope S`): then `Re (W conj L) = W L > 0`, and
`P.offset (log L + 1) W < L W` gives the damping clause. Uniformly for `t` in the closed ball of radius `κ.radius`
(bounded backgrounds `κ.ball_background`, bounded clock remainders) and `s` near the reference free point at large `q`,
both clocks tend to infinity and `W / L → 0` (the leading node of `L` is earlier, `g.dominant_earlier`; leading-scale
dominance of the primaries with positive leading coefficients `g.leading_pos`: by
`FlagSequences.background_uniform_hierarchy`, as in `fcRef_flag_clock_tendsto`, uniformly on the background box
`Z_l / Z_{i_L} → 0` for `l > i_L`, so `W / Z_{i_L} → 0` and `L / Z_{i_L} → A_L`), so all real points over such `s` are
central (the three conditions are strict, hence open in `s` at each `t`; compactness of the closed `t` ball as in
`fastCentral_reference`); the set of such `s` in the open `D.freeDomain` is a neighbourhood of the reference free point, hence inside the
interior defining `smallFreeDomain P κ`. -/
/-- The free parts of the reference eventually lie in the free domain. Source: `08-mixed.tex:209–305,1138–1155`. -/
theorem smallCentral_reference {G : MixedTreeCoefficients S} (P : MixedSmallPassage G)
    {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G) :
    ∀ᶠ (q : ℕ) in Filter.atTop, (fun (j : Fin k) => D.reference q (Fin.natAdd n j)) ∈ smallFreeDomain P κ := by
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
  have hT : 0 < P.threshold := by linarith [P.offset_large, P.threshold_large]
  have hK : 0 ≤ P.offset := le_trans zero_le_one P.offset_large
  have hσpos : 0 < mixedSmallSlope S := scRef_slope_pos S
  have hdom : g.leadingNode 0 < g.leadingNode 1 := by
    simpa [otherMixedClock] using g.dominant_earlier
  have hlogEv := scRef_log_eventually hK
  rw [eventually_atTop] at hlogEv
  obtain ⟨Λ0, hΛ0⟩ := hlogEv
  let Λ : ℝ := max Λ0 1
  have hΛspec : ∀ x, Λ < x → P.offset * (Real.log x + 1) < x := by
    intro x hx
    exact hΛ0 x (le_trans (le_max_left _ _) (le_of_lt hx))
  let σ : ℝ := mixedSmallSlope S
  let need : ℝ := 2 * (B1 + σ * B0) / σ
  let Mbig : ℝ := max (P.threshold + B0) (max (Λ + B0) need)
  have hMthr : P.threshold + B0 ≤ Mbig := le_max_left _ _
  have hMΛ : Λ + B0 ≤ Mbig := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMneed : need ≤ Mbig := le_trans (le_max_right _ _) (le_max_right _ _)
  have hneed_id : (σ / 2) * need = B1 + σ * B0 := by
    dsimp [need]
    have hσne : σ ≠ 0 := hσpos.ne'
    calc (σ / 2) * (2 * (B1 + σ * B0) / σ)
        = ((σ / 2) * 2) * ((B1 + σ * B0) / σ) := by ring
      _ = σ * ((B1 + σ * B0) / σ) := by ring
      _ = B1 + σ * B0 := mul_div_cancel₀ _ hσne
  let c0 : Fin m → ℝ := clockCoefficients (A.clockExpression 0)
  let c1 : Fin m → ℝ := clockCoefficients (A.clockExpression 1)
  have hevL := fcRef_reference_clock_eventually D c0 (g.leadingNode 0) (hlead 0) (hbefore 0) Mbig
  have hevW := fcRef_reference_clock_eventually D c1 (g.leadingNode 1) (hlead 1) (hbefore 1)
    (P.threshold + B1)
  have hevR := scRef_reference_ratio_eventually D c0 c1 (g.leadingNode 0) (g.leadingNode 1)
    (hlead 0) (hbefore 0) (hbefore 1) hdom (half_pos hσpos)
  let clock0 : Space k × Space n → ℝ := fun z =>
    ∑ l, c0 l * D.scale (Fin.append z.2 z.1) l + clockOrdinaryPart (A.clockExpression 0) z.2
  let clock1 : Space k × Space n → ℝ := fun z =>
    ∑ l, c1 l * D.scale (Fin.append z.2 z.1) l + clockOrdinaryPart (A.clockExpression 1) z.2
  filter_upwards [hevL, hevW, hevR] with q hqL hqW hqR
  have hsq : (fun j => D.reference q (Fin.natAdd n j)) ∈ D.freeDomain := D.reference_free q
  have hgood : ∀ᶠ s in nhds (fun j => D.reference q (Fin.natAdd n j)),
      ∀ t ∈ Metric.closedBall b ((fastExtension D).restrict κ.radius κ.radius_pos).radius,
        P.threshold < clock0 (s, t) ∧ P.threshold < clock1 (s, t) ∧
          P.offset * (Real.log (clock0 (s, t)) + 1) < clock0 (s, t) ∧
          clock1 (s, t) < σ * clock0 (s, t) := by
    refine (isCompact_closedBall b _).eventually_forall_of_forall_eventually (fun t ht => ?_)
    have htD : t ∈ D.ordinaryDomain := hKD ht
    have hLs : Mbig < ∑ l, c0 l * D.scale (Fin.append t (fun j => D.reference q (Fin.natAdd n j))) l :=
      hqL t htD
    have hWs : P.threshold + B1 <
        ∑ l, c1 l * D.scale (Fin.append t (fun j => D.reference q (Fin.natAdd n j))) l :=
      hqW t htD
    have hrat : ∑ l, c1 l * D.scale (Fin.append t (fun j => D.reference q (Fin.natAdd n j))) l <
        (σ / 2) * ∑ l, c0 l * D.scale (Fin.append t (fun j => D.reference q (Fin.natAdd n j))) l :=
      hqR t htD
    set Ls := ∑ l, c0 l * D.scale (Fin.append t (fun j => D.reference q (Fin.natAdd n j))) l
    set Ws := ∑ l, c1 l * D.scale (Fin.append t (fun j => D.reference q (Fin.natAdd n j))) l
    set O0 := clockOrdinaryPart (A.clockExpression 0) t
    set O1 := clockOrdinaryPart (A.clockExpression 1) t
    have hO0 := abs_le.mp (hB0 t htD)
    have hO1 := abs_le.mp (hB1 t htD)
    have hLthr : P.threshold < Ls + O0 := by
      have : P.threshold + B0 < Ls := lt_of_le_of_lt hMthr hLs
      linarith
    have hWthr : P.threshold < Ws + O1 := by linarith
    have hLbig : Λ < Ls + O0 := by
      have : Λ + B0 < Ls := lt_of_le_of_lt hMΛ hLs
      linarith
    have hlogHere : P.offset * (Real.log (Ls + O0) + 1) < Ls + O0 := hΛspec _ hLbig
    have hslopeHere : Ws + O1 < σ * (Ls + O0) := by
      have hhalf : B1 + σ * B0 < (σ / 2) * Ls := by
        have hneed : need < Ls := lt_of_le_of_lt hMneed hLs
        have hmul := mul_lt_mul_of_pos_left hneed (half_pos hσpos)
        rwa [hneed_id] at hmul
      have hstep1 : Ws + O1 < (σ / 2) * Ls + B1 := by linarith
      have hstep2 : (σ / 2) * Ls + B1 < σ * Ls - σ * B0 := by linarith [hhalf]
      have hstep3 : σ * Ls - σ * B0 ≤ σ * (Ls + O0) := by
        have hdiff : Ls - B0 ≤ Ls + O0 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hdiff hσpos.le
        have heq : σ * (Ls - B0) = σ * Ls - σ * B0 := by ring
        linarith
      linarith
    have hptL : clock0 ((fun j => D.reference q (Fin.natAdd n j)), t) = Ls + O0 := by
      simp [clock0, Ls, O0]
    have hptW : clock1 ((fun j => D.reference q (Fin.natAdd n j)), t) = Ws + O1 := by
      simp [clock1, Ws, O1]
    have hc0 : ContinuousAt clock0 ((fun j => D.reference q (Fin.natAdd n j)), t) :=
      fcRef_continuousAt_scaleClock D c0 (clockOrdinaryPart (A.clockExpression 0)) hsq htD
        (hcont 0 t htD)
    have hc1 : ContinuousAt clock1 ((fun j => D.reference q (Fin.natAdd n j)), t) :=
      fcRef_continuousAt_scaleClock D c1 (clockOrdinaryPart (A.clockExpression 1)) hsq htD
        (hcont 1 t htD)
    have hlogC : ContinuousAt (fun z => clock0 z - P.offset * (Real.log (clock0 z) + 1))
        ((fun j => D.reference q (Fin.natAdd n j)), t) := by
      have hne : clock0 ((fun j => D.reference q (Fin.natAdd n j)), t) ≠ 0 := by
        rw [hptL]; linarith
      exact hc0.sub (continuousAt_const.mul ((hc0.log hne).add continuousAt_const))
    have hslopeC : ContinuousAt (fun z => σ * clock0 z - clock1 z)
        ((fun j => D.reference q (Fin.natAdd n j)), t) :=
      (continuousAt_const.mul hc0).sub hc1
    have hEv1 := hc0.tendsto.eventually_const_lt (by rw [hptL]; exact hLthr)
    have hEv2 := hc1.tendsto.eventually_const_lt (by rw [hptW]; exact hWthr)
    have hposLog : (0 : ℝ) < clock0 ((fun j => D.reference q (Fin.natAdd n j)), t) -
        P.offset * (Real.log (clock0 ((fun j => D.reference q (Fin.natAdd n j)), t)) + 1) := by
      rw [hptL]
      linarith
    have hEv3 : ∀ᶠ z in nhds ((fun j => D.reference q (Fin.natAdd n j)), t),
        P.offset * (Real.log (clock0 z) + 1) < clock0 z :=
      (hlogC.tendsto.eventually_const_lt hposLog).mono fun _ hz => by linarith
    have hposSlope : (0 : ℝ) < σ * clock0 ((fun j => D.reference q (Fin.natAdd n j)), t) -
        clock1 ((fun j => D.reference q (Fin.natAdd n j)), t) := by
      rw [hptL, hptW]
      linarith
    have hEv4 : ∀ᶠ z in nhds ((fun j => D.reference q (Fin.natAdd n j)), t),
        clock1 z < σ * clock0 z :=
      (hslopeC.tendsto.eventually_const_lt hposSlope).mono fun _ hz => by linarith
    exact ((hEv1.and hEv2).and (hEv3.and hEv4)).mono fun z h => ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
  have hfree : ∀ᶠ s in nhds (fun j => D.reference q (Fin.natAdd n j)), s ∈ D.freeDomain :=
    D.free_open.mem_nhds hsq
  have hnhds := hfree.and hgood
  unfold smallFreeDomain
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hnhds] with s hs
  refine ⟨hs.1, fun t ht => ?_⟩
  have htK : t ∈ Metric.closedBall b ((fastExtension D).restrict κ.radius κ.radius_pos).radius :=
    Metric.ball_subset_closedBall ht
  have htE : t ∈ Metric.ball b (fastExtension D).radius := Metric.ball_subset_ball hrE ht
  have hsD : s ∈ D.freeDomain := hs.1
  obtain ⟨hL0, hL1, hlog, hslope⟩ := hs.2 t htK
  have hball : complexOrdinaryPart (complexify (Fin.append t s)) ∈
      Metric.ball (fun j => (b j : ℂ)) κ.radius := by
    rw [fcRef_complexOrdinaryPart_append]
    exact complexify_mem_ball.mpr (Metric.ball_subset_ball hrκ.le ht)
  show complexOrdinaryPart (complexify (Fin.append t s)) ∈ Metric.ball (fun j => (b j : ℂ)) κ.radius ∧
    ((fastChartData A).point (complexify (Fin.append t s))).1 ∈ mixedSmallClocks S P.threshold P.offset 1
  refine ⟨hball, ?_⟩
  rw [MixedChartData.point, fcRef_flagComplexClock_real (fastExtension D) (A.clockExpression 0)
    ((fastChartData A).clock 0) htE hsD, fcRef_flagComplexClock_real (fastExtension D)
    (A.clockExpression 1) ((fastChartData A).clock 1) htE hsD]
  have hreal0 : (∑ l, clockCoefficients (A.clockExpression 0) l * D.scale (Fin.append t s) l +
      clockOrdinaryPart (A.clockExpression 0) t) = clock0 (s, t) := by
    simp [clock0, c0]
  have hreal1 : (∑ l, clockCoefficients (A.clockExpression 1) l * D.scale (Fin.append t s) l +
      clockOrdinaryPart (A.clockExpression 1) t) = clock1 (s, t) := by
    simp [clock1, c1]
  rw [hreal0, hreal1]
  exact scRef_real_mem hT hL0 hL1 hlog hslope

end Hilbert16.MixedLayers
