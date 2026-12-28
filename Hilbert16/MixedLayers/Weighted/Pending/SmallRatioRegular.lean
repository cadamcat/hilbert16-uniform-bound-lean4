import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallPreChartBase
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotExponent
import Hilbert16.MixedLayers.Weighted.Pending.SmallSlotExponent
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private def smallCorrectionSlot : FastSlot m → Bool
  | .thetaNode _ _ => true
  | .thetaOrdinary _ => true
  | _ => false

private def smallCorrectionPres {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) :
    FlagPresentation (fastExtension D) := by
  classical
  let B := smallBasePres g (fastChartData A) ν hν
  let inv : FastSlotIndex g := ⟨.inverse, trivial⟩
  refine
    { count := Fintype.card (FastSlotIndex g)
      exponent := fun t => if smallCorrectionSlot (Subtype.val ((fastSlotEquiv g).symm t)) then B.exponent t
        else fastSlotExponent g (fastOmega S : ℝ) 1 .inverse
      exponent_positive := ?_
      ordinaryDomain := B.ordinaryDomain
      ordinaryDomain_open := B.ordinaryDomain_open
      ordinaryDomain_chart := B.ordinaryDomain_chart
      factor := fun t => if smallCorrectionSlot (Subtype.val ((fastSlotEquiv g).symm t)) then B.factor t else fun _ => 1
      factor_analytic := ?_
      room := ∅
      room_open := isOpen_empty
      value := fun _ => 0
      analytic := analyticOnNhd_const }
  · intro t
    by_cases ht : smallCorrectionSlot (Subtype.val ((fastSlotEquiv g).symm t))
    · simpa [ht] using B.exponent_positive t
    · simpa [ht] using fastSlot_exponent_pos g (fastOmega_pos S) (by norm_num) inv
  · intro t
    by_cases ht : smallCorrectionSlot (Subtype.val ((fastSlotEquiv g).symm t))
    · simpa [ht, B] using B.factor_analytic t
    · simpa [ht, B, smallBasePres] using (analyticOnNhd_const :
        AnalyticOnNhd ℂ (fun _ : ComplexSpace n => (1 : ℂ)) (fastChartData A).ordinaryDomain)

private theorem smallPresentation_factor_bound {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) (P : FlagPresentation (fastExtension D))
    (hord : P.ordinaryDomain = (fastChartData A).ordinaryDomain) :
    ∃ K₁ : ℝ, ∀ w ∈ ((fastExtension D).restrict κ.radius κ.radius_pos).domain,
      ∀ t, ‖P.factor t w‖ ≤ K₁ := by
  classical
  let c : ComplexSpace n := fun j => (b j : ℂ)
  have hclosed : Metric.closedBall c (2 * κ.radius) ⊆ P.ordinaryDomain := by
    intro w hw
    rw [hord]
    apply κ.ball_inside
    rw [Metric.mem_ball]
    have hd := Metric.mem_closedBall.mp hw
    nlinarith [κ.radius_pos]
  have hrestrict : ((fastExtension D).restrict κ.radius κ.radius_pos).domain ⊆
      Metric.closedBall c (2 * κ.radius) := by
    intro w hw
    rw [Metric.mem_closedBall]
    have hd := Metric.mem_ball.mp (FlagChartExtension.restrict_domain
      (fastExtension D) κ.radius κ.radius_pos hw)
    have hc : complexify b = c := by
      funext j
      rfl
    rw [hc] at hd
    exact le_of_lt (by nlinarith [κ.radius_pos])
  have hcompact : IsCompact (Metric.closedBall c (2 * κ.radius)) := isCompact_closedBall c (2 * κ.radius)
  let Kt : Fin P.count → ℝ := fun t =>
    max 0 (Classical.choose (hcompact.exists_bound_of_continuousOn
      ((P.factor_analytic t).continuousOn.mono hclosed)))
  have hKt : ∀ t w, w ∈ Metric.closedBall c (2 * κ.radius) → ‖P.factor t w‖ ≤ Kt t := by
    intro t w hw
    dsimp [Kt]
    exact le_trans (Classical.choose_spec (hcompact.exists_bound_of_continuousOn
      ((P.factor_analytic t).continuousOn.mono hclosed)) w hw) (le_max_right _ _)
  refine ⟨∑ t, Kt t, ?_⟩
  intro w hw t
  calc
    ‖P.factor t w‖ ≤ Kt t := hKt t w (hrestrict hw)
    _ ≤ ∑ t', Kt t' := by
      exact Finset.single_le_sum (f := Kt) (fun t' ht' => by
        dsimp [Kt]
        exact le_max_left 0 _) (Finset.mem_univ t)

private theorem smallFirstIndex_eq_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) :
    flagFirstIndex ν = Nat.find h := by
  classical
  simp only [flagFirstIndex]
  exact dif_pos h

private theorem smallFirstIndex_ne_zero_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) {hf : flagFirstIndex ν < m} :
    ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := by
  have hidx : (⟨flagFirstIndex ν, hf⟩ : Fin m) = ⟨Nat.find h, (Nat.find_spec h).1⟩ := by
    apply Fin.ext
    exact smallFirstIndex_eq_of_exists h
  intro hz
  exact (Nat.find_spec h).2 (by rwa [hidx] at hz)

private theorem smallFirstIndex_zero_of_lt {m : ℕ} {ν : Space m} {l : ℕ} (hl : l < m)
    (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  rw [smallFirstIndex_eq_of_exists hex] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

private theorem smallExponent_neg_of_leading {m : ℕ} {v : Space m} {j : Fin m}
    (hj : v j < 0) (hzero : ∀ l, l < j → v l = 0) : exponentOfCoordinates m v < 0 := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [← exponentOfCoordinates_zero (m + 1)]
    change toLex (v 0, exponentOfCoordinates m (Fin.tail v)) <
      toLex (0, exponentOfCoordinates m 0)
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases hj0 : j = 0
    · exact Or.inl (by simpa [hj0] using hj)
    · have hpos : 0 < j.val := by
        have hjne : j.val ≠ 0 := fun hz => hj0 (Fin.ext hz)
        omega
      have hzeroHead : v 0 = 0 := hzero 0 (Fin.mk_lt_mk.mpr hpos)
      let j' : Fin m := ⟨j.val - 1, by omega⟩
      have hj' : j'.succ = j := by
        apply Fin.ext
        dsimp [j']
        omega
      refine Or.inr ⟨?_, ?_⟩
      · simp [hzeroHead]
      · rw [exponentOfCoordinates_zero m]
        exact ih (v := Fin.tail v) (j := j')
          (by simpa only [Fin.tail, hj'] using hj) (by
            intro l hl
            apply hzero l.succ
            rw [← hj']
            exact Fin.succ_lt_succ_iff.mpr hl)

private theorem smallFirstIndex_pos {m : ℕ} {ν : Space m} (hpos : 0 < exponentOfCoordinates m ν)
    {hf : flagFirstIndex ν < m} : 0 < ν ⟨flagFirstIndex ν, hf⟩ := by
  have hne : ν = 0 → False := by
    intro hz
    rw [hz, exponentOfCoordinates_zero] at hpos
    exact (lt_irrefl _ hpos)
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun l => h l.val l.isLt)
  have hhead := smallFirstIndex_ne_zero_of_exists hex (hf := hf)
  rcases lt_trichotomy (ν ⟨flagFirstIndex ν, hf⟩) 0 with hneg | heq | hpos'
  · have hbefore : ∀ l, l < (⟨flagFirstIndex ν, hf⟩ : Fin m) → ν l = 0 := by
      intro l hl
      exact smallFirstIndex_zero_of_lt l.isLt hl
    have hlt := smallExponent_neg_of_leading hneg hbefore
    exact False.elim (not_lt_of_ge hpos.le hlt)
  · exact False.elim (hhead heq)
  · exact hpos'

private theorem smallFirstIndex_lt_of_pos {m : ℕ} {ν : Space m}
    (hpos : 0 < exponentOfCoordinates m ν) : flagFirstIndex ν < m := by
  have hne : ν = 0 → False := by
    intro hz
    rw [hz, exponentOfCoordinates_zero] at hpos
    exact (lt_irrefl _ hpos)
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun l => h l.val l.isLt)
  rw [smallFirstIndex_eq_of_exists hex]
  exact (Nat.find_spec hex).1

private theorem eventually_mul_one_add_pow_le_exp (K : ℝ) (N : ℕ) :
    ∀ᶠ y : ℝ in atTop, K * (1 + y) ^ N ≤ Real.exp y := by
  have h1 : Tendsto (fun y : ℝ => (1 + y) ^ N * Real.exp (-(1 + y))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 := h1.const_mul (|K| * Real.exp 1 + 1)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 0]
    with y hy hy0
  have hpos : 0 ≤ (1 + y) ^ N := by positivity
  have e1 : Real.exp (-(1 + y)) = Real.exp (-1) * Real.exp (-y) := by
    rw [← Real.exp_add]
    ring_nf
  have hexp : 0 < Real.exp y := Real.exp_pos y
  have key : (|K| * Real.exp 1 + 1) * ((1 + y) ^ N * Real.exp (-1)) ≤ Real.exp y := by
    have := hy
    rw [e1] at this
    have h3 : Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
    rw [h3] at this
    have := mul_le_mul_of_nonneg_right this.le hexp.le
    rw [show (|K| * Real.exp 1 + 1) *
        ((1 + y) ^ N * (Real.exp (-1) * (Real.exp y)⁻¹)) * Real.exp y =
        (|K| * Real.exp 1 + 1) * ((1 + y) ^ N * Real.exp (-1)) by field_simp] at this
    linarith
  have h4 : K * (1 + y) ^ N ≤ |K| * (1 + y) ^ N :=
    mul_le_mul_of_nonneg_right (le_abs_self K) hpos
  have h5 : |K| * (1 + y) ^ N =
      (|K| * Real.exp 1) * ((1 + y) ^ N * Real.exp (-1)) := by
    rw [show |K| * Real.exp 1 * ((1 + y) ^ N * Real.exp (-1)) =
      |K| * (1 + y) ^ N * (Real.exp 1 * Real.exp (-1)) by ring,
      ← Real.exp_add]
    simp
  have h6 : (|K| * Real.exp 1) * ((1 + y) ^ N * Real.exp (-1)) ≤
      (|K| * Real.exp 1 + 1) * ((1 + y) ^ N * Real.exp (-1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

private theorem smallComplexOrdinaryPart_input {F : FlagSignature m k} {b : Space n}
    {W : PacketRequest m n k b} (T : PacketTest F n b W) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext l
  simp [complexOrdinaryPart, PacketTest.input]

private theorem smallFlagScale_restrict {A : PrimitiveFlagMap (.mixed S C) D}
    (ρ : ℝ) (hρ : 0 < ρ) (x : ComplexSpace (n + k)) :
    flagScales ((fastExtension D).restrict ρ hρ) x = flagScales (fastExtension D) x := by
  funext l
  simp [flagScales, FlagChartExtension.restrict]

private theorem smallFlagShiftFrom_zero {E : FlagChartExtension D} (v : Space m)
    (x : ComplexSpace (n + k)) :
    flagShiftFrom E 0 v x = Complex.exp (-∑ l : Fin m, (v l : ℂ) * flagScales E x l) := by
  simp [flagShiftFrom]

private theorem smallInverseSlotIndex {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) :
    ((fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot)).1 =
      FastSlot.inverse := by
  classical
  let inv : FastSlotIndex g := ⟨FastSlot.inverse, by simp [FastSlot.Valid]⟩
  have h : (fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot) = inv := by
    change (fastSlotEquiv g).symm ((fastSlotEquiv g) inv) = inv
    exact Equiv.symm_apply_apply (fastSlotEquiv g) inv
  exact congrArg Subtype.val h

private theorem smallNormFlagShiftFrom_zero {E : FlagChartExtension D} (v : Space m)
    (x : ComplexSpace (n + k)) :
    ‖flagShiftFrom E 0 v x‖ =
      Real.exp (-((∑ l : Fin m, (v l : ℂ) * flagScales E x l).re)) := by
  rw [smallFlagShiftFrom_zero, Complex.norm_exp]
  simp [Complex.neg_re, Complex.re_sum]

theorem smallPresentation_argument_small_one
    {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 0}
    {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (P : FlagPresentation (fastExtension D)) (K₁ : ℝ)
    (hK₁ : ∀ w ∈ ((fastExtension D).restrict κ.radius κ.radius_pos).domain,
      ∀ t, ‖P.factor t w‖ ≤ K₁)
    (W : PacketRequest m n k b)
    (hW : ∀ t (ht : flagFirstIndex (P.exponent t) < m),
      2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (P.exponent t), ht⟩ then 0
        else P.exponent t l / P.exponent t ⟨flagFirstIndex (P.exponent t), ht⟩| ≤ W.minimumSideWeight)
    (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (t : Fin P.count) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos)
          ((fastExtension D).restrict κ.radius κ.radius_pos).domain M pw εm T →
        ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
        ∀ (sign : Bool) (j : Fin m) z, z ∈ (T.geometry.room sign j).domain →
          H.Ready T.path z.re → ¬ P.Early j.val t →
            ‖P.argument t (T.input z)‖ ≤ κ.slot := by
  classical
  let v := P.exponent t
  have hpos := P.exponent_positive t
  have hf : flagFirstIndex v < m := smallFirstIndex_lt_of_pos hpos
  let i : Fin m := ⟨flagFirstIndex v, hf⟩
  have hci : 0 < v i := by simpa [i, v] using smallFirstIndex_pos hpos
  have hlow : ∀ l, l < i → v l = 0 := by
    intro l hl
    have hlval : l.val < flagFirstIndex v := by
      simpa [i] using Fin.lt_def.mp hl
    exact smallFirstIndex_zero_of_lt l.isLt hlval
  have hwt : 2 + 4 * ∑ l, |if l = i then 0 else v l / v i| ≤ W.minimumSideWeight := by
    simpa [i, v] using hW t hf
  obtain ⟨H₀, hH₀, hdom⟩ := chart_primary_dominance_of_start v i hci hlow M pw εm
  let K₀ := max 1 K₁
  let L := max 0 (Real.log (K₀ / κ.slot))
  let Kreq := 2 * L / v i + 1
  have hKreq : 0 < Kreq := by dsimp [Kreq]; positivity
  have hevent := eventually_mul_one_add_pow_le_exp Kreq pw
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1 hevent
  let U₀ := max U 0
  let H : RateThreshold m := ⟨H₀.comparisons ++ [(.logarithm i, U₀)]⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    simp only [H, List.mem_append, List.mem_singleton] at he
    rcases he with he | he
    · exact hH₀ e he
    · rcases he with rfl
      exact Or.inl ⟨i, rfl⟩
  · intro T hT hCR sign j z hz hr hnot
    rcases hT with ⟨hbox, hbg, him, hjet, hder, -, -, hconst, hbuf, hpoly, herr, -, -⟩
    have hr₀ : H₀.Ready T.path z.re := by
      intro e he
      exact hr e (List.mem_append.mpr (Or.inl he))
    have hu : U₀ ≤ T.path.referenceLog i z.re := by
      apply hr (.logarithm i, U₀)
      simp [H]
    have hUle : U ≤ T.path.referenceLog i z.re := le_trans (le_max_left U 0) hu
    have hu0 : 0 ≤ T.path.referenceLog i z.re := le_trans (le_max_right U 0) hu
    have hnot' : ¬ i.val < j.val := by
      change ¬ flagFirstIndex (P.exponent t) < j.val at hnot
      simpa [i, v] using hnot
    have hji : j ≤ i := Fin.le_iff_val_le_val.mpr (Nat.le_of_not_gt hnot')
    have hdominance := hdom ((fastExtension D).restrict κ.radius κ.radius_pos) T hCR
      (by
        calc
          2 + 4 * ∑ l, |if l = i then 0 else v l / v i| ≤ W.minimumSideWeight := hwt
          _ ≤ T.geometry.sideWeight := T.side_weight_guard)
      hconst hbuf hpoly herr sign j z hji hz hr₀
    have hsumEq : (∑ l, (v l : ℂ) * flagScales ((fastExtension D).restrict κ.radius κ.radius_pos)
          (T.input z) l) =
        ∑ l, (v l : ℂ) * (T.geometry.determination sign j).scale l z := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [flagScales_input_eq_scale _ T hz (hbg sign j z hz) l]
    rw [← hsumEq] at hdominance
    let Zsum : ℂ := ∑ l, (v l : ℂ) *
      flagScales ((fastExtension D).restrict κ.radius κ.radius_pos) (T.input z) l
    have hlogBound : Real.log (K₀ / κ.slot) ≤ (v i / 2) *
        ((T.geometry.determination sign j).scale i z).re := by
      have hUevent := hU (T.path.referenceLog i z.re) hUle
      have hdenpos : 0 < (1 + T.path.referenceLog i z.re) ^ pw := by positivity
      have hneed : Kreq ≤ Real.exp (T.path.referenceLog i z.re) /
          (1 + T.path.referenceLog i z.re) ^ pw :=
        (le_div_iff₀ hdenpos).2 hUevent
      have hpow : (1 + T.path.referenceLog i z.re) ^ T.geometry.bufferPower ≤
          (1 + T.path.referenceLog i z.re) ^ pw := by
        exact pow_le_pow_right₀ (by linarith [hu0]) hbuf
      have hfrac : Real.exp (T.path.referenceLog i z.re) /
            (1 + T.path.referenceLog i z.re) ^ pw ≤
          Real.exp (T.path.referenceLog i z.re) /
            (1 + T.path.referenceLog i z.re) ^ T.geometry.bufferPower := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      have hret := T.geometry.retained_buffer sign j i z hji hz
      have hret' : Real.exp (T.path.referenceLog i z.re) /
          (1 + T.path.referenceLog i z.re) ^ T.geometry.bufferPower ≤
          ((T.geometry.determination sign j).scale i z).re := by
        simpa [FreePath.scale] using hret
      have hscale : Kreq ≤ ((T.geometry.determination sign j).scale i z).re :=
        le_trans hneed (le_trans hfrac hret')
      have hL : Real.log (K₀ / κ.slot) ≤ L := le_max_right _ _
      have hLA : L ≤ (v i / 2) * Kreq := by
        dsimp [Kreq]
        have heq : (v i / 2) * (2 * L / v i + 1) = L + v i / 2 := by
          field_simp [ne_of_gt hci]
        rw [heq]
        nlinarith [hci]
      exact le_trans hL (le_trans hLA (mul_le_mul_of_nonneg_left hscale (by positivity)))
    have hK₀pos : 0 < K₀ := by dsimp [K₀]; positivity
    have hslotpos : 0 < κ.slot := κ.slot_pos
    have hbound : K₀ * Real.exp (-((v i / 2) *
        ((T.geometry.determination sign j).scale i z).re)) ≤ κ.slot := by
      have hlog : Real.log K₀ - Real.log κ.slot ≤
          (v i / 2) * ((T.geometry.determination sign j).scale i z).re := by
        rw [← Real.log_div hK₀pos.ne' hslotpos.ne']
        exact hlogBound
      calc
        K₀ * Real.exp (-((v i / 2) * ((T.geometry.determination sign j).scale i z).re)) =
            Real.exp (Real.log K₀) *
              Real.exp (-((v i / 2) * ((T.geometry.determination sign j).scale i z).re)) := by
                rw [Real.exp_log hK₀pos]
        _ = Real.exp (Real.log K₀ - (v i / 2) * ((T.geometry.determination sign j).scale i z).re) := by
              rw [← Real.exp_add]
              congr 1 <;> ring_nf
        _ ≤ Real.exp (Real.log κ.slot) := Real.exp_le_exp.mpr (by linarith)
        _ = κ.slot := Real.exp_log hslotpos
    have hZlower : (v i / 2) * ((T.geometry.determination sign j).scale i z).re ≤ Zsum.re := by
      simpa [Zsum] using hdominance
    have hExp : Real.exp (-Zsum.re) ≤ Real.exp (-((v i / 2) *
        ((T.geometry.determination sign j).scale i z).re)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hw : complexOrdinaryPart (T.input z) ∈
        ((fastExtension D).restrict κ.radius κ.radius_pos).domain := by
      rw [smallComplexOrdinaryPart_input]
      exact hbox sign j z hz
    have hfactor := hK₁ _ hw t
    have hfactor₀ : ‖P.factor t (complexOrdinaryPart (T.input z))‖ ≤ K₀ :=
      le_trans hfactor (le_max_right 1 K₁)
    have hnorm : ‖P.argument t (T.input z)‖ =
        Real.exp (-Zsum.re) * ‖P.factor t (complexOrdinaryPart (T.input z))‖ := by
      change ‖flagShiftFrom (fastExtension D) 0 (P.exponent t) (T.input z) *
        P.factor t (complexOrdinaryPart (T.input z))‖ = _
      rw [norm_mul, smallNormFlagShiftFrom_zero (E := fastExtension D) (P.exponent t) (T.input z)]
      have hsum : (∑ l, (P.exponent t l : ℂ) *
          flagScales (fastExtension D) (T.input z) l) = Zsum := by
        dsimp [Zsum]
        apply Finset.sum_congr rfl
        intro l hl
        have hscale := congrFun
          (smallFlagScale_restrict (A := A) κ.radius κ.radius_pos (T.input z)) l
        rw [← hscale]
      rw [hsum]
    calc
      ‖P.argument t (T.input z)‖ =
          Real.exp (-Zsum.re) * ‖P.factor t (complexOrdinaryPart (T.input z))‖ := hnorm
      _ ≤ Real.exp (-((v i / 2) * ((T.geometry.determination sign j).scale i z).re)) * K₀ :=
        mul_le_mul hExp hfactor₀ (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ κ.slot := by simpa [mul_comm] using hbound

theorem smallPresentation_argument_small
    {A : PrimitiveFlagMap (.mixed S C) D} {g : MixedUnbalancedGeometry A 0}
    {G : MixedTreeCoefficients S} (κ : MixedSmallConstants g G)
    (P : FlagPresentation (fastExtension D)) (K₁ : ℝ)
    (hK₁ : ∀ w ∈ ((fastExtension D).restrict κ.radius κ.radius_pos).domain,
      ∀ t, ‖P.factor t w‖ ≤ K₁)
    (W : PacketRequest m n k b)
    (hW : ∀ t (ht : flagFirstIndex (P.exponent t) < m),
      2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (P.exponent t), ht⟩ then 0
        else P.exponent t l / P.exponent t ⟨flagFirstIndex (P.exponent t), ht⟩| ≤ W.minimumSideWeight)
    (M : ℝ) (pw : ℕ) (εm : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos)
          ((fastExtension D).restrict κ.radius κ.radius_pos).domain M pw εm T →
        ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
        ∀ (sign : Bool) (j : Fin m) z, z ∈ (T.geometry.room sign j).domain →
          H.Ready T.path z.re → ∀ t, ¬ P.Early j.val t →
            ‖P.argument t (T.input z)‖ ≤ κ.slot := by
  classical
  let Ht : Fin P.count → RateThreshold m := fun t =>
    Classical.choose (smallPresentation_argument_small_one κ P K₁ hK₁ W hW M pw εm t)
  have hHt : ∀ t, (∀ e ∈ (Ht t).comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos)
          ((fastExtension D).restrict κ.radius κ.radius_pos).domain M pw εm T →
        ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
        ∀ (sign : Bool) (j : Fin m) z, z ∈ (T.geometry.room sign j).domain →
          (Ht t).Ready T.path z.re → ¬ P.Early j.val t →
            ‖P.argument t (T.input z)‖ ≤ κ.slot := by
    intro t
    exact Classical.choose_spec (smallPresentation_argument_small_one κ P K₁ hK₁ W hW M pw εm t)
  let ts : List (Fin P.count) := List.ofFn id
  let H : RateThreshold m := ⟨ts.flatMap fun t => (Ht t).comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_flatMap.mp he with ⟨t, ht, he⟩
    exact (hHt t).1 e he
  · intro T hT hCR sign j z hz hr t hlate
    have ht : t ∈ ts := by simp [ts]
    have hrₜ : (Ht t).Ready T.path z.re := by
      intro e he
      exact hr e (List.mem_flatMap.mpr ⟨t, ht, he⟩)
    exact (hHt t).2 T hT hCR sign j z hz hrₜ hlate

private theorem smallFastSlotWeight_bound {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} (u : FastSlotIndex g)
    (hf : flagFirstIndex (fastSlotExponent g (fastOmega S : ℝ) 1 u.1) < m) :
    4 * ∑ l, |if l = ⟨flagFirstIndex (fastSlotExponent g (fastOmega S : ℝ) 1 u.1), hf⟩ then 0
      else fastSlotExponent g (fastOmega S : ℝ) 1 u.1 l /
        fastSlotExponent g (fastOmega S : ℝ) 1 u.1
          ⟨flagFirstIndex (fastSlotExponent g (fastOmega S : ℝ) 1 u.1), hf⟩| ≤ fastExtraWeight g := by
  classical
  let v : Space m := fastSlotExponent g (fastOmega S : ℝ) 1 u.1
  let f : Fin m := ⟨flagFirstIndex v, hf⟩
  have hpos : 0 < exponentOfCoordinates m v := fastSlot_exponent_pos g (fastOmega_pos S) (by norm_num) u
  have hdenpos : 0 < v f := by simpa [f, v] using smallFirstIndex_pos hpos
  have hden : v f ≠ 0 := ne_of_gt hdenpos
  have hterm : ∀ l : Fin m, |if l = f then 0 else v l / v f| ≤
      ∑ l' : Fin m, |v l| / |v l'| := by
    intro l
    by_cases hlf : l = f
    · simp [hlf]
      positivity
    · rw [if_neg hlf, abs_div]
      exact Finset.single_le_sum (f := fun l' : Fin m => |v l| / |v l'|)
        (fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
        (Finset.mem_univ f)
  have hsum : (∑ l : Fin m, |if l = f then 0 else v l / v f|) ≤
      ∑ l : Fin m, ∑ l' : Fin m, |v l| / |v l'| :=
    Finset.sum_le_sum (fun l _ => hterm l)
  have hslot : (∑ l : Fin m, ∑ l' : Fin m, |v l| / |v l'|) ≤
      ∑ s : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
        |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := by
    have hsingle := Finset.single_le_sum
      (f := fun s : FastSlotIndex g => ∑ l : Fin m, ∑ l' : Fin m,
        |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|)
      (fun s hs => by positivity) (Finset.mem_univ u)
    simpa [v] using hsingle
  unfold fastExtraWeight
  dsimp [v, f] at hsum hslot ⊢
  calc
    4 * ∑ l, |if l = ⟨flagFirstIndex (fastSlotExponent g (fastOmega S : ℝ) 1 u.1), hf⟩ then 0
        else fastSlotExponent g (fastOmega S : ℝ) 1 u.1 l /
          fastSlotExponent g (fastOmega S : ℝ) 1 u.1 ⟨flagFirstIndex (fastSlotExponent g (fastOmega S : ℝ) 1 u.1), hf⟩|
        ≤ 4 * ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 u.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 u.1 l'| := by
            exact mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ 4 * ∑ s : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := by
            exact mul_le_mul_of_nonneg_left hslot (by norm_num)

private theorem smallInverseLate {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) (hν : 0 ≤ ν) :
    g.ratioNode.val < flagFirstIndex
      ((smallBasePres g (fastChartData A) ν hν).exponent
        (fastPoleRatio g (fastExtension D)).inverseSlot) := by
  classical
  let v : Space m := F.coefficient g.ratioNode
  have hex : ∃ l : ℕ, ∃ hl : l < m, v ⟨l, hl⟩ ≠ 0 :=
    ⟨g.retirementNode.val, g.retirementNode.isLt, by
      simpa [v] using ne_of_gt g.retirement_pos⟩
  have hfind : Nat.find hex = g.retirementNode.val := by
    have hle := (Nat.find_spec hex).1
    have hle' : Nat.find hex ≤ g.retirementNode.val :=
      Nat.find_min' hex ⟨g.retirementNode.isLt, by
        simpa [v] using ne_of_gt g.retirement_pos⟩
    have hnot : ¬ Nat.find hex < g.retirementNode.val := by
      intro hlt
      have hz : v ⟨Nat.find hex, hle⟩ = 0 := by
        simpa [v] using g.retirement_before ⟨Nat.find hex, hle⟩ hlt
      exact (Nat.find_spec hex).2 hz
    omega
  have hfirst : flagFirstIndex v = g.retirementNode.val := by
    rw [smallFirstIndex_eq_of_exists hex, hfind]
  have hinv : (smallBasePres g (fastChartData A) ν hν).exponent
      (fastPoleRatio g (fastExtension D)).inverseSlot = v := by
    change smallSlotExponent g ν
      ((fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot)).1 = v
    have hinvslot : ((fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot)).1 =
        FastSlot.inverse := by
      have hinv' : (fastSlotEquiv g).symm ((fastPoleRatio g (fastExtension D)).inverseSlot) =
          (⟨FastSlot.inverse, by simp [FastSlot.Valid]⟩ : FastSlotIndex g) := by
        change (fastSlotEquiv g).symm ((fastSlotEquiv g)
          (⟨FastSlot.inverse, by simp [FastSlot.Valid]⟩ : FastSlotIndex g)) = _
        exact Equiv.symm_apply_apply (fastSlotEquiv g) _
      exact congrArg Subtype.val hinv'
    rw [hinvslot]
    simp [v, smallSlotExponent, fastSlotExponent]
  rw [hinv, hfirst]
  have hrt := g.ratio_lt_retirement
  omega

/-- The retained formula is regular at the ready room points of the meromorphic bands. Source: `08-mixed.tex:120–126,544–548,1170–1175`. -/
theorem smallPreChart_ratio_regular {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0) (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (κ : MixedSmallConstants g G) (word : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m),
      g.leadingNode 0 < j →
        j ≤ g.ratioNode →
          ∀ (W : PacketRequest m n k b), 2 + fastExtraWeight g ≤ W.minimumSideWeight →
          ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus),
            ∃ (H : RateThreshold m),
              (∀ e ∈ H.comparisons, ChartComparison e) ∧
                ∀ (T : PacketTest F n b W),
                  ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos)
                      ((fastExtension D).restrict κ.radius κ.radius_pos).domain M pw εm T →
                    ∀ (sign : Bool),
                      ∀ z ∈ (T.geometry.room sign j).domain,
                        H.Ready T.path z.re →
                          (ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T ∨
                            ∃ p : ℤ, T.input z ∈
                              ((smallStagePres G g I κ word ν hν false p).restrictBall κ.radius κ.radius_pos).extractDomain
                                j.val) →
                          (fastPoleRatio g (fastExtension D)).Regular
                            ((smallBasePres g (fastChartData A) ν hν).pointAt j.val (T.input z)) := by
  classical
  intro ν hν j hlj hjk W hW M pw εm
  let B := smallBasePres g (fastChartData A) ν hν
  let Q := fastPoleRatio g (fastExtension D)
  let P := smallCorrectionPres g ν hν
  obtain ⟨K₁, hK₁⟩ := smallPresentation_factor_bound κ P (by rfl)
  have hW' : ∀ t (ht : flagFirstIndex (P.exponent t) < m),
      2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (P.exponent t), ht⟩ then 0
        else P.exponent t l / P.exponent t ⟨flagFirstIndex (P.exponent t), ht⟩| ≤ W.minimumSideWeight := by
    intro t ht
    let s : FastSlotIndex g := (fastSlotEquiv g).symm t
    let u : FastSlotIndex g := if smallCorrectionSlot s.1 = true then s else ⟨.inverse, trivial⟩
    by_cases hs : smallCorrectionSlot s.1 = true
    · have hθ : smallSlotExponent g ν s.1 = fastSlotExponent g (fastOmega S : ℝ) 1 s.1 := by
        cases hslot : s.1 with
        | thetaNode c l => simp [smallSlotExponent, fastSlotExponent, hslot]
        | thetaOrdinary c => simp [smallSlotExponent, fastSlotExponent, hslot]
        | charge => simp [smallCorrectionSlot, hslot] at hs
        | shift => simp [smallCorrectionSlot, hslot] at hs
        | shiftNode l => simp [smallCorrectionSlot, hslot] at hs
        | shiftOrdinary => simp [smallCorrectionSlot, hslot] at hs
        | inverse => simp [smallCorrectionSlot, hslot] at hs
        | leadInverse c => simp [smallCorrectionSlot, hslot] at hs
      have he : P.exponent t = fastSlotExponent g (fastOmega S : ℝ) 1 u.1 := by
        simp [P, smallCorrectionPres, B, smallBasePres, s, u, hs, hθ]
      have ht' : flagFirstIndex (fastSlotExponent g (fastOmega S : ℝ) 1 u.1) < m := by
        simpa [he] using ht
      have hb := smallFastSlotWeight_bound u ht'
      have hb' : 4 * ∑ l, |if l = ⟨flagFirstIndex (P.exponent t), ht⟩ then 0
          else P.exponent t l / P.exponent t ⟨flagFirstIndex (P.exponent t), ht⟩| ≤ fastExtraWeight g := by
        simpa [he] using hb
      calc
        2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (P.exponent t), ht⟩ then 0
            else P.exponent t l / P.exponent t ⟨flagFirstIndex (P.exponent t), ht⟩|
            ≤ 2 + fastExtraWeight g := by linarith
        _ ≤ W.minimumSideWeight := hW
    · have he : P.exponent t = fastSlotExponent g (fastOmega S : ℝ) 1 u.1 := by
        simp [P, smallCorrectionPres, B, smallBasePres, s, u, hs]
      have ht' : flagFirstIndex (fastSlotExponent g (fastOmega S : ℝ) 1 u.1) < m := by
        simpa [he] using ht
      have hb := smallFastSlotWeight_bound u ht'
      have hb' : 4 * ∑ l, |if l = ⟨flagFirstIndex (P.exponent t), ht⟩ then 0
          else P.exponent t l / P.exponent t ⟨flagFirstIndex (P.exponent t), ht⟩| ≤ fastExtraWeight g := by
        simpa [he] using hb
      calc
        2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (P.exponent t), ht⟩ then 0
            else P.exponent t l / P.exponent t ⟨flagFirstIndex (P.exponent t), ht⟩|
            ≤ 2 + fastExtraWeight g := by linarith
        _ ≤ W.minimumSideWeight := hW
  obtain ⟨H, hH, hsmall⟩ := smallPresentation_argument_small κ P K₁ hK₁ W hW' M pw εm
  refine ⟨H, hH, ?_⟩
  intro T hT sign z hz hready hroom
  rcases hroom with hCR | ⟨p, hp⟩
  · let y := B.pointAt j.val (T.input z)
    have harg : ∀ t, smallCorrectionSlot ((fastSlotEquiv g).symm t).1 = true →
        ¬ P.Early j.val t → ‖P.argument t (T.input z)‖ ≤ κ.slot := by
      intro t hactive hlate
      exact hsmall T hT hCR sign j z hz hready t hlate
    have hslot : ∀ t, smallCorrectionSlot ((fastSlotEquiv g).symm t).1 = true →
        ‖y.1 t‖ ≤ κ.slot := by
      intro t hactive
      by_cases hearly : B.Early j.val t
      · have hzero : y.1 t = 0 := by simp [y, FlagPresentation.pointAt, hearly]
        rw [hzero, norm_zero]
        exact κ.slot_pos.le
      · have hExp : P.exponent t = B.exponent t := by
          simp [P, smallCorrectionPres, hactive, B, smallBasePres]
        have hFac : P.factor t = B.factor t := by
          simp [P, smallCorrectionPres, hactive, B, smallBasePres]
        have hArg : P.argument t (T.input z) = B.argument t (T.input z) := by
          simp [FlagPresentation.argument, hExp, hFac]
        have hlate : ¬ P.Early j.val t := by
          simpa [FlagPresentation.Early, hExp] using hearly
        have hcoord : y.1 t = B.argument t (T.input z) := by
          simp [y, FlagPresentation.pointAt, hearly]
        calc
          ‖y.1 t‖ = ‖B.argument t (T.input z)‖ := by rw [hcoord]
          _ = ‖P.argument t (T.input z)‖ := by rw [hArg]
          _ ≤ κ.slot := harg t hactive hlate
    have hcoeffSum : (∑ t : Fin (Fintype.card (FastSlotIndex g)), ‖Q.denominator t y.2‖) =
        ∑ s : FastSlotIndex g, ‖fastThetaCoeff g 1 s.1‖ := by
      change (∑ t : Fin (Fintype.card (FastSlotIndex g)), ‖Q.denominator t y.2‖) = _
      rw [← Equiv.sum_comp (fastSlotEquiv g)
        (fun t : Fin (Fintype.card (FastSlotIndex g)) => ‖Q.denominator t y.2‖)]
      apply Finset.sum_congr rfl
      intro s hs
      simp [Q, fastPoleRatio, otherMixedClock]
    have hcor : ‖∑ t, Q.denominator t y.2 * y.1 t‖ ≤ 1 / 8 := by
      calc
        ‖∑ t, Q.denominator t y.2 * y.1 t‖ ≤ ∑ t, ‖Q.denominator t y.2 * y.1 t‖ := norm_sum_le _ _
        _ ≤ ∑ t, κ.slot * ‖Q.denominator t y.2‖ := by
          apply Finset.sum_le_sum
          intro t ht
          by_cases hactive : smallCorrectionSlot ((fastSlotEquiv g).symm t).1 = true
          · calc
              ‖Q.denominator t y.2 * y.1 t‖ =
                  ‖Q.denominator t y.2‖ * ‖y.1 t‖ := norm_mul _ _
              _ ≤ ‖Q.denominator t y.2‖ * κ.slot :=
                mul_le_mul_of_nonneg_left (hslot t hactive) (norm_nonneg _)
              _ = κ.slot * ‖Q.denominator t y.2‖ := mul_comm _ _
          · have hzcoef : Q.denominator t y.2 = 0 := by
              change fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 = 0
              cases hslot : ((fastSlotEquiv g).symm t).1 with
              | thetaNode c l => simp [smallCorrectionSlot, hslot] at hactive
              | thetaOrdinary c => simp [smallCorrectionSlot, hslot] at hactive
              | charge => simp [fastThetaCoeff, hslot]
              | shift => simp [fastThetaCoeff, hslot]
              | shiftNode l => simp [fastThetaCoeff, hslot]
              | shiftOrdinary => simp [fastThetaCoeff, hslot]
              | inverse => simp [fastThetaCoeff, hslot]
              | leadInverse c => simp [fastThetaCoeff, hslot]
            simp [hzcoef]
        _ = κ.slot * ∑ t, ‖Q.denominator t y.2‖ := by rw [Finset.mul_sum]
        _ = κ.slot * ∑ s : FastSlotIndex g, ‖fastThetaCoeff g 1 s.1‖ := by
            rw [hcoeffSum]
        _ ≤ κ.slot * ∑ s : FastSlotIndex g,
              (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by
            apply mul_le_mul_of_nonneg_left
            · apply Finset.sum_le_sum
              intro s hs
              exact le_add_of_nonneg_left (norm_nonneg _)
            · exact κ.slot_pos.le
        _ ≤ 1 / 8 := by
            have hsum : 0 ≤ ∑ s : FastSlotIndex g,
                (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖) := by positivity
            nlinarith [κ.slot_small]
    have hden : 1 + ∑ t, Q.denominator t y.2 * y.1 t ≠ 0 := by
      have hnorm : ‖∑ t, Q.denominator t y.2 * y.1 t‖ < 1 := by linarith
      intro hzero
      have hsum : (∑ t, Q.denominator t y.2 * y.1 t) = -1 := by linear_combination hzero
      rw [hsum, norm_neg, norm_one] at hnorm
      norm_num at hnorm
    have hlate : ¬ B.Early j.val Q.inverseSlot := by
      have hInv := smallInverseLate g ν hν
      have hji : j.val ≤ g.ratioNode.val := Fin.le_iff_val_le_val.mp hjk
      have hlate' : j.val < flagFirstIndex (B.exponent Q.inverseSlot) := by
        simpa [B, Q] using Nat.lt_of_le_of_lt hji hInv
      exact not_lt_of_ge hlate'.le
    have hyinv : y.1 Q.inverseSlot = B.argument Q.inverseSlot (T.input z) := by
      simp [y, FlagPresentation.pointAt, hlate]
    have hfactor0 : B.factor Q.inverseSlot (complexOrdinaryPart (T.input z)) ≠ 0 := by
      change smallSlotFactor g (fastChartData A) ν
        ((fastSlotEquiv g).symm Q.inverseSlot).1 (complexOrdinaryPart (T.input z)) ≠ 0
      rw [smallInverseSlotIndex g]
      simp [smallSlotFactor, fastSlotFactor]
    have hinvarg : B.argument Q.inverseSlot (T.input z) ≠ 0 := by
      change flagShiftFrom (fastExtension D) 0 (B.exponent Q.inverseSlot) (T.input z) *
        B.factor Q.inverseSlot (complexOrdinaryPart (T.input z)) ≠ 0
      exact mul_ne_zero (Complex.exp_ne_zero _) hfactor0
    exact ⟨by rw [hyinv]; exact hinvarg, hden⟩
  · rcases hp with ⟨-, ⟨hroom, -⟩⟩
    obtain ⟨-, -, -, -, hden, hst, -⟩ := hroom
    exact ⟨(hst rfl).1, hden⟩

end Hilbert16.MixedLayers
