import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.LayerTransitionDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.AnalyticStepBound
import Hilbert16.OneRateLayers.Pending.AnalyticStepDecay
import Hilbert16.OneRateLayers.Pending.AnalyticStepHolo
import Hilbert16.OneRateLayers.Pending.AnalyticStepReal
import Hilbert16.OneRateLayers.Pending.BackgroundBound
import Hilbert16.OneRateLayers.Pending.BoxNear
import Hilbert16.OneRateLayers.Pending.ConjAnalytic
import Hilbert16.OneRateLayers.Pending.CpowHalfNormSq
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractSum
import Hilbert16.OneRateLayers.Pending.FlagScalePerturb
import Hilbert16.OneRateLayers.Pending.FlagScalesAnalytic
import Hilbert16.OneRateLayers.Pending.GevreyWeightedSum
import Hilbert16.OneRateLayers.Pending.InverseClockArgument
import Hilbert16.OneRateLayers.Pending.LatePointMotion
import Hilbert16.OneRateLayers.Pending.LayerJetGevreyWide
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Pending.LayerRawValue
import Hilbert16.OneRateLayers.Pending.LeadScaleMotionRel
import Hilbert16.OneRateLayers.Pending.MatchesFinite
import Hilbert16.OneRateLayers.Pending.PolarizedJetBound
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus
import Hilbert16.OneRateLayers.Pending.ProportionPos
import Hilbert16.OneRateLayers.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Pending.RestrictFactorBound
import Hilbert16.OneRateLayers.Pending.ShiftBound
import Hilbert16.OneRateLayers.Pending.SqrtNear
import Hilbert16.OneRateLayers.Pending.ThetaMotionPoly
import Hilbert16.OneRateLayers.Pending.TsumAnalytic
import Hilbert16.OneRateLayers.Pending.WeightedBidisk
import Hilbert16.OneRateLayers.Pending.WeightedDefectIndependent.RoomInputs
import Hilbert16.OneRateLayers.Pending.WeightedTaylorBound
import Hilbert16.Retest.FormalArray
/-!
# Independent anti-Cauchy–Riemann defects of the weighted prefix functions
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

private lemma layerRawFun_prefix_eq (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) (sign : Bool) (j : Fin m)
    (α : Space j.val) (hprefix : layerLabelPrefix X C A word sign j α) :
    layerRawFun X C A word sign ⟨j.castSucc, α⟩ =
      layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α := by
  dsimp [layerRawFun]
  obtain ⟨hj0, habs, hlead⟩ := hprefix
  have h0 : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1 = 0 := by
    intro h
    have : j.castSucc.val = 0 := congrArg Fin.val h
    exact hj0 this
  have hlast : ¬ (⟨j.castSucc, α⟩ : PacketLabel m).1 = Fin.last m := by
    intro h
    have : j.castSucc.val = m := congrArg Fin.val h
    have hjlt : j.castSucc.val < m := j.isLt
    omega
  have hle : ¬ j.val ≤ (layerLeadNode A).val := by omega
  rw [if_neg h0, if_neg habs, dif_neg hlast, if_neg hle]

private lemma chartReevaluation_raw_liftedDefect
    (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hlab : (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (word' : List (ComplexDerivativeSlot (n + k))) (direction : DefectDirection (n + k))
    (z : ℂ) (hz_dom : z ∈ (seed i).domain sign ⟨j.castSucc, α⟩) :
    liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) word' direction z =
      liftedDefect ((seed i).raw sign ⟨j.castSucc, α⟩) word' direction z := by
  cases direction with
  | independent l =>
    dsimp [liftedDefect]
    rw [(hE i).raw_jet sign ⟨j.castSucc, α⟩ ((l, true) :: word') z hz_dom,
        (hE i).raw_jet sign ⟨j.castSucc, α⟩ ((l, false) :: word') z hz_dom]
  | path =>
    dsimp [liftedDefect]
    have hopen := (seed i).domain_open sign ⟨j.castSucc, α⟩
    have heq : ((E' i).raw sign ⟨j.castSucc, α⟩).jet word' =ᶠ[nhds z]
        ((seed i).raw sign ⟨j.castSucc, α⟩).jet word' := by
      filter_upwards [hopen.mem_nhds hz_dom] with w hw
      exact (hE i).raw_jet sign ⟨j.castSucc, α⟩ word' w hw
    rw [heq.fderiv_eq]

private lemma liftedDefect_independent_eq
    (X : LayerChargeDescription Φ) (C : LayerCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    {R' : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val)
    (hlab : (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩)
    (hprefix : layerLabelPrefix X C A word sign j α)
    (word' : List (ComplexDerivativeSlot (n + k))) (l : Fin (n + k))
    (z : ℂ) (hz_dom : z ∈ (seed i).domain sign ⟨j.castSucc, α⟩) :
    liftedDefect ((seed i).raw sign ⟨j.castSucc, α⟩) word' (.independent l) z =
      inputDefect l (complexIndependentJet word'
        (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α)) ((T.test i).input z) := by
  obtain ⟨W, r, hW, hzW, -, hloc⟩ :=
    ((seed i).raw sign ⟨j.castSucc, α⟩).locally_represented z hz_dom
  have hzU : z ∈ W ∩ (seed i).domain sign ⟨j.castSucc, α⟩ := ⟨hzW, hz_dom⟩
  have hjet1 := (hloc z hzU).2 ((l, true) :: word')
  have hjet2 := (hloc z hzU).2 ((l, false) :: word')
  have hval := layerCore_raw_value X C hC A word sign ⟨j.castSucc, α⟩ r
  have hpre := layerRawFun_prefix_eq X C A word sign j α hprefix
  have hval_eq : ((layerCore X C hC A word).raw sign ⟨j.castSucc, α⟩).value r =
      layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α := by
    ext x
    rw [hval, hpre]
  dsimp [liftedDefect, inputDefect]
  rw [hjet1, hjet2, hval_eq]
  rfl

/-! ### The step profile's derivative

The derivative of the holomorphic step is `2 cosh v · exp (-2 sinh v) · ψ(v)^2`;
on the strip `|Im v| ≤ π/4` it is at most `8 |cosh v| exp (-2 Re sinh v)`, doubly
exponentially small for `Re v → +∞`. -/

/-- Decomposition of `sinh` into its real and imaginary parts. -/
private lemma complex_sinh_eq (v : ℂ) :
    Complex.sinh v = ((Real.sinh v.re * Real.cos v.im : ℝ) : ℂ) +
      ((Real.cosh v.re * Real.sin v.im : ℝ) : ℂ) * Complex.I := by
  conv_lhs => rw [← Complex.re_add_im v]
  rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_sinh,
    ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

private lemma complex_sinh_re (v : ℂ) :
    (Complex.sinh v).re = Real.sinh v.re * Real.cos v.im := by
  have h := complex_sinh_eq v
  rw [h, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma complex_sinh_im (v : ℂ) :
    (Complex.sinh v).im = Real.cosh v.re * Real.sin v.im := by
  have h := complex_sinh_eq v
  rw [h, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- On the strip `|Im v| ≤ π/4` the denominator `1 + exp (-2 sinh v)` does not vanish:
`-2 sinh v` stays at imaginary distance at least `π/2` from the odd multiples of `π i`. -/
private lemma analyticStepC_den_ne_zero {v : ℂ} (hv : |v.im| ≤ Real.pi / 4) :
    1 + Complex.exp (-2 * Complex.sinh v) ≠ 0 := by
  intro hzero
  have hu : Complex.exp (-2 * Complex.sinh v) = -1 := by linear_combination hzero
  have hsq : Complex.exp (-4 * Complex.sinh v) = 1 := by
    have hsplit : -4 * Complex.sinh v = (-2 * Complex.sinh v) + (-2 * Complex.sinh v) := by ring
    rw [hsplit, Complex.exp_add, hu]
    ring
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hsq
  have hu2 : -2 * Complex.sinh v = (n : ℂ) * (Real.pi * Complex.I) := by
    linear_combination hn / 2
  have hb : |v.im| < Real.pi / 2 := hv.trans_lt (by linarith [Real.pi_pos])
  have hcos : Real.cos v.im ≠ 0 := by
    apply ne_of_gt
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hb).1], (abs_lt.mp hb).2⟩
  have hre : (-2 * Complex.sinh v).re = 0 := by
    rw [hu2]; norm_num [Complex.mul_re]
  have hre2 : (Complex.sinh v).re = 0 := by
    have hmul : (-2 * Complex.sinh v).re = -2 * (Complex.sinh v).re := by
      rw [Complex.mul_re]; norm_num
    rw [hmul] at hre
    linarith
  rw [complex_sinh_re] at hre2
  have hsinh : Real.sinh v.re = 0 :=
    (mul_eq_zero.mp hre2).resolve_right hcos
  have hrev : v.re = 0 := by simpa using hsinh
  have him : (-2 * Complex.sinh v).im = (n : ℝ) * Real.pi := by
    rw [hu2]; norm_num [Complex.mul_im]
  have him2 : (Complex.sinh v).im = -((n : ℝ) * Real.pi) / 2 := by
    have hmul : (-2 * Complex.sinh v).im = -2 * (Complex.sinh v).im := by
      rw [Complex.mul_im]; norm_num
    rw [hmul] at him
    linarith
  rw [complex_sinh_im, hrev] at him2
  simp only [Real.cosh_zero, one_mul] at him2
  have him3 : -(2 * Real.sin v.im) = (n : ℝ) * Real.pi := by linarith
  have hbound : |(n : ℝ) * Real.pi| ≤ Real.pi / 2 := by
    have h1 : |Real.sin v.im| ≤ Real.pi / 4 := (Real.abs_sin_le_abs (x := v.im)).trans hv
    have h2 : |(-(2 * Real.sin v.im) : ℝ)| ≤ Real.pi / 2 := by
      rw [abs_neg, abs_mul, abs_two]
      linarith [Real.pi_pos]
    rw [← him3]
    exact h2
  have hn0 : n = 0 := by
    rw [abs_mul, abs_of_pos Real.pi_pos] at hbound
    have hbound' : |(n : ℝ)| * Real.pi ≤ (1 / 2 : ℝ) * Real.pi := by
      calc |(n : ℝ)| * Real.pi ≤ Real.pi / 2 := hbound
        _ = (1 / 2 : ℝ) * Real.pi := by ring
    have hscaled : |(n : ℝ)| ≤ 1 / 2 :=
      le_of_mul_le_mul_right hbound' Real.pi_pos
    have h1 : |(n : ℝ)| < 1 := by linarith only [hscaled]
    have h3 : |n| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.mp h3
  rw [hn0] at hu2
  simp only [Int.cast_zero, zero_mul] at hu2
  have he1 : Complex.exp (-2 * Complex.sinh v) = 1 := by rw [hu2]; simp
  rw [he1] at hu
  norm_num at hu

/-- The derivative of the holomorphic step, away from its poles. -/
private lemma deriv_analyticStepC_of_ne {v : ℂ}
    (h : 1 + Complex.exp (-2 * Complex.sinh v) ≠ 0) :
    deriv analyticStepC v =
      2 * Complex.cosh v * Complex.exp (-2 * Complex.sinh v) *
        (1 + Complex.exp (-2 * Complex.sinh v))⁻¹ ^ 2 := by
  have hsinh : HasDerivAt (fun w : ℂ => Complex.sinh w) (Complex.cosh v) v :=
    Complex.hasDerivAt_sinh v
  have harg : HasDerivAt (fun w : ℂ => -2 * Complex.sinh w) (-2 * Complex.cosh v) v := by
    simpa using hsinh.const_mul (-2)
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp (-2 * Complex.sinh w))
      (Complex.exp (-2 * Complex.sinh v) * (-2 * Complex.cosh v)) v := harg.cexp
  have hden : HasDerivAt (fun w : ℂ => 1 + Complex.exp (-2 * Complex.sinh w))
      (Complex.exp (-2 * Complex.sinh v) * (-2 * Complex.cosh v)) v := by
    have h1 := hexp.const_add (1 : ℂ)
    simpa using h1
  have hinv : HasDerivAt (fun w : ℂ => (1 + Complex.exp (-2 * Complex.sinh w))⁻¹)
      (-(Complex.exp (-2 * Complex.sinh v) * (-2 * Complex.cosh v)) /
        (1 + Complex.exp (-2 * Complex.sinh v)) ^ 2) v := by
    exact hden.inv h
  have hfun : analyticStepC = fun w : ℂ => (1 + Complex.exp (-2 * Complex.sinh w))⁻¹ := by
    funext w
    simp only [analyticStepC, one_div]
  rw [hfun, hinv.deriv, div_eq_mul_inv, inv_pow]
  ring

/-- On `|Im v| ≤ π/4` the derivative of the holomorphic step is at most
`8 |cosh v| exp (-2 Re sinh v)`. -/
private lemma norm_deriv_analyticStepC_le {v : ℂ} (hv : |v.im| ≤ Real.pi / 4) :
    ‖deriv analyticStepC v‖ ≤ 8 * ‖Complex.cosh v‖ * Real.exp (-2 * (Complex.sinh v).re) := by
  rw [deriv_analyticStepC_of_ne (analyticStepC_den_ne_zero hv)]
  have hψ : ‖analyticStepC v‖ ≤ 2 := norm_analyticStepC_le hv
  have hval : analyticStepC v = (1 + Complex.exp (-2 * Complex.sinh v))⁻¹ := by
    simp only [analyticStepC, one_div]
  have hden : ‖(1 + Complex.exp (-2 * Complex.sinh v))⁻¹‖ ≤ 2 := by
    rw [← hval]; exact hψ
  have hexp : ‖Complex.exp (-2 * Complex.sinh v)‖ = Real.exp (-2 * (Complex.sinh v).re) := by
    rw [Complex.norm_exp]
    congr 1
    simp
  calc ‖2 * Complex.cosh v * Complex.exp (-2 * Complex.sinh v) *
        (1 + Complex.exp (-2 * Complex.sinh v))⁻¹ ^ 2‖
      = 2 * ‖Complex.cosh v‖ * ‖Complex.exp (-2 * Complex.sinh v)‖ *
          ‖(1 + Complex.exp (-2 * Complex.sinh v))⁻¹‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, norm_pow]
        norm_num
    _ ≤ 2 * ‖Complex.cosh v‖ * Real.exp (-2 * (Complex.sinh v).re) * 2 ^ 2 := by
        rw [hexp]
        gcongr
    _ = 8 * ‖Complex.cosh v‖ * Real.exp (-2 * (Complex.sinh v).re) := by ring

/-- Real part of `cos` on the strip `|b| ≤ π/4` is at least one half. -/
private lemma half_le_cos_of_abs_le_pi_div_four {b : ℝ} (hb : |b| ≤ Real.pi / 4) :
    1 / 2 ≤ Real.cos b := by
  have hb2 : b ^ 2 ≤ 1 := by
    have h1 : |b| ≤ 1 := hb.trans (by linarith [Real.pi_le_four])
    have h2 : |b| ^ 2 ≤ 1 := by nlinarith only [h1, abs_nonneg b]
    simpa [sq_abs] using h2
  have := Real.one_sub_sq_div_two_le_cos (x := b)
  linarith

/-- The modulus of `cosh` is at most the hyperbolic cosine of its real part. -/
private lemma norm_cosh_le_cosh_re (w : ℂ) : ‖Complex.cosh w‖ ≤ Real.cosh w.re := by
  rw [Complex.cosh, Real.cosh_eq]
  have h1 : ‖Complex.exp w‖ = Real.exp w.re := Complex.norm_exp w
  have h2 : ‖Complex.exp (-w)‖ = Real.exp (-w.re) := by
    rw [Complex.norm_exp]
    simp
  calc ‖(Complex.exp w + Complex.exp (-w)) / 2‖
      = ‖Complex.exp w + Complex.exp (-w)‖ / 2 := by
        rw [norm_div]; norm_num
    _ ≤ (‖Complex.exp w‖ + ‖Complex.exp (-w)‖) / 2 := by
        gcongr
        exact norm_add_le _ _
    _ = (Real.exp w.re + Real.exp (-w.re)) / 2 := by rw [h1, h2]

/-- Two-sided tail of the derivative of the holomorphic step profile on the strip `|Im w| ≤ π/4`:
doubly exponentially small wherever `|sinh (Re w)| ≥ log 2`. -/
private lemma norm_deriv_analyticStepC_tail {w : ℂ} (hw : |w.im| ≤ Real.pi / 4)
    (ha : Real.log 2 ≤ |Real.sinh w.re|) :
    ‖deriv analyticStepC w‖ ≤ 8 * Real.cosh w.re * Real.exp (-|Real.sinh w.re|) := by
  have hcos := half_le_cos_of_abs_le_pi_div_four hw
  rcases le_or_gt 0 w.re with hpos | hneg
  · -- Positive real part: the bound of `norm_deriv_analyticStepC_le`.
    have hsin : 0 ≤ Real.sinh w.re := Real.sinh_nonneg_iff.mpr hpos
    have h := norm_deriv_analyticStepC_le hw
    have hre : (Complex.sinh w).re = Real.sinh w.re * Real.cos w.im := complex_sinh_re w
    have hexp : -2 * (Complex.sinh w).re ≤ -Real.sinh w.re := by
      rw [hre]
      nlinarith only [hsin, hcos, mul_nonneg hsin (sub_nonneg.mpr hcos)]
    have h1 : ‖Complex.cosh w‖ ≤ Real.cosh w.re := norm_cosh_le_cosh_re w
    have h2 : Real.exp (-2 * (Complex.sinh w).re) ≤ Real.exp (-Real.sinh w.re) :=
      Real.exp_le_exp.mpr hexp
    rw [abs_of_nonneg hsin]
    calc ‖deriv analyticStepC w‖
        ≤ 8 * ‖Complex.cosh w‖ * Real.exp (-2 * (Complex.sinh w).re) := h
      _ ≤ 8 * Real.cosh w.re * Real.exp (-Real.sinh w.re) := by gcongr
  · -- Negative real part: the derivative is `2 cosh w · Z / (1 + Z)^2` with `Z = exp (2 sinh w)`,
    -- and `|Z| ≤ exp (sinh (Re w)) ≤ 1/2`.
    have hneg' : Real.sinh w.re < 0 := Real.sinh_neg_iff.mpr hneg
    have habs : |Real.sinh w.re| = -Real.sinh w.re := abs_of_neg hneg'
    have hsn : Real.sinh w.re ≤ -Real.log 2 := by linarith
    set Z : ℂ := Complex.exp (2 * Complex.sinh w) with hZdef
    have hZnorm : ‖Z‖ = Real.exp (2 * (Complex.sinh w).re) := by
      rw [hZdef, Complex.norm_exp, Complex.mul_re]
      norm_num
    have hre2 : 2 * (Complex.sinh w).re = 2 * (Real.sinh w.re * Real.cos w.im) := by
      rw [complex_sinh_re]
    have hcosb : Real.cos w.im ≤ 1 := Real.cos_le_one _
    have hZle : ‖Z‖ ≤ Real.exp (Real.sinh w.re) := by
      rw [hZnorm]
      apply Real.exp_le_exp.mpr
      rw [hre2]
      have hmul : Real.sinh w.re * Real.cos w.im ≤ Real.sinh w.re * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonpos_left hcos (by linarith only [hneg'])
      calc 2 * (Real.sinh w.re * Real.cos w.im)
          ≤ 2 * (Real.sinh w.re * (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (by norm_num)
        _ = Real.sinh w.re := by ring
    have hZhalf : ‖Z‖ ≤ 1 / 2 := by
      have h1 : Real.exp (Real.sinh w.re) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr hsn
      rw [Real.exp_neg, Real.exp_log (by norm_num)] at h1
      linarith [hZle]
    have hY : Complex.exp (-2 * Complex.sinh w) = Z⁻¹ := by
      rw [hZdef, show (-2 * Complex.sinh w) = -(2 * Complex.sinh w) by ring, Complex.exp_neg]
    have hden : 1 + Complex.exp (-2 * Complex.sinh w) ≠ 0 := analyticStepC_den_ne_zero hw
    have hZne : Z ≠ 0 := Complex.exp_ne_zero _
    have hZ1 : (1 + Z) ≠ 0 := by
      intro h
      have hZm : Z = -1 := by linear_combination h
      rw [hZm, norm_neg, norm_one] at hZhalf
      norm_num at hZhalf
    have hinv : (1 + Z⁻¹)⁻¹ = Z / (1 + Z) := by
      have h : (1 + Z⁻¹) = (1 + Z) / Z := by
        rw [add_div, div_self hZne]
        ring
      rw [h, inv_div]
    have hder : deriv analyticStepC w = 2 * Complex.cosh w * Z / (1 + Z) ^ 2 := by
      rw [deriv_analyticStepC_of_ne hden, hY, hinv]
      field_simp
      try ring
    have hnorm1 : 1 / 2 ≤ ‖1 + Z‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-Z)
      rw [sub_neg_eq_add, norm_neg, norm_one] at h
      linarith [hZhalf]
    rw [hder, habs, neg_neg]
    calc ‖2 * Complex.cosh w * Z / (1 + Z) ^ 2‖
        = 2 * ‖Complex.cosh w‖ * ‖Z‖ / ‖1 + Z‖ ^ 2 := by
          rw [norm_div, norm_mul, norm_mul, norm_pow]
          norm_num
      _ ≤ 2 * Real.cosh w.re * ‖Z‖ / (1 / 2) ^ 2 := by
          have h1 : ‖Complex.cosh w‖ ≤ Real.cosh w.re := norm_cosh_le_cosh_re w
          gcongr
      _ = 8 * Real.cosh w.re * ‖Z‖ := by ring
      _ ≤ 8 * Real.cosh w.re * Real.exp (Real.sinh w.re) := by gcongr

/-- The holomorphic step profile is differentiable wherever its denominator does not vanish. -/
private lemma differentiableAt_analyticStepC {v : ℂ} (h : 1 + Complex.exp (-2 * Complex.sinh v) ≠ 0) :
    DifferentiableAt ℂ analyticStepC v := by
  have hfun : analyticStepC = fun w : ℂ => (1 + Complex.exp (-2 * Complex.sinh w))⁻¹ := by
    funext w
    simp only [analyticStepC, one_div]
  rw [hfun]
  have hd : DifferentiableAt ℂ (fun w : ℂ => 1 + Complex.exp (-2 * Complex.sinh w)) v := by
    fun_prop
  exact hd.inv h

/-- On the strip `|Im w| ≤ π/4` the derivative of the holomorphic step profile is at most
`250 cosh (Re w) exp (-|sinh (Re w)|)`, uniformly in the imaginary part. -/
private lemma norm_deriv_analyticStepC_le_cosh_exp {w : ℂ} (hw : |w.im| ≤ Real.pi / 4) :
    ‖deriv analyticStepC w‖ ≤ 250 * Real.cosh w.re * Real.exp (-|Real.sinh w.re|) := by
  have hcosh0 : 0 ≤ Real.cosh w.re := (Real.cosh_pos _).le
  have hexp0 : 0 ≤ Real.exp (-|Real.sinh w.re|) := (Real.exp_pos _).le
  have hprod0 : 0 ≤ Real.cosh w.re * Real.exp (-|Real.sinh w.re|) := mul_nonneg hcosh0 hexp0
  by_cases h1 : 1 ≤ |Real.sinh w.re|
  · -- Large `|sinh (Re w)|`: the two-sided tail bound.
    have hlog : Real.log 2 ≤ |Real.sinh w.re| :=
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by linarith)
    have h := norm_deriv_analyticStepC_tail hw hlog
    have hc : 8 * Real.cosh w.re * Real.exp (-|Real.sinh w.re|) ≤
        250 * Real.cosh w.re * Real.exp (-|Real.sinh w.re|) := by nlinarith
    exact h.trans hc
  · -- Small `|sinh (Re w)|`: the general bound `8 |cosh| exp (-2 Re sinh)` with `exp (2 |sinh|) ≤ 9`.
    have h1' : |Real.sinh w.re| < 1 := not_le.mp h1
    have hb := norm_deriv_analyticStepC_le hw
    have hc : ‖Complex.cosh w‖ ≤ Real.cosh w.re := norm_cosh_le_cosh_re w
    have hre : (Complex.sinh w).re = Real.sinh w.re * Real.cos w.im := complex_sinh_re w
    have hcos : |Real.cos w.im| ≤ 1 := Real.abs_cos_le_one _
    have hx : -2 * (Complex.sinh w).re ≤ 2 * |Real.sinh w.re| := by
      rw [hre]
      have h3 : -(Real.sinh w.re * Real.cos w.im) ≤ |Real.sinh w.re * Real.cos w.im| :=
        neg_le_abs _
      rw [abs_mul] at h3
      have h4 : |Real.sinh w.re| * |Real.cos w.im| ≤ |Real.sinh w.re| :=
        mul_le_of_le_one_right (abs_nonneg _) hcos
      linarith only [h3, h4]
    have he1 : Real.exp 1 ≤ 3 := by
      have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := 1) (by norm_num))).2
      norm_num at h
      linarith
    have he1' : 0 < Real.exp 1 := Real.exp_pos 1
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hexp9 : Real.exp (-2 * (Complex.sinh w).re) ≤ 9 := by
      calc Real.exp (-2 * (Complex.sinh w).re) ≤ Real.exp (2 * |Real.sinh w.re|) :=
            Real.exp_le_exp.mpr hx
        _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith [abs_nonneg (Real.sinh w.re)])
        _ ≤ 9 := by
          rw [he2]
          calc Real.exp 1 * Real.exp 1 ≤ 3 * 3 :=
                mul_le_mul he1 he1 (Real.exp_pos _).le (by norm_num)
            _ = 9 := by norm_num
    have hexpneg : (1 : ℝ) / 3 ≤ Real.exp (-|Real.sinh w.re|) := by
      have h5 : Real.exp (-1) ≤ Real.exp (-|Real.sinh w.re|) :=
        Real.exp_le_exp.mpr (by linarith)
      have h6 : Real.exp (-1) = 1 / Real.exp 1 := by
        rw [Real.exp_neg]; ring
      rw [h6] at h5
      have h7 : (1 : ℝ) / 3 ≤ 1 / Real.exp 1 := by
        rw [div_le_div_iff₀ (by norm_num) he1']
        linarith only [he1]
      linarith
    have hnorm : ‖deriv analyticStepC w‖ ≤ 72 * Real.cosh w.re := by
      have hpos : 0 ≤ Real.exp (-2 * (Complex.sinh w).re) := (Real.exp_pos _).le
      have h9 : ‖Complex.cosh w‖ * Real.exp (-2 * (Complex.sinh w).re) ≤
          Real.cosh w.re * 9 :=
        mul_le_mul hc hexp9 hpos hcosh0
      calc ‖deriv analyticStepC w‖
          ≤ 8 * ‖Complex.cosh w‖ * Real.exp (-2 * (Complex.sinh w).re) := hb
        _ = 8 * (‖Complex.cosh w‖ * Real.exp (-2 * (Complex.sinh w).re)) := by ring
        _ ≤ 8 * (Real.cosh w.re * 9) := mul_le_mul_of_nonneg_left h9 (by norm_num)
        _ = 72 * Real.cosh w.re := by ring
    have hfin : 72 * Real.cosh w.re ≤ 250 * Real.cosh w.re * Real.exp (-|Real.sinh w.re|) := by
      have hcoef : 72 ≤ (250 : ℝ) / 3 := by norm_num
      have h1 : 72 * Real.cosh w.re ≤ (250 / 3) * Real.cosh w.re :=
        mul_le_mul_of_nonneg_right hcoef hcosh0
      calc 72 * Real.cosh w.re ≤ (250 / 3) * Real.cosh w.re := h1
        _ = 250 * Real.cosh w.re * (1 / 3) := by ring
        _ ≤ 250 * Real.cosh w.re * Real.exp (-|Real.sinh w.re|) :=
          mul_le_mul_of_nonneg_left hexpneg (by positivity)
    exact hnorm.trans hfin

/-- Abstract core of the derivative estimate: the derivative at the centre of a series
`∑ ψ(v(p + s w) - k) E_k` along a line `s ↦ p + s w` is bounded by `∑ β_k C_k`, where `|E_k| ≤ β_k`
and `C_k` bounds the derivatives of the `k`-th summand on the disc of radius `R₁`. -/
private theorem abstract_series_line_deriv_bound {d : ℕ}
    (v : ComplexSpace d × ComplexSpace d → ℂ) (E : ℕ → ComplexSpace d → ℂ) (β C : ℕ → ℝ)
    (p w : ComplexSpace d × ComplexSpace d) {R₁ : ℝ} (hR₁ : 0 < R₁)
    (hβ : Summable β) (hβ0 : ∀ k : ℕ, 0 ≤ β k) (hCβ : Summable (fun k : ℕ => β k * C k))
    (hEb : ∀ k : ℕ, ‖E k p.1‖ ≤ β k)
    (hg : ∀ k : ℕ, ∀ t : ℂ, ‖t‖ < R₁ →
      DifferentiableAt ℂ (fun s : ℂ => analyticStepC (v (p + s • w) - (k : ℂ))) t)
    (hvim : ∀ t : ℂ, ‖t‖ < R₁ → |(v (p + t • w)).im| ≤ Real.pi / 4)
    (hC : ∀ k : ℕ, ∀ t : ℂ, ‖t‖ < R₁ →
      ‖deriv (fun s : ℂ => analyticStepC (v (p + s • w) - (k : ℂ))) t‖ ≤ C k)
    (hFd : DifferentiableOn ℂ
      (fun s : ℂ => ∑' k : ℕ, analyticStepC (v (p + s • w) - (k : ℂ)) * E k p.1)
      (Metric.ball (0 : ℂ) R₁)) :
    ‖deriv (fun s : ℂ => ∑' k : ℕ, analyticStepC (v (p + s • w) - (k : ℂ)) * E k p.1) 0‖ ≤
      ∑' k : ℕ, β k * C k := by
  -- Each summand is bounded by `2 β_k` on the disc.
  have hterm_bound : ∀ k : ℕ, ∀ t : ℂ, ‖t‖ < R₁ →
      ‖analyticStepC (v (p + t • w) - (k : ℂ)) * E k p.1‖ ≤ 2 * β k := by
    intro k t ht
    have him : |(v (p + t • w) - (k : ℂ)).im| ≤ Real.pi / 4 := by
      simpa using hvim t ht
    rw [norm_mul]
    exact mul_le_mul (norm_analyticStepC_le him) (hEb k) (norm_nonneg _) (by norm_num)
  set R := R₁ / 2 with hRdef
  have hRpos : 0 < R := by positivity
  have hRlt : R < R₁ := by linarith
  -- Lipschitz bound for each summand along the disc.
  have hstep : ∀ k : ℕ, ∀ z : ℂ, ‖z‖ ≤ R →
      ‖analyticStepC (v (p + z • w) - (k : ℂ)) - analyticStepC (v (p + (0 : ℂ) • w) - (k : ℂ))‖ ≤
        C k * ‖z‖ := by
    intro k z hz
    have hzin : z ∈ Metric.ball (0 : ℂ) R₁ := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have h0in : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R₁ := by
      rw [Metric.mem_ball, dist_zero_right, norm_zero]
      exact hR₁
    have key := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun s : ℂ => analyticStepC (v (p + s • w) - (k : ℂ)))
      (s := Metric.ball (0 : ℂ) R₁) (C := C k)
      (fun t ht => hg k t (by simpa [dist_zero_right] using ht))
      (fun t ht => hC k t (by simpa [dist_zero_right] using ht))
      (convex_ball _ _) h0in hzin
    simpa using key
  -- Difference of the series at `z` and at `0`.
  have hdiff_series : ∀ z : ℂ, ‖z‖ ≤ R →
      ‖(∑' k : ℕ, analyticStepC (v (p + z • w) - (k : ℂ)) * E k p.1) -
          (∑' k : ℕ, analyticStepC (v (p + (0 : ℂ) • w) - (k : ℂ)) * E k p.1)‖ ≤
        (∑' k : ℕ, β k * C k) * ‖z‖ := by
    intro z hz
    have hzin : z ∈ Metric.ball (0 : ℂ) R₁ := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have h0in : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R₁ := by
      rw [Metric.mem_ball, dist_zero_right, norm_zero]
      exact hR₁
    have hs_z : Summable (fun k : ℕ => analyticStepC (v (p + z • w) - (k : ℂ)) * E k p.1) :=
      Summable.of_norm_bounded (hβ.mul_left 2)
        (fun k => hterm_bound k z (by simpa [dist_zero_right] using hzin))
    have hs_0 : Summable (fun k : ℕ =>
        analyticStepC (v (p + (0 : ℂ) • w) - (k : ℂ)) * E k p.1) :=
      Summable.of_norm_bounded (hβ.mul_left 2)
        (fun k => hterm_bound k 0 (by simpa [dist_zero_right] using h0in))
    have hdiff_pt : ∀ k : ℕ,
        ‖analyticStepC (v (p + z • w) - (k : ℂ)) * E k p.1 -
            analyticStepC (v (p + (0 : ℂ) • w) - (k : ℂ)) * E k p.1‖ ≤
          β k * C k * ‖z‖ := by
      intro k
      rw [← sub_mul, norm_mul]
      have h1 := hstep k z hz
      have h2 := hEb k
      have hCnn : 0 ≤ C k := (norm_nonneg _).trans (hC k 0 (by simpa using hR₁))
      calc ‖analyticStepC (v (p + z • w) - (k : ℂ)) - analyticStepC (v (p + (0 : ℂ) • w) - (k : ℂ))‖ *
            ‖E k p.1‖ ≤ (C k * ‖z‖) * β k :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hCnn (norm_nonneg _))
        _ = β k * C k * ‖z‖ := by ring
    have hsum_norm : Summable (fun k : ℕ => β k * C k * ‖z‖) := hCβ.mul_right _
    rw [← Summable.tsum_sub hs_z hs_0]
    calc ‖∑' k : ℕ, (analyticStepC (v (p + z • w) - (k : ℂ)) * E k p.1 -
            analyticStepC (v (p + (0 : ℂ) • w) - (k : ℂ)) * E k p.1)‖
        ≤ ∑' k : ℕ, β k * C k * ‖z‖ :=
          (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun k => norm_nonneg _) hdiff_pt
            hsum_norm)).trans (Summable.tsum_le_tsum (fun k => hdiff_pt k)
              (Summable.of_nonneg_of_le (fun k => norm_nonneg _) hdiff_pt hsum_norm) hsum_norm)
      _ = (∑' k : ℕ, β k * C k) * ‖z‖ := by rw [tsum_mul_right]
  -- Cauchy estimate for the difference on the disc of radius `R`.
  have hcl : closure (Metric.ball (0 : ℂ) R) ⊆ Metric.ball (0 : ℂ) R₁ :=
    (Metric.closure_ball_subset_closedBall).trans (Metric.closedBall_subset_ball hRlt)
  have hdiffCont : DiffContOnCl ℂ (fun s : ℂ =>
      (∑' k : ℕ, analyticStepC (v (p + s • w) - (k : ℂ)) * E k p.1) -
        (∑' k : ℕ, analyticStepC (v (p + (0 : ℂ) • w) - (k : ℂ)) * E k p.1))
      (Metric.ball (0 : ℂ) R) := by
    have hball : Metric.ball (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) R₁ := Metric.ball_subset_ball hRlt.le
    exact ⟨(hFd.mono hball).sub_const _, (hFd.continuousOn.mono hcl).sub continuousOn_const⟩
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) R,
      ‖(∑' k : ℕ, analyticStepC (v (p + z • w) - (k : ℂ)) * E k p.1) -
          (∑' k : ℕ, analyticStepC (v (p + (0 : ℂ) • w) - (k : ℂ)) * E k p.1)‖ ≤
        (∑' k : ℕ, β k * C k) * R := by
    intro z hz
    have hz' : ‖z‖ = R := by simpa using hz
    have h := hdiff_series z hz'.le
    rw [hz'] at h
    exact h
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hRpos hdiffCont hbound
  rw [deriv_sub_const] at hc
  rwa [mul_div_assoc, div_self hRpos.ne', mul_one] at hc

/-! ### Independent defects of a diagonal restriction -/

section DiagonalDefect

variable {d : ℕ}

/-- The real-linear embedding `v ↦ (v, v̄)` of a diagonal restriction. -/
private def diagPairL : ComplexSpace d →L[ℝ] (ComplexSpace d × ComplexSpace d) :=
  (ContinuousLinearMap.id ℝ (ComplexSpace d)).prod ((starL' ℝ).toContinuousLinearMap)

private theorem diagPairL_apply (v : ComplexSpace d) : diagPairL v = (v, star v) := rfl

private theorem dist_diagPair (x y : ComplexSpace d) :
    dist (x, star x) (y, star y) = dist x y := by
  have h : dist (star x) (star y) = dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ← star_sub, norm_star]
  rw [Prod.dist_eq, h, max_self]

private theorem diag_mem_ball {x₀ x : ComplexSpace d} {R : ℝ} (hx : x ∈ Metric.ball x₀ R) :
    (x, star x) ∈ Metric.ball (x₀, star x₀) R := by
  rw [Metric.mem_ball, dist_diagPair]
  exact Metric.mem_ball.mp hx

/-- The defect of the diagonal restriction `x ↦ G (x, x̄)` of a holomorphic `G` is `-2 i` times the
derivative of `G` in the conjugate variable along the unit direction `e_j`. -/
private theorem inputDefect_diag_eq {G : ComplexSpace d × ComplexSpace d → ℂ} {f : ComplexSpace d → ℂ}
    {x₀ : ComplexSpace d} {R : ℝ} (hG : AnalyticOnNhd ℂ G (Metric.ball (x₀, star x₀) R))
    (hf : ∀ x ∈ Metric.ball x₀ R, f x = G (x, star x)) (j : Fin d) {x : ComplexSpace d}
    (hx : x ∈ Metric.ball x₀ R) :
    inputDefect j f x = -(2 * Complex.I) * fderiv ℂ G (x, star x) (0, Pi.single j 1) := by
  have hGd : DifferentiableAt ℂ G (x, star x) := (hG _ (diag_mem_ball hx)).differentiableAt
  set L := fderiv ℂ G (x, star x) with hL
  have hcomp : HasFDerivAt (fun y => G (diagPairL y)) ((L.restrictScalars ℝ).comp diagPairL) x :=
    HasFDerivAt.comp x (hGd.hasFDerivAt.restrictScalars ℝ) diagPairL.hasFDerivAt
  have hfd : HasFDerivAt f ((L.restrictScalars ℝ).comp diagPairL) x := by
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact hf y hy
  have hd : ∀ v : ComplexSpace d, fderiv ℝ f x v = L (v, star v) := by
    intro v
    rw [hfd.fderiv]
    rfl
  have hsplit : ∀ u w : ComplexSpace d, L (u, w) = L (u, 0) + L (0, w) := by
    intro u w
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hscale : ∀ (c : ℂ) (u : ComplexSpace d), L (c • u, 0) = c * L (u, 0) := by
    intro c u
    have h : ((c • u, (0 : ComplexSpace d)) : ComplexSpace d × ComplexSpace d) = c • (u, 0) := by
      simp
    rw [h, map_smul, smul_eq_mul]
  have hscale2 : ∀ (c : ℂ) (w : ComplexSpace d), L (0, c • w) = c * L (0, w) := by
    intro c w
    have h : ((0 : ComplexSpace d), c • w) = c • ((0 : ComplexSpace d), w) := by simp
    rw [h, map_smul, smul_eq_mul]
  have hsingle : ∀ c : ℂ, (Pi.single j c : ComplexSpace d) = c • Pi.single j 1 := by
    intro c
    ext k
    by_cases h : k = j <;> simp [h, Pi.single_apply]
  have hstar1 : star (Pi.single j (1 : ℂ) : ComplexSpace d) = Pi.single j 1 := by
    ext k
    by_cases h : k = j <;> simp [h, Pi.single_apply]
  have hstarI : star (Pi.single j Complex.I : ComplexSpace d) = (-Complex.I) • Pi.single j 1 := by
    rw [hsingle, star_smul, hstar1]
    simp
  have hdef : inputDefect j f x =
      L (Pi.single j Complex.I, star (Pi.single j Complex.I)) -
        Complex.I * L (Pi.single j 1, star (Pi.single j 1)) := by
    simp only [inputDefect, complexIndependentJet, if_true, Bool.false_eq_true, if_false]
    rw [hd, hd]
  have h1 : L (Pi.single j Complex.I, star (Pi.single j Complex.I)) =
      Complex.I * L (Pi.single j 1, 0) + (-Complex.I) * L (0, Pi.single j 1) := by
    rw [hstarI, show (Pi.single j Complex.I : ComplexSpace d) = Complex.I • Pi.single j 1 from hsingle _,
      hsplit (Complex.I • Pi.single j 1) ((-Complex.I) • Pi.single j 1), hscale, hscale2]
  have h2 : L (Pi.single j 1, star (Pi.single j 1)) = L (Pi.single j 1, 0) + L (0, Pi.single j 1) := by
    rw [hstar1, hsplit]
  rw [hdef, h1, h2]
  ring

/-- The defect kernel `p ↦ -2 i D₂G(p)(0, e_j)` of a holomorphic `G` is holomorphic. -/
private theorem analyticOnNhd_defect_kernel {G : ComplexSpace d × ComplexSpace d → ℂ}
    {x₀ : ComplexSpace d} {R : ℝ} (hG : AnalyticOnNhd ℂ G (Metric.ball (x₀, star x₀) R)) (j : Fin d) :
    AnalyticOnNhd ℂ (fun p => -(2 * Complex.I) * fderiv ℂ G p (0, Pi.single j 1))
      (Metric.ball (x₀, star x₀) R) := by
  have h1 : AnalyticOnNhd ℂ (fun p => fderiv ℂ G p (0, Pi.single j 1))
      (Metric.ball (x₀, star x₀) R) :=
    (ContinuousLinearMap.apply ℂ ℂ ((0 : ComplexSpace d), (Pi.single j (1 : ℂ) : ComplexSpace d))).comp_analyticOnNhd
      hG.fderiv
  exact analyticOnNhd_const.mul h1

private theorem contDiffOn_diag {G : ComplexSpace d × ComplexSpace d → ℂ} {x₀ : ComplexSpace d} {R : ℝ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball (x₀, star x₀) R)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => G (x, star x)) (Metric.ball x₀ R) := by
  have hG' : ContDiffOn ℝ (⊤ : ℕ∞) G (Metric.ball (x₀, star x₀) R) :=
    ContDiffOn.restrict_scalars (𝕜 := ℝ) (hG.contDiffOn Metric.isOpen_ball.uniqueDiffOn)
  exact hG'.comp diagPairL.contDiff.contDiffOn (fun x hx => diag_mem_ball hx)

private theorem contDiffOn_jet {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (word : List (ComplexDerivativeSlot d)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (complexIndependentJet word f) U := by
  induction word with
  | nil => simpa [complexIndependentJet] using hf
  | cons s rest ih =>
    obtain ⟨k, imag⟩ := s
    have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => fderiv ℝ (complexIndependentJet rest f) y) U :=
      ih.fderiv_of_isOpen hU (by simp)
    have hfun : complexIndependentJet ((k, imag) :: rest) f = fun y =>
        fderiv ℝ (complexIndependentJet rest f) y (Pi.single k (if imag then Complex.I else 1)) := rfl
    rw [hfun]
    exact hfd.clm_apply contDiffOn_const

/-- Symmetry of the second real derivative of a function that is smooth at a point. -/
private theorem secondFDeriv_symm_apply {F : ComplexSpace d → ℂ} {x : ComplexSpace d}
    (hF : ContDiffAt ℝ (⊤ : ℕ∞) F x) (a b : ComplexSpace d) :
    fderiv ℝ (fun y => fderiv ℝ F y a) x b = fderiv ℝ (fun y => fderiv ℝ F y b) x a := by
  have hsymm : IsSymmSndFDerivAt ℝ F x := hF.isSymmSndFDerivAt (by simp)
  have hD : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x :=
    ((hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have key : ∀ c : ComplexSpace d, fderiv ℝ (fun y => fderiv ℝ F y c) x =
      (fderiv ℝ (fderiv ℝ F) x).flip c := by
    intro c
    have h := hD.clm_apply (hasFDerivAt_const c x)
    rw [h.fderiv]
    simp
  rw [key a, key b, ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
  exact hsymm b a

/-- Real derivatives of a smooth function along constant directions commute with the independent
defect. -/
private theorem inputDefect_jet_comm {f : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (j : Fin d) (word : List (ComplexDerivativeSlot d)) :
    ∀ x ∈ U, inputDefect j (complexIndependentJet word f) x =
      complexIndependentJet word (inputDefect j f) x := by
  induction word with
  | nil => intro x _; rfl
  | cons s rest ih =>
    intro x hx
    obtain ⟨k, imag⟩ := s
    set J := complexIndependentJet rest f with hJ
    have hJs : ContDiffOn ℝ (⊤ : ℕ∞) J U := contDiffOn_jet hU hf rest
    have hJa : ContDiffAt ℝ (⊤ : ℕ∞) J x := hJs.contDiffAt (hU.mem_nhds hx)
    have hfd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ J) x :=
      hJa.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    have hdiffT : DifferentiableAt ℝ (fun y => fderiv ℝ J y (Pi.single j Complex.I)) x :=
      (hfd.clm_apply contDiffAt_const).differentiableAt (by simp)
    have hdiffF : DifferentiableAt ℝ (fun y => fderiv ℝ J y (Pi.single j 1)) x :=
      (hfd.clm_apply contDiffAt_const).differentiableAt (by simp)
    have hdef : ∀ (g : ComplexSpace d → ℂ) (y : ComplexSpace d), inputDefect j g y =
        fderiv ℝ g y (Pi.single j Complex.I) - Complex.I * fderiv ℝ g y (Pi.single j 1) :=
      fun g y => by simp [inputDefect, complexIndependentJet]
    have hLHS_fun : complexIndependentJet ((k, imag) :: rest) f = fun y =>
        fderiv ℝ J y (Pi.single k (if imag then Complex.I else 1)) := rfl
    have hlin : ∀ v : ComplexSpace d,
        fderiv ℝ (fun y => fderiv ℝ J y (Pi.single j Complex.I) -
          Complex.I * fderiv ℝ J y (Pi.single j 1)) x v =
          fderiv ℝ (fun y => fderiv ℝ J y (Pi.single j Complex.I)) x v -
            Complex.I * fderiv ℝ (fun y => fderiv ℝ J y (Pi.single j 1)) x v := by
      intro v
      have hh : HasFDerivAt (fun y => fderiv ℝ J y (Pi.single j Complex.I) -
          Complex.I * fderiv ℝ J y (Pi.single j 1))
          (fderiv ℝ (fun y => fderiv ℝ J y (Pi.single j Complex.I)) x -
            Complex.I • fderiv ℝ (fun y => fderiv ℝ J y (Pi.single j 1)) x) x :=
        hdiffT.hasFDerivAt.sub (hdiffF.hasFDerivAt.const_mul Complex.I)
      rw [hh.fderiv]
      simp
    have hIH' : (fun y => fderiv ℝ J y (Pi.single j Complex.I) -
        Complex.I * fderiv ℝ J y (Pi.single j 1)) =ᶠ[nhds x]
        complexIndependentJet rest (inputDefect j f) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (hdef J y).symm.trans (ih y hy)
    rw [hdef, hLHS_fun, secondFDeriv_symm_apply hJa (Pi.single k (if imag then Complex.I else 1))
        (Pi.single j Complex.I), secondFDeriv_symm_apply hJa (Pi.single k (if imag then Complex.I else 1))
        (Pi.single j 1), ← hlin, hIH'.fderiv_eq]
    rfl

end DiagonalDefect

/-- If a function is the diagonal restriction `x ↦ G (x, x̄)` of a function `G` holomorphic on a
bidisk of radius `R` and its anti-holomorphic derivative is at most `ε` in unit directions there,
then the independent defects of its jets at the centre are at most `2 ε (2/δ)^N` for `(N + 1) δ < R`. -/
private theorem inputDefect_jet_bound_polarized {d : ℕ} {f : ComplexSpace d → ℂ}
    {G : ComplexSpace d × ComplexSpace d → ℂ} {x₀ : ComplexSpace d} {R ε : ℝ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball (x₀, star x₀) R))
    (hf : ∀ x ∈ Metric.ball x₀ R, f x = G (x, star x))
    (hε : ∀ p ∈ Metric.ball (x₀, star x₀) R, ∀ e : ComplexSpace d, ‖e‖ ≤ 1 →
      ‖fderiv ℂ G p (0, e)‖ ≤ ε)
    (word : List (ComplexDerivativeSlot d)) (j : Fin d) {δ : ℝ} (hδ : 0 < δ)
    (hR : ((word.length : ℝ) + 1) * δ < R) :
    ‖inputDefect j (complexIndependentJet word f) x₀‖ ≤ 2 * ε * (2 / δ) ^ word.length := by
  have hlen : (0 : ℝ) ≤ word.length * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
  have hsplit : ((word.length : ℝ) + 1) * δ = word.length * δ + δ := by ring
  have hR' : word.length * δ < R := by linarith
  have hR0 : 0 < R := by linarith
  have hx₀ : x₀ ∈ Metric.ball x₀ R := Metric.mem_ball_self hR0
  have hfs : ContDiffOn ℝ (⊤ : ℕ∞) f (Metric.ball x₀ R) :=
    (contDiffOn_diag hG).congr (fun x hx => hf x hx)
  have hcomm := inputDefect_jet_comm Metric.isOpen_ball hfs j word x₀ hx₀
  have hΦb : ∀ p ∈ Metric.ball (x₀, star x₀) R,
      ‖-(2 * Complex.I) * fderiv ℂ G p (0, Pi.single j 1)‖ ≤ 2 * ε := by
    intro p hp
    have hn : ‖(Pi.single j (1 : ℂ) : ComplexSpace d)‖ ≤ 1 := by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun k => ?_)
      by_cases h : k = j <;> simp [h, Pi.single_apply]
    have h := hε p hp _ hn
    have h2 : ‖-(2 * Complex.I)‖ = 2 := by simp
    rw [norm_mul, h2]
    linarith
  have hdef : ∀ x ∈ Metric.ball x₀ R, inputDefect j f x =
      -(2 * Complex.I) * fderiv ℂ G (x, star x) (0, Pi.single j 1) :=
    fun x hx => inputDefect_diag_eq hG hf j hx
  have hb := complexIndependentJet_bound_of_polarization (f := inputDefect j f)
    (G := fun p => -(2 * Complex.I) * fderiv ℂ G p (0, Pi.single j 1)) (x₀ := x₀) (R := R) (M := 2 * ε)
    (analyticOnNhd_defect_kernel hG j) hdef hΦb word hδ hR'
  rw [hcomm]
  exact hb


/-! ### Gevrey-weighted tail of the derivative of the step profile

Estimates for series `∑ (1+d)^N G^{d+1} d! (2/Λ)^d w_d` whose weights are bounded by the derivative of the
holomorphic step profile on the strip, with decay `exp (-θ a)` in the real parameter `a`.
Source: `07-regular.tex:511–526`. -/

namespace IndepTail

private lemma cosh_le_exp_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.cosh x ≤ Real.exp x := by
  rw [Real.cosh_eq]
  have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- `cosh x e^{-sinh x} ≤ e^{9/2} e^{-x}` for `x ≥ 0`. -/
private lemma cosh_mul_exp_neg_sinh_le {x : ℝ} (hx : 0 ≤ x) :
    Real.cosh x * Real.exp (-Real.sinh x) ≤ Real.exp (9 / 2) * Real.exp (-x) := by
  have hc := cosh_le_exp_of_nonneg hx
  have hs : (Real.exp x - 1) / 2 ≤ Real.sinh x := by
    rw [Real.sinh_eq]
    have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hq : 1 + x + x ^ 2 / 2 ≤ Real.exp x := Real.quadratic_le_exp_of_nonneg hx
  have hbd : x - Real.sinh x ≤ 9 / 2 - x := by
    nlinarith only [hs, hq, sq_nonneg (x - 3)]
  have h1 : Real.cosh x * Real.exp (-Real.sinh x) ≤ Real.exp x * Real.exp (-Real.sinh x) :=
    mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
  have h2 : Real.exp x * Real.exp (-Real.sinh x) = Real.exp (x - Real.sinh x) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (x - Real.sinh x) ≤ Real.exp (9 / 2) * Real.exp (-x) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  linarith

/-- For `t ≥ 7/16`, `sinh t ≥ e^t / 4`. -/
private lemma exp_div_four_le_sinh {t : ℝ} (ht : 7 / 16 ≤ t) :
    Real.exp t / 4 ≤ Real.sinh t := by
  rw [Real.sinh_eq]
  have h2 : (2 : ℝ) ≤ Real.exp (2 * t) := by
    have hq := Real.quadratic_le_exp_of_nonneg (x := 2 * t) (by linarith)
    nlinarith only [ht, hq]
  have h3 : Real.exp (-t) * 2 ≤ Real.exp t := by
    have hm : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have h4 : Real.exp (2 * t) = Real.exp t * Real.exp t := by
      rw [← Real.exp_add]; ring_nf
    have hleft : 2 * Real.exp (-t) * Real.exp t = 2 := by
      calc 2 * Real.exp (-t) * Real.exp t = 2 * (Real.exp (-t) * Real.exp t) := by ring
        _ = 2 := by rw [hm]; norm_num
    have hright : Real.exp t * Real.exp t = Real.exp (2 * t) := h4.symm
    have hmul : 2 * Real.exp (-t) * Real.exp t ≤ Real.exp t * Real.exp t := by
      rw [hleft, hright]
      exact h2
    have hmul' : Real.exp (-t) * 2 * Real.exp t ≤ Real.exp t * Real.exp t := by
      calc Real.exp (-t) * 2 * Real.exp t = 2 * Real.exp (-t) * Real.exp t := by ring
        _ ≤ Real.exp t * Real.exp t := hmul
    exact le_of_mul_le_mul_right hmul' (Real.exp_pos t)
  linarith

/-- Geometric-polynomial series: `∑ (1+d)^N x^d` is summable for `0 ≤ x < 1`. -/
private lemma summable_poly_geom (N : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Summable (fun d : ℕ => (1 + (d : ℝ)) ^ N * x ^ d) := by
  have hx : ‖x‖ < 1 := by
    rw [Real.norm_of_nonneg h0]; exact h1
  have hsum : Summable (fun d : ℕ => ∑ m ∈ Finset.range (N + 1),
      (N.choose m : ℝ) * ((d : ℝ) ^ m * x ^ d)) := by
    refine summable_sum (fun m _ => ?_)
    exact (summable_pow_mul_geometric_of_norm_lt_one m hx).mul_left _
  refine hsum.congr (fun d => ?_)
  have hadd : (1 + (d : ℝ)) ^ N =
      ∑ m ∈ Finset.range (N + 1), (d : ℝ) ^ m * 1 ^ (N - m) * (N.choose m : ℝ) := by
    rw [← add_pow]; ring_nf
  rw [hadd, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  simp only [one_pow, mul_one]
  ring

/-- `e ≤ 27/8`, from `e^{1/3} ≤ 3/2`. -/
private lemma exp_one_le_27_div_8 : Real.exp 1 ≤ 27 / 8 := by
  have h1 : Real.exp (-(1 / 3 : ℝ)) * Real.exp (1 / 3) = 1 := by
    rw [← Real.exp_add]; simp
  have hlow : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3)) := by
    have := Real.add_one_le_exp (-(1 / 3 : ℝ)); linarith
  have hpos : 0 ≤ Real.exp (1 / 3) := (Real.exp_pos _).le
  have hup : Real.exp (1 / 3) ≤ 3 / 2 := by
    have hprod : (2 / 3 : ℝ) * Real.exp (1 / 3) ≤ 1 := by
      calc (2 / 3 : ℝ) * Real.exp (1 / 3) ≤ Real.exp (-(1 / 3)) * Real.exp (1 / 3) :=
            mul_le_mul_of_nonneg_right hlow hpos
        _ = 1 := h1
    calc Real.exp (1 / 3) = (3 / 2 : ℝ) * ((2 / 3 : ℝ) * Real.exp (1 / 3)) := by ring
      _ ≤ (3 / 2 : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = 3 / 2 := by norm_num
  have h3 : Real.exp 1 = Real.exp (1 / 3) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h3]
  calc Real.exp (1 / 3) ^ 3 ≤ (3 / 2) ^ 3 := pow_le_pow_left₀ hpos hup 3
    _ = 27 / 8 := by norm_num

/-- Cubic lower bound of the exponent in the far regime: `e^{7d/16}/4 ≥ κ d³`. -/
private lemma exp_seven_sixteenths_ge {d : ℝ} (hd : 0 ≤ d) :
    (7 / 16) ^ 3 / 24 * d ^ 3 ≤ Real.exp (7 / 16 * d) / 4 := by
  have h := Real.pow_div_factorial_le_exp (x := 7 / 16 * d) (by positivity) 3
  have h6 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6, mul_pow] at h
  nlinarith only [h]

/-- A uniform bound for the quadratic-cubic exponent of the far regime. -/
private lemma exponent_bound (N : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    ∃ M₀ : ℝ, ∀ d : ℕ, (N : ℝ) * d + K * d ^ 2 + 2 * d - (7 / 16) ^ 3 / 24 * (d : ℝ) ^ 3 ≤ M₀ := by
  set κ : ℝ := (7 / 16) ^ 3 / 24 with hκ
  have hκpos : 0 < κ := by rw [hκ]; norm_num
  set D₁ : ℝ := max 1 (((N : ℝ) + 2 + K) / κ) with hD₁
  refine ⟨((N : ℝ) + 2 + K) * D₁ ^ 2, fun d => ?_⟩
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp
    · have h1 : (1 : ℝ) ≤ d := by exact_mod_cast h
      nlinarith only [h1]
  have hNnn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  by_cases hle : (d : ℝ) ≤ D₁
  · have hsq : (d : ℝ) ^ 2 ≤ D₁ ^ 2 := by
      exact pow_le_pow_left₀ hd0 hle 2
    have h1 : (N : ℝ) * d ≤ N * d ^ 2 := mul_le_mul_of_nonneg_left hdd hNnn
    have h2 : 2 * (d : ℝ) ≤ 2 * d ^ 2 := mul_le_mul_of_nonneg_left hdd (by norm_num)
    have h3 : 0 ≤ κ * (d : ℝ) ^ 3 := by positivity
    have h4 : (N : ℝ) * d + K * d ^ 2 + 2 * d ≤ ((N : ℝ) + 2 + K) * d ^ 2 := by
      calc (N : ℝ) * d + K * d ^ 2 + 2 * d
          ≤ (N : ℝ) * d ^ 2 + K * d ^ 2 + 2 * d ^ 2 := by linarith only [h1, h2]
        _ = ((N : ℝ) + 2 + K) * d ^ 2 := by ring
    have hcoef0 : 0 ≤ (N : ℝ) + 2 + K := by linarith only [hNnn, hK]
    have hsq' := mul_le_mul_of_nonneg_left hsq hcoef0
    have hgoal : (N : ℝ) * d + K * d ^ 2 + 2 * d - κ * d ^ 3 ≤
        ((N : ℝ) + 2 + K) * D₁ ^ 2 := by linarith only [h4, h3, hsq']
    simpa [hκ] using hgoal
  · have hgt : ((N : ℝ) + 2 + K) / κ < d := by
      have : ((N : ℝ) + 2 + K) / κ ≤ D₁ := le_max_right _ _
      linarith [not_le.mp hle]
    have hcub : (N : ℝ) + 2 + K < κ * d := by
      rw [div_lt_iff₀ hκpos] at hgt
      linarith
    have h1 : (N : ℝ) * d + K * d ^ 2 + 2 * d ≤ ((N : ℝ) + 2 + K) * d ^ 2 := by
      have hNd := mul_le_mul_of_nonneg_left hdd hNnn
      have h2d := mul_le_mul_of_nonneg_left hdd (by norm_num : (0 : ℝ) ≤ 2)
      calc (N : ℝ) * d + K * d ^ 2 + 2 * d
          ≤ (N : ℝ) * d ^ 2 + K * d ^ 2 + 2 * d ^ 2 := by linarith only [hNd, h2d]
        _ = ((N : ℝ) + 2 + K) * d ^ 2 := by ring
    have h2 : ((N : ℝ) + 2 + K) * d ^ 2 ≤ κ * d ^ 3 := by
      have : κ * d ^ 3 = κ * d * d ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hcub.le (by positivity)
    have h3 : 0 ≤ ((N : ℝ) + 2 + K) * D₁ ^ 2 := by
      have : (0 : ℝ) ≤ D₁ := le_trans zero_le_one (le_max_left _ _)
      positivity
    linarith

private lemma half_pow_mul_exp (d : ℕ) :
    (1 / 2 : ℝ) ^ d * Real.exp (-(d : ℝ)) = Real.exp (-(1 + Real.log 2)) ^ d := by
  have h1 : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
  have h2 : Real.exp (-(1 + Real.log 2)) = Real.exp (-1) * (1 / 2) := by
    rw [← h1, ← Real.exp_add]; ring_nf
  have h3 : Real.exp (-1) ^ d = Real.exp (-(d : ℝ)) := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [h2, mul_pow, h3]; ring

private lemma poly_absorb (N : ℕ) {θ : ℝ} (hθ : 0 < θ) {a : ℝ} (ha : 0 ≤ a) :
    (2 + a) ^ N * Real.exp (-(2 * θ * a)) ≤
      ((N.factorial : ℝ) / θ ^ N) * Real.exp (2 * θ) * Real.exp (-(θ * a)) := by
  have hx : 0 ≤ (2 + a) * θ := by positivity
  have h := Real.pow_div_factorial_le_exp (x := (2 + a) * θ) hx N
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hpow : (2 + a) ^ N * θ ^ N ≤ N.factorial * Real.exp ((2 + a) * θ) := by
    rw [mul_pow] at h
    rw [div_le_iff₀ hfac] at h
    linarith
  have hθN : 0 < θ ^ N := pow_pos hθ N
  have hA : (2 + a) ^ N ≤ (N.factorial : ℝ) / θ ^ N * Real.exp ((2 + a) * θ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hθN]
    linarith
  have hE : Real.exp (-(2 * θ * a)) > 0 := Real.exp_pos _
  have hexp : Real.exp ((2 + a) * θ) * Real.exp (-(2 * θ * a)) =
      Real.exp (2 * θ) * Real.exp (-(θ * a)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc (2 + a) ^ N * Real.exp (-(2 * θ * a))
      ≤ ((N.factorial : ℝ) / θ ^ N * Real.exp ((2 + a) * θ)) * Real.exp (-(2 * θ * a)) :=
        mul_le_mul_of_nonneg_right hA hE.le
    _ = ((N.factorial : ℝ) / θ ^ N) * (Real.exp ((2 + a) * θ) * Real.exp (-(2 * θ * a))) := by
        ring
    _ = ((N.factorial : ℝ) / θ ^ N) * Real.exp (2 * θ) * Real.exp (-(θ * a)) := by
        rw [hexp]; ring


/-- The derivative weight is even in its argument. -/
private lemma weight_abs (s : ℝ) :
    Real.cosh s * Real.exp (-|Real.sinh s|) = Real.cosh |s| * Real.exp (-Real.sinh |s|) := by
  rw [Real.cosh_abs, Real.abs_sinh]

/-- Regime A: `d ≤ a`. -/
private lemma regimeA (N : ℕ) {G a r w : ℝ} (d : ℕ) (hG : 0 < G) (ha : 0 ≤ a) (hda : (d : ℝ) ≤ a)
    (hr0 : 0 ≤ r) (hra : r * a ≤ 9 / 32) (hw0 : 0 ≤ w)
    (hw : w ≤ 250 * Real.cosh (a - d) * Real.exp (-|Real.sinh (a - d)|)) :
    (1 + (d : ℝ)) ^ N * G * (r * d) ^ d * w ≤
      250 * G * Real.exp (9 / 2) * Real.exp (-a) * ((1 + (d : ℝ)) ^ N * (9 / 32 * Real.exp 1) ^ d) := by
  have hrd : r * d ≤ 9 / 32 := le_trans (mul_le_mul_of_nonneg_left hda hr0) hra
  have hpow : (r * d) ^ d ≤ (9 / 32) ^ d := pow_le_pow_left₀ (by positivity) hrd d
  have hsd : 0 ≤ a - d := by linarith
  have hs : |a - d| = a - d := abs_of_nonneg hsd
  have hwe : w ≤ 250 * (Real.exp (9 / 2) * Real.exp (-(a - d))) := by
    have h1 := weight_abs (a - d)
    have h2 := cosh_mul_exp_neg_sinh_le hsd
    rw [hs] at h1
    have h3 : Real.cosh (a - d) * Real.exp (-|Real.sinh (a - d)|) ≤
        Real.exp (9 / 2) * Real.exp (-(a - d)) := by
      rw [h1]; exact h2
    nlinarith
  have he : Real.exp (-(a - d)) = Real.exp (-a) * Real.exp 1 ^ d := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  calc (1 + (d : ℝ)) ^ N * G * (r * d) ^ d * w
      ≤ (1 + (d : ℝ)) ^ N * G * (9 / 32) ^ d * (250 * (Real.exp (9 / 2) * Real.exp (-(a - d)))) := by
        gcongr
    _ = 250 * G * Real.exp (9 / 2) * Real.exp (-a) * ((1 + (d : ℝ)) ^ N * (9 / 32 * Real.exp 1) ^ d) := by
        rw [he, mul_pow]; ring

/-- Regime B1: `a < d` and `r d ≤ 1/2`. -/
private lemma regimeB1 (N : ℕ) {G a r w : ℝ} (d : ℕ) (hG : 0 < G) (ha : 0 ≤ a) (had : a < d)
    (hr0 : 0 ≤ r) (hrd : r * d ≤ 1 / 2) (hw0 : 0 ≤ w)
    (hw : w ≤ 250 * Real.cosh (a - d) * Real.exp (-|Real.sinh (a - d)|)) :
    (1 + (d : ℝ)) ^ N * G * (r * d) ^ d * w ≤
      250 * G * Real.exp (9 / 2) * Real.exp a * ((1 + (d : ℝ)) ^ N * Real.exp (-(1 + Real.log 2)) ^ d) := by
  have hdpos : 0 ≤ (d : ℝ) - a := by linarith
  have hs : |a - d| = (d : ℝ) - a := by
    rw [abs_sub_comm]; exact abs_of_nonneg hdpos
  have hpow : (r * d) ^ d ≤ (1 / 2) ^ d := pow_le_pow_left₀ (by positivity) hrd d
  have hwe : w ≤ 250 * (Real.exp (9 / 2) * Real.exp (-((d : ℝ) - a))) := by
    have h1 := weight_abs (a - d)
    have h2 := cosh_mul_exp_neg_sinh_le hdpos
    rw [hs] at h1
    have h3 : Real.cosh (a - d) * Real.exp (-|Real.sinh (a - d)|) ≤
        Real.exp (9 / 2) * Real.exp (-((d : ℝ) - a)) := by
      rw [h1]; exact h2
    nlinarith
  have he : Real.exp (-((d : ℝ) - a)) = Real.exp a * Real.exp (-(d : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (1 + (d : ℝ)) ^ N * G * (r * d) ^ d * w
      ≤ (1 + (d : ℝ)) ^ N * G * (1 / 2) ^ d * (250 * (Real.exp (9 / 2) * Real.exp (-((d : ℝ) - a)))) := by
        gcongr
    _ = 250 * G * Real.exp (9 / 2) * Real.exp a * ((1 + (d : ℝ)) ^ N * ((1 / 2) ^ d * Real.exp (-(d : ℝ)))) := by
        rw [he]; ring
    _ = 250 * G * Real.exp (9 / 2) * Real.exp a * ((1 + (d : ℝ)) ^ N * Real.exp (-(1 + Real.log 2)) ^ d) := by
        rw [half_pow_mul_exp]

/-- Regime B2: `a < d` and `r d > 1/2`, with `r = 2G/Λ`, `Λ ≥ η`, `a ≤ (9/8) p Λ`, `8pG ≤ 1`. -/
private lemma regimeB2 (N : ℕ) {G p η Λ a w M₀ : ℝ} (d : ℕ) (hG : 0 < G) (hp : 0 < p) (hpG : 8 * p * G ≤ 1)
    (hη : 0 < η) (hηΛ : η ≤ Λ) (ha : 0 ≤ a) (haP : a ≤ 9 / 8 * p * Λ) (had : a < d)
    (hrd : 1 / 2 < 2 * G / Λ * d) (hw0 : 0 ≤ w)
    (hw : w ≤ 250 * Real.cosh (a - d) * Real.exp (-|Real.sinh (a - d)|))
    (hM₀ : (N : ℝ) * d + (2 * G / η) * d ^ 2 + 2 * d - (7 / 16) ^ 3 / 24 * (d : ℝ) ^ 3 ≤ M₀) :
    (1 + (d : ℝ)) ^ N * G * (2 * G / Λ * d) ^ d * w ≤ 250 * G * Real.exp M₀ * Real.exp (-(d : ℝ)) := by
  have hΛ : 0 < Λ := lt_of_lt_of_le hη hηΛ
  have hd1 : (1 : ℝ) ≤ d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hrd; linarith
    · exact_mod_cast h
  have hd0 : (0 : ℝ) ≤ d := by linarith
  -- Λ < 4 G d
  have hΛd : Λ < 4 * G * d := by
    have h : 1 / 2 < 2 * G * d / Λ := by
      rw [show 2 * G / Λ * (d : ℝ) = 2 * G * d / Λ by ring] at hrd; exact hrd
    rw [lt_div_iff₀ hΛ] at h
    linarith
  -- a G ≤ 9 Λ / 64
  have hpΛ : p * G ≤ 1 / 8 := by linarith
  have haG : a * G ≤ 9 / 64 * Λ := by
    have h1 : a * G ≤ 9 / 8 * p * Λ * G := mul_le_mul_of_nonneg_right haP hG.le
    have h2 : 9 / 8 * p * Λ * G = 9 / 8 * (p * G) * Λ := by ring
    have h3 : 9 / 8 * (p * G) * Λ ≤ 9 / 8 * (1 / 8) * Λ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpΛ (by norm_num)) hΛ.le
    linarith
  -- a < 9 d / 16
  have had9 : a < 9 / 16 * d := by
    have h1 : a * G < 9 / 16 * d * G := by
      calc a * G ≤ 9 / 64 * Λ := haG
        _ < 9 / 64 * (4 * G * d) := mul_lt_mul_of_pos_left hΛd (by norm_num)
        _ = 9 / 16 * d * G := by ring
    exact lt_of_mul_lt_mul_right h1 hG.le
  have ht7 : 7 / 16 * (d : ℝ) ≤ (d : ℝ) - a := by linarith
  have ht_ge : 7 / 16 ≤ (d : ℝ) - a := by linarith
  have hdpos : 0 ≤ (d : ℝ) - a := by linarith
  -- weight bound: w ≤ 250 exp (d - κ d³)
  have hs : |a - d| = (d : ℝ) - a := by
    rw [abs_sub_comm]; exact abs_of_nonneg hdpos
  have hwe : w ≤ 250 * Real.exp ((d : ℝ) - (7 / 16) ^ 3 / 24 * (d : ℝ) ^ 3) := by
    have h1 := weight_abs (a - d)
    rw [hs] at h1
    have hc := cosh_le_exp_of_nonneg hdpos
    have hsin := exp_div_four_le_sinh ht_ge
    have hcs : Real.cosh (a - d) * Real.exp (-|Real.sinh (a - d)|) ≤
        Real.exp ((d : ℝ) - a) * Real.exp (-Real.sinh ((d : ℝ) - a)) := by
      rw [h1]
      exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
    have hexp1 : Real.exp ((d : ℝ) - a) * Real.exp (-Real.sinh ((d : ℝ) - a)) ≤
        Real.exp ((d : ℝ) - a) * Real.exp (-(Real.exp ((d : ℝ) - a) / 4)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply Real.exp_le_exp.mpr
      linarith
    have hexp2 : Real.exp ((d : ℝ) - a) * Real.exp (-(Real.exp ((d : ℝ) - a) / 4)) =
        Real.exp ((d : ℝ) - a - Real.exp ((d : ℝ) - a) / 4) := by
      rw [← Real.exp_add]; ring_nf
    have hmono : Real.exp (7 / 16 * (d : ℝ)) ≤ Real.exp ((d : ℝ) - a) :=
      Real.exp_le_exp.mpr ht7
    have hcub := exp_seven_sixteenths_ge hd0
    have hexp3 : (d : ℝ) - a - Real.exp ((d : ℝ) - a) / 4 ≤
        (d : ℝ) - Real.exp (7 / 16 * (d : ℝ)) / 4 := by linarith
    have hexp4 : Real.exp ((d : ℝ) - a - Real.exp ((d : ℝ) - a) / 4) ≤
        Real.exp ((d : ℝ) - (7 / 16) ^ 3 / 24 * (d : ℝ) ^ 3) := by
      apply Real.exp_le_exp.mpr
      linarith
    have : w ≤ 250 * Real.exp ((d : ℝ) - a - Real.exp ((d : ℝ) - a) / 4) := by
      rw [← hexp2]
      nlinarith
    linarith [this, hexp4]
  set K : ℝ := 2 * G / η with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hr_le : 2 * G / Λ * (d : ℝ) ≤ K * d := by
    apply mul_le_mul_of_nonneg_right _ hd0
    rw [hK]
    exact div_le_div_of_nonneg_left (by positivity) hη hηΛ
  have hpowK : (2 * G / Λ * (d : ℝ)) ^ d ≤ (K * d) ^ d :=
    pow_le_pow_left₀ (by positivity) hr_le d
  have hKd : K * d ≤ Real.exp (K * d) := by linarith [Real.add_one_le_exp (K * d)]
  have hpowK2 : (K * d) ^ d ≤ Real.exp (K * d) ^ d := pow_le_pow_left₀ (by positivity) hKd d
  have hexpK : Real.exp (K * d) ^ d = Real.exp (d * (K * d)) := (Real.exp_nat_mul _ _).symm
  have hone : (1 + (d : ℝ)) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
  have hpowN : (1 + (d : ℝ)) ^ N ≤ Real.exp d ^ N := pow_le_pow_left₀ (by positivity) hone N
  have hexpN : Real.exp d ^ N = Real.exp (N * d) := (Real.exp_nat_mul _ _).symm
  have hexp_ineq : (N : ℝ) * d + d * (K * d) + ((d : ℝ) - (7 / 16) ^ 3 / 24 * (d : ℝ) ^ 3) ≤ M₀ - d := by
    nlinarith [hM₀]
  have hG1 : (0 : ℝ) ≤ G := hG.le
  calc (1 + (d : ℝ)) ^ N * G * (2 * G / Λ * (d : ℝ)) ^ d * w
      ≤ (1 + (d : ℝ)) ^ N * G * (K * d) ^ d * (250 * Real.exp ((d : ℝ) - (7 / 16) ^ 3 / 24 * (d : ℝ) ^ 3)) := by
        gcongr
    _ ≤ Real.exp (N * d) * G * Real.exp (d * (K * d)) * (250 * Real.exp ((d : ℝ) - (7 / 16) ^ 3 / 24 * (d : ℝ) ^ 3)) := by
        rw [← hexpN, ← hexpK]
        gcongr
    _ = 250 * G * Real.exp ((N : ℝ) * d + d * (K * d) + ((d : ℝ) - (7 / 16) ^ 3 / 24 * (d : ℝ) ^ 3)) := by
        rw [Real.exp_add, Real.exp_add]
        ring
    _ ≤ 250 * G * Real.exp (M₀ - d) := by
        gcongr
    _ = 250 * G * Real.exp M₀ * Real.exp (-(d : ℝ)) := by
        rw [Real.exp_sub, Real.exp_neg]; ring


/-- The summand of the Gevrey-weighted series. -/
private noncomputable def tailTerm (N : ℕ) (G Λ : ℝ) (w : ℕ → ℝ) (d : ℕ) : ℝ :=
  (1 + (d : ℝ)) ^ N * G ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d * w d

private lemma tailTerm_le (N : ℕ) {G Λ : ℝ} {w : ℕ → ℝ} (hG : 0 < G) (hΛ : 0 < Λ)
    (hw0 : ∀ d, 0 ≤ w d) (d : ℕ) :
    tailTerm N G Λ w d ≤ (1 + (d : ℝ)) ^ N * G * (2 * G / Λ * d) ^ d * w d := by
  have hfac : (d.factorial : ℝ) ≤ (d : ℝ) ^ d := by exact_mod_cast Nat.factorial_le_pow d
  have hGd : G ^ (d + 1) * (2 / Λ) ^ d = G * (2 * G / Λ) ^ d := by
    rw [pow_succ, div_pow, div_pow, mul_pow]; ring
  have hX : 0 ≤ (1 + (d : ℝ)) ^ N * w d * (G * (2 * G / Λ) ^ d) :=
    mul_nonneg (mul_nonneg (by positivity) (hw0 d)) (by positivity)
  have e1 : tailTerm N G Λ w d = ((1 + (d : ℝ)) ^ N * w d * (G * (2 * G / Λ) ^ d)) * (d.factorial : ℝ) := by
    unfold tailTerm; rw [← hGd]; ring
  rw [e1]
  calc ((1 + (d : ℝ)) ^ N * w d * (G * (2 * G / Λ) ^ d)) * (d.factorial : ℝ)
      ≤ ((1 + (d : ℝ)) ^ N * w d * (G * (2 * G / Λ) ^ d)) * (d : ℝ) ^ d :=
        mul_le_mul_of_nonneg_left hfac hX
    _ = (1 + (d : ℝ)) ^ N * G * (2 * G / Λ * d) ^ d * w d := by
        rw [mul_pow]; ring

private lemma b1_tail (N : ℕ) {θ a : ℝ} (hθ : 2 * θ = Real.log 2) (ha : 0 ≤ a) (k n : ℕ)
    (hn1 : a < n) (hn2 : (n : ℝ) ≤ a + 1) :
    Real.exp a * ((1 + ((k + n : ℕ) : ℝ)) ^ N * Real.exp (-(1 + Real.log 2)) ^ (k + n)) ≤
      (2 + a) ^ N * Real.exp (-(2 * θ * a)) *
        ((1 + (k : ℝ)) ^ N * Real.exp (-(1 + Real.log 2)) ^ k) := by
  have hc : 0 < 1 + Real.log 2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
  have hyn : Real.exp (-(1 + Real.log 2)) ^ n ≤ Real.exp (-(1 + Real.log 2) * a) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hE : Real.exp a * Real.exp (-(1 + Real.log 2) * a) = Real.exp (-(2 * θ * a)) := by
    rw [← Real.exp_add, hθ]; congr 1; ring
  have hpoly : (1 + ((k + n : ℕ) : ℝ)) ^ N ≤ (2 + a) ^ N * (1 + (k : ℝ)) ^ N := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    nlinarith
  have hpow : Real.exp (-(1 + Real.log 2)) ^ (k + n) =
      Real.exp (-(1 + Real.log 2)) ^ k * Real.exp (-(1 + Real.log 2)) ^ n := pow_add _ _ _
  have hk0 : 0 ≤ Real.exp (-(1 + Real.log 2)) ^ k := by positivity
  have hea : 0 ≤ Real.exp a := (Real.exp_pos a).le
  calc Real.exp a * ((1 + ((k + n : ℕ) : ℝ)) ^ N * Real.exp (-(1 + Real.log 2)) ^ (k + n))
      ≤ Real.exp a * (((2 + a) ^ N * (1 + (k : ℝ)) ^ N) *
          (Real.exp (-(1 + Real.log 2)) ^ k * Real.exp (-(1 + Real.log 2) * a))) := by
        rw [hpow]
        gcongr
    _ = (2 + a) ^ N * Real.exp (-(2 * θ * a)) *
        ((1 + (k : ℝ)) ^ N * Real.exp (-(1 + Real.log 2)) ^ k) := by
        rw [← hE]; ring

private lemma b2_tail (N : ℕ) {a : ℝ} (ha : 0 ≤ a) (k n : ℕ) (hn1 : a < n) :
    Real.exp (-((k + n : ℕ) : ℝ)) ≤ Real.exp (-a) * Real.exp (-1) ^ k := by
  have h1 : Real.exp (-((k + n : ℕ) : ℝ)) = Real.exp (-(n : ℝ)) * Real.exp (-(k : ℝ)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have h2 : Real.exp (-(k : ℝ)) = Real.exp (-1) ^ k := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [h1, h2]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Real.exp_le_exp.mpr (by linarith)


private lemma tailTerm_nonneg (N : ℕ) {G Λ : ℝ} {w : ℕ → ℝ} (hG : 0 < G) (hΛ : 0 < Λ)
    (hw0 : ∀ d, 0 ≤ w d) (d : ℕ) : 0 ≤ tailTerm N G Λ w d := by
  unfold tailTerm
  have := hw0 d
  positivity

/-- The Gevrey-weighted derivative tail: summable, with decay `exp(-θ a)` in `a`. -/
private theorem tail_bound (G p η : ℝ) (N : ℕ) (hG : 0 < G) (hp : 0 < p) (hpG : 8 * p * G ≤ 1)
    (hη : 0 < η) :
    ∃ S c : ℝ, 0 < c ∧ ∀ (Λ a : ℝ) (w : ℕ → ℝ), η ≤ Λ → 0 ≤ a → a ≤ 9 / 8 * p * Λ →
      (∀ d : ℕ, 0 ≤ w d ∧ w d ≤ 250 * Real.cosh (a - d) * Real.exp (-|Real.sinh (a - d)|)) →
      Summable (tailTerm N G Λ w) ∧
      ∑' d : ℕ, tailTerm N G Λ w d ≤ S * Real.exp (-(c * a)) := by
  obtain ⟨M₀, hM₀⟩ := exponent_bound N (K := 2 * G / η) (by positivity)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2lt : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = Real.log 2 / 2 := ⟨_, rfl⟩
  have hθpos : 0 < θ := by rw [hθdef]; positivity
  have hθle : θ ≤ 1 := by rw [hθdef]; linarith
  have h2θ : 2 * θ = Real.log 2 := by rw [hθdef]; ring
  have hx₁0 : (0 : ℝ) ≤ 9 / 32 * Real.exp 1 := by positivity
  have hx₁1 : 9 / 32 * Real.exp 1 < 1 := by
    have := exp_one_le_27_div_8; nlinarith
  have hy₁0 : (0 : ℝ) ≤ Real.exp (-(1 + Real.log 2)) := (Real.exp_pos _).le
  have hy₁1 : Real.exp (-(1 + Real.log 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hy₂0 : (0 : ℝ) ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hy₂1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsA := summable_poly_geom N hx₁0 hx₁1
  have hsB := summable_poly_geom N hy₁0 hy₁1
  have hsG : Summable (fun k : ℕ => Real.exp (-1) ^ k) := summable_geometric_of_lt_one hy₂0 hy₂1
  obtain ⟨SA, hSA⟩ : ∃ SA : ℝ, SA = ∑' d : ℕ, (1 + (d : ℝ)) ^ N * (9 / 32 * Real.exp 1) ^ d :=
    ⟨_, rfl⟩
  obtain ⟨SB, hSB⟩ : ∃ SB : ℝ,
      SB = ∑' k : ℕ, (1 + (k : ℝ)) ^ N * Real.exp (-(1 + Real.log 2)) ^ k := ⟨_, rfl⟩
  obtain ⟨SG, hSG⟩ : ∃ SG : ℝ, SG = ∑' k : ℕ, Real.exp (-1) ^ k := ⟨_, rfl⟩
  have hSA0 : 0 ≤ SA := by rw [hSA]; exact tsum_nonneg (fun d => by positivity)
  have hSB0 : 0 ≤ SB := by rw [hSB]; exact tsum_nonneg (fun d => by positivity)
  have hSG0 : 0 ≤ SG := by rw [hSG]; exact tsum_nonneg (fun d => by positivity)
  refine ⟨250 * G * Real.exp (9 / 2) * SA +
      250 * G * Real.exp (9 / 2) * SB * ((N.factorial : ℝ) / θ ^ N * Real.exp (2 * θ)) +
      250 * G * Real.exp M₀ * SG, θ, hθpos, ?_⟩
  intro Λ a w hηΛ ha haP hw
  have hΛ : 0 < Λ := lt_of_lt_of_le hη hηΛ
  have hw0 : ∀ d, 0 ≤ w d := fun d => (hw d).1
  have hr0 : 0 ≤ 2 * G / Λ := by positivity
  have hra : 2 * G / Λ * a ≤ 9 / 32 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hΛ]
    have h1 : 2 * G * a ≤ 2 * G * (9 / 8 * p * Λ) :=
      mul_le_mul_of_nonneg_left haP (by positivity)
    have h3 : 2 * G * (9 / 8 * p * Λ) ≤ 9 / 32 * Λ := by
      have e : 2 * G * (9 / 8 * p * Λ) = 9 / 4 * (p * G) * Λ := by ring
      rw [e]
      have hpG' : p * G ≤ 1 / 8 := by linarith
      nlinarith
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌊a⌋₊ + 1 := ⟨_, rfl⟩
  have hn_gt : a < (n : ℝ) := by
    rw [hn]; push_cast; exact Nat.lt_floor_add_one a
  have hn_le : (n : ℝ) ≤ a + 1 := by
    rw [hn]; push_cast; linarith [Nat.floor_le ha]
  -- head: `d < n` gives `d ≤ a`
  have hhead : ∀ d : ℕ, d < n → tailTerm N G Λ w d ≤
      250 * G * Real.exp (9 / 2) * Real.exp (-a) * ((1 + (d : ℝ)) ^ N * (9 / 32 * Real.exp 1) ^ d) := by
    intro d hd
    have hda : (d : ℝ) ≤ a := by
      have h1 : d ≤ ⌊a⌋₊ := by omega
      have h2 : (d : ℝ) ≤ (⌊a⌋₊ : ℝ) := by exact_mod_cast h1
      linarith [Nat.floor_le ha]
    exact le_trans (tailTerm_le N hG hΛ hw0 d) (regimeA N d hG ha hda hr0 hra (hw0 d) (hw d).2)
  -- tail: `d = k + n > a`
  have hPos1 : ∀ k : ℕ, 0 ≤ 250 * G * Real.exp (9 / 2) * ((2 + a) ^ N * Real.exp (-(2 * θ * a)) *
      ((1 + (k : ℝ)) ^ N * Real.exp (-(1 + Real.log 2)) ^ k)) := fun k => by positivity
  have hPos2 : ∀ k : ℕ, 0 ≤ 250 * G * Real.exp M₀ * (Real.exp (-a) * Real.exp (-1) ^ k) :=
    fun k => by positivity
  have htail : ∀ k : ℕ, tailTerm N G Λ w (k + n) ≤
      250 * G * Real.exp (9 / 2) * ((2 + a) ^ N * Real.exp (-(2 * θ * a)) *
        ((1 + (k : ℝ)) ^ N * Real.exp (-(1 + Real.log 2)) ^ k)) +
      250 * G * Real.exp M₀ * (Real.exp (-a) * Real.exp (-1) ^ k) := by
    intro k
    have hd_gt : a < ((k + n : ℕ) : ℝ) := by
      push_cast
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    by_cases hrd : 2 * G / Λ * ((k + n : ℕ) : ℝ) ≤ 1 / 2
    · have hB1 : tailTerm N G Λ w (k + n) ≤
          250 * G * Real.exp (9 / 2) * ((2 + a) ^ N * Real.exp (-(2 * θ * a)) *
            ((1 + (k : ℝ)) ^ N * Real.exp (-(1 + Real.log 2)) ^ k)) :=
        calc tailTerm N G Λ w (k + n)
            ≤ (1 + ((k + n : ℕ) : ℝ)) ^ N * G * (2 * G / Λ * ((k + n : ℕ) : ℝ)) ^ (k + n) *
                w (k + n) := tailTerm_le N hG hΛ hw0 (k + n)
          _ ≤ 250 * G * Real.exp (9 / 2) * Real.exp a *
                ((1 + ((k + n : ℕ) : ℝ)) ^ N * Real.exp (-(1 + Real.log 2)) ^ (k + n)) :=
              regimeB1 N (k + n) hG ha hd_gt hr0 hrd (hw0 _) (hw _).2
          _ = 250 * G * Real.exp (9 / 2) * (Real.exp a *
                ((1 + ((k + n : ℕ) : ℝ)) ^ N * Real.exp (-(1 + Real.log 2)) ^ (k + n))) := by ring
          _ ≤ 250 * G * Real.exp (9 / 2) * ((2 + a) ^ N * Real.exp (-(2 * θ * a)) *
                ((1 + (k : ℝ)) ^ N * Real.exp (-(1 + Real.log 2)) ^ k)) :=
              mul_le_mul_of_nonneg_left (b1_tail N h2θ ha k n hn_gt hn_le)
                (by positivity)
      have := hPos2 k
      linarith
    · have hrd' : 1 / 2 < 2 * G / Λ * ((k + n : ℕ) : ℝ) := not_le.mp hrd
      have hB2 : tailTerm N G Λ w (k + n) ≤
          250 * G * Real.exp M₀ * Real.exp (-(((k + n : ℕ)) : ℝ)) :=
        calc tailTerm N G Λ w (k + n)
            ≤ (1 + ((k + n : ℕ) : ℝ)) ^ N * G * (2 * G / Λ * ((k + n : ℕ) : ℝ)) ^ (k + n) *
                w (k + n) := tailTerm_le N hG hΛ hw0 (k + n)
          _ ≤ 250 * G * Real.exp M₀ * Real.exp (-(((k + n : ℕ)) : ℝ)) :=
              regimeB2 N (k + n) hG hp hpG hη hηΛ ha haP hd_gt hrd' (hw0 _) (hw _).2 (hM₀ (k + n))
      have hb2 := b2_tail N ha k n hn_gt
      have hB2' : tailTerm N G Λ w (k + n) ≤
          250 * G * Real.exp M₀ * (Real.exp (-a) * Real.exp (-1) ^ k) := by
        refine le_trans hB2 ?_
        exact mul_le_mul_of_nonneg_left hb2 (by positivity)
      have := hPos1 k
      linarith
  -- summability of the tail and of the whole series
  have hM1s : Summable (fun k : ℕ => 250 * G * Real.exp (9 / 2) * ((2 + a) ^ N * Real.exp (-(2 * θ * a)) *
      ((1 + (k : ℝ)) ^ N * Real.exp (-(1 + Real.log 2)) ^ k))) :=
    (hsB.mul_left _).mul_left _
  have hM2s : Summable (fun k : ℕ => 250 * G * Real.exp M₀ * (Real.exp (-a) * Real.exp (-1) ^ k)) :=
    (hsG.mul_left _).mul_left _
  have hshift : Summable (fun k : ℕ => tailTerm N G Λ w (k + n)) :=
    Summable.of_nonneg_of_le (fun k => tailTerm_nonneg N hG hΛ hw0 (k + n)) htail (hM1s.add hM2s)
  have hSumT : Summable (tailTerm N G Λ w) := (summable_nat_add_iff n).mp hshift
  have hsplit := Summable.sum_add_tsum_nat_add n hSumT
  -- head
  have hhead_sum : ∑ i ∈ Finset.range n, tailTerm N G Λ w i ≤
      250 * G * Real.exp (9 / 2) * Real.exp (-a) * SA := by
    have hH : Summable (fun i : ℕ => 250 * G * Real.exp (9 / 2) * Real.exp (-a) *
        ((1 + (i : ℝ)) ^ N * (9 / 32 * Real.exp 1) ^ i)) := hsA.mul_left _
    calc ∑ i ∈ Finset.range n, tailTerm N G Λ w i
        ≤ ∑ i ∈ Finset.range n, 250 * G * Real.exp (9 / 2) * Real.exp (-a) *
            ((1 + (i : ℝ)) ^ N * (9 / 32 * Real.exp 1) ^ i) :=
          Finset.sum_le_sum (fun i hi => hhead i (Finset.mem_range.mp hi))
      _ ≤ ∑' i : ℕ, 250 * G * Real.exp (9 / 2) * Real.exp (-a) *
            ((1 + (i : ℝ)) ^ N * (9 / 32 * Real.exp 1) ^ i) :=
          hH.sum_le_tsum (Finset.range n) (fun i _ => by positivity)
      _ = 250 * G * Real.exp (9 / 2) * Real.exp (-a) * SA := by
          rw [tsum_mul_left, hSA]
  -- tail
  have htail_sum : ∑' k : ℕ, tailTerm N G Λ w (k + n) ≤
      250 * G * Real.exp (9 / 2) * ((2 + a) ^ N * Real.exp (-(2 * θ * a))) * SB +
        250 * G * Real.exp M₀ * (Real.exp (-a) * SG) := by
    calc ∑' k : ℕ, tailTerm N G Λ w (k + n)
        ≤ ∑' k : ℕ, (250 * G * Real.exp (9 / 2) * ((2 + a) ^ N * Real.exp (-(2 * θ * a)) *
            ((1 + (k : ℝ)) ^ N * Real.exp (-(1 + Real.log 2)) ^ k)) +
          250 * G * Real.exp M₀ * (Real.exp (-a) * Real.exp (-1) ^ k)) :=
          Summable.tsum_le_tsum htail hshift (hM1s.add hM2s)
      _ = ∑' k : ℕ, 250 * G * Real.exp (9 / 2) * ((2 + a) ^ N * Real.exp (-(2 * θ * a)) *
            ((1 + (k : ℝ)) ^ N * Real.exp (-(1 + Real.log 2)) ^ k)) +
          ∑' k : ℕ, 250 * G * Real.exp M₀ * (Real.exp (-a) * Real.exp (-1) ^ k) :=
          Summable.tsum_add hM1s hM2s
      _ = 250 * G * Real.exp (9 / 2) * ((2 + a) ^ N * Real.exp (-(2 * θ * a))) * SB +
          250 * G * Real.exp M₀ * (Real.exp (-a) * SG) := by
          rw [hSB, hSG]
          simp only [tsum_mul_left]
          ring
  -- absorption of the constants
  have hE1 : Real.exp (-a) ≤ Real.exp (-(θ * a)) := Real.exp_le_exp.mpr (by nlinarith)
  have hE2 := poly_absorb N hθpos ha
  have hc1 : 0 ≤ 250 * G * Real.exp (9 / 2) * SA := by positivity
  have hc2 : 0 ≤ 250 * G * Real.exp (9 / 2) * SB := by positivity
  have hc3 : 0 ≤ 250 * G * Real.exp M₀ * SG := by positivity
  have T1 : 250 * G * Real.exp (9 / 2) * Real.exp (-a) * SA ≤
      250 * G * Real.exp (9 / 2) * SA * Real.exp (-(θ * a)) := by
    calc 250 * G * Real.exp (9 / 2) * Real.exp (-a) * SA
        = (250 * G * Real.exp (9 / 2) * SA) * Real.exp (-a) := by ring
      _ ≤ (250 * G * Real.exp (9 / 2) * SA) * Real.exp (-(θ * a)) :=
          mul_le_mul_of_nonneg_left hE1 hc1
      _ = 250 * G * Real.exp (9 / 2) * SA * Real.exp (-(θ * a)) := by ring
  have T2 : 250 * G * Real.exp (9 / 2) * ((2 + a) ^ N * Real.exp (-(2 * θ * a))) * SB ≤
      250 * G * Real.exp (9 / 2) * SB * ((N.factorial : ℝ) / θ ^ N * Real.exp (2 * θ)) *
        Real.exp (-(θ * a)) := by
    calc 250 * G * Real.exp (9 / 2) * ((2 + a) ^ N * Real.exp (-(2 * θ * a))) * SB
        = (250 * G * Real.exp (9 / 2) * SB) * ((2 + a) ^ N * Real.exp (-(2 * θ * a))) := by ring
      _ ≤ (250 * G * Real.exp (9 / 2) * SB) *
          ((N.factorial : ℝ) / θ ^ N * Real.exp (2 * θ) * Real.exp (-(θ * a))) :=
          mul_le_mul_of_nonneg_left hE2 hc2
      _ = 250 * G * Real.exp (9 / 2) * SB * ((N.factorial : ℝ) / θ ^ N * Real.exp (2 * θ)) *
          Real.exp (-(θ * a)) := by ring
  have T3 : 250 * G * Real.exp M₀ * (Real.exp (-a) * SG) ≤
      250 * G * Real.exp M₀ * SG * Real.exp (-(θ * a)) := by
    calc 250 * G * Real.exp M₀ * (Real.exp (-a) * SG)
        = (250 * G * Real.exp M₀ * SG) * Real.exp (-a) := by ring
      _ ≤ (250 * G * Real.exp M₀ * SG) * Real.exp (-(θ * a)) :=
          mul_le_mul_of_nonneg_left hE1 hc3
      _ = 250 * G * Real.exp M₀ * SG * Real.exp (-(θ * a)) := by ring
  refine ⟨hSumT, ?_⟩
  rw [← hsplit]
  refine le_trans (add_le_add (hhead_sum.trans T1) (htail_sum.trans (add_le_add T2 T3))) (le_of_eq ?_)
  ring

end IndepTail

namespace IndepDeriv

/-- The envelope `cosh x · exp (-|sinh x|)` of the derivative of the holomorphic step on the real line. -/
def gW (x : ℝ) : ℝ := Real.cosh x * Real.exp (-|Real.sinh x|)

lemma gW_nonneg (x : ℝ) : 0 ≤ gW x :=
  mul_nonneg (Real.cosh_pos x).le (Real.exp_pos _).le

lemma gW_even (x : ℝ) : gW (-x) = gW x := by
  unfold gW
  rw [Real.cosh_neg, Real.sinh_neg, abs_neg]

lemma gW_le_one (x : ℝ) : gW x ≤ 1 := by
  unfold gW
  have hc : Real.cosh x ^ 2 = Real.sinh x ^ 2 + 1 := Real.cosh_sq x
  have h1 : Real.cosh x ≤ 1 + |Real.sinh x| := by
    have hs0 : 0 ≤ |Real.sinh x| := abs_nonneg _
    have hsq : |Real.sinh x| ^ 2 = Real.sinh x ^ 2 := sq_abs _
    nlinarith [Real.cosh_pos x]
  have h2 : 1 + |Real.sinh x| ≤ Real.exp (|Real.sinh x|) := by
    linarith [Real.add_one_le_exp (|Real.sinh x|)]
  have h3 : Real.cosh x * Real.exp (-|Real.sinh x|) ≤
      Real.exp (|Real.sinh x|) * Real.exp (-|Real.sinh x|) :=
    mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
  exact h3

/-- On `[0, ∞)` the envelope is antitone. -/
lemma gW_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : gW y ≤ gW x := by
  have hfun : ∀ t : ℝ, 0 ≤ t → gW t = Real.cosh t * Real.exp (-Real.sinh t) := by
    intro t ht
    unfold gW
    rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr ht)]
  have hanti : AntitoneOn (fun t : ℝ => Real.cosh t * Real.exp (-Real.sinh t)) (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (Continuous.continuousOn (by fun_prop))
    · exact (Differentiable.differentiableOn (by fun_prop))
    · intro t ht
      rw [interior_Ici] at ht
      have hd : HasDerivAt (fun t : ℝ => Real.cosh t * Real.exp (-Real.sinh t))
          (Real.sinh t * Real.exp (-Real.sinh t) +
            Real.cosh t * (Real.exp (-Real.sinh t) * (-Real.cosh t))) t :=
        (Real.hasDerivAt_cosh t).mul ((Real.hasDerivAt_sinh t).neg.exp)
      rw [hd.deriv]
      have hsq : Real.cosh t ^ 2 = Real.sinh t ^ 2 + 1 := Real.cosh_sq t
      have hE : 0 < Real.exp (-Real.sinh t) := Real.exp_pos _
      have hpoly : Real.sinh t - Real.cosh t ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (Real.sinh t - 1 / 2)]
      have : Real.sinh t * Real.exp (-Real.sinh t) +
          Real.cosh t * (Real.exp (-Real.sinh t) * (-Real.cosh t)) =
          Real.exp (-Real.sinh t) * (Real.sinh t - Real.cosh t ^ 2) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos hE.le hpoly
  have hx' : x ∈ Set.Ici (0 : ℝ) := hx
  have hy' : y ∈ Set.Ici (0 : ℝ) := hx.trans hxy
  rw [hfun x hx, hfun y (hx.trans hxy)]
  exact hanti hx' hy' hxy

/-- For `|y| ≤ 1/4` the envelope is at least `1/2`. -/
lemma gW_ge_half {y : ℝ} (hy : |y| ≤ 1 / 4) : 1 / 2 ≤ gW y := by
  have hb := abs_le.mp hy
  have hexp1 : 3 / 4 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hsinh : |Real.sinh y| ≤ 1 / 2 := by
    rw [Real.sinh_eq, abs_le]
    have h1 : 3 / 4 ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
    have h2 : Real.exp (-y) ≤ 4 / 3 := by
      have h4 : Real.exp (-y) * Real.exp y = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos y, Real.exp_pos (-y)]
    have h5 : Real.exp y ≤ 4 / 3 := by
      have h6 : Real.exp y * Real.exp (-y) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      nlinarith [Real.exp_pos y, Real.exp_pos (-y)]
    constructor <;> linarith
  have hcos : 1 ≤ Real.cosh y := Real.one_le_cosh y
  unfold gW
  have hE : 1 - |Real.sinh y| ≤ Real.exp (-|Real.sinh y|) := by
    linarith [Real.add_one_le_exp (-|Real.sinh y|)]
  have hEpos : 0 ≤ Real.exp (-|Real.sinh y|) := (Real.exp_pos _).le
  nlinarith [mul_le_mul_of_nonneg_right hcos hEpos]

/-- Uniform comparison on a window: for `|u - a| ≤ η ≤ 1/8` the envelope at `u - k` is dominated by the
envelopes at the two window ends. -/
lemma gW_window_le {a η u : ℝ} {k : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 8) (hu : |u - a| ≤ η) :
    gW (u - k) ≤ gW (a - η - k) + gW (a + η - k) := by
  have hl : -η ≤ u - a := (abs_le.mp hu).1
  have hr : u - a ≤ η := (abs_le.mp hu).2
  rcases le_or_gt 0 (a - η - k) with hα | hα
  · have h1 : gW (u - k) ≤ gW (a - η - k) := gW_anti hα (by linarith)
    linarith [gW_nonneg (a + η - k)]
  rcases le_or_gt (a + η - k) 0 with hβ | hβ
  · have h1 : gW (-(u - k)) ≤ gW (-(a + η - k)) := gW_anti (by linarith) (by linarith)
    rw [gW_even, gW_even] at h1
    linarith [gW_nonneg (a - η - k)]
  · have hα' : |a - η - k| ≤ 1 / 4 := by
      rw [abs_le]; constructor <;> linarith
    have hβ' : |a + η - k| ≤ 1 / 4 := by
      rw [abs_le]; constructor <;> linarith
    linarith [gW_ge_half hα', gW_ge_half hβ', gW_le_one (u - k)]

/-- Chain rule for the step along a line: the derivative of `s ↦ analyticStepC (v s - k)` is bounded by the
envelope at the real part of `v t - k`, times the derivative of `v`. -/
private lemma deriv_step_chain_bound {v : ℂ → ℂ} {v' t : ℂ} {k : ℕ} {L : ℝ}
    (hv : HasDerivAt v v' t) (him : |(v t).im| ≤ Real.pi / 4) (hL : ‖v'‖ ≤ L) :
    ‖deriv (fun s => analyticStepC (v s - (k : ℂ))) t‖ ≤
      250 * Real.cosh ((v t).re - k) * Real.exp (-|Real.sinh ((v t).re - k)|) * L := by
  have hw : |(v t - (k : ℂ)).im| ≤ Real.pi / 4 := by simpa using him
  have hden := analyticStepC_den_ne_zero hw
  have hstep : HasDerivAt analyticStepC (deriv analyticStepC (v t - (k : ℂ))) (v t - (k : ℂ)) :=
    (differentiableAt_analyticStepC hden).hasDerivAt
  have hcomp := hstep.comp t (hv.sub_const (k : ℂ))
  have hfun : (fun s => analyticStepC (v s - (k : ℂ))) = analyticStepC ∘ (fun s => v s - (k : ℂ)) := rfl
  rw [hfun, hcomp.deriv, norm_mul]
  have hb := norm_deriv_analyticStepC_le_cosh_exp hw
  have hre : (v t - (k : ℂ)).re = (v t).re - k := by simp
  rw [hre] at hb
  have hL0 : 0 ≤ ‖v'‖ := norm_nonneg _
  calc ‖deriv analyticStepC (v t - (k : ℂ))‖ * ‖v'‖
      ≤ (250 * Real.cosh ((v t).re - k) * Real.exp (-|Real.sinh ((v t).re - k)|)) * L :=
        mul_le_mul hb hL hL0 (by positivity)
    _ = 250 * Real.cosh ((v t).re - k) * Real.exp (-|Real.sinh ((v t).re - k)|) * L := rfl

end IndepDeriv

namespace IndepDeriv

/-- Along the line `s ↦ y + s • e` with `|s| ≤ r/2`, the conjugated point stays in the ball of radius `r`. -/
private lemma star_line_mem {d : ℕ} {x₀ y e : ComplexSpace d} {r : ℝ} {s : ℂ}
    (hy : ‖star y - x₀‖ < r / 2) (he : ‖e‖ ≤ 1) (hs : ‖s‖ ≤ r / 2) :
    ‖star (y + s • e) - x₀‖ < r := by
  have h1 : star (y + s • e) - x₀ = (star y - x₀) + star s • star e := by
    rw [star_add, star_smul]; abel
  rw [h1]
  have h2 : ‖star s • star e‖ ≤ r / 2 := by
    rw [norm_smul, norm_star, norm_star]
    calc ‖s‖ * ‖e‖ ≤ (r / 2) * 1 :=
          mul_le_mul hs he (norm_nonneg _) (by linarith [norm_nonneg (star y - x₀)])
      _ = r / 2 := mul_one _
  calc ‖(star y - x₀) + star s • star e‖ ≤ ‖star y - x₀‖ + ‖star s • star e‖ := norm_add_le _ _
    _ < r / 2 + r / 2 := by linarith
    _ = r := by ring

/-- The conjugated line function is differentiable at every `s` with `|s| ≤ r/2`. -/
private lemma star_line_differentiableAt {d : ℕ} {Z : ComplexSpace d → ℂ} {x₀ : ComplexSpace d} {r : ℝ}
    (hZa : AnalyticOnNhd ℂ Z (Metric.ball x₀ r)) {y e : ComplexSpace d}
    (hy : ‖star y - x₀‖ < r / 2) (he : ‖e‖ ≤ 1) {s : ℂ} (hs : ‖s‖ ≤ r / 2) :
    DifferentiableAt ℂ (fun s : ℂ => star (Z (star (y + s • e)))) s := by
  have hF : AnalyticOnNhd ℂ (fun z : ComplexSpace d => star (Z (star z)))
      {z | star z ∈ Metric.ball x₀ r} :=
    analyticOnNhd_star_comp_star hZa
  have hmem : y + s • e ∈ {z : ComplexSpace d | star z ∈ Metric.ball x₀ r} := by
    show star (y + s • e) ∈ Metric.ball x₀ r
    rw [Metric.mem_ball, dist_eq_norm]
    exact star_line_mem hy he hs
  have hline : DifferentiableAt ℂ (fun s : ℂ => y + s • e) s :=
    (differentiableAt_const y).add (differentiableAt_id.smul_const e)
  have hg : DifferentiableAt ℂ (fun z : ComplexSpace d => star (Z (star z)))
      ((fun s : ℂ => y + s • e) s) := (hF _ hmem).differentiableAt
  exact DifferentiableAt.comp (f := fun s : ℂ => y + s • e) (x := s) hg hline

/-- Cauchy estimate for the conjugated line function: on `|t| ≤ r/4` its derivative is at most
`(25/24) Z₀ / (r/4)`. -/
private lemma star_line_deriv_bound {d : ℕ} {Z : ComplexSpace d → ℂ} {x₀ : ComplexSpace d} {r Z₀ : ℝ}
    (hr : 0 < r) (hZa : AnalyticOnNhd ℂ Z (Metric.ball x₀ r)) (hZ₀ : ‖Z x₀‖ = Z₀)
    {δ : ℝ} (hδ : δ ≤ Z₀ / 24) (hZ : ∀ x ∈ Metric.ball x₀ r, ‖Z x - Z x₀‖ ≤ δ)
    {y e : ComplexSpace d} (hy : ‖star y - x₀‖ < r / 2) (he : ‖e‖ ≤ 1) {t : ℂ} (ht : ‖t‖ ≤ r / 4) :
    DifferentiableAt ℂ (fun s : ℂ => star (Z (star (y + s • e)))) t ∧
      ‖deriv (fun s : ℂ => star (Z (star (y + s • e)))) t‖ ≤ (25 / 24) * Z₀ / (r / 4) := by
  have hcl : ∀ s ∈ Metric.closedBall t (r / 4), ‖s‖ ≤ r / 2 := by
    intro s hs
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    calc ‖s‖ = ‖t + (s - t)‖ := by congr 1; ring
      _ ≤ ‖t‖ + ‖s - t‖ := norm_add_le _ _
      _ ≤ r / 2 := by linarith
  have hdOn : DifferentiableOn ℂ (fun s : ℂ => star (Z (star (y + s • e))))
      (closure (Metric.ball t (r / 4))) := by
    intro s hs
    have hs' : s ∈ Metric.closedBall t (r / 4) := Metric.closure_ball_subset_closedBall hs
    exact (star_line_differentiableAt hZa hy he (hcl s hs')).differentiableWithinAt
  have hC : ∀ z ∈ Metric.sphere t (r / 4),
      ‖(fun s : ℂ => star (Z (star (y + s • e)))) z‖ ≤ (25 / 24) * Z₀ := by
    intro z hz
    have hz' : z ∈ Metric.closedBall t (r / 4) := Metric.sphere_subset_closedBall hz
    have hzn := hcl z hz'
    have hm := star_line_mem hy he hzn
    have hZm : ‖Z (star (y + z • e)) - Z x₀‖ ≤ δ :=
      hZ _ (by rw [Metric.mem_ball, dist_eq_norm]; exact hm)
    show ‖star (Z (star (y + z • e)))‖ ≤ _
    rw [norm_star]
    have htri : ‖Z (star (y + z • e))‖ ≤ ‖Z x₀‖ + ‖Z (star (y + z • e)) - Z x₀‖ := by
      have := norm_add_le (Z (star (y + z • e)) - Z x₀) (Z x₀)
      rw [sub_add_cancel] at this
      linarith
    rw [hZ₀] at htri
    linarith
  have hcb := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : (0 : ℝ) < r / 4)
    (DifferentiableOn.diffContOnCl hdOn) hC
  have hdt : DifferentiableAt ℂ (fun s : ℂ => star (Z (star (y + s • e)))) t :=
    star_line_differentiableAt hZa hy he (hcl t (Metric.mem_closedBall_self (by positivity)))
  exact ⟨hdt, hcb⟩

end IndepDeriv


namespace IndepDeriv

private theorem cpow_half_sq' (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [one_div]
  exact Complex.cpow_ofNat_inv_pow w 2

/-- On `|s| ≤ r/2` the conjugated line function is within `Z₀/24` of its value at the centre `star (Z x₀)`. -/
private lemma star_line_close {d : ℕ} {Z : ComplexSpace d → ℂ} {x₀ : ComplexSpace d} {r δ : ℝ}
    (hZ : ∀ x ∈ Metric.ball x₀ r, ‖Z x - Z x₀‖ ≤ δ)
    {y e : ComplexSpace d} (hy : ‖star y - x₀‖ < r / 2) (he : ‖e‖ ≤ 1) {s : ℂ} (hs : ‖s‖ ≤ r / 2) :
    ‖star (Z (star (y + s • e))) - star (Z x₀)‖ ≤ δ := by
  have hm := star_line_mem hy he hs
  have hZm : ‖Z (star (y + s • e)) - Z x₀‖ ≤ δ :=
    hZ _ (by rw [Metric.mem_ball, dist_eq_norm]; exact hm)
  rw [← star_sub (Z (star (y + s • e))) (Z x₀), norm_star]
  exact hZm

/-- Along the line, the square root of `Z x · conj (Z (conj (y + s e)))` is differentiable on `|t| ≤ r/4`,
with derivative at most `3 Z₀ / r`. -/
private lemma sq_line_deriv_bound {d : ℕ} {Z : ComplexSpace d → ℂ} {x₀ : ComplexSpace d} {r Z₀ δ : ℝ}
    (hr : 0 < r) (hZ0 : 0 < Z₀) (hZa : AnalyticOnNhd ℂ Z (Metric.ball x₀ r)) (hZ₀ : ‖Z x₀‖ = Z₀)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ Z₀ / 24) (hZ : ∀ x ∈ Metric.ball x₀ r, ‖Z x - Z x₀‖ ≤ δ)
    {x y e : ComplexSpace d} (hx : x ∈ Metric.ball x₀ r) (hy : ‖star y - x₀‖ < r / 2) (he : ‖e‖ ≤ 1)
    {t : ℂ} (ht : ‖t‖ ≤ r / 4) :
    DifferentiableAt ℂ (fun s : ℂ => (Z x * star (Z (star (y + s • e)))) ^ (1 / 2 : ℂ)) t ∧
      ‖(Z x * star (Z (star (y + t • e)))) ^ (1 / 2 : ℂ) - (Z₀ : ℂ)‖ ≤ 3 * δ ∧
      ‖deriv (fun s : ℂ => (Z x * star (Z (star (y + s • e)))) ^ (1 / 2 : ℂ)) t‖ ≤ 3 * Z₀ / r := by
  obtain ⟨hh, hhb⟩ := star_line_deriv_bound hr hZa hZ₀ hδ hZ hy he ht
  have htr : ‖t‖ ≤ r / 2 := by linarith
  have hclose := star_line_close hZ hy he htr
  have hζζ : Z x₀ * star (Z x₀) = (Z₀ : ℂ) ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hZ₀]
    push_cast
    ring
  have hstarζ : ‖star (Z x₀)‖ = Z₀ := by rw [norm_star, hZ₀]
  have hht : ‖star (Z (star (y + t • e))) - star (Z x₀)‖ ≤ δ := hclose
  have hhn : ‖star (Z (star (y + t • e)))‖ ≤ (25 / 24) * Z₀ := by
    have h1 : ‖star (Z (star (y + t • e)))‖ ≤
        ‖star (Z (star (y + t • e))) - star (Z x₀)‖ + ‖star (Z x₀)‖ := by
      have h3 := norm_add_le (star (Z (star (y + t • e))) - star (Z x₀)) (star (Z x₀))
      rwa [sub_add_cancel] at h3
    linarith
  have hZxn : ‖Z x‖ ≤ (25 / 24) * Z₀ := by
    have h1 : ‖Z x‖ ≤ ‖Z x - Z x₀‖ + ‖Z x₀‖ := by
      have h2 : Z x = (Z x - Z x₀) + Z x₀ := by ring
      calc ‖Z x‖ = ‖(Z x - Z x₀) + Z x₀‖ := by rw [← h2]
        _ ≤ ‖Z x - Z x₀‖ + ‖Z x₀‖ := norm_add_le _ _
    have h3 := hZ x hx
    linarith
  have hA' : ‖Z x * star (Z (star (y + t • e))) - (Z₀ : ℂ) ^ 2‖ ≤ (49 / 24) * δ * Z₀ := by
    have hid : Z x * star (Z (star (y + t • e))) - (Z₀ : ℂ) ^ 2 =
        (Z x - Z x₀) * star (Z (star (y + t • e))) +
          Z x₀ * (star (Z (star (y + t • e))) - star (Z x₀)) := by
      rw [← hζζ]
      ring
    rw [hid]
    have h1 : ‖(Z x - Z x₀) * star (Z (star (y + t • e)))‖ ≤ δ * ((25 / 24) * Z₀) := by
      rw [norm_mul]
      exact mul_le_mul (hZ x hx) hhn (norm_nonneg _) hδ0
    have h2 : ‖Z x₀ * (star (Z (star (y + t • e))) - star (Z x₀))‖ ≤ Z₀ * δ := by
      rw [norm_mul, hZ₀]
      exact mul_le_mul_of_nonneg_left hht hZ0.le
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ δ * ((25 / 24) * Z₀) + Z₀ * δ := add_le_add h1 h2
      _ = (49 / 24) * δ * Z₀ := by ring
  have hA : ‖Z x * star (Z (star (y + t • e))) - (Z₀ : ℂ) ^ 2‖ ≤ 49 / 576 * Z₀ ^ 2 :=
    hA'.trans (by nlinarith)
  have hsq3 : ‖(Z x * star (Z (star (y + t • e)))) ^ (1 / 2 : ℂ) - (Z₀ : ℂ)‖ ≤ 3 * δ := by
    have h1 := norm_cpow_half_sub_le (Z x * star (Z (star (y + t • e)))) hZ0
    have h6 : ‖Z x * star (Z (star (y + t • e))) - (Z₀ : ℂ) ^ 2‖ / Z₀ ≤ 3 * δ := by
      rw [div_le_iff₀ hZ0]
      nlinarith [hA', hδ0]
    exact h1.trans h6
  have hre : 0 < (Z x * star (Z (star (y + t • e)))).re := by
    have h1 := Complex.abs_re_le_norm (Z x * star (Z (star (y + t • e))) - (Z₀ : ℂ) ^ 2)
    have h2 : (Z x * star (Z (star (y + t • e))) - (Z₀ : ℂ) ^ 2).re =
        (Z x * star (Z (star (y + t • e)))).re - Z₀ ^ 2 := by
      rw [Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [h2] at h1
    have h3 := (abs_le.mp (h1.trans hA)).1
    nlinarith [sq_nonneg Z₀]
  have hslit : Z x * star (Z (star (y + t • e))) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hwdiff : DifferentiableAt ℂ (fun s : ℂ => Z x * star (Z (star (y + s • e)))) t :=
    hh.const_mul (Z x)
  have hsqd : DifferentiableAt ℂ (fun s : ℂ => (Z x * star (Z (star (y + s • e)))) ^ (1 / 2 : ℂ)) t :=
    hwdiff.cpow_const hslit
  refine ⟨hsqd, hsq3, ?_⟩
  set D := deriv (fun s : ℂ => (Z x * star (Z (star (y + s • e)))) ^ (1 / 2 : ℂ)) t with hDdef
  set sqv := (Z x * star (Z (star (y + t • e)))) ^ (1 / 2 : ℂ) with hsqvdef
  have hsqHD : HasDerivAt (fun s : ℂ => (Z x * star (Z (star (y + s • e)))) ^ (1 / 2 : ℂ)) D t :=
    hsqd.hasDerivAt
  have hpowHD : HasDerivAt (fun s : ℂ => (Z x * star (Z (star (y + s • e)))) ^ (1 / 2 : ℂ) *
      (Z x * star (Z (star (y + s • e)))) ^ (1 / 2 : ℂ))
      (D * sqv + sqv * D) t := hsqHD.mul hsqHD
  have hfun : (fun s : ℂ => (Z x * star (Z (star (y + s • e)))) ^ (1 / 2 : ℂ) *
      (Z x * star (Z (star (y + s • e)))) ^ (1 / 2 : ℂ)) =
      fun s : ℂ => Z x * star (Z (star (y + s • e))) := by
    funext s
    rw [← pow_two]
    exact cpow_half_sq' _
  rw [hfun] at hpowHD
  have hwHD : HasDerivAt (fun s : ℂ => Z x * star (Z (star (y + s • e))))
      (Z x * deriv (fun s : ℂ => star (Z (star (y + s • e)))) t) t :=
    (hh.hasDerivAt).const_mul (Z x)
  have heq := hpowHD.unique hwHD
  have heq' : 2 * sqv * D = Z x * deriv (fun s : ℂ => star (Z (star (y + s • e)))) t := by
    rw [← heq]
    ring
  -- lower bound for the modulus of the square root
  have hsqn : (527 / 576) * Z₀ ≤ ‖sqv‖ := by
    have h1 := norm_cpow_half_sub_le (Z x * star (Z (star (y + t • e)))) hZ0
    have h2 : ‖Z x * star (Z (star (y + t • e))) - (Z₀ : ℂ) ^ 2‖ / Z₀ ≤ 49 / 576 * Z₀ := by
      rw [div_le_iff₀ hZ0]
      nlinarith [hA]
    have h3 : ‖(Z₀ : ℂ)‖ = Z₀ := by simp [abs_of_pos hZ0]
    have h4 := norm_sub_norm_le (Z₀ : ℂ) sqv
    rw [h3, norm_sub_rev] at h4
    have h5 : ‖sqv - (Z₀ : ℂ)‖ ≤ 49 / 576 * Z₀ := h1.trans h2
    linarith
  -- the final estimate
  have hnorm : 2 * ‖sqv‖ * ‖D‖ = ‖Z x‖ * ‖deriv (fun s : ℂ => star (Z (star (y + s • e)))) t‖ := by
    have := congrArg (fun z => ‖z‖) heq'
    simp only [norm_mul] at this
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2] at this
    linarith
  have hh' : ‖deriv (fun s : ℂ => star (Z (star (y + s • e)))) t‖ * (r / 4) ≤ (25 / 24) * Z₀ :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < r / 4)).mp hhb
  have hDr : ‖D‖ * r ≤ 3 * Z₀ := by
    have hprod : ‖Z x‖ * (‖deriv (fun s : ℂ => star (Z (star (y + s • e)))) t‖ * (r / 4)) ≤
        (25 / 24) * Z₀ * ((25 / 24) * Z₀) :=
      mul_le_mul hZxn hh' (by positivity) (by positivity)
    have hkey : (527 / 288) * Z₀ * (‖D‖ * r / 4) ≤ (625 / 576) * Z₀ ^ 2 := by
      have h1 : 2 * ‖sqv‖ * (‖D‖ * r / 4) ≥ (527 / 288) * Z₀ * (‖D‖ * r / 4) := by
        have hDnn : 0 ≤ ‖D‖ * r / 4 := by positivity
        nlinarith [hsqn, hDnn]
      have h2 : 2 * ‖sqv‖ * (‖D‖ * r / 4) = ‖Z x‖ * (‖deriv (fun s : ℂ => star (Z (star (y + s • e)))) t‖ * (r / 4)) := by
        calc _ = (2 * ‖sqv‖ * ‖D‖) * (r / 4) := by ring
          _ = (‖Z x‖ * ‖deriv (fun s : ℂ => star (Z (star (y + s • e)))) t‖) * (r / 4) := by rw [hnorm]
          _ = _ := by ring
      nlinarith [h1, h2, hprod]
    nlinarith [hkey, hZ0]
  exact (le_div_iff₀ hr).mpr hDr

end IndepDeriv

namespace IndepDeriv

/-- Series of analytic steps along a line: if the terms are dominated on a disc by a summable majorant `u`, their
derivatives by `C k`, and `‖E k‖ ≤ β k` with `∑ β C` summable, then the derivative at the centre is at most
`∑ β k * C k` (Cauchy estimate for the difference of the sum with its value at the centre). -/
private theorem series_line_deriv_le {vL : ℂ → ℂ} {E : ℕ → ℂ} {β C u : ℕ → ℝ} {R₁ : ℝ} (hR₁ : 0 < R₁)
    (hdiff : ∀ k : ℕ, ∀ t : ℂ, ‖t‖ < R₁ → DifferentiableAt ℂ (fun s => analyticStepC (vL s - (k : ℂ))) t)
    (hC : ∀ k : ℕ, ∀ t : ℂ, ‖t‖ < R₁ → ‖deriv (fun s => analyticStepC (vL s - (k : ℂ))) t‖ ≤ C k)
    (hu : Summable u)
    (hu_bd : ∀ k : ℕ, ∀ t : ℂ, ‖t‖ < R₁ → ‖analyticStepC (vL t - (k : ℂ))‖ * ‖E k‖ ≤ u k)
    (hβ : ∀ k : ℕ, ‖E k‖ ≤ β k) (hCβ : Summable (fun k : ℕ => β k * C k)) :
    ‖deriv (fun s : ℂ => ∑' k : ℕ, analyticStepC (vL s - (k : ℂ)) * E k) 0‖ ≤ ∑' k : ℕ, β k * C k := by
  have hterm_bound : ∀ k : ℕ, ∀ t : ℂ, ‖t‖ < R₁ →
      ‖analyticStepC (vL t - (k : ℂ)) * E k‖ ≤ u k := by
    intro k t ht
    rw [norm_mul]
    exact hu_bd k t ht
  have hball : ∀ t : ℂ, ‖t‖ < R₁ → t ∈ Metric.ball (0 : ℂ) R₁ := fun t ht => by
    rw [Metric.mem_ball, dist_zero_right]; exact ht
  have hfA : ∀ k : ℕ, AnalyticOnNhd ℂ (fun s : ℂ => analyticStepC (vL s - (k : ℂ)) * E k)
      (Metric.ball (0 : ℂ) R₁) := fun k => by
    have hd : DifferentiableOn ℂ (fun s : ℂ => analyticStepC (vL s - (k : ℂ)) * E k)
        (Metric.ball (0 : ℂ) R₁) := fun t ht =>
      ((hdiff k t (by simpa [dist_zero_right] using ht)).mul_const (E k)).differentiableWithinAt
    exact hd.analyticOnNhd Metric.isOpen_ball
  have hFd : DifferentiableOn ℂ (fun s : ℂ => ∑' k : ℕ, analyticStepC (vL s - (k : ℂ)) * E k)
      (Metric.ball (0 : ℂ) R₁) :=
    (analyticOnNhd_tsum_of_bound Metric.isOpen_ball
      (f := fun k s => analyticStepC (vL s - (k : ℂ)) * E k) hfA hu
      (fun k t ht => hterm_bound k t (by simpa [dist_zero_right] using ht))).differentiableOn
  set R := R₁ / 2 with hRdef
  have hRpos : 0 < R := by positivity
  have hRlt : R < R₁ := by linarith
  have h0in : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R₁ := by
    rw [Metric.mem_ball, dist_zero_right, norm_zero]
    exact hR₁
  have hstep : ∀ k : ℕ, ∀ z : ℂ, ‖z‖ ≤ R →
      ‖analyticStepC (vL z - (k : ℂ)) - analyticStepC (vL 0 - (k : ℂ))‖ ≤ C k * ‖z‖ := by
    intro k z hz
    have hzin : z ∈ Metric.ball (0 : ℂ) R₁ := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have key := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun s : ℂ => analyticStepC (vL s - (k : ℂ)))
      (s := Metric.ball (0 : ℂ) R₁) (C := C k)
      (fun t ht => hdiff k t (by simpa [dist_zero_right] using ht))
      (fun t ht => hC k t (by simpa [dist_zero_right] using ht))
      (convex_ball _ _) h0in hzin
    simpa using key
  have hdiff_series : ∀ z : ℂ, ‖z‖ ≤ R →
      ‖(∑' k : ℕ, analyticStepC (vL z - (k : ℂ)) * E k) -
          (∑' k : ℕ, analyticStepC (vL 0 - (k : ℂ)) * E k)‖ ≤
        (∑' k : ℕ, β k * C k) * ‖z‖ := by
    intro z hz
    have hzin : ‖z‖ < R₁ := by linarith
    have hs_z : Summable (fun k : ℕ => analyticStepC (vL z - (k : ℂ)) * E k) :=
      Summable.of_norm_bounded hu (fun k => hterm_bound k z hzin)
    have hs_0 : Summable (fun k : ℕ => analyticStepC (vL 0 - (k : ℂ)) * E k) :=
      Summable.of_norm_bounded hu (fun k => hterm_bound k 0 (by simpa using hR₁))
    have hdiff_pt : ∀ k : ℕ,
        ‖analyticStepC (vL z - (k : ℂ)) * E k - analyticStepC (vL 0 - (k : ℂ)) * E k‖ ≤
          β k * C k * ‖z‖ := by
      intro k
      rw [← sub_mul, norm_mul]
      have h1 := hstep k z hz
      have h2 := hβ k
      have hCnn : 0 ≤ C k := (norm_nonneg _).trans (hC k 0 (by simpa using hR₁))
      calc ‖analyticStepC (vL z - (k : ℂ)) - analyticStepC (vL 0 - (k : ℂ))‖ * ‖E k‖
          ≤ (C k * ‖z‖) * β k :=
            mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hCnn (norm_nonneg _))
        _ = β k * C k * ‖z‖ := by ring
    have hsum_norm : Summable (fun k : ℕ => β k * C k * ‖z‖) := hCβ.mul_right _
    rw [← Summable.tsum_sub hs_z hs_0]
    calc ‖∑' k : ℕ, (analyticStepC (vL z - (k : ℂ)) * E k - analyticStepC (vL 0 - (k : ℂ)) * E k)‖
        ≤ ∑' k : ℕ, β k * C k * ‖z‖ :=
          (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun k => norm_nonneg _) hdiff_pt
            hsum_norm)).trans (Summable.tsum_le_tsum (fun k => hdiff_pt k)
              (Summable.of_nonneg_of_le (fun k => norm_nonneg _) hdiff_pt hsum_norm) hsum_norm)
      _ = (∑' k : ℕ, β k * C k) * ‖z‖ := by rw [tsum_mul_right]
  have hcl : closure (Metric.ball (0 : ℂ) R) ⊆ Metric.ball (0 : ℂ) R₁ :=
    (Metric.closure_ball_subset_closedBall).trans (Metric.closedBall_subset_ball hRlt)
  have hdiffCont : DiffContOnCl ℂ (fun s : ℂ =>
      (∑' k : ℕ, analyticStepC (vL s - (k : ℂ)) * E k) -
        (∑' k : ℕ, analyticStepC (vL 0 - (k : ℂ)) * E k))
      (Metric.ball (0 : ℂ) R) := by
    have hball' : Metric.ball (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) R₁ := Metric.ball_subset_ball hRlt.le
    exact ⟨(hFd.mono hball').sub_const _, (hFd.continuousOn.mono hcl).sub continuousOn_const⟩
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) R,
      ‖(∑' k : ℕ, analyticStepC (vL z - (k : ℂ)) * E k) -
          (∑' k : ℕ, analyticStepC (vL 0 - (k : ℂ)) * E k)‖ ≤
        (∑' k : ℕ, β k * C k) * R := by
    intro z hz
    have hz' : ‖z‖ = R := by simpa using hz
    have h := hdiff_series z hz'.le
    rw [hz'] at h
    exact h
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hRpos hdiffCont hbound
  rw [deriv_sub_const] at hc
  rwa [mul_div_assoc, div_self hRpos.ne', mul_one] at hc

end IndepDeriv

namespace IndepDeriv

set_option maxHeartbeats 4000000 in
/-- The derivative along the line `s ↦ (x, y + s e)` of the polarized series with fixed extractions `E k x`
is bounded by `500 Ct S (3 p A₀ Z₀ / r) exp (-c p A₀ Z₀ / 2)`, where `S, c` come from the tail estimate
(`htail`), the extractions satisfy the per-degree bound `hE`, and the radius is `r`. -/
private theorem line_series_deriv_bound {d : ℕ} (N : ℕ) {G p η A₀ Ct S c : ℝ}
    (hG : 0 < G) (hp : 0 < p) (hA₀ : 0 < A₀) (hη : 0 < η) (hc : 0 < c) (hCt : 0 ≤ Ct)
    (htail : ∀ (Λ a : ℝ) (w : ℕ → ℝ), A₀ * η ≤ Λ → 0 ≤ a → a ≤ 9 / 8 * p * Λ →
      (∀ n : ℕ, 0 ≤ w n ∧ w n ≤ 250 * Real.cosh (a - n) * Real.exp (-|Real.sinh (a - n)|)) →
      Summable (IndepTail.tailTerm N G Λ w) ∧
        ∑' n : ℕ, IndepTail.tailTerm N G Λ w n ≤ S * Real.exp (-(c * a)))
    {Z : ComplexSpace d → ℂ} {x₀ : ComplexSpace d} {r Z₀ δ : ℝ} (hr : 0 < r) (hZ0 : 0 < Z₀)
    (hZa : AnalyticOnNhd ℂ Z (Metric.ball x₀ r)) (hZ₀ : ‖Z x₀‖ = Z₀) (hδ0 : 0 ≤ δ) (hδ : δ ≤ Z₀ / 24)
    (hZ : ∀ x ∈ Metric.ball x₀ r, ‖Z x - Z x₀‖ ≤ δ)
    (hstrip : 3 * p * A₀ * δ ≤ Real.pi / 4) (hηZ : η ≤ Z₀)
    {x y e : ComplexSpace d} (hx : x ∈ Metric.ball x₀ r) (hy : ‖star y - x₀‖ < r / 2) (he : ‖e‖ ≤ 1)
    (E : ℕ → ComplexSpace d → ℂ)
    (hE : ∀ x' ∈ Metric.ball x₀ r, ∀ k : ℕ, ‖E k x'‖ ≤
      Ct * ((1 + (k : ℝ)) ^ N * G ^ (k + 1) * (k.factorial : ℝ) * (2 / (115 / 96 * A₀ * Z₀)) ^ k)) :
    ‖deriv (fun s : ℂ => ∑' k : ℕ, analyticStepC ((p : ℂ) *
        ((A₀ : ℂ) * (Z x * star (Z (star (y + s • e)))) ^ (1 / 2 : ℂ)) - (k : ℂ)) * E k x) 0‖ ≤
      500 * Ct * S * (3 * p * A₀ * Z₀ / r) * Real.exp (-(c * (p * A₀ * Z₀ / 2))) := by
  classical
  have hΛpos : 0 < 115 / 96 * A₀ * Z₀ := by positivity
  set Λ : ℝ := 115 / 96 * A₀ * Z₀ with hΛdef
  set L : ℝ := 3 * p * A₀ * Z₀ / r with hLdef
  have hLpos : 0 < L := by rw [hLdef]; positivity
  have hpA : 0 < p * A₀ := mul_pos hp hA₀
  have hQ : 0 < p * A₀ * Z₀ := by positivity
  set ρ0 : ℝ := ((fun s : ℂ => (p : ℂ) * ((A₀ : ℂ) * (Z x * star (Z (star (y + s • e)))) ^ (1 / 2 : ℂ))) 0).re
    with hρ0def
  set vL : ℂ → ℂ := fun s => (p : ℂ) * ((A₀ : ℂ) * (Z x * star (Z (star (y + s • e)))) ^ (1 / 2 : ℂ))
    with hvLdef
  -- square-root data on the disc
  have hsq : ∀ t : ℂ, ‖t‖ ≤ r / 4 → DifferentiableAt ℂ
      (fun s : ℂ => (Z x * star (Z (star (y + s • e)))) ^ (1 / 2 : ℂ)) t ∧
      ‖(Z x * star (Z (star (y + t • e)))) ^ (1 / 2 : ℂ) - (Z₀ : ℂ)‖ ≤ 3 * δ ∧
      ‖deriv (fun s : ℂ => (Z x * star (Z (star (y + s • e)))) ^ (1 / 2 : ℂ)) t‖ ≤ 3 * Z₀ / r :=
    fun t ht => sq_line_deriv_bound hr hZ0 hZa hZ₀ hδ0 hδ hZ hx hy he ht
  have hvd : ∀ t : ℂ, ‖t‖ ≤ r / 4 → HasDerivAt vL
      ((p : ℂ) * ((A₀ : ℂ) * deriv (fun s : ℂ => (Z x * star (Z (star (y + s • e)))) ^ (1 / 2 : ℂ)) t)) t := by
    intro t ht
    obtain ⟨h1, -, -⟩ := hsq t ht
    exact ((h1.hasDerivAt).const_mul (A₀ : ℂ)).const_mul (p : ℂ)
  have hLbd : ∀ t : ℂ, ‖t‖ ≤ r / 4 →
      ‖(p : ℂ) * ((A₀ : ℂ) * deriv (fun s : ℂ => (Z x * star (Z (star (y + s • e)))) ^ (1 / 2 : ℂ)) t)‖ ≤ L := by
    intro t ht
    obtain ⟨-, -, h3⟩ := hsq t ht
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp.le,
      Real.norm_of_nonneg hA₀.le]
    have h4 : p * (A₀ * ‖deriv (fun s : ℂ => (Z x * star (Z (star (y + s • e)))) ^ (1 / 2 : ℂ)) t‖) ≤
        p * (A₀ * (3 * Z₀ / r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hA₀.le) hp.le
    refine h4.trans (le_of_eq ?_)
    rw [hLdef]
    ring
  -- imaginary part on the disc
  have him : ∀ t : ℂ, ‖t‖ ≤ r / 4 → |(vL t).im| ≤ Real.pi / 4 := by
    intro t ht
    obtain ⟨-, h2, -⟩ := hsq t ht
    have h3 : |((Z x * star (Z (star (y + t • e)))) ^ (1 / 2 : ℂ)).im| ≤ 3 * δ := by
      have h4 := Complex.abs_im_le_norm ((Z x * star (Z (star (y + t • e)))) ^ (1 / 2 : ℂ) - (Z₀ : ℂ))
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h4
      linarith
    have h5 : (vL t).im = (p * A₀ : ℝ) * ((Z x * star (Z (star (y + t • e)))) ^ (1 / 2 : ℂ)).im := by
      simp only [hvLdef, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        zero_add, Complex.mul_re, mul_zero, sub_zero]
      ring
    rw [h5, abs_mul, abs_of_pos hpA]
    have h6 : p * A₀ * |((Z x * star (Z (star (y + t • e)))) ^ (1 / 2 : ℂ)).im| ≤ p * A₀ * (3 * δ) :=
      mul_le_mul_of_nonneg_left h3 hpA.le
    linarith [hstrip]
  -- radius of the disc, the window size η₀ = L R₁
  set R₁ : ℝ := min (r / 4) (min ((1 / 8) / L) ((p * A₀ * Z₀ / 5) / L)) with hR₁def
  have hR₁pos : 0 < R₁ := by
    rw [hR₁def]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hR₁le : R₁ ≤ r / 4 := min_le_left _ _
  have hR₁8 : R₁ ≤ (1 / 8) / L := (min_le_right _ _).trans (min_le_left _ _)
  have hR₁5 : R₁ ≤ (p * A₀ * Z₀ / 5) / L := (min_le_right _ _).trans (min_le_right _ _)
  have hLne : L ≠ 0 := hLpos.ne'
  set η₀ : ℝ := L * R₁ with hη₀def
  have hη₀0 : 0 ≤ η₀ := by rw [hη₀def]; positivity
  have hη₀8 : η₀ ≤ 1 / 8 := by
    have h := mul_le_mul_of_nonneg_left hR₁8 hLpos.le
    have h2 : L * ((1 / 8) / L) = 1 / 8 := by field_simp
    linarith
  have hη₀5 : η₀ ≤ p * A₀ * Z₀ / 5 := by
    have h := mul_le_mul_of_nonneg_left hR₁5 hLpos.le
    have h2 : L * ((p * A₀ * Z₀ / 5) / L) = p * A₀ * Z₀ / 5 := by field_simp
    linarith
  -- the real part of `v` on the disc and at the centre
  have hre5 : ∀ t : ℂ, (vL t).re = (p * A₀ : ℝ) *
      ((Z x * star (Z (star (y + t • e)))) ^ (1 / 2 : ℂ)).re := by
    intro t
    simp only [hvLdef, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero,
      add_zero, zero_sub, Complex.mul_im]
    ring
  have hre_bd : ∀ t : ℂ, ‖t‖ ≤ r / 4 → |((Z x * star (Z (star (y + t • e)))) ^ (1 / 2 : ℂ)).re - Z₀| ≤ 3 * δ := by
    intro t ht
    obtain ⟨-, h2, -⟩ := hsq t ht
    have h4 := Complex.abs_re_le_norm ((Z x * star (Z (star (y + t • e)))) ^ (1 / 2 : ℂ) - (Z₀ : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at h4
    linarith
  have hρbd := hre_bd 0 (by simpa using (by positivity : (0 : ℝ) ≤ r / 4))
  have hρ0eq : ρ0 = (vL 0).re := rfl
  have hρlo : (7 / 8) * (p * A₀ * Z₀) ≤ ρ0 := by
    rw [hρ0eq, hre5 0]
    have h1 := (abs_le.mp hρbd).1
    have h2 : (7 / 8) * Z₀ ≤ Z₀ - 3 * δ := by linarith
    have h3 : (p * A₀) * ((7 / 8) * Z₀) ≤ (p * A₀) * (((Z x * star (Z (star (y + (0:ℂ) • e)))) ^ (1 / 2 : ℂ)).re) := by
      apply mul_le_mul_of_nonneg_left _ hpA.le
      linarith
    linarith [h3]
  have hρhi : ρ0 ≤ (9 / 8) * (p * A₀ * Z₀) := by
    rw [hρ0eq, hre5 0]
    have h1 := (abs_le.mp hρbd).2
    have h2 : ((Z x * star (Z (star (y + (0:ℂ) • e)))) ^ (1 / 2 : ℂ)).re ≤ (9 / 8) * Z₀ := by linarith
    have h3 : (p * A₀) * (((Z x * star (Z (star (y + (0:ℂ) • e)))) ^ (1 / 2 : ℂ)).re) ≤ (p * A₀) * ((9 / 8) * Z₀) :=
      mul_le_mul_of_nonneg_left h2 hpA.le
    linarith [h3]
  -- the window
  have hwin : ∀ t : ℂ, ‖t‖ < R₁ → |(vL t).re - ρ0| ≤ η₀ := by
    intro t ht
    have hdiffv : ∀ s ∈ Metric.ball (0 : ℂ) R₁, DifferentiableAt ℂ vL s := by
      intro s hs
      rw [Metric.mem_ball, dist_zero_right] at hs
      exact (hvd s (by linarith)).differentiableAt
    have hderivv : ∀ s ∈ Metric.ball (0 : ℂ) R₁, ‖deriv vL s‖ ≤ L := by
      intro s hs
      rw [Metric.mem_ball, dist_zero_right] at hs
      rw [(hvd s (by linarith)).deriv]
      exact hLbd s (by linarith)
    have key := Convex.norm_image_sub_le_of_norm_deriv_le (f := vL) (s := Metric.ball (0 : ℂ) R₁) (C := L)
      hdiffv hderivv (convex_ball _ _) (Metric.mem_ball_self hR₁pos)
      (by rw [Metric.mem_ball, dist_zero_right]; exact ht)
    rw [sub_zero] at key
    have hnorm : ‖t‖ ≤ R₁ := ht.le
    have h1 : |(vL t).re - (vL 0).re| ≤ ‖vL t - vL 0‖ := by
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have h2 : L * ‖t‖ ≤ L * R₁ := mul_le_mul_of_nonneg_left hnorm hLpos.le
    rw [hρ0eq]
    rw [hη₀def]
    have h3 := le_trans h1 (le_trans key h2)
    exact h3
  -- the window ends and the tail estimates
  have hΛ' : A₀ * η ≤ 115 / 96 * A₀ * Z₀ := by
    have h := mul_le_mul_of_nonneg_left hηZ hA₀.le
    have h2 : A₀ * Z₀ ≤ 115 / 96 * A₀ * Z₀ := by nlinarith [mul_pos hA₀ hZ0]
    linarith
  have hpΛ : p * (115 / 96 * A₀ * Z₀) = 115 / 96 * (p * A₀ * Z₀) := by ring
  have hap0 : 0 ≤ ρ0 + η₀ := by linarith
  have ham0 : 0 ≤ ρ0 - η₀ := by linarith
  have hΛU : 9 / 8 * p * (115 / 96 * A₀ * Z₀) = (1035 / 768) * (p * A₀ * Z₀) := by ring
  have hapU : ρ0 + η₀ ≤ 9 / 8 * p * (115 / 96 * A₀ * Z₀) := by
    rw [hΛU]
    linarith
  have hamU : ρ0 - η₀ ≤ 9 / 8 * p * (115 / 96 * A₀ * Z₀) := by
    rw [hΛU]
    linarith
  have gW_le_250 : ∀ x : ℝ, gW x ≤ 250 * Real.cosh x * Real.exp (-|Real.sinh x|) := by
    intro x
    unfold gW
    have h1 := Real.cosh_pos x
    have h2 := Real.exp_pos (-|Real.sinh x|)
    nlinarith [mul_pos h1 h2]
  have hwM : ∀ n : ℕ, 0 ≤ gW (ρ0 - η₀ - n) ∧ gW (ρ0 - η₀ - n) ≤ 250 * Real.cosh (ρ0 - η₀ - n) * Real.exp (-|Real.sinh (ρ0 - η₀ - n)|) :=
    fun n => ⟨gW_nonneg _, gW_le_250 _⟩
  have hwP : ∀ n : ℕ, 0 ≤ gW (ρ0 + η₀ - n) ∧ gW (ρ0 + η₀ - n) ≤ 250 * Real.cosh (ρ0 + η₀ - n) * Real.exp (-|Real.sinh (ρ0 + η₀ - n)|) :=
    fun n => ⟨gW_nonneg _, gW_le_250 _⟩
  obtain ⟨hsumM, htM⟩ := htail Λ (ρ0 - η₀) (fun n => gW (ρ0 - η₀ - n)) hΛ' ham0 hamU hwM
  obtain ⟨hsumP, htP⟩ := htail Λ (ρ0 + η₀) (fun n => gW (ρ0 + η₀ - n)) hΛ' hap0 hapU hwP
  -- the per-degree envelope, the derivative weights and the majorant
  set Tk : ℕ → ℝ := fun k => (1 + (k : ℝ)) ^ N * G ^ (k + 1) * (k.factorial : ℝ) * (2 / Λ) ^ k with hTkdef
  set β : ℕ → ℝ := fun k => Ct * Tk k with hβdef
  have hβ0 : ∀ k, 0 ≤ β k := by
    intro k
    rw [hβdef]
    have : 0 ≤ Tk k := by rw [hTkdef]; positivity
    exact mul_nonneg hCt this
  have hβE : ∀ k : ℕ, ‖E k x‖ ≤ β k := fun k => hE x hx k
  set C : ℕ → ℝ := fun k => 250 * L * (gW (ρ0 - η₀ - k) + gW (ρ0 + η₀ - k)) with hCdef
  have hCβ : Summable (fun k : ℕ => β k * C k) := by
    refine ((hsumM.add hsumP).mul_left (250 * L * Ct)).congr (fun k => ?_)
    simp only [hβdef, hCdef, hTkdef, IndepTail.tailTerm, Pi.add_apply]
    ring
  set M : ℕ → ℝ := fun k => if ρ0 + η₀ ≤ (k : ℝ) then 2 * Real.exp (Real.sqrt 2 * Real.sinh (ρ0 + η₀ - k)) else 2
    with hMdef
  have hM0 : ∀ k, 0 ≤ M k := by
    intro k
    simp only [hMdef]
    split_ifs
    · exact mul_nonneg (by norm_num) (Real.exp_pos _).le
    · norm_num
  set u : ℕ → ℝ := fun k => β k * M k with hudef
  have hu_sum : Summable u := by
    set wt : ℕ → ℝ := fun n => if ρ0 + η₀ ≤ (n : ℝ) then 2 * Real.exp (Real.sqrt 2 * Real.sinh (ρ0 + η₀ - n)) else 0
      with hwtdef
    have hwt : ∀ n : ℕ, 0 ≤ wt n ∧ wt n ≤ 250 * Real.cosh (ρ0 + η₀ - n) * Real.exp (-|Real.sinh (ρ0 + η₀ - n)|) := by
      intro n
      simp only [hwtdef]
      split_ifs with hn
      · have hs : Real.sinh (ρ0 + η₀ - n) ≤ 0 := Real.sinh_nonpos_iff.mpr (by linarith)
        have habs : -|Real.sinh (ρ0 + η₀ - n)| = Real.sinh (ρ0 + η₀ - n) := by
          rw [abs_of_nonpos hs]; ring
        have hsq1 : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]
          exact Real.sqrt_le_sqrt (by norm_num)
        have hle1 : Real.sqrt 2 * Real.sinh (ρ0 + η₀ - n) ≤ Real.sinh (ρ0 + η₀ - n) := by nlinarith
        have hexp : Real.exp (Real.sqrt 2 * Real.sinh (ρ0 + η₀ - n)) ≤
            Real.exp (-|Real.sinh (ρ0 + η₀ - n)|) := by
          rw [habs]; exact Real.exp_le_exp.mpr hle1
        have hcosh : (1 : ℝ) ≤ Real.cosh (ρ0 + η₀ - n) := Real.one_le_cosh _
        have hE0 : 0 ≤ Real.exp (-|Real.sinh (ρ0 + η₀ - n)|) := (Real.exp_pos _).le
        have h2 : 2 * Real.exp (-|Real.sinh (ρ0 + η₀ - n)|) ≤
            250 * Real.cosh (ρ0 + η₀ - n) * Real.exp (-|Real.sinh (ρ0 + η₀ - n)|) := by
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ 250 * Real.cosh (ρ0 + η₀ - n) - 2 by linarith) hE0]
        have h1 : 2 * Real.exp (Real.sqrt 2 * Real.sinh (ρ0 + η₀ - n)) ≤
            2 * Real.exp (-|Real.sinh (ρ0 + η₀ - n)|) := by linarith
        exact ⟨by positivity, h1.trans h2⟩
      · exact ⟨le_rfl, by positivity⟩
    obtain ⟨hsumW, -⟩ := htail Λ (ρ0 + η₀) wt hΛ' hap0 hapU hwt
    have hF1 : Summable (fun k : ℕ => if (k : ℝ) < ρ0 + η₀ then 2 * β k else 0) := by
      apply summable_of_ne_finset_zero (s := Finset.range (Nat.ceil (ρ0 + η₀)))
      intro k hk
      have hk' : Nat.ceil (ρ0 + η₀) ≤ k := by
        simpa [Finset.mem_range, not_lt] using hk
      have hge : ρ0 + η₀ ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hk')
      simp [not_lt.mpr hge]
    have hF2 : Summable (fun k : ℕ => Ct * IndepTail.tailTerm N G Λ wt k) := hsumW.mul_left Ct
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (hF1.add hF2)
    · exact mul_nonneg (hβ0 k) (hM0 k)
    · by_cases hk : ρ0 + η₀ ≤ (k : ℝ)
      · have hnot : ¬ ((k : ℝ) < ρ0 + η₀) := not_lt.mpr hk
        have hu_eq : u k = Ct * IndepTail.tailTerm N G Λ wt k := by
          simp only [hudef, hMdef, hβdef, hTkdef, IndepTail.tailTerm, hwtdef, if_pos hk]
          ring
        simp only [Pi.add_apply, if_neg hnot, zero_add]
        exact hu_eq.le
      · have hlt : (k : ℝ) < ρ0 + η₀ := lt_of_not_ge hk
        have hu_eq : u k = 2 * β k := by
          simp only [hudef, hMdef, if_neg hk]
          ring
        have hnonneg : 0 ≤ Ct * IndepTail.tailTerm N G Λ wt k :=
          mul_nonneg hCt (IndepTail.tailTerm_nonneg N hG hΛpos (fun n => (hwt n).1) k)
        simp only [Pi.add_apply, if_pos hlt]
        linarith [hu_eq.le, hnonneg]
  -- the termwise hypotheses of the series lemma
  have hdiffψ : ∀ k : ℕ, ∀ t : ℂ, ‖t‖ < R₁ → DifferentiableAt ℂ (fun s => analyticStepC (vL s - (k : ℂ))) t := by
    intro k t ht
    have hd := hvd t (by linarith)
    have hi : |(vL t - (k : ℂ)).im| ≤ Real.pi / 4 := by simpa using him t (by linarith)
    have hstep := differentiableAt_analyticStepC (analyticStepC_den_ne_zero hi)
    exact (hstep.hasDerivAt.comp t (hd.sub_const (k : ℂ))).differentiableAt
  have hCb : ∀ k : ℕ, ∀ t : ℂ, ‖t‖ < R₁ → ‖deriv (fun s => analyticStepC (vL s - (k : ℂ))) t‖ ≤ C k := by
    intro k t ht
    have hd := hvd t (by linarith)
    have hb := deriv_step_chain_bound (v := vL) (k := k) (L := L) hd (him t (by linarith)) (hLbd t (by linarith))
    have hwin' := gW_window_le (a := ρ0) (η := η₀) (u := (vL t).re) (k := (k : ℝ)) hη₀0 hη₀8 (hwin t ht)
    have hEq : 250 * Real.cosh ((vL t).re - k) * Real.exp (-|Real.sinh ((vL t).re - k)|) * L =
        250 * L * gW ((vL t).re - k) := by
      unfold gW
      ring
    rw [hEq] at hb
    refine hb.trans ?_
    rw [hCdef]
    exact mul_le_mul_of_nonneg_left hwin' (by positivity)
  have hu_bd : ∀ k : ℕ, ∀ t : ℂ, ‖t‖ < R₁ → ‖analyticStepC (vL t - (k : ℂ))‖ * ‖E k x‖ ≤ u k := by
    intro k t ht
    have hi : |(vL t - (k : ℂ)).im| ≤ Real.pi / 4 := by simpa using him t (by linarith)
    have hre : (vL t - (k : ℂ)).re = (vL t).re - k := by simp
    have hwt' := (abs_le.mp (hwin t ht))
    have hψ : ‖analyticStepC (vL t - (k : ℂ))‖ ≤ M k := by
      by_cases h : ρ0 + η₀ ≤ (k : ℝ)
      · have hM : M k = 2 * Real.exp (Real.sqrt 2 * Real.sinh (ρ0 + η₀ - k)) := by
          rw [hMdef]
          simp only [if_pos h]
        rw [hM]
        have hre0 : (vL t - (k : ℂ)).re ≤ 0 := by
          rw [hre]
          linarith [hwt'.2]
        refine (norm_analyticStepC_le_of_re_nonpos hi hre0).trans ?_
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 2)
        apply Real.sinh_le_sinh.mpr
        rw [hre]
        linarith [hwt'.2]
      · have hM : M k = 2 := by
          rw [hMdef]
          simp only [if_neg h]
        rw [hM]
        exact norm_analyticStepC_le hi
    have hEb := hβE k
    calc ‖analyticStepC (vL t - (k : ℂ))‖ * ‖E k x‖ ≤ M k * β k :=
          mul_le_mul hψ hEb (norm_nonneg _) (hM0 k)
      _ = u k := by rw [hudef]; ring
  have key := series_line_deriv_le (vL := vL) (E := fun k => E k x) (β := β) (C := C) (u := u)
    hR₁pos hdiffψ hCb hu_sum hu_bd hβE hCβ
  -- S is nonnegative (the tail sums are nonnegative)
  have hSnn : 0 ≤ S := by
    have h0 : 0 ≤ ∑' n : ℕ, IndepTail.tailTerm N G Λ (fun n => gW (ρ0 + η₀ - n)) n :=
      tsum_nonneg (fun n => IndepTail.tailTerm_nonneg N hG hΛpos (fun m => (hwP m).1) n)
    by_contra hneg
    push_neg at hneg
    have hneg' := mul_neg_of_neg_of_pos hneg (Real.exp_pos (-(c * (ρ0 + η₀))))
    linarith [htP]
  -- the summands of the derivative bound
  have hpt : ∀ k : ℕ, β k * C k =
      (250 * L * Ct) * (IndepTail.tailTerm N G Λ (fun n => gW (ρ0 - η₀ - n)) k +
        IndepTail.tailTerm N G Λ (fun n => gW (ρ0 + η₀ - n)) k) := by
    intro k
    simp only [hβdef, hCdef, hTkdef, IndepTail.tailTerm]
    ring
  have hsumC_eq : ∑' k : ℕ, β k * C k =
      (250 * L * Ct) * (∑' n : ℕ, IndepTail.tailTerm N G Λ (fun n => gW (ρ0 - η₀ - n)) n +
        ∑' n : ℕ, IndepTail.tailTerm N G Λ (fun n => gW (ρ0 + η₀ - n)) n) := by
    rw [tsum_congr hpt, tsum_mul_left, Summable.tsum_add hsumM hsumP]
  -- comparison of the exponentials
  have hhalf : p * A₀ * Z₀ / 2 ≤ ρ0 - η₀ := by linarith [hρlo, hη₀5, hQ]
  have hhalf' : p * A₀ * Z₀ / 2 ≤ ρ0 + η₀ := by linarith [hρlo, hη₀0, hQ]
  have hexp1 : Real.exp (-(c * (ρ0 - η₀))) ≤ Real.exp (-(c * (p * A₀ * Z₀ / 2))) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hhalf hc.le
    linarith
  have hexp2 : Real.exp (-(c * (ρ0 + η₀))) ≤ Real.exp (-(c * (p * A₀ * Z₀ / 2))) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hhalf' hc.le
    linarith
  have hsumT : ∑' n : ℕ, IndepTail.tailTerm N G Λ (fun n => gW (ρ0 - η₀ - n)) n +
      ∑' n : ℕ, IndepTail.tailTerm N G Λ (fun n => gW (ρ0 + η₀ - n)) n ≤
        2 * S * Real.exp (-(c * (p * A₀ * Z₀ / 2))) := by
    have h3 : S * Real.exp (-(c * (ρ0 - η₀))) ≤ S * Real.exp (-(c * (p * A₀ * Z₀ / 2))) :=
      mul_le_mul_of_nonneg_left hexp1 hSnn
    have h4 : S * Real.exp (-(c * (ρ0 + η₀))) ≤ S * Real.exp (-(c * (p * A₀ * Z₀ / 2))) :=
      mul_le_mul_of_nonneg_left hexp2 hSnn
    linarith [htM, htP]
  have hLCt : 0 ≤ 250 * L * Ct := by positivity
  calc ‖deriv (fun s : ℂ => ∑' k : ℕ, analyticStepC ((p : ℂ) *
        ((A₀ : ℂ) * (Z x * star (Z (star (y + s • e)))) ^ (1 / 2 : ℂ)) - (k : ℂ)) * E k x) 0‖
      ≤ ∑' k : ℕ, β k * C k := key
    _ = (250 * L * Ct) * (∑' n : ℕ, IndepTail.tailTerm N G Λ (fun n => gW (ρ0 - η₀ - n)) n +
        ∑' n : ℕ, IndepTail.tailTerm N G Λ (fun n => gW (ρ0 + η₀ - n)) n) := hsumC_eq
    _ ≤ (250 * L * Ct) * (2 * S * Real.exp (-(c * (p * A₀ * Z₀ / 2)))) :=
        mul_le_mul_of_nonneg_left hsumT hLCt
    _ = 500 * Ct * S * (3 * p * A₀ * Z₀ / r) * Real.exp (-(c * (p * A₀ * Z₀ / 2))) := by
        rw [hLdef]
        ring

end IndepDeriv

namespace IndepDeriv

/-- If an analytic function agrees near each point of an open ball with a function whose line derivatives
`s ↦ Ser (p.1, p.2 + s e)` are bounded by `ε`, then the Fréchet derivative of the analytic function in the
direction `(0, e)` is bounded by `ε` on the ball. -/
private theorem fderiv_bound_of_line {d : ℕ} {G Ser : ComplexSpace d × ComplexSpace d → ℂ}
    {x₀ : ComplexSpace d} {R ε : ℝ}
    (hG : AnalyticOnNhd ℂ G (Metric.ball (x₀, star x₀) R))
    (hser : ∀ pr ∈ Metric.ball (x₀, star x₀) R, G pr = Ser pr)
    (hline : ∀ p ∈ Metric.ball (x₀, star x₀) R, ∀ e : ComplexSpace d, ‖e‖ ≤ 1 →
      ‖deriv (fun s : ℂ => Ser (p.1, p.2 + s • e)) 0‖ ≤ ε) :
    ∀ p ∈ Metric.ball (x₀, star x₀) R, ∀ e : ComplexSpace d, ‖e‖ ≤ 1 →
      ‖fderiv ℂ G p (0, e)‖ ≤ ε := by
  intro p hp e he
  have hGd : DifferentiableAt ℂ G p := (hG p hp).differentiableAt
  have hmap : HasDerivAt (fun s : ℂ => p + s • ((0 : ComplexSpace d), e)) ((0 : ComplexSpace d), e) 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const ((0 : ComplexSpace d), e)).const_add p
    simpa using h
  have hcomp : HasDerivAt (fun s : ℂ => G (p + s • ((0 : ComplexSpace d), e))) (fderiv ℂ G p (0, e)) 0 := by
    have h := hGd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hmap (by simp)
    exact h
  have hcont : Continuous (fun s : ℂ => p + s • ((0 : ComplexSpace d), e)) := by fun_prop
  have hev : ∀ᶠ s in nhds (0 : ℂ), p + s • ((0 : ComplexSpace d), e) ∈ Metric.ball (x₀, star x₀) R := by
    have h0 : (p + (0 : ℂ) • ((0 : ComplexSpace d), e)) ∈ Metric.ball (x₀, star x₀) R := by simpa using hp
    exact (hcont.tendsto 0).eventually (Metric.isOpen_ball.mem_nhds h0)
  have hEq : (fun s : ℂ => G (p + s • ((0 : ComplexSpace d), e))) =ᶠ[nhds (0 : ℂ)]
      (fun s : ℂ => Ser (p.1, p.2 + s • e)) := by
    filter_upwards [hev] with s hs
    have h2 : p + s • ((0 : ComplexSpace d), e) = (p.1, p.2 + s • e) := by
      ext <;> simp
    have hs' := hs
    rw [h2] at hs' ⊢
    exact hser _ hs'
  have hderiv_eq : deriv (fun s : ℂ => G (p + s • ((0 : ComplexSpace d), e))) 0 =
      deriv (fun s : ℂ => Ser (p.1, p.2 + s • e)) 0 := hEq.deriv_eq
  rw [← hcomp.deriv, hderiv_eq]
  exact hline p hp e he

end IndepDeriv

/-! ### Bidisk estimates copied from the weighted bidisk proof (same statements, namespace-local) -/

namespace IndepBidisk

open scoped Topology

variable {C : LayerCertificate K S} {E : FlagChartExtension D}

private theorem freePart_motion (x₀ x : ComplexSpace (n + k)) :
    ‖complexFreePart x - complexFreePart x₀‖ ≤ ‖x - x₀‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  exact norm_le_pi_norm (x - x₀) (Fin.natAdd n i)

private theorem ordinaryPart_motion (x₀ x : ComplexSpace (n + k)) :
    ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ ‖x - x₀‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  exact norm_le_pi_norm (x - x₀) (Fin.castAdd k i)

/-- Backgrounds are Lipschitz on the ball of radius `ρ` when the ball of radius `4ρ`
lies in the holomorphic domain. -/
private theorem background_motion_sharp {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball (complexify b) (4 * ρ) ⊆ (layerBaseExtension D).domain) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (w₀ : ComplexSpace n), w₀ ∈ Metric.ball (complexify b) ρ →
      ∀ (w : ComplexSpace n), ‖w - w₀‖ < ρ →
        ∀ l, ‖(layerBaseExtension D).background w l - (layerBaseExtension D).background w₀ l‖ ≤
          L * ‖w - w₀‖ := by
  obtain ⟨M, hM⟩ := exists_background_ball_bound (layerBaseExtension D) (ρ := 2 * ρ) (by positivity)
    (by
      have h2 : 2 * (2 * ρ) = 4 * ρ := by ring
      rw [h2]
      exact hball)
  refine ⟨max 0 (2 * M / ρ), le_max_left _ _, ?_⟩
  intro w₀ hw₀ w hw l
  have hw₀d : dist w₀ (complexify b) < ρ := Metric.mem_ball.mp hw₀
  have hw₀2 : w₀ ∈ Metric.ball (complexify b) (2 * ρ) := by
    rw [Metric.mem_ball]; linarith
  have hdiff : DifferentiableOn ℂ (fun w => (layerBaseExtension D).background w l) (Metric.ball w₀ ρ) := by
    intro z hz
    have hz' : z ∈ (layerBaseExtension D).domain := by
      apply hball
      rw [Metric.mem_ball]
      calc dist z (complexify b) ≤ dist z w₀ + dist w₀ (complexify b) := dist_triangle _ _ _
        _ < ρ + ρ := by
            have := Metric.mem_ball.mp hz
            linarith
        _ = 2 * ρ := by ring
        _ < 4 * ρ := by linarith
    exact ((layerBaseExtension D).background_analytic l z hz').differentiableWithinAt
  have hmaps : MapsTo (fun w => (layerBaseExtension D).background w l) (Metric.ball w₀ ρ)
      (Metric.closedBall ((layerBaseExtension D).background w₀ l) (2 * M)) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hz2 : z ∈ Metric.ball (complexify b) (2 * ρ) := by
      rw [Metric.mem_ball]
      calc dist z (complexify b) ≤ dist z w₀ + dist w₀ (complexify b) := dist_triangle _ _ _
        _ < ρ + ρ := by
            have := Metric.mem_ball.mp hz
            linarith
        _ = 2 * ρ := by ring
    have h1 : ‖((layerBaseExtension D).background z l - (layerBaseExtension D).background w₀ l)‖ ≤
        ‖(layerBaseExtension D).background z l‖ + ‖(layerBaseExtension D).background w₀ l‖ :=
      norm_sub_le _ _
    have h2 := hM z hz2 l
    have h3 := hM w₀ hw₀2 l
    linarith
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps
    (show w ∈ Metric.ball w₀ ρ from by rw [Metric.mem_ball, dist_eq_norm]; exact hw)
  rw [dist_eq_norm, dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- An ordinary extension is Lipschitz on the ball of radius `ρ` when it is analytic
on the doubled ball and bounded there. -/
private theorem ordinary_extension_lipschitz {f : Space n → ℝ} (o : FlagOrdinaryExtension E f)
    {ρ Kk : ℝ} (hρ : 0 < ρ) (hdom : Metric.ball (complexify b) (2 * ρ) ⊆ o.domain)
    (hK : ∀ w ∈ Metric.ball (complexify b) (2 * ρ), ‖o.value w‖ ≤ Kk) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (w₀ : ComplexSpace n), w₀ ∈ Metric.ball (complexify b) ρ →
      ∀ (w : ComplexSpace n), ‖w - w₀‖ < ρ → ‖o.value w - o.value w₀‖ ≤ L * ‖w - w₀‖ := by
  refine ⟨max 0 (2 * Kk / ρ), le_max_left _ _, ?_⟩
  intro w₀ hw₀ w hw
  have hw₀d : dist w₀ (complexify b) < ρ := Metric.mem_ball.mp hw₀
  have hw₀2 : w₀ ∈ Metric.ball (complexify b) (2 * ρ) := by
    rw [Metric.mem_ball]; linarith
  have hdiff : DifferentiableOn ℂ o.value (Metric.ball w₀ ρ) := by
    intro z hz
    have hz' : z ∈ o.domain := by
      apply hdom
      rw [Metric.mem_ball]
      calc dist z (complexify b) ≤ dist z w₀ + dist w₀ (complexify b) := dist_triangle _ _ _
        _ < ρ + ρ := by
            have := Metric.mem_ball.mp hz
            linarith
        _ = 2 * ρ := by ring
    exact (o.analytic z hz').differentiableWithinAt
  have hmaps : MapsTo o.value (Metric.ball w₀ ρ) (Metric.closedBall (o.value w₀) (2 * Kk)) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hz2 : z ∈ Metric.ball (complexify b) (2 * ρ) := by
      rw [Metric.mem_ball]
      calc dist z (complexify b) ≤ dist z w₀ + dist w₀ (complexify b) := dist_triangle _ _ _
        _ < ρ + ρ := by
            have := Metric.mem_ball.mp hz
            linarith
        _ = 2 * ρ := by ring
    have h1 : ‖o.value z - o.value w₀‖ ≤ ‖o.value z‖ + ‖o.value w₀‖ := norm_sub_le _ _
    have h2 := hK z hz2
    have h3 := hK w₀ hw₀2
    linarith
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps
    (show w ∈ Metric.ball w₀ ρ from by rw [Metric.mem_ball, dist_eq_norm]; exact hw)
  rw [dist_eq_norm, dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Sharp motion of the scales from node `j` on: the bound is the input budget times
the polynomial factor `(4 (1 + Σ|c|) W)^m`. -/
private theorem flagScales_motion_sharp {W δ : ℝ} (hW : 1 ≤ W) (hδ : 0 ≤ δ) {j : ℕ} (hj : j < m)
    (x₀ x : ComplexSpace (n + k))
    (hZ : ∀ l : Fin m, j ≤ l.val → ‖flagScales (layerBaseExtension D) x₀ l‖ ≤ W)
    (hB : ∀ l, ‖(layerBaseExtension D).background (complexOrdinaryPart x) l -
      (layerBaseExtension D).background (complexOrdinaryPart x₀) l‖ ≤ δ)
    (hX : ‖complexFreePart x - complexFreePart x₀‖ ≤ δ)
    (hsmall : δ * (4 * (1 + ∑ i, ∑ l, |F.coefficient i l|) * W) ^ m ≤ 1) :
    ∀ l : Fin m, j ≤ l.val →
      ‖flagScales (layerBaseExtension D) x l - flagScales (layerBaseExtension D) x₀ l‖ ≤
        δ * (4 * (1 + ∑ i, ∑ l, |F.coefficient i l|) * W) ^ m := by
  have h := flagScaleVector_perturb F ⟨j, hj⟩
    (B := (layerBaseExtension D).background (complexOrdinaryPart x₀))
    (B' := (layerBaseExtension D).background (complexOrdinaryPart x))
    (X := complexFreePart x₀) (X' := complexFreePart x) hW hδ
    (fun l hl => hZ l hl) (fun l => hB l) (fun l _ => by
      have := norm_le_pi_norm (complexFreePart x - complexFreePart x₀) l
      have hcomp : (complexFreePart x - complexFreePart x₀) l =
          complexFreePart x l - complexFreePart x₀ l := rfl
      rw [hcomp] at this
      exact this.trans hX) hsmall
  intro l hl
  exact h l hl

set_option maxHeartbeats 30000000 in
/-- Before the first index of `h₀`, the prefix function of a label after the leading node is, on complex balls of
radius `ε₀ (C₀ W)^{-(m+1)} (1 + |Z_i(x₀)|)^{-1}` about every point of the prefix domain whose scales from node `j` on are bounded
by `W ≥ 1`, have real parts of modulus at most `s`, whose late small arguments are bounded by `W` and whose leading
scale has modulus at least `η`, the diagonal
restriction of the polarized prefix function, holomorphic on the bidisk of the same radius and bounded there by
`M exp (c s)`. Source: `07-regular.tex:459–526,528–557`. -/
theorem layerPrefixWeighted_bidisk (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D) (j : Fin m) (α : Space j.val)
    (hl : (layerLeadNode A).val < j.val) (hσ : j.val ≤ layerInverseIndex A) {η : ℝ} (hη : 0 < η) :
    ∃ C₀ ε₀ M c Ct₀ Sθ cθ : ℝ, 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 ≤ M ∧ 0 ≤ c ∧ 0 ≤ Ct₀ ∧ 0 < cθ ∧
      ∀ W s : ℝ, 1 ≤ W → 0 ≤ s →
      ∀ x₀ ∈ layerPrefixDomain X C word (layerChartData A) j.val,
        (∀ l, j ≤ l → ‖flagScales (layerChartExtension A) x₀ l‖ ≤ W) →
        (∀ l, j ≤ l → |(flagScales (layerChartExtension A) x₀ l).re| ≤ s) →
        η ≤ ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ →
        (∀ t, ¬ (layerPresentation X C word (layerChartData A) 0 0).Early j.val t →
          ‖((layerPresentation X C word (layerChartData A) 0 0).pointAt j.val x₀).1 t‖ ≤ W) →
          AnalyticOnNhd ℂ (layerPolarizedPrefix X C word A j.val j.isLt.le α)
            (Metric.ball (x₀, star x₀) (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖)))) ∧
          (∀ x ∈ Metric.ball x₀ (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖))),
            layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α x =
              layerPolarizedPrefix X C word A j.val j.isLt.le α (x, star x)) ∧
          (∀ p ∈ Metric.ball (x₀, star x₀) (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖))),
            ‖layerPolarizedPrefix X C word A j.val j.isLt.le α p‖ ≤ M * Real.exp (c * s)) ∧
          ∀ pt ∈ Metric.ball (x₀, star x₀)
              (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖)) / 2),
            ∀ e : ComplexSpace (n + k), ‖e‖ ≤ 1 →
              ‖fderiv ℂ (layerPolarizedPrefix X C word A j.val j.isLt.le α) pt (0, e)‖ ≤
                500 * (Ct₀ * Real.exp (c * (s + 1))) * Sθ *
                  (3 * layerProportion X C word (layerCharge A α) * layerLeadCoeff A *
                      ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ /
                    (ε₀ / ((C₀ * W) ^ (m + 1) * (1 + ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖)))) *
                  Real.exp (-(cθ * (layerProportion X C word (layerCharge A α) * layerLeadCoeff A *
                    ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ / 2))) := by
  classical
  have hρ : 0 < layerChartRadius A := layerChartRadius_pos A
  have h2ρ : 0 < 2 * layerChartRadius A := by positivity
  set Yb := layerBaseChartData A with hYbdef
  set Y₂ := Yb.restrict (2 * layerChartRadius A) h2ρ with hY₂def
  have hj : j.val ≤ m := j.isLt.le
  set κ := layerCharge A α with hκdef
  set i := layerLeadNode A with hidef
  set A₀ := layerLeadCoeff A with hA₀def
  have hA₀pos : 0 < A₀ := layerLeadCoeff_pos A
  set p := layerProportion X C word κ with hpdef
  obtain ⟨hp0, hpG0⟩ := layerProportion_pos X C word κ
  have hp : 0 < p := by simpa [hpdef] using hp0
  set Gg := (exists_layerJetCoefficient_gevrey_wide X C word κ).choose with hGgdef
  have hGg : 0 < Gg := (exists_layerJetCoefficient_gevrey_wide X C word κ).choose_spec.1
  have hpG : 8 * p * Gg ≤ 1 := by simpa [hpdef, hGgdef] using hpG0
  -- balls
  have hball : Metric.ball (complexify b) (2 * (2 * layerChartRadius A)) ⊆ Yb.ordinaryDomain := by
    have h := ball_layerChartRadius A
    rw [show 2 * (2 * layerChartRadius A) = 4 * layerChartRadius A by ring]
    exact h
  have hball4 : Metric.ball (complexify b) (4 * layerChartRadius A) ⊆ Yb.ordinaryDomain := by
    have h := ball_layerChartRadius A
    simpa using h
  have hballE : Metric.ball (complexify b) (2 * (2 * layerChartRadius A)) ⊆ (layerBaseExtension D).domain :=
    fun w hw => (hball hw).1.1
  have hdomain4 : Metric.ball (complexify b) (4 * layerChartRadius A) ⊆ (layerBaseExtension D).domain :=
    fun w hw => (hball4 hw).1.1
  -- data bounds and constants of the interfaces
  obtain ⟨K₀, hK₀⟩ := LayerChartData.exists_restrict_clock_bound Yb h2ρ hball
  obtain ⟨K₁, hK₁⟩ := exists_layerFactor_restrict_bound Yb h2ρ hball
  obtain ⟨K_B, hKB⟩ := exists_background_ball_bound (layerBaseExtension D) h2ρ hballE
  obtain ⟨C_late, hC_late1, hmot⟩ := layerLatePoint_motion A
  obtain ⟨κ₁, hκ₁, hθ⟩ := layerTheta_pointAt_motion_poly X C word Y₂ j.val K₀
  obtain ⟨C₁, hC₁, hlead⟩ := layerLeadScale_motion_rel A (layerBaseExtension D) j.val hσ
  -- Lipschitz constants on the fixed ball
  obtain ⟨Lb, hLb0, hLb⟩ := background_motion_sharp (D := D) hρ hdomain4
  have hKb : ∀ w ∈ Metric.ball (complexify b) (2 * layerChartRadius A), ‖Yb.clock.value w‖ ≤ K₀ := by
    intro w hw
    have hw4 : w ∈ Yb.ordinaryDomain := hball4 (Metric.ball_subset_ball (by linarith) hw)
    exact hK₀ w (LayerChartData.mem_restrict_ordinaryDomain Yb _ h2ρ hw4 hw)
  have hdomc : Metric.ball (complexify b) (2 * layerChartRadius A) ⊆ Yb.clock.domain := by
    intro w hw
    exact (hball4 (Metric.ball_subset_ball (by linarith) hw)).1.2
  obtain ⟨Lc, hLc0, hLc⟩ := ordinary_extension_lipschitz (o := Y₂.clock) (Kk := K₀) hρ hdomc hKb
  -- the finite set of matching multi-indices and the Taylor constants
  have hfin := (layerPresentation X C word Y₂ 0 0).matches_finite j.val hj α
  have hβearly : ∀ β ∈ hfin.toFinset, ∀ t, β t ≠ 0 →
      (layerPresentation X C word Y₂ 0 0).Early j.val t :=
    fun β hβ t ht => by
      by_contra h
      exact ht ((hfin.mem_toFinset.mp hβ).1 t h)
  have hW4 : ∀ β : Fin (m + 3) → ℕ, ∃ Cb : ℝ, 0 ≤ Cb ∧ (β ∈ hfin.toFinset →
      ∀ (d : ℕ) (y : (Fin (m + 3) → ℂ) × ComplexSpace n), y.2 ∈ Y₂.ordinaryDomain →
        layerBoundedPointAt Y₂ y.2 ∈
          layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) →
        (∀ t, (layerPresentation X C word Y₂ 0 0).Early j.val t → y.1 t = 0) →
        ‖layerTheta Y₂ y‖ ≤ 3 / 8 →
        ‖smallTaylorCoeff (layerValue X C word Y₂ κ d) y β‖ ≤
          Cb * (1 + d : ℝ) ^ (∑ t, β t) * Gg ^ (d + 1) * (d.factorial : ℝ) *
            (‖y.1 2‖ / ‖1 + layerTheta Y₂ y‖) ^ d) := by
    intro β
    by_cases hβ : β ∈ hfin.toFinset
    · obtain ⟨Cb, h0, h⟩ := layerValue_smallTaylorCoeff_bound_weighted X C word Y₂ κ j.val hl hσ hK₀ β
        (hβearly β hβ)
      exact ⟨Cb, h0, fun _ => h⟩
    · exact ⟨0, le_rfl, fun h => absurd h hβ⟩
  choose Cβ hCβ0 hCβ using hW4
  -- exponents and constants
  set nν : Fin (m + 3) → ℝ := fun t => ∑ l, |layerExponent A t l| with hnν
  have hnν0 : ∀ t, 0 ≤ nν t := fun t => Finset.sum_nonneg fun l _ => abs_nonneg _
  set cβ : (Fin (m + 3) → ℕ) → ℝ := fun β => ∑ t, (β t : ℝ) * nν t with hcβ
  have hcβ0 : ∀ β, 0 ≤ cβ β := fun β => Finset.sum_nonneg fun t _ =>
    mul_nonneg (by positivity) (hnν0 t)
  set c := ∑ β ∈ hfin.toFinset, cβ β with hcdef
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun β _ => hcβ0 β
  have hcβc : ∀ β ∈ hfin.toFinset, cβ β ≤ c := fun β hβ =>
    Finset.single_le_sum (f := fun β => cβ β) (fun β _ => hcβ0 β) hβ
  set Nn := ∑ β ∈ hfin.toFinset, ∑ t, β t with hNndef
  have hNβ : ∀ β ∈ hfin.toFinset, ∑ t, β t ≤ Nn := fun β hβ =>
    Finset.single_le_sum (f := fun β : Fin (m + 3) → ℕ => ∑ t, β t)
      (fun _ _ => Nat.zero_le _) hβ
  set K₁' := max 1 K₁ with hK₁'def
  have hK₁'1 : 1 ≤ K₁' := le_max_left _ _
  have hK₁'0 : 0 < K₁' := lt_of_lt_of_le zero_lt_one hK₁'1
  set Ct0 := ∑ β ∈ hfin.toFinset, Cβ β * K₁' ^ (∑ t, β t) with hCt0def
  have hCt00 : 0 ≤ Ct0 := Finset.sum_nonneg fun β _ =>
    mul_nonneg (hCβ0 β) (by positivity)
  obtain ⟨Sg, hSg⟩ := gevrey_weighted_sum_bound Gg p (A₀ * η) Nn hGg hp hpG (by positivity)
  obtain ⟨Sθ, cθ, hcθ, htailθ⟩ := IndepTail.tail_bound Gg p (A₀ * η) Nn hGg hp hpG (mul_pos hA₀pos hη)
  set M := Ct0 * Real.exp c * max Sg 0 with hMdef
  have hM0 : 0 ≤ M := by
    rw [hMdef]; positivity
  set μ := min B.amplitude (min B.inputRadius B.parameterRadius) / 2 with hμdef
  have hμ0 : 0 < μ := by
    have h1 := B.amplitude_positive
    have h2 := B.input_positive
    have h3 := B.parameter_positive
    rw [hμdef]; positivity
  -- the sharp motion scale
  set Sc := ∑ ip, ∑ l, |F.coefficient ip l| with hScdef
  have hSc0 : 0 ≤ Sc := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  set Qw := 4 * (1 + Sc) with hQwdef
  have hQw1 : 1 ≤ Qw := by rw [hQwdef]; linarith only [hSc0]
  have hQw0 : 0 < Qw := lt_of_lt_of_le zero_lt_one hQw1
  set βm := Lb + Lc + 1 with hβmdef
  have hβm1 : 1 ≤ βm := by rw [hβmdef]; linarith
  have hβm0 : 0 < βm := lt_of_lt_of_le zero_lt_one hβm1
  set C₀ := max C_late (max (2 / layerChartRadius A) (max (βm * Qw ^ m + 1) 2)) with hC₀def
  have hC₀1 : 1 ≤ C₀ := le_trans hC_late1 (le_max_left _ _)
  have hC₀late : C_late ≤ C₀ := le_max_left _ _
  have hC₀ρ : 2 / layerChartRadius A ≤ C₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₀Q : βm * Qw ^ m + 1 ≤ C₀ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC₀2 : 2 ≤ C₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hC₀pow : βm * Qw ^ m ≤ C₀ ^ (m + 1) := by
    have h1 : C₀ ^ 1 ≤ C₀ ^ (m + 1) := pow_le_pow_right₀ hC₀1 (by omega)
    have h2 : βm * Qw ^ m ≤ C₀ := by linarith
    calc βm * Qw ^ m ≤ C₀ := h2
      _ = C₀ ^ 1 := (pow_one _).symm
      _ ≤ C₀ ^ (m + 1) := h1
  -- the small radius parameter
  set ε₀ := min 1 (min μ (min (1 / κ₁) (min (1 / (24 * C₁)) (min (η / (24 * C₁))
    (min (Real.pi / (12 * p * A₀ * C₁)) (1 / (16 * κ₁ * βm * Qw ^ m))))))) with hε₀def
  have hε₀0 : 0 < ε₀ := by
    have h1 := Real.pi_pos
    refine lt_min one_pos (lt_min hμ0 (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  have hε₀1 : ε₀ ≤ 1 := min_le_left _ _
  have hε₀μ : ε₀ ≤ μ := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀κ : ε₀ ≤ 1 / κ₁ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀C : ε₀ ≤ 1 / (24 * C₁) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε₀η : ε₀ ≤ η / (24 * C₁) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hε₀π : ε₀ ≤ Real.pi / (12 * p * A₀ * C₁) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hε₀β : ε₀ ≤ 1 / (16 * κ₁ * βm * Qw ^ m) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  refine ⟨C₀, ε₀, M, c, Ct0, Sθ, cθ, hC₀1, hε₀0, hM0, hc0, hCt00, hcθ, ?_⟩
  intro W s hW hs x₀ hx₀ hWx hsx hηx hWxLate
  set Z₀ := ‖flagScales (layerChartExtension A) x₀ i‖ with hZ₀def
  have hW0 : 0 < W := lt_of_lt_of_le zero_lt_one hW
  have hZ₀η : η ≤ Z₀ := hηx
  have hZ₀pos : 0 < Z₀ := lt_of_lt_of_le hη hZ₀η
  set εm := ε₀ / (1 + Z₀) with hεmdef
  have h1Z₀ : (0 : ℝ) < 1 + Z₀ := by positivity
  have hεm0 : 0 < εm := by rw [hεmdef]; positivity
  have hεm_le : εm ≤ ε₀ := by
    rw [hεmdef]
    exact div_le_self hε₀0.le (by linarith)
  have hεm1 : εm ≤ 1 := hεm_le.trans hε₀1
  set r := ε₀ / ((C₀ * W) ^ (m + 1) * (1 + Z₀)) with hrdef
  have hr0 : 0 < r := by rw [hrdef]; positivity
  have hC₀pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀1
  have hpow_ge : C₀ ≤ (C₀ * W) ^ (m + 1) * (1 + Z₀) := by
    have h1 : C₀ ^ (m + 1) ≤ (C₀ * W) ^ (m + 1) := by
      have hbase : C₀ ≤ C₀ * W := le_mul_of_one_le_right hC₀pos.le hW
      exact pow_le_pow_left₀ hC₀pos.le hbase _
    have h2 : C₀ ≤ C₀ ^ (m + 1) := by
      simpa using pow_le_pow_right₀ hC₀1 (show 1 ≤ m + 1 by omega)
    have h3 : C₀ ^ (m + 1) ≤ (C₀ * W) ^ (m + 1) * (1 + Z₀) := by
      have h4 : C₀ ^ (m + 1) * 1 ≤ (C₀ * W) ^ (m + 1) * (1 + Z₀) :=
        mul_le_mul h1 (by linarith : (1 : ℝ) ≤ 1 + Z₀) (by norm_num)
          (by positivity)
      linarith
    linarith
  have hr_le_C : r ≤ 1 / C₀ := by
    rw [hrdef, div_le_div_iff₀ (by positivity) hC₀pos]
    nlinarith only [hε₀1, hpow_ge, hC₀pos]
  have hr_le_rho : r ≤ layerChartRadius A := by
    have h1 : 1 / C₀ ≤ layerChartRadius A / 2 := by
      rw [div_le_div_iff₀ hC₀pos (by norm_num)]
      have h2 : 2 / layerChartRadius A ≤ C₀ := hC₀ρ
      rw [div_le_iff₀ hρ] at h2
      linarith
    linarith
  -- the motion budget of the poly theta lemma
  set εs := βm * r * (Qw * W) ^ m with hεsdef
  have hεs0 : 0 ≤ εs := by rw [hεsdef]; positivity
  have hεs_le : εs ≤ ε₀ / (W * (1 + Z₀)) := by
    have h1 : εs = (βm * Qw ^ m) * (r * W ^ m) := by
      rw [hεsdef, mul_pow]; ring
    rw [h1]
    calc (βm * Qw ^ m) * (r * W ^ m) ≤ C₀ ^ (m + 1) * (r * W ^ m) :=
          mul_le_mul_of_nonneg_right hC₀pow (by positivity)
      _ = ε₀ / (W * (1 + Z₀)) := by
          rw [hrdef]
          field_simp
          ring
  have hεs_le₀ : εs ≤ ε₀ := by
    have h1 : ε₀ / (W * (1 + Z₀)) ≤ ε₀ := by
      exact div_le_self hε₀0.le (by nlinarith only [hW, hZ₀pos.le])
    linarith
  have hεs1 : εs ≤ 1 := hεs_le₀.trans hε₀1
  have hβmr_εs : βm * r ≤ εs := by
    rw [hεsdef]
    have h1 : (1 : ℝ) ≤ (Qw * W) ^ m := one_le_pow₀ (by nlinarith only [hQw1, hW])
    have hmul := mul_le_mul_of_nonneg_left h1 (mul_nonneg hβm0.le hr0.le)
    simpa only [mul_one] using hmul
  have hεs_C : εs * C₁ ≤ 1 := by
    have h1 : C₁ * εs ≤ C₁ * ε₀ := mul_le_mul_of_nonneg_left hεs_le₀ hC₁.le
    have h2 : C₁ * ε₀ ≤ 1 := by
      have h := hε₀C
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 24 * C₁)] at h
      linarith
    calc εs * C₁ = C₁ * εs := by ring
      _ ≤ C₁ * ε₀ := h1
      _ ≤ 1 := h2
  have hεs_κ : εs * κ₁ ≤ 1 := by
    have h1 : κ₁ * εs ≤ κ₁ * ε₀ := mul_le_mul_of_nonneg_left hεs_le₀ hκ₁.le
    have h2 : κ₁ * ε₀ ≤ 1 := by
      have h := hε₀κ
      rw [le_div_iff₀ hκ₁] at h
      linarith
    calc εs * κ₁ = κ₁ * εs := by ring
      _ ≤ κ₁ * ε₀ := h1
      _ ≤ 1 := h2
  have hεs_24 : C₁ * εs ≤ 1 / 24 := by
    have h1 : C₁ * εs ≤ C₁ * ε₀ := mul_le_mul_of_nonneg_left hεs_le₀ hC₁.le
    have h2 : C₁ * ε₀ ≤ 1 / 24 := by
      have h := hε₀C
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 24 * C₁)] at h
      linarith only [h]
    linarith
  have hΘsmall : κ₁ * εs * (1 + W) ≤ 1 / 8 := by
    have h1 : εs * (1 + W) ≤ ε₀ / (W * (1 + Z₀)) * (1 + W) :=
      mul_le_mul_of_nonneg_right hεs_le (by linarith)
    have h2 : ε₀ / (W * (1 + Z₀)) * (1 + W) ≤ ε₀ * 2 := by
      have hr1 : (1 + W) / (W * (1 + Z₀)) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [hW, hZ₀pos.le]
      have h3 : ε₀ * ((1 + W) / (W * (1 + Z₀))) ≤ ε₀ * 2 :=
        mul_le_mul_of_nonneg_left hr1 hε₀0.le
      calc ε₀ / (W * (1 + Z₀)) * (1 + W) = ε₀ * ((1 + W) / (W * (1 + Z₀))) := by
            field_simp
        _ ≤ ε₀ * 2 := h3
    have hq1 : (1 : ℝ) ≤ βm * Qw ^ m := by
      have : (1 : ℝ) ≤ Qw ^ m := one_le_pow₀ hQw1
      have hmul := mul_le_mul hβm1 this (by norm_num) hβm0.le
      simpa only [one_mul] using hmul
    have hκ₁ε : κ₁ * ε₀ ≤ 1 / 16 := by
      have h := hε₀β
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * κ₁ * βm * Qw ^ m)] at h
      nlinarith only [h, hκ₁.le, hβm0.le, hq1]
    have h12 := h1.trans h2
    have hmul := mul_le_mul_of_nonneg_left h12 hκ₁.le
    calc κ₁ * εs * (1 + W) = κ₁ * (εs * (1 + W)) := by ring
      _ ≤ κ₁ * (ε₀ * 2) := hmul
      _ = (κ₁ * ε₀) * 2 := by ring
      _ ≤ (1 / 16) * 2 := mul_le_mul_of_nonneg_right hκ₁ε (by norm_num)
      _ = 1 / 8 := by norm_num
  -- the constants of the series and the bidisk
  set Λ₀ := 115 / 96 * A₀ * Z₀ with hΛ₀def
  have hΛ₀η : A₀ * η ≤ Λ₀ := by
    rw [hΛ₀def]
    have hη : A₀ * η ≤ A₀ * Z₀ := mul_le_mul_of_nonneg_left hZ₀η hA₀pos.le
    have hmul : A₀ * Z₀ ≤ 115 / 96 * (A₀ * Z₀) := by
      have hcoef : (1 : ℝ) ≤ 115 / 96 := by norm_num
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hcoef (mul_nonneg hA₀pos.le hZ₀pos.le)
    calc A₀ * η ≤ A₀ * Z₀ := hη
      _ ≤ 115 / 96 * (A₀ * Z₀) := hmul
      _ = 115 / 96 * A₀ * Z₀ := by ring
  have hΛ₀pos : 0 < Λ₀ := by rw [hΛ₀def]; positivity
  set aa := 9 / 8 * p * Λ₀ with haadef
  set wgt : ℕ → ℝ := fun d =>
    if aa ≤ d then 2 * Real.exp (Real.sqrt 2 * Real.sinh (aa - d)) else 2 with hwgtdef
  set T : ℕ → ℝ := fun d =>
    (1 + d : ℝ) ^ Nn * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ₀) ^ d with hTdef
  have hT0 : ∀ d, 0 ≤ T d := fun d => by rw [hTdef]; positivity
  set Ct := ∑ β ∈ hfin.toFinset, Cβ β * Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) with hCtdef
  have hCt0 : 0 ≤ Ct := Finset.sum_nonneg fun β _ => by
    have := hCβ0 β
    positivity
  have hCtM : Ct * max Sg 0 ≤ M * Real.exp (c * s) := by
    have h1 : Ct ≤ Ct0 * (Real.exp c * Real.exp (c * s)) := by
      rw [hCtdef, hCt0def, Finset.sum_mul]
      refine Finset.sum_le_sum fun β hβ => ?_
      have he : Real.exp (cβ β * (s + 1)) ≤ Real.exp c * Real.exp (c * s) := by
        rw [← Real.exp_add]
        have hlin : cβ β * (s + 1) ≤ c + c * s := by
          calc cβ β * (s + 1) ≤ c * (s + 1) :=
                mul_le_mul_of_nonneg_right (hcβc β hβ) (by linarith [hs])
            _ = c + c * s := by ring
        exact Real.exp_le_exp.mpr hlin
      calc Cβ β * Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t)
          = Cβ β * K₁' ^ (∑ t, β t) * Real.exp (cβ β * (s + 1)) := by ring
        _ ≤ Cβ β * K₁' ^ (∑ t, β t) * (Real.exp c * Real.exp (c * s)) :=
          mul_le_mul_of_nonneg_left he (mul_nonneg (hCβ0 β) (by positivity))
    calc Ct * max Sg 0 ≤ Ct0 * (Real.exp c * Real.exp (c * s)) * max Sg 0 :=
          mul_le_mul_of_nonneg_right h1 (le_max_right _ _)
      _ = M * Real.exp (c * s) := by rw [hMdef]; ring
  have hwgt02 : ∀ d, 0 ≤ wgt d ∧ wgt d ≤ 2 := by
    intro d
    simp only [hwgtdef]
    split_ifs with had
    · refine ⟨by positivity, ?_⟩
      have h1 : Real.sinh (aa - d) ≤ 0 := Real.sinh_nonpos_iff.mpr (by linarith)
      have h2 : Real.exp (Real.sqrt 2 * Real.sinh (aa - d)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) h1)
      linarith
    · exact ⟨by norm_num, le_rfl⟩
  have hwdec : ∀ d : ℕ, aa ≤ d →
      wgt d ≤ 2 * Real.exp (Real.sqrt 2 * Real.sinh (aa - d)) := by
    intro d hd
    have h : wgt d = 2 * Real.exp (Real.sqrt 2 * Real.sinh (aa - d)) := by
      simp only [hwgtdef]
      exact if_pos hd
    rw [h]
  obtain ⟨hsumT, hSbound⟩ := hSg Λ₀ aa wgt hΛ₀η le_rfl hwgt02 hwdec
  have hsumT' : Summable (fun d : ℕ => T d * wgt d) := by
    have heq : (fun d : ℕ => T d * wgt d) = (fun d : ℕ =>
        (1 + d : ℝ) ^ Nn * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ₀) ^ d * wgt d) := by
      funext d
      rw [hTdef]
    rw [heq]
    exact hsumT
  -- the leading scale motion budget
  set δ_lead := C₁ * εs * Z₀ with hδleaddef
  have hSbound' : ∑' d : ℕ, T d * wgt d ≤ Sg := by
    have heq : (fun d : ℕ => T d * wgt d) = (fun d : ℕ =>
        (1 + d : ℝ) ^ Nn * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ₀) ^ d * wgt d) := by
      funext d
      rw [hTdef]
    rw [heq]
    exact hSbound
  have hδlead0 : 0 ≤ δ_lead := by
    rw [hδleaddef]
    exact mul_nonneg (mul_nonneg hC₁.le hεs0) hZ₀pos.le
  have hδZ : δ_lead ≤ Z₀ / 24 := by
    rw [hδleaddef]
    calc C₁ * εs * Z₀ ≤ (1 / 24) * Z₀ :=
          mul_le_mul_of_nonneg_right hεs_24 hZ₀pos.le
      _ = Z₀ / 24 := by ring
  have hδ_ε : δ_lead ≤ C₁ * ε₀ := by
    rw [hδleaddef]
    have h1 : C₁ * εs * Z₀ ≤ C₁ * εs * (1 + Z₀) := by
      have := hεs0
      exact mul_le_mul_of_nonneg_left (by linarith only [hZ₀pos]) (mul_nonneg hC₁.le hεs0)
    have h2 : C₁ * εs * (1 + Z₀) ≤ C₁ * (ε₀ / (W * (1 + Z₀))) * (1 + Z₀) := by
      have h3 : εs * (1 + Z₀) ≤ (ε₀ / (W * (1 + Z₀))) * (1 + Z₀) :=
        mul_le_mul_of_nonneg_right hεs_le (by linarith)
      calc C₁ * εs * (1 + Z₀) = C₁ * (εs * (1 + Z₀)) := by ring
        _ ≤ C₁ * ((ε₀ / (W * (1 + Z₀))) * (1 + Z₀)) :=
          mul_le_mul_of_nonneg_left h3 hC₁.le
        _ = C₁ * (ε₀ / (W * (1 + Z₀))) * (1 + Z₀) := by ring
    have h4 : C₁ * (ε₀ / (W * (1 + Z₀))) * (1 + Z₀) = C₁ * ε₀ / W := by
      field_simp
    have h5 : C₁ * ε₀ / W ≤ C₁ * ε₀ := div_le_self (by positivity) hW
    linarith
  have hδη : δ_lead ≤ η / 24 := by
    have h1 : C₁ * ε₀ ≤ η / 24 := by
      have h := hε₀η
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 24 * C₁)] at h
      linarith only [h]
    linarith
  have hδπ : 3 * p * A₀ * δ_lead ≤ Real.pi / 4 := by
    have h1 : 3 * p * A₀ * C₁ * ε₀ ≤ Real.pi / 4 := by
      have h := hε₀π
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 12 * p * A₀ * C₁)] at h
      nlinarith only [h]
    have h2 : 3 * p * A₀ * δ_lead ≤ 3 * p * A₀ * (C₁ * ε₀) := by
      have h3 : 0 ≤ 3 * p * A₀ := by positivity
      exact mul_le_mul_of_nonneg_left hδ_ε h3
    linarith only [h1, h2]
  -- the radius written with the coarse motion budget
  have hr_late : r ≤ εm / (C_late * W) ^ (m + 1) := by
    have h1 : (C_late * W) ^ (m + 1) ≤ (C₀ * W) ^ (m + 1) := by
      have hbase : C_late * W ≤ C₀ * W := mul_le_mul_of_nonneg_right hC₀late hW0.le
      exact pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ C_late * W) hbase (m + 1)
    have h2 : r ≤ ε₀ / ((C_late * W) ^ (m + 1) * (1 + Z₀)) := by
      rw [hrdef]
      exact div_le_div_of_nonneg_left hε₀0.le (by positivity)
        (mul_le_mul_of_nonneg_right h1 (by linarith : (0:ℝ) ≤ 1 + Z₀))
    refine h2.trans (le_of_eq ?_)
    rw [hεmdef, div_div]
    congr 1
    ring
  -- facts at the center
  have hx₀ord : complexOrdinaryPart x₀ ∈ Yb.ordinaryDomain ∩
      Metric.ball (complexify b) (layerChartRadius A) :=
    LayerChartData.restrict_ordinaryDomain Yb _ hρ hx₀.1.1
  have hx₀Y : complexOrdinaryPart x₀ ∈ Y₂.ordinaryDomain :=
    LayerChartData.mem_restrict_ordinaryDomain Yb _ h2ρ hx₀ord.1
      (Metric.ball_subset_ball (by linarith) hx₀ord.2)
  have hx₀θ : ‖layerTheta Y₂ ((layerPresentation X C word Y₂ 0 0).pointAt j.val x₀)‖ < 1 / 4 :=
    hx₀.1.2.2.2
  have hx₀box : layerBoundedPointAt Yb (complexOrdinaryPart x₀) ∈
      layerBoundedBox S B.amplitude B.inputRadius B.parameterRadius := hx₀.2
  -- sharp facts for a point of the ball
  have hsharpBg : ∀ x, ‖x - x₀‖ < r → ∀ l,
      ‖(layerBaseExtension D).background (complexOrdinaryPart x) l -
        (layerBaseExtension D).background (complexOrdinaryPart x₀) l‖ ≤ εs := by
    intro x hd l
    have hlt : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ < r :=
      lt_of_le_of_lt (ordinaryPart_motion x₀ x) hd
    have h := hLb (complexOrdinaryPart x₀) hx₀ord.2 (complexOrdinaryPart x) (lt_of_lt_of_le hlt hr_le_rho) l
    have h2 : Lb * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ βm * r := by
      have h3 : Lb * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ Lb * r :=
        mul_le_mul_of_nonneg_left hlt.le hLb0
      have h4 : Lb * r ≤ βm * r :=
        mul_le_mul_of_nonneg_right (by rw [hβmdef]; linarith) hr0.le
      linarith
    linarith [h, h2, hβmr_εs]
  have hsharpClk : ∀ x, ‖x - x₀‖ < r →
      ‖Y₂.clock.value (complexOrdinaryPart x) - Y₂.clock.value (complexOrdinaryPart x₀)‖ ≤ εs := by
    intro x hd
    have hlt : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ < r :=
      lt_of_le_of_lt (ordinaryPart_motion x₀ x) hd
    have h := hLc (complexOrdinaryPart x₀) hx₀ord.2 (complexOrdinaryPart x) (lt_of_lt_of_le hlt hr_le_rho)
    have h2 : Lc * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ βm * r := by
      have h3 : Lc * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ Lc * r :=
        mul_le_mul_of_nonneg_left hlt.le hLc0
      have h4 : Lc * r ≤ βm * r :=
        mul_le_mul_of_nonneg_right (by rw [hβmdef]; linarith) hr0.le
      linarith
    linarith [h, h2, hβmr_εs]
  have hsharpScales : ∀ x, ‖x - x₀‖ < r → ∀ l : Fin m, j.val ≤ l.val →
      ‖flagScales (layerBaseExtension D) x l - flagScales (layerBaseExtension D) x₀ l‖ ≤ εs := by
    intro x hd l hl'
    have hXsh : ‖complexFreePart x - complexFreePart x₀‖ ≤ βm * r := by
      have h1 : ‖complexFreePart x - complexFreePart x₀‖ ≤ ‖x - x₀‖ := freePart_motion x₀ x
      have hβmr : r ≤ βm * r := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hβm1 hr0.le
      have h2 : ‖x - x₀‖ ≤ βm * r := hd.le.trans hβmr
      linarith
    have hsmall : βm * r * (4 * (1 + ∑ i', ∑ l', |F.coefficient i' l'|) * W) ^ m ≤ 1 := by
      have h1 : εs ≤ 1 := hεs1
      simpa [hεsdef, hQwdef, hScdef] using h1
    have hBraw : ∀ l, ‖(layerBaseExtension D).background (complexOrdinaryPart x) l -
        (layerBaseExtension D).background (complexOrdinaryPart x₀) l‖ ≤ βm * r := by
      intro l
      have hlt : ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ < r :=
        lt_of_le_of_lt (ordinaryPart_motion x₀ x) hd
      have h := hLb (complexOrdinaryPart x₀) hx₀ord.2 (complexOrdinaryPart x) (lt_of_lt_of_le hlt hr_le_rho) l
      have h2 : Lb * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ βm * r := by
        have h3 : Lb * ‖complexOrdinaryPart x - complexOrdinaryPart x₀‖ ≤ Lb * r :=
          mul_le_mul_of_nonneg_left hlt.le hLb0
        have h4 : Lb * r ≤ βm * r :=
          mul_le_mul_of_nonneg_right (by rw [hβmdef]; linarith) hr0.le
        linarith
      linarith
    have hbound := flagScales_motion_sharp (D := D) (F := F) hW (by positivity : 0 ≤ βm * r)
      (j := j.val) j.isLt x₀ x (fun l' hl'' => hWx l' (Fin.le_iff_val_le_val.mpr hl''))
      hBraw hXsh hsmall
    exact hbound l hl'
  -- the combined motion facts
  have hmotion : ∀ x, ‖x - x₀‖ < r →
      complexOrdinaryPart x ∈ Y₂.ordinaryDomain ∧
      layerBoundedPointAt Y₂ (complexOrdinaryPart x) ∈
        layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) ∧
      ‖layerTheta Y₂ ((layerPresentation X C word Y₂ 0 0).pointAt j.val x)‖ ≤ 3 / 8 ∧
      (∀ l : Fin m, j.val ≤ l.val → |(flagScales (layerBaseExtension D) x l).re| ≤ s + 1) ∧
      x ∈ layerWideDomain X C word Y₂ j.val ∧
      ‖flagScales (layerBaseExtension D) x i - flagScales (layerBaseExtension D) x₀ i‖ ≤ δ_lead ∧
      (∀ l : Fin m, j.val ≤ l.val → ‖flagScales (layerBaseExtension D) x l -
        flagScales (layerBaseExtension D) x₀ l‖ ≤ εs) ∧
      (∀ l, ‖(layerBaseExtension D).background (complexOrdinaryPart x) l -
        (layerBaseExtension D).background (complexOrdinaryPart x₀) l‖ ≤ εs) ∧
      ‖Y₂.clock.value (complexOrdinaryPart x) - Y₂.clock.value (complexOrdinaryPart x₀)‖ ≤ εs := by
    intro x hd
    have hdC : ‖x - x₀‖ < εm / (C_late * W) ^ (m + 1) := lt_of_lt_of_le hd hr_late
    obtain ⟨hxo, hxb, hbpt, hbgc, hclkc, hscC, hfac⟩ :=
      hmot j W εm hW hεm0 hεm1 x₀ x hx₀ord.2 hWx hdC
    have hxY : complexOrdinaryPart x ∈ Y₂.ordinaryDomain :=
      LayerChartData.mem_restrict_ordinaryDomain Yb _ h2ρ hxo hxb
    have hbox : layerBoundedPointAt Y₂ (complexOrdinaryPart x) ∈
        layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) :=
      mem_layerBoundedBox_of_near hx₀box (hbpt.trans (hεm_le.trans hε₀μ))
    have hssh := hsharpScales x hd
    have hbgsh := hsharpBg x hd
    have hclksh := hsharpClk x hd
    have hWxY : ∀ t : Fin (layerPresentation X C word Y₂ 0 0).count,
        ¬ (layerPresentation X C word Y₂ 0 0).Early j.val t →
        ‖((layerPresentation X C word Y₂ 0 0).pointAt j.val x₀).1 t‖ ≤ W := by
      intro t ht
      exact hWxLate t ht
    have hθpoly := hθ W εs x₀ x hεs0 (by linarith : (0:ℝ) ≤ W) hεs_κ hWxY
      (fun l hl' => hssh l hl') hbgsh (hK₀ _ hx₀Y) hclksh
    have hθ38 : ‖layerTheta Y₂ ((layerPresentation X C word Y₂ 0 0).pointAt j.val x)‖ ≤ 3 / 8 := by
      have hn := norm_sub_norm_le (layerTheta Y₂ ((layerPresentation X C word Y₂ 0 0).pointAt j.val x))
        (layerTheta Y₂ ((layerPresentation X C word Y₂ 0 0).pointAt j.val x₀))
      have hlt : κ₁ * εs * (1 + W) ≤ 1 / 8 := hΘsmall
      have h1 : ‖layerTheta Y₂ ((layerPresentation X C word Y₂ 0 0).pointAt j.val x)‖ ≤
          ‖layerTheta Y₂ ((layerPresentation X C word Y₂ 0 0).pointAt j.val x₀)‖ + 1 / 8 := by
        linarith
      linarith
    have hδ : ‖flagScales (layerBaseExtension D) x i - flagScales (layerBaseExtension D) x₀ i‖ ≤ δ_lead :=
      hlead εs x₀ x hεs0 hεs_C hbgsh hssh
    refine ⟨hxY, hbox, hθ38, ?_, ?_, hδ, hssh, hbgsh, hclksh⟩
    · intro l hl'
      have h1 := hsx l (Fin.le_iff_val_le_val.mpr hl')
      have h2 := hscC l (Fin.le_iff_val_le_val.mpr hl')
      have h3 : |(flagScales (layerBaseExtension D) x l).re -
          (flagScales (layerBaseExtension D) x₀ l).re| ≤ εm := by
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans h2
      have h4 := abs_sub_abs_le_abs_sub (flagScales (layerBaseExtension D) x l).re
        (flagScales (layerBaseExtension D) x₀ l).re
      have h5 : |(flagScales (layerBaseExtension D) x₀ l).re| ≤ s := h1
      have h5' : |(flagScales (layerBaseExtension D) x₀ l).re - 0| ≤ s := by simpa using h5
      linarith [hεm1]
    · exact ⟨hxY, hxY,
        layerBoundedBox_mono (by linarith [B.amplitude_positive]) (by linarith [B.input_positive])
          (by linarith [B.parameter_positive]) hbox, by linarith [hθ38]⟩


  -- the holomorphic extension
  set Zi : ComplexSpace (n + k) → ℂ := fun x => flagScales (layerBaseExtension D) x i with hZidef
  have hZi0 : ‖Zi x₀‖ = Z₀ := rfl
  set sq : ComplexSpace (n + k) × ComplexSpace (n + k) → ℂ :=
    fun pr => (Zi pr.1 * star (Zi (star pr.2))) ^ (1 / 2 : ℂ) with hsqdef
  set Ψ : ℕ → ComplexSpace (n + k) × ComplexSpace (n + k) → ℂ :=
    fun d pr => analyticStepC ((p : ℂ) * ((A₀ : ℂ) * sq pr) - d) with hΨdef
  set ext : ℕ → ComplexSpace (n + k) → ℂ :=
    fun d => (layerPresentation X C word Y₂ κ d).extract j.val hj α with hextdef
  have h2exp : layerExponent A (2 : Fin (m + 3)) = F.coefficient i := by
    simp [layerExponent, hidef, Nat.mod_eq_of_lt (show 2 < m + 3 by omega)]
  have hnot2 : ¬ (layerPresentation X C word Y₂ 0 0).Early j.val (2 : Fin (m + 3)) := by
    change ¬ flagFirstIndex (layerExponent A (2 : Fin (m + 3))) < j.val
    rw [h2exp]
    exact not_lt.mpr (by simpa [layerInverseIndex, ← hidef] using hσ)
  have hy2 : ∀ x : ComplexSpace (n + k),
      ((layerPresentation X C word Y₂ 0 0).pointAt j.val x).1 (2 : Fin (m + 3)) =
        1 / ((A₀ : ℂ) * Zi x) := by
    intro x
    have h := layerArgument_two_eq X C word Y₂ x
    simp only [FlagPresentation.pointAt]
    rw [if_neg hnot2]
    exact h
  have hbi : ∀ pr ∈ Metric.ball (x₀, star x₀) r, ‖pr.1 - x₀‖ < r ∧ ‖star pr.2 - x₀‖ < r := by
    intro pr hpr
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hpr
    refine ⟨hpr.1, ?_⟩
    have h : star pr.2 - x₀ = star (pr.2 - star x₀) := by rw [star_sub, star_star]
    rw [h, norm_star]
    exact hpr.2
  -- the product of the leading scales is close to the squared modulus
  have hw : ∀ pr ∈ Metric.ball (x₀, star x₀) r,
      ‖Zi pr.1 * star (Zi (star pr.2)) - (Z₀ : ℂ) ^ 2‖ ≤ 3 * δ_lead * Z₀ := by
    intro pr hpr
    obtain ⟨h1, h2⟩ := hbi pr hpr
    obtain ⟨-, -, -, -, -, hda, -, -, -⟩ := hmotion pr.1 h1
    obtain ⟨-, -, -, -, -, hdb, -, -, -⟩ := hmotion (star pr.2) h2
    have hda' : ‖Zi pr.1 - Zi x₀‖ ≤ δ_lead := hda
    have hdb' : ‖Zi (star pr.2) - Zi x₀‖ ≤ δ_lead := hdb
    have hZ : (Z₀ : ℂ) ^ 2 = Zi x₀ * star (Zi x₀) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hZi0]
      norm_cast
    have hexp : Zi pr.1 * star (Zi (star pr.2)) - Zi x₀ * star (Zi x₀) =
        (Zi pr.1 - Zi x₀) * star (Zi x₀) + Zi x₀ * star (Zi (star pr.2) - Zi x₀) +
          (Zi pr.1 - Zi x₀) * star (Zi (star pr.2) - Zi x₀) := by
      rw [star_sub]; ring
    rw [hZ, hexp]
    have hn1 : ‖(Zi pr.1 - Zi x₀) * star (Zi x₀)‖ ≤ δ_lead * Z₀ := by
      rw [norm_mul, norm_star, hZi0]
      exact mul_le_mul_of_nonneg_right hda' hZ₀pos.le
    have hn2 : ‖Zi x₀ * star (Zi (star pr.2) - Zi x₀)‖ ≤ Z₀ * δ_lead := by
      rw [norm_mul, norm_star, hZi0]
      exact mul_le_mul_of_nonneg_left hdb' hZ₀pos.le
    have hn3 : ‖(Zi pr.1 - Zi x₀) * star (Zi (star pr.2) - Zi x₀)‖ ≤ δ_lead * δ_lead := by
      rw [norm_mul, norm_star]
      exact mul_le_mul hda' hdb' (norm_nonneg _) hδlead0
    calc _ ≤ ‖(Zi pr.1 - Zi x₀) * star (Zi x₀) +
          Zi x₀ * star (Zi (star pr.2) - Zi x₀)‖ +
          ‖(Zi pr.1 - Zi x₀) * star (Zi (star pr.2) - Zi x₀)‖ := norm_add_le _ _
      _ ≤ δ_lead * Z₀ + Z₀ * δ_lead + δ_lead * δ_lead := by
          have := norm_add_le ((Zi pr.1 - Zi x₀) * star (Zi x₀))
            (Zi x₀ * star (Zi (star pr.2) - Zi x₀))
          linarith
      _ ≤ 3 * δ_lead * Z₀ := by
        have hquad : δ_lead * δ_lead ≤ δ_lead * Z₀ / 24 := by
          calc δ_lead * δ_lead ≤ δ_lead * (Z₀ / 24) :=
                mul_le_mul_of_nonneg_left hδZ hδlead0
            _ = δ_lead * Z₀ / 24 := by ring
        have hdz : 0 ≤ δ_lead * Z₀ := mul_nonneg hδlead0 hZ₀pos.le
        calc δ_lead * Z₀ + Z₀ * δ_lead + δ_lead * δ_lead =
              2 * (δ_lead * Z₀) + δ_lead * δ_lead := by ring
          _ ≤ 2 * (δ_lead * Z₀) + (δ_lead * Z₀) / 24 := by
            calc 2 * (δ_lead * Z₀) + δ_lead * δ_lead =
                  δ_lead * δ_lead + 2 * (δ_lead * Z₀) := by ring
              _ ≤ (δ_lead * Z₀) / 24 + 2 * (δ_lead * Z₀) := add_le_add_left hquad _
              _ = 2 * (δ_lead * Z₀) + (δ_lead * Z₀) / 24 := by ring
          _ ≤ 3 * (δ_lead * Z₀) := by linarith only [hdz]
          _ = 3 * δ_lead * Z₀ := by ring
  have hsqb : ∀ pr ∈ Metric.ball (x₀, star x₀) r, ‖sq pr - (Z₀ : ℂ)‖ ≤ 3 * δ_lead := by
    intro pr hpr
    have h := norm_cpow_half_sub_le (Zi pr.1 * star (Zi (star pr.2))) hZ₀pos
    calc ‖sq pr - (Z₀ : ℂ)‖ ≤ ‖Zi pr.1 * star (Zi (star pr.2)) - (Z₀ : ℂ) ^ 2‖ / Z₀ := h
      _ ≤ 3 * δ_lead * Z₀ / Z₀ := by gcongr; exact hw pr hpr
      _ = 3 * δ_lead := by rw [mul_div_assoc, div_self hZ₀pos.ne', mul_one]
  have hvre : ∀ (z : ℂ) (d : ℕ), ((p : ℂ) * ((A₀ : ℂ) * z) - d).re = p * A₀ * z.re - d := by
    intro z d
    simp
    ring
  have hvim : ∀ (z : ℂ) (d : ℕ), ((p : ℂ) * ((A₀ : ℂ) * z) - d).im = p * A₀ * z.im := by
    intro z d
    simp
    ring
  have hvIm : ∀ pr ∈ Metric.ball (x₀, star x₀) r, ∀ d : ℕ,
      |((p : ℂ) * ((A₀ : ℂ) * sq pr) - d).im| ≤ Real.pi / 4 := by
    intro pr hpr d
    rw [hvim]
    have h1 : |(sq pr).im| ≤ 3 * δ_lead := by
      have h2 : (sq pr).im = (sq pr - (Z₀ : ℂ)).im := by simp
      rw [h2]
      exact (Complex.abs_im_le_norm _).trans (hsqb pr hpr)
    rw [abs_mul, abs_of_nonneg (mul_nonneg hp.le hA₀pos.le)]
    calc p * A₀ * |(sq pr).im| ≤ p * A₀ * (3 * δ_lead) := by gcongr
      _ = 3 * p * A₀ * δ_lead := by ring
      _ ≤ Real.pi / 4 := hδπ
  have hvRe : ∀ pr ∈ Metric.ball (x₀, star x₀) r, ∀ d : ℕ,
      ((p : ℂ) * ((A₀ : ℂ) * sq pr) - d).re ≤ aa - d := by
    intro pr hpr d
    rw [hvre]
    have h1 : (sq pr).re ≤ Z₀ + 3 * δ_lead := by
      have h2 : (sq pr).re = Z₀ + (sq pr - (Z₀ : ℂ)).re := by simp
      rw [h2]
      linarith [(Complex.re_le_norm _).trans (hsqb pr hpr)]
    have h2 : p * A₀ * (sq pr).re ≤ p * A₀ * (Z₀ + 3 * δ_lead) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hp.le hA₀pos.le)
    have h3 : p * A₀ * (Z₀ + 3 * δ_lead) ≤ aa := by
      rw [haadef, hΛ₀def]
      have hδsmall : 3 * δ_lead ≤ Z₀ / 8 := by linarith only [hδZ]
      have hZsmall : Z₀ + 3 * δ_lead ≤ 9 / 8 * Z₀ := by linarith only [hδsmall]
      calc p * A₀ * (Z₀ + 3 * δ_lead) ≤ p * A₀ * (9 / 8 * Z₀) :=
            mul_le_mul_of_nonneg_left hZsmall (mul_nonneg hp.le hA₀pos.le)
        _ = 9 / 8 * p * (A₀ * Z₀) := by ring
        _ ≤ 9 / 8 * p * (115 / 96 * A₀ * Z₀) := by
          have hcoef : (1 : ℝ) ≤ 115 / 96 := by norm_num
          have hbase : 0 ≤ 9 / 8 * p * (A₀ * Z₀) := by positivity
          calc 9 / 8 * p * (A₀ * Z₀) = (9 / 8 * p * (A₀ * Z₀)) * 1 := by ring
            _ ≤ (9 / 8 * p * (A₀ * Z₀)) * (115 / 96) :=
              mul_le_mul_of_nonneg_left hcoef hbase
            _ = 9 / 8 * p * (115 / 96 * A₀ * Z₀) := by ring
    linarith
  have hΨb : ∀ pr ∈ Metric.ball (x₀, star x₀) r, ∀ d : ℕ, ‖Ψ d pr‖ ≤ wgt d := by
    intro pr hpr d
    have him : |((p : ℂ) * ((A₀ : ℂ) * sq pr) - d).im| ≤ Real.pi / 4 := hvIm pr hpr d
    simp only [hΨdef, hwgtdef]
    split_ifs with had
    · have hre := hvRe pr hpr d
      refine (norm_analyticStepC_le_of_re_nonpos him (by linarith)).trans ?_
      gcongr
      exact Real.sinh_le_sinh.mpr hre
    · exact norm_analyticStepC_le him
  -- the bounds of the extractions on the ball
  have hextb : ∀ x, ‖x - x₀‖ < r → ∀ d, ‖ext d x‖ ≤ Ct * T d := by
    intro x hd d
    obtain ⟨hxY, hbox, hθ38, hre, -, hδx, -, hbgx, -⟩ := hmotion x hd
    have hδx' : ‖Zi x - Zi x₀‖ ≤ δ_lead := hδx
    have hZxl : 23 / 24 * Z₀ ≤ ‖Zi x‖ := by
      have h1 := norm_sub_norm_le (Zi x₀) (Zi x)
      rw [norm_sub_rev (Zi x₀) (Zi x), hZi0] at h1
      linarith [hδx', hδZ]
    have hρb : ‖((layerPresentation X C word Y₂ 0 0).pointAt j.val x).1 (2 : Fin (m + 3))‖ /
        ‖1 + layerTheta Y₂ ((layerPresentation X C word Y₂ 0 0).pointAt j.val x)‖ ≤ 2 / Λ₀ := by
      rw [hy2 x, norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA₀pos.le]
      have h1 : 5 / 8 ≤ ‖1 + layerTheta Y₂ ((layerPresentation X C word Y₂ 0 0).pointAt j.val x)‖ := by
        have h := norm_sub_norm_le (1 : ℂ)
          (-(layerTheta Y₂ ((layerPresentation X C word Y₂ 0 0).pointAt j.val x)))
        rw [sub_neg_eq_add, norm_one, norm_neg] at h
        linarith
      have hpos : 0 < A₀ * ‖Zi x‖ * ‖1 + layerTheta Y₂ ((layerPresentation X C word Y₂ 0 0).pointAt j.val x)‖ :=
        mul_pos (mul_pos hA₀pos (by linarith [hZxl, hZ₀pos])) (by linarith [h1])
      rw [div_div, div_le_div_iff₀ hpos hΛ₀pos]
      have hprod : (23 / 24 * Z₀) * (5 / 8) ≤ ‖Zi x‖ *
          ‖1 + layerTheta Y₂ ((layerPresentation X C word Y₂ 0 0).pointAt j.val x)‖ :=
        mul_le_mul hZxl h1 (by norm_num) (norm_nonneg _)
      rw [hΛ₀def]
      nlinarith only [hprod, mul_le_mul_of_nonneg_left hprod hA₀pos.le,
        mul_pos hA₀pos hZ₀pos]
    rw [show ext d x = (layerPresentation X C word Y₂ κ d).extract j.val hj α x from rfl,
      (layerPresentation X C word Y₂ κ d).extract_eq_sum j.val hj α hfin x, hCtdef,
      Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β hβ => ?_)
    have hearly : ∀ t, (layerPresentation X C word Y₂ 0 0).Early j.val t →
        ((layerPresentation X C word Y₂ 0 0).pointAt j.val x).1 t = 0 := fun t ht => by
      simp only [FlagPresentation.pointAt]
      exact if_pos ht
    have hcoef := hCβ β hβ d ((layerPresentation X C word Y₂ 0 0).pointAt j.val x) hxY hbox
      hearly hθ38
    have hpt : (layerPresentation X C word Y₂ κ d).pointAt j.val x =
        (layerPresentation X C word Y₂ 0 0).pointAt j.val x := rfl
    have hsh : ∀ t, ‖(layerPresentation X C word Y₂ κ d).shifted j.val t x‖ ≤
        Real.exp (nν t * (s + 1)) * K₁' := by
      intro t
      simp only [FlagPresentation.shifted, norm_mul]
      exact mul_le_mul (norm_flagShiftFrom_le
        ((layerBaseExtension D).restrict (2 * layerChartRadius A) h2ρ) j.val (layerExponent A t) x
        (by linarith) (fun l hl => hre l hl))
        ((hK₁ _ hxY t).trans (le_max_right _ _)) (norm_nonneg _) (Real.exp_pos _).le
    have hprod : ‖∏ t, (layerPresentation X C word Y₂ κ d).shifted j.val t x ^ β t‖ ≤
        Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := by
      rw [norm_prod]
      have hprodEq : ∏ t, (Real.exp (nν t * (s + 1)) * K₁') ^ β t =
          Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := by
        rw [Finset.prod_congr rfl (fun t _ => mul_pow (Real.exp (nν t * (s + 1))) K₁' (β t)),
          Finset.prod_mul_distrib]
        congr 1
        · rw [Finset.prod_congr rfl (fun t _ => (Real.exp_nat_mul (nν t * (s + 1)) (β t)).symm),
            ← Real.exp_sum]
          congr 1
          show ∑ t, (β t : ℝ) * (nν t * (s + 1)) = (∑ t, (β t : ℝ) * nν t) * (s + 1)
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
        · exact Finset.prod_pow_eq_pow_sum _ _ _
      calc ∏ t, ‖(layerPresentation X C word Y₂ κ d).shifted j.val t x ^ β t‖
          ≤ ∏ t, (Real.exp (nν t * (s + 1)) * K₁') ^ β t := by
            refine Finset.prod_le_prod₀ (fun t _ => norm_nonneg _) (fun t _ => ?_)
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hsh t) _
        _ = Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) := hprodEq
    have hpowN : (1 + d : ℝ) ^ (∑ t, β t) ≤ (1 + d : ℝ) ^ Nn :=
      pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) (hNβ β hβ)
    have hρd : (‖((layerPresentation X C word Y₂ 0 0).pointAt j.val x).1 (2 : Fin (m + 3))‖ /
        ‖1 + layerTheta Y₂ ((layerPresentation X C word Y₂ 0 0).pointAt j.val x)‖) ^ d ≤
          (2 / Λ₀) ^ d := pow_le_pow_left₀ (by positivity) hρb d
    have hcoefN : ‖smallTaylorCoeff (layerPresentation X C word Y₂ κ d).value
        ((layerPresentation X C word Y₂ 0 0).pointAt j.val x) β‖ ≤
        Cβ β * (1 + d : ℝ) ^ Nn * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ₀) ^ d := by
      refine hcoef.trans ?_
      have hC := hCβ0 β
      have hG : (0 : ℝ) ≤ Gg ^ (d + 1) := pow_nonneg hGg.le _
      have hF : (0 : ℝ) ≤ (d.factorial : ℝ) := by positivity
      have hQ : (0 : ℝ) ≤ (1 + d : ℝ) ^ Nn := by positivity
      have hR : (0 : ℝ) ≤ (‖((layerPresentation X C word Y₂ 0 0).pointAt j.val x).1 (2 : Fin (m + 3))‖ /
          ‖1 + layerTheta Y₂ ((layerPresentation X C word Y₂ 0 0).pointAt j.val x)‖) ^ d :=
        pow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) d
      have hS : (0 : ℝ) ≤ (2 / Λ₀) ^ d := pow_nonneg (div_nonneg (by norm_num) hΛ₀pos.le) d
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpowN hC) hG) hF) hρd hR
        (mul_nonneg (mul_nonneg (mul_nonneg hC hQ) hG) hF)
    rw [norm_mul, hpt]
    calc ‖smallTaylorCoeff (layerPresentation X C word Y₂ κ d).value
          ((layerPresentation X C word Y₂ 0 0).pointAt j.val x) β‖ *
          ‖∏ t, (layerPresentation X C word Y₂ κ d).shifted j.val t x ^ β t‖
        ≤ (Cβ β * (1 + d : ℝ) ^ Nn * Gg ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ₀) ^ d) *
            (Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t)) :=
          mul_le_mul hcoefN hprod (norm_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hCβ0 β) (by positivity))
              (pow_nonneg hGg.le _)) (by positivity))
              (pow_nonneg (div_nonneg (by norm_num) hΛ₀pos.le) d))
      _ = Cβ β * Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t) * T d := by
          rw [hTdef]; ring
  -- the diagonal series is holomorphic on the bidisk of radius `r`
  have hanal : AnalyticOnNhd ℂ (fun pr : ComplexSpace (n + k) × ComplexSpace (n + k) =>
      ∑' d : ℕ, Ψ d pr * ext d pr.1) (Metric.ball (x₀, star x₀) r) := by
    refine analyticOnNhd_tsum_of_bound Metric.isOpen_ball (u := fun d => Ct * (T d * wgt d))
      (fun d pr hpr => ?_) (hsumT'.mul_left Ct) (fun d pr hpr => ?_)
    · obtain ⟨h1, h2⟩ := hbi pr hpr
      obtain ⟨hxY, -, -, -, hxU, -, -, -, -⟩ := hmotion pr.1 h1
      obtain ⟨hyY, -, -, -, -, -, -, -, -⟩ := hmotion (star pr.2) h2
      have hextA : AnalyticAt ℂ (fun pr : ComplexSpace (n + k) × ComplexSpace (n + k) =>
          ext d pr.1) pr :=
        ((layerWidePresentation X C word Y₂ κ d).analyticOnNhd_extract j.val hj α pr.1 hxU).comp
          analyticAt_fst
      have hZiA : AnalyticAt ℂ Zi pr.1 :=
        analyticOnNhd_flagScales (layerBaseExtension D) i pr.1 hxY.1.1.1
      have hstarA : AnalyticAt ℂ (fun y => star (Zi (star y))) pr.2 :=
        analyticOnNhd_star_comp_star (analyticOnNhd_flagScales (layerBaseExtension D) i) pr.2
          hyY.1.1.1
      have hbase : AnalyticAt ℂ
          (fun pr : ComplexSpace (n + k) × ComplexSpace (n + k) =>
            Zi pr.1 * star (Zi (star pr.2))) pr :=
        (hZiA.comp analyticAt_fst).mul (hstarA.comp analyticAt_snd)
      have hslit : Zi pr.1 * star (Zi (star pr.2)) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]; left
        have h := hw pr hpr
        have h3 : |(Zi pr.1 * star (Zi (star pr.2)) - (Z₀ : ℂ) ^ 2).re| ≤
            3 * δ_lead * Z₀ := (Complex.abs_re_le_norm _).trans h
        have h4 : ((Z₀ : ℂ) ^ 2).re = Z₀ ^ 2 := by norm_cast
        rw [Complex.sub_re, h4] at h3
        nlinarith only [abs_le.mp h3, hδZ, hZ₀pos]
      have hsqA : AnalyticAt ℂ sq pr := hbase.cpow analyticAt_const hslit
      have hvA : AnalyticAt ℂ (fun pr => (p : ℂ) * ((A₀ : ℂ) * sq pr) - d) pr :=
        (analyticAt_const.mul (analyticAt_const.mul hsqA)).sub analyticAt_const
      have hΨA : AnalyticAt ℂ (Ψ d) pr := by
        have him : |((p : ℂ) * ((A₀ : ℂ) * sq pr) - d).im| ≤ Real.pi / 4 := hvIm pr hpr d
        have hstep : AnalyticAt ℂ analyticStepC ((p : ℂ) * ((A₀ : ℂ) * sq pr) - d) :=
          analyticOnNhd_analyticStepC _ (lt_of_le_of_lt him (by linarith [Real.pi_pos]))
        exact AnalyticAt.comp (g := analyticStepC)
          (f := fun pr => (p : ℂ) * ((A₀ : ℂ) * sq pr) - d) hstep hvA
      exact hΨA.mul hextA
    · obtain ⟨h1, -⟩ := hbi pr hpr
      rw [norm_mul]
      calc ‖Ψ d pr‖ * ‖ext d pr.1‖ ≤ wgt d * (Ct * T d) :=
            mul_le_mul (hΨb pr hpr d) (hextb _ h1 d) (norm_nonneg _) (hwgt02 d).1
        _ = Ct * (T d * wgt d) := by ring
  -- the diagonal series agrees with the polarized prefix function on the bidisk
  have hpol : ∀ pr ∈ Metric.ball (x₀, star x₀) r,
      layerPolarizedPrefix X C word A j.val j.isLt.le α pr = ∑' d : ℕ, Ψ d pr * ext d pr.1 := by
    intro pr _
    unfold layerPolarizedPrefix
    exact tsum_congr fun d => rfl
  -- the bound of the diagonal series on the bidisk
  have hbound : ∀ pr ∈ Metric.ball (x₀, star x₀) r,
      ‖∑' d : ℕ, Ψ d pr * ext d pr.1‖ ≤ M * Real.exp (c * s) := by
    intro pr hpr
    have hsum : Summable fun d => ‖Ψ d pr * ext d pr.1‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) (hsumT'.mul_left Ct)
      obtain ⟨h1, -⟩ := hbi pr hpr
      rw [norm_mul]
      calc ‖Ψ d pr‖ * ‖ext d pr.1‖ ≤ wgt d * (Ct * T d) :=
            mul_le_mul (hΨb pr hpr d) (hextb _ h1 d) (norm_nonneg _) (hwgt02 d).1
        _ = Ct * (T d * wgt d) := by ring
    calc ‖∑' d, Ψ d pr * ext d pr.1‖ ≤ ∑' d, ‖Ψ d pr * ext d pr.1‖ := norm_tsum_le_tsum_norm hsum
      _ ≤ ∑' d, Ct * (T d * wgt d) := by
          refine hsum.tsum_le_tsum (fun d => ?_) (hsumT'.mul_left Ct)
          obtain ⟨h1, -⟩ := hbi pr hpr
          rw [norm_mul]
          calc ‖Ψ d pr‖ * ‖ext d pr.1‖ ≤ wgt d * (Ct * T d) :=
                mul_le_mul (hΨb pr hpr d) (hextb _ h1 d) (norm_nonneg _) (hwgt02 d).1
            _ = Ct * (T d * wgt d) := by ring
      _ = Ct * ∑' d, T d * wgt d := tsum_mul_left
      _ ≤ Ct * max Sg 0 := by
          refine mul_le_mul_of_nonneg_left ?_ hCt0
          exact hSbound' |>.trans (le_max_left _ _)
      _ ≤ M * Real.exp (c * s) := hCtM
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact AnalyticOnNhd.congr Metric.isOpen_ball hanal (fun pr hpr => (hpol pr hpr).symm)
  · intro x _hx
    have hval : layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α =
        layerPrefixValue X C word Y₂ j.val hj α := rfl
    rw [hval]
    show (∑' d : ℕ, layerBandWeight X C word A ((layerBaseExtension D).restrict (2 * layerChartRadius A) h2ρ) j.val κ d x * ext d x) =
      ∑' d, Ψ d (x, star x) * ext d x
    refine tsum_congr fun d => ?_
    congr 1
    have hsqx : sq (x, star x) = (‖Zi x‖ : ℂ) := by
      simp only [hsqdef, star_star]
      exact cpow_half_mul_star (Zi x)
    simp only [layerBandWeight, if_pos hσ, layerTruncationWeight, layerLeadModulus, hΨdef, hsqx]
    rw [← analyticStepC_ofReal]
    congr 1
    push_cast
    rfl
  · intro pr hpr
    rw [hpol pr hpr]
    exact hbound pr hpr
  · -- derivative bound along the lines of the polarized series (line derivatives, then Fréchet on the half ball)
    have hbiR : ∀ (ρ : ℝ) (pr : ComplexSpace (n + k) × ComplexSpace (n + k)),
        pr ∈ Metric.ball (x₀, star x₀) ρ → ‖pr.1 - x₀‖ < ρ ∧ ‖star pr.2 - x₀‖ < ρ := by
      intro ρ pr hpr
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hpr
      refine ⟨hpr.1, ?_⟩
      have h : star pr.2 - x₀ = star (pr.2 - star x₀) := by rw [star_sub, star_star]
      rw [h, norm_star]
      exact hpr.2
    have hZa : AnalyticOnNhd ℂ Zi (Metric.ball x₀ r) := fun x hx =>
      analyticOnNhd_flagScales (layerBaseExtension D) i x
        (hmotion x (by rwa [Metric.mem_ball, dist_eq_norm] at hx)).1.1.1.1
    have hCt_le : Ct ≤ Ct0 * Real.exp (c * (s + 1)) := by
      rw [hCtdef, hCt0def, Finset.sum_mul]
      refine Finset.sum_le_sum fun β hβ => ?_
      have h1 : Real.exp (cβ β * (s + 1)) ≤ Real.exp (c * (s + 1)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hcβc β hβ) (by linarith))
      have h0 : 0 ≤ Cβ β * K₁' ^ (∑ t, β t) := mul_nonneg (hCβ0 β) (by positivity)
      calc Cβ β * Real.exp (cβ β * (s + 1)) * K₁' ^ (∑ t, β t)
          = (Cβ β * K₁' ^ (∑ t, β t)) * Real.exp (cβ β * (s + 1)) := by ring
        _ ≤ (Cβ β * K₁' ^ (∑ t, β t)) * Real.exp (c * (s + 1)) := mul_le_mul_of_nonneg_left h1 h0
    have hE : ∀ x ∈ Metric.ball x₀ r, ∀ k : ℕ,
        ‖ext k x‖ ≤ Ct0 * Real.exp (c * (s + 1)) *
          ((1 + (k : ℝ)) ^ Nn * Gg ^ (k + 1) * (k.factorial : ℝ) * (2 / (115 / 96 * A₀ * Z₀)) ^ k) := by
      intro x hx k
      have hx' : ‖x - x₀‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hx
      have h1 := hextb x hx' k
      have h2 : Ct * T k ≤ Ct0 * Real.exp (c * (s + 1)) * T k :=
        mul_le_mul_of_nonneg_right hCt_le (hT0 k)
      exact h1.trans h2
    have hline : ∀ pt ∈ Metric.ball (x₀, star x₀) (r / 2), ∀ e : ComplexSpace (n + k), ‖e‖ ≤ 1 →
        ‖deriv (fun s' : ℂ => ∑' d : ℕ, Ψ d (pt.1, pt.2 + s' • e) * ext d pt.1) 0‖ ≤
          500 * (Ct0 * Real.exp (c * (s + 1))) * Sθ * (3 * p * A₀ * Z₀ / r) *
            Real.exp (-(cθ * (p * A₀ * Z₀ / 2))) := by
      intro pt hpt e he
      obtain ⟨h1, h2⟩ := hbiR (r / 2) pt hpt
      have hxr : pt.1 ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, dist_eq_norm]
        linarith
      exact IndepDeriv.line_series_deriv_bound (d := n + k) Nn hGg hp hA₀pos hη hcθ
        (mul_nonneg hCt00 (Real.exp_pos _).le) htailθ hr0 hZ₀pos hZa hZi0 hδlead0 hδZ
        (fun x hx => (by
          obtain ⟨-, -, -, -, -, hδx, -, -, -⟩ := hmotion x (by rwa [Metric.mem_ball, dist_eq_norm] at hx)
          exact hδx))
        hδπ hZ₀η hxr h2 he (fun k x => ext k x) hE
    have hGanal : AnalyticOnNhd ℂ (layerPolarizedPrefix X C word A j.val j.isLt.le α)
        (Metric.ball (x₀, star x₀) r) :=
      AnalyticOnNhd.congr Metric.isOpen_ball hanal (fun pr hpr => (hpol pr hpr).symm)
    have hfd := IndepDeriv.fderiv_bound_of_line (d := n + k)
      (G := layerPolarizedPrefix X C word A j.val j.isLt.le α)
      (Ser := fun pr => ∑' d : ℕ, Ψ d pr * ext d pr.1) (x₀ := x₀) (R := r / 2)
      (ε := 500 * (Ct0 * Real.exp (c * (s + 1))) * Sθ * (3 * p * A₀ * Z₀ / r) *
        Real.exp (-(cθ * (p * A₀ * Z₀ / 2))))
      (hGanal.mono (Metric.ball_subset_ball (by linarith)))
      (fun pr hpr => hpol pr (Metric.ball_subset_ball (by linarith) hpr)) hline
    intro pt hpt e he
    exact hfd pt hpt e he

end IndepBidisk


/- Proof sketch of the analytic core (`layer_independentDefect_input_bound`). Write the polarized prefix as
`G p = ∑' d, ψ(v(p) - d) e_d(p.1)` with `v := p_κ A₀ (sq)`, the extractions `e_d` holomorphic in `p.1` alone and
`ψ` the holomorphic step profile; only the weight `ψ(v - d)` depends on `p.2`.
(1) Abel summation against `S_d - S_J`, where `S_d := ∑_{d' ≤ d} e_{d'}` and `J := ⌊Re v / 2⌋`; the weight
differences telescope to `ψ(v)`.
(2) For `d ≤ 2 Re v` the Gevrey bound of the extractions gives `‖S_d - S_J‖ ≲ 2^{-J}`; beyond `2 Re v` the derivative
of the step profile on the strip `|Im| ≤ π/4` is doubly exponentially small (`deriv_analyticStepC_of_ne`,
`norm_deriv_analyticStepC_le`).
(3) Hence `‖D₂ G p (0, e)‖ ≤ C e^{C s} exp (-c |q₀|)` on the polarized bidisk of `layerPrefixWeighted_bidisk`. The
diagonal-restriction estimate for independent jets (a bound by `2 ε (2/δ)^N` at the centre) turns this into the bound
for the independent defects, with radius `δ := R/(N+1)`.
Choose `c₀` from the fixed leading coefficient and the step-profile constant.
Read `K` from `T.ordinary_room_growth` and `C` from the bidisk bound on `s`.
Apply `layer_prefix_lead_modulus_small` (stable: `stable_prefix_lead_modulus_small`)
at `δ = c₀ / (2 * max(C, K))`, and intersect that threshold with the decay threshold.
(4) The constant `c₀` is free, for example `min (A₀ / 4) ((log 2 / 4) p_κ A₀)`. -/
/-- Pointwise form of the independent anti-holomorphic defects of the weighted prefix function of a layer jet at the
test inputs: they are bounded by a constant times an exponential of minus a multiple of the modulus of the leading
scale, uniformly over the family, with every requested independent derivative.
Source: `07-regular.tex:511–526`. -/


private theorem layer_independentDefect_input_bound (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        layerLabelPrefix X C A word sign j α → j.val ≤ layerInverseIndex A →
        ∀ word' ∈ (layerRequestPlan X C hC A word R').working.derivatives, ∀ l : Fin (n + k),
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
          ‖inputDefect l (complexIndependentJet word'
              (layerPrefixValue X C word (layerChartData A) j.val j.isLt.le α)) ((T.test i).input z)‖ ≤
            K * Real.exp (-(c₀ * ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖)) := by
  exact layer_independentDefect_input_bound_of_bidisk X C hC A word R' T hrooms
    (IndepBidisk.layerPrefixWeighted_bidisk X C word A)
    inputDefect_jet_bound_polarized

/-- The independent anti-holomorphic defects of the weighted prefix raw functions of a re-evaluated layer jet are
exponentially small in the modulus of the leading scale, with every requested derivative.
Source: `07-regular.tex:511–526`. -/
theorem layer_weightedDefect_bound_independent (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hrooms : ∀ i, ChartTestRooms (layerChartExtension A) (T.test i))
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i)) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ EventuallyInThreshold T fun K H =>
      ∀ i sign (j : Fin m) (α : Space j.val),
        (layerRequestPlan X C hC A word R').working.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
        layerLabelPrefix X C A word sign j α → j.val ≤ layerInverseIndex A →
        ∀ word' ∈ (layerRequestPlan X C hC A word R').working.derivatives, ∀ l : Fin (n + k),
        ∀ z, z ∈ ((T.test i).geometry.room sign j).domain →
          z ∈ (E' i).domain sign ⟨j.castSucc, α⟩ → H.Ready (T.test i).path z.re →
          ‖liftedDefect ((E' i).raw sign ⟨j.castSucc, α⟩) word' (.independent l) z‖ ≤
            K * Real.exp (-(c₀ * ‖flagScales (layerChartExtension A) ((T.test i).input z) (layerLeadNode A)‖)) := by
  classical
  obtain ⟨c₀, hc₀, hP⟩ := layer_independentDefect_input_bound X C hC A word R' T hT hrooms
  refine ⟨c₀, hc₀, ?_⟩
  unfold EventuallyInThreshold at hP ⊢
  obtain ⟨K₀, H₀, hH₀, hP'⟩ := hP
  refine ⟨K₀, H₀, hH₀, fun K H hK hH => ?_⟩
  intro i sign j α hlab hprefix hσ word' hword' l z hz admitted hready
  have seedMem : z ∈ (seed i).domain sign ⟨j.castSucc, α⟩ := (hE i).domain ▸ admitted
  rw [chartReevaluation_raw_liftedDefect X C hC A word R' T seed E' hE i sign j α hlab word' (.independent l) z seedMem,
    liftedDefect_independent_eq X C hC A word T seed i sign j α hlab hprefix word' l z seedMem]
  exact hP' K H hK hH i sign j α hlab hprefix hσ word' hword' l z hz hready

end Hilbert16.OneRateLayers
