import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastBall
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.BandScalePhase
import Hilbert16.MixedLayers.Weighted.Pending.FastExtraWeightBound
import Hilbert16.MixedLayers.Weighted.Pending.FastFactorBound
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioCorrections
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioCorrections.Analytic
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioCorrections.Presentation
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioCorrections.Slots
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioPointValue
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioRegular
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioShape
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioUnitShape
import Hilbert16.MixedLayers.Weighted.Pending.RoomVerticalSegment
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.MixedLayers.Weighted.PoleMargins
import Hilbert16.MixedLayers.Weighted.PreChart
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmallBox
import Hilbert16.Retest.PrefixSupport
/-!
# Real detuning persists at small imaginary parts
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}


open scoped Topology

private theorem exponentOfCoordinates_neg_of_leading {m : ℕ} {v : Space m} {j : Fin m}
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
    · have hjpos : 0 < j.val := by
        have hjne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        omega
      have hzeroHead : v 0 = 0 := hzero 0 (by exact hjpos)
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

private theorem flagFirstIndex_eq_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) :
    flagFirstIndex ν = Nat.find h := by
  classical
  simp only [flagFirstIndex]
  exact dif_pos h

private theorem flagFirstIndex_lt_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν < m := by
  rw [flagFirstIndex_eq_of_exists h]
  exact (Nat.find_spec h).1

private theorem flagFirstIndex_ne_zero_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) {hf : flagFirstIndex ν < m} :
    ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := by
  have hidx : (⟨flagFirstIndex ν, hf⟩ : Fin m) = ⟨Nat.find h, (Nat.find_spec h).1⟩ := by
    apply Fin.ext
    exact flagFirstIndex_eq_of_exists h
  intro hzero
  exact (Nat.find_spec h).2 (by rwa [hidx] at hzero)

private theorem flagFirstIndex_zero_of_lt {m : ℕ} {ν : Space m} {l : ℕ} (hl : l < m)
    (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  rw [flagFirstIndex_eq_of_exists hex] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

private theorem flagFirstIndex_lt_of_pos {m : ℕ} {ν : Space m}
    (hpos : 0 < exponentOfCoordinates m ν) : flagFirstIndex ν < m := by
  have hne : ν = 0 → False := by
    intro h0
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun l => h l.val l.isLt)
  exact flagFirstIndex_lt_of_exists hex

private theorem flagFirstIndex_pos {m : ℕ} {ν : Space m} (hpos : 0 < exponentOfCoordinates m ν)
    {hf : flagFirstIndex ν < m} : 0 < ν ⟨flagFirstIndex ν, hf⟩ := by
  have hne : ν = 0 → False := by
    intro h0
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun l => h l.val l.isLt)
  have hnor : ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := flagFirstIndex_ne_zero_of_exists hex
  rcases lt_trichotomy (ν ⟨flagFirstIndex ν, hf⟩) 0 with hneg | heq | hgt
  · have hbefore : ∀ l, l < (⟨flagFirstIndex ν, hf⟩ : Fin m) → ν l = 0 := by
      intro l hl
      exact flagFirstIndex_zero_of_lt l.isLt hl
    have := exponentOfCoordinates_neg_of_leading hneg hbefore
    exact absurd this (not_lt.mpr hpos.le)
  · exact absurd heq hnor
  · exact hgt

private theorem abs_cos_sub_one_le (s : ℝ) : |Real.cos s - 1| ≤ s ^ 2 / 2 := by
  have hle : Real.cos s ≤ 1 := Real.cos_le_one s
  have hge : 1 - s ^ 2 / 2 ≤ Real.cos s := Real.one_sub_sq_div_two_le_cos
  rw [abs_le]
  constructor <;> linarith

private theorem abs_increment_01 {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hfd : DifferentiableOn ℝ f (Ioo (0 : ℝ) 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, |deriv f t| ≤ C) :
    |f 1 - f 0| ≤ C := by
  have hconv : Convex ℝ (Icc (0 : ℝ) 1) := convex_Icc _ _
  have hint : interior (Icc (0 : ℝ) 1) = Ioo (0 : ℝ) 1 := interior_Icc
  have hup : f 1 - f 0 ≤ C := by
    have hderiv : ∀ t ∈ interior (Icc (0 : ℝ) 1), deriv f t ≤ C := by
      intro t ht
      exact (abs_le.mp (hd t (by simpa [hint] using ht))).2
    simpa using hconv.image_sub_le_mul_sub_of_deriv_le hf (by simpa [hint] using hfd)
      hderiv 0 (by simp) 1 (by simp) zero_le_one
  have hlow : -C ≤ f 1 - f 0 := by
    have hderiv : ∀ t ∈ interior (Icc (0 : ℝ) 1), -C ≤ deriv f t := by
      intro t ht
      exact (abs_le.mp (hd t (by simpa [hint] using ht))).1
    have := hconv.mul_sub_le_image_sub_of_le_deriv hf (by simpa [hint] using hfd)
      hderiv 0 (by simp) 1 (by simp) zero_le_one
    simpa using this
  rw [abs_le]
  constructor <;> linarith

private theorem abs_exp_sub_one_le (x : ℝ) : |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  let g : ℝ → ℝ := fun t => Real.exp (t * x)
  have hg : ContinuousOn g (Icc (0 : ℝ) 1) :=
    (Real.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn
  have hgd : DifferentiableOn ℝ g (Ioo (0 : ℝ) 1) := by
    intro t _
    have hmul : HasDerivAt (fun s => s * x) x t := hasDerivAt_mul_const x
    exact hmul.exp.differentiableAt.differentiableWithinAt
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, |deriv g t| ≤ |x| * Real.exp |x| := by
    intro t ht
    have hmul : HasDerivAt (fun s => s * x) x t := hasDerivAt_mul_const x
    rw [hmul.exp.deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
    have habs : |t * x| ≤ |x| := by
      rw [abs_mul]
      have ht1 : |t| ≤ 1 := by
        rw [abs_of_nonneg (by linarith [ht.1])]
        exact ht.2.le
      nlinarith [abs_nonneg x]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr (le_abs_self (t * x))).trans (Real.exp_le_exp.mpr habs))
      (abs_nonneg x)
  have hinc := abs_increment_01 (by positivity) hg hgd hd
  simpa [g, Real.exp_zero] using hinc

private theorem abs_arg_exp_le_abs_im (w : ℂ) : |Complex.arg (Complex.exp w)| ≤ |w.im| := by
  have h : Complex.exp w = ((Real.exp w.re : ℝ) : ℂ) *
      (Complex.cos (w.im : ℂ) + Complex.sin (w.im : ℂ) * Complex.I) := by
    rw [Complex.exp_eq_exp_re_mul_sin_add_cos, Complex.ofReal_exp]
  rw [h, Complex.arg_real_mul _ (Real.exp_pos _)]
  by_cases hθ : w.im ∈ Set.Ioc (-Real.pi) Real.pi
  · exact le_of_eq (by rw [Complex.arg_cos_add_sin_mul_I hθ])
  · have hpi : Real.pi ≤ |w.im| := by
      by_cases hlo : -Real.pi < w.im
      · have hhi : Real.pi < w.im := by
          by_contra hc
          exact hθ ⟨hlo, not_lt.1 hc⟩
        exact hhi.le.trans (le_abs_self _)
      · exact le_abs.2 (Or.inr (by linarith [not_lt.1 hlo]))
    exact (Complex.abs_arg_le_pi _).trans hpi

private theorem abs_arg_one_add_le {w : ℂ} (hw : ‖w‖ ≤ (1 / 8 : ℝ)) :
    |Complex.arg (1 + w)| ≤ (8 / 7) * |w.im| := by
  set z := (1 : ℂ) + w
  have hre : (7 / 8 : ℝ) ≤ z.re := by
    have hwre := abs_le.mp ((Complex.abs_re_le_norm w).trans hw)
    rw [show z.re = 1 + w.re by simp [z]]
    linarith
  have hpos : 0 < z.re := by linarith
  have hne : z ≠ 0 := by
    intro hz
    rw [hz, Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  have harg : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos)
  set θ := Complex.arg z
  have hreθ : ‖z‖ * Real.cos θ = z.re := Complex.norm_mul_cos_arg z
  have himθ : ‖z‖ * Real.sin θ = z.im := Complex.norm_mul_sin_arg z
  have hcos : 0 < Real.cos θ := by
    have hmul : 0 < ‖z‖ * Real.cos θ := by simpa [hreθ] using hpos
    exact pos_of_mul_pos_right hmul (norm_nonneg _)
  have hcross : Real.sin θ * z.re = Real.cos θ * z.im := by
    calc Real.sin θ * z.re = Real.sin θ * (‖z‖ * Real.cos θ) := by rw [hreθ]
      _ = Real.cos θ * (‖z‖ * Real.sin θ) := by ring
      _ = Real.cos θ * z.im := by rw [himθ]
  have htan : Real.tan |θ| = |z.im| / z.re := by
    rw [Real.tan_eq_sin_div_cos, Real.cos_abs]
    have hsin : Real.sin |θ| = |Real.sin θ| :=
      (Real.abs_sin_eq_sin_abs_of_abs_le_pi
        (harg.le.trans (by linarith [Real.pi_pos]))).symm
    rw [hsin, div_eq_div_iff hcos.ne' hpos.ne']
    rcases le_or_gt 0 (Real.sin θ) with hs | hs
    · have him : 0 ≤ z.im := by
        have hmul : 0 ≤ ‖z‖ * Real.sin θ := mul_nonneg (norm_nonneg _) hs
        simpa [himθ] using hmul
      rw [abs_of_nonneg hs, abs_of_nonneg him]
      linarith [hcross]
    · have him : z.im < 0 := by
        have hmul : ‖z‖ * Real.sin θ < 0 := mul_neg_of_pos_of_neg (norm_pos_iff.mpr hne) hs
        simpa [himθ] using hmul
      rw [abs_of_neg hs, abs_of_neg him]
      linarith [hcross]
  have hle_tan : |θ| ≤ Real.tan |θ| := Real.le_tan (abs_nonneg _) harg
  have himle : |z.im| / z.re ≤ (8 / 7) * |w.im| := by
    have hzIm : z.im = w.im := by simp [z]
    rw [hzIm]
    have hinv : (1 / z.re) ≤ 8 / 7 := by
      rw [div_le_div_iff₀ hpos (by norm_num)]
      linarith
    calc |w.im| / z.re = |w.im| * (1 / z.re) := by ring
      _ ≤ |w.im| * (8 / 7) := mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
      _ = (8 / 7) * |w.im| := by ring
  linarith

private theorem angle_toReal_add {α β : ℝ}
    (h : α + β ∈ Set.Ioc (-Real.pi) Real.pi) :
    ((↑α : Real.Angle) + ↑β).toReal = α + β := by
  rw [← Real.Angle.coe_add, Real.Angle.toReal_coe_eq_self_iff_mem_Ioc]
  exact h

private theorem abs_arg_mul_le {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hsum : |Complex.arg a| + |Complex.arg b| ≤ Real.pi / 2) :
    |Complex.arg (a * b)| ≤ |Complex.arg a| + |Complex.arg b| := by
  have hbound : |Complex.arg a + Complex.arg b| ≤ Real.pi / 2 := (abs_add_le _ _).trans hsum
  have hmem : Complex.arg a + Complex.arg b ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Set.mem_Ioc]
    have habs := abs_le.mp hbound
    refine ⟨lt_of_lt_of_le (by linarith [Real.pi_pos]) habs.1, habs.2.trans (by linarith [Real.pi_pos])⟩
  have hangle := Complex.arg_mul_coe_angle ha hb
  have hto := Complex.arg_coe_angle_toReal_eq_arg (a * b)
  have hsumEq := angle_toReal_add hmem
  have heq : Complex.arg (a * b) = Complex.arg a + Complex.arg b := by
    have hcongr := congrArg Real.Angle.toReal hangle
    simpa [hto, hsumEq] using hcongr
  rw [heq]
  exact abs_add_le _ _

private theorem abs_arg_div_le {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hsum : |Complex.arg a| + |Complex.arg b| ≤ Real.pi / 2) :
    |Complex.arg (a / b)| ≤ |Complex.arg a| + |Complex.arg b| := by
  have hbound : |Complex.arg a - Complex.arg b| ≤ Real.pi / 2 := by
    have hsum' : |Complex.arg a| + |-(Complex.arg b)| ≤ Real.pi / 2 := by
      simpa [abs_neg] using hsum
    simpa [sub_eq_add_neg] using
      (abs_add_le (Complex.arg a) (-(Complex.arg b))).trans hsum'
  have hmem : Complex.arg a - Complex.arg b ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Set.mem_Ioc]
    have habs := abs_le.mp hbound
    refine ⟨lt_of_lt_of_le (by linarith [Real.pi_pos]) habs.1, habs.2.trans (by linarith [Real.pi_pos])⟩
  have hangle := Complex.arg_div_coe_angle ha hb
  have hto := Complex.arg_coe_angle_toReal_eq_arg (a / b)
  have hsub : ((↑(Complex.arg a) : Real.Angle) - ↑(Complex.arg b)).toReal =
      Complex.arg a - Complex.arg b := by
    rw [sub_eq_add_neg, ← Real.Angle.coe_neg, angle_toReal_add]
    · ring
    · simpa [sub_eq_add_neg] using hmem
  have heq : Complex.arg (a / b) = Complex.arg a - Complex.arg b := by
    have hcongr := congrArg Real.Angle.toReal hangle
    simpa [hto, hsub] using hcongr
  rw [heq]
  simpa [sub_eq_add_neg, abs_neg] using abs_add_le (Complex.arg a) (-Complex.arg b)

private theorem im_mul_lower_norm {Z U : ℂ} {c φ : ℝ} (hZre : 0 < Z.re) (hU : c ≤ ‖U‖)
    (hc : 0 ≤ c) (hφ : 0 ≤ φ) (hZarg : φ / 2 ≤ |Complex.arg Z|)
    (hUarg : |Complex.arg U| ≤ φ / 16) :
    c * ‖Z‖ * (φ / (2 * Real.pi)) ≤ |(Z * U).im| := by
  have ha : |Complex.arg Z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hZre)
  obtain ⟨h1, h2, h3⟩ := arg_sum_bounds ha hZarg hφ hUarg
  have hs := abs_sin_ge_of_bounds hφ h3 h1 h2
  rw [im_mul_eq_norm_mul_sin, abs_mul, abs_mul, abs_norm, abs_norm]
  have hsin : c * (φ / (2 * Real.pi)) ≤ ‖U‖ * |Real.sin (Complex.arg Z + Complex.arg U)| :=
    mul_le_mul hU hs (by positivity) (norm_nonneg _)
  calc c * ‖Z‖ * (φ / (2 * Real.pi))
      = ‖Z‖ * (c * (φ / (2 * Real.pi))) := by ring
    _ ≤ ‖Z‖ * (‖U‖ * |Real.sin (Complex.arg Z + Complex.arg U)|) :=
        mul_le_mul_of_nonneg_left hsin (norm_nonneg _)
    _ = ‖Z‖ * ‖U‖ * |Real.sin (Complex.arg Z + Complex.arg U)| := by ring

private theorem logarithms_eq_of_background {P : FreePath F} (geometry : AngularGeometry P)
    {sign sign' : Bool} {j j' : Fin m} {z : ℂ}
    (hz : z ∈ (geometry.room sign j).domain) (hz' : z ∈ (geometry.room sign' j').domain)
    (hbackground : ∀ l, (geometry.determination sign j).background z l =
      (geometry.determination sign' j').background z l) (l : Fin m) :
    (geometry.determination sign j).logarithm l z =
      (geometry.determination sign' j').logarithm l z := by
  let V := geometry.determination sign j
  let W := geometry.determination sign' j'
  have hV := geometry.domain_inside sign j hz
  have hW := geometry.domain_inside sign' j' hz'
  have h : ∀ d : ℕ, ∀ r : Fin m, m - r.val = d → V.logarithm r z = W.logarithm r z := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro r hr
      by_cases hfree : r ∈ Set.range F.freeNode
      · obtain ⟨t, rfl⟩ := hfree
        exact (V.free_identity z hV t).trans (W.free_identity z hW t).symm
      · rw [V.dependency_identity z hV r hfree, W.dependency_identity z hW r hfree, hbackground r]
        congr 1
        apply Finset.sum_congr rfl
        intro s _
        by_cases hrs : r < s
        · have hs : m - s.val < d := by
            have := s.isLt
            change r.val < s.val at hrs
            omega
          rw [ih (m - s.val) hs s rfl]
        · simp only [F.triangular r s (le_of_not_gt hrs), Complex.ofReal_zero, zero_mul]
  exact h (m - l.val) l rfl

private theorem bandRoom_domain_open {sign : Bool} (B : BandRoom sign) : IsOpen B.domain := by
  have hheight : Continuous (signedHeight sign) := continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt (B.continuous_lower.comp Complex.continuous_re) hheight).inter
      (isOpen_lt hheight (B.continuous_upper.comp Complex.continuous_re)))

private theorem band_log_differentiable {P : FreePath F} (geometry : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (geometry.room sign j).domain) (l : Fin m) :
    DifferentiableAt ℝ ((geometry.determination sign j).logarithm l) z := by
  have hdom := geometry.domain_inside sign j hz
  have hd := ((geometry.determination sign j).logarithm_smooth l).differentiableOn (by simp) z hdom
  exact hd.differentiableAt ((geometry.determination sign j).domain_open.mem_nhds hdom)

/-- The real part of a band logarithm changes by at most the height times the vertical real speed. -/
private theorem vertical_re_gap {W : PacketRequest m n k b} (T : PacketTest F n b W)
    {E : FlagChartExtension D} (hrooms : ChartTestRooms E T) {sign : Bool} {j l : Fin m} {z : ℂ}
    (hjl : j ≤ l) (hz : z ∈ (T.geometry.room sign j).domain) :
    |((T.geometry.determination sign j).logarithm l z).re -
        ((T.geometry.determination sign ⟨0, j.pos⟩).logarithm l (z.re : ℂ)).re| ≤
      |z.im| * T.geometry.error.value z.re * T.path.rate l z.re := by
  classical
  let G := T.geometry
  let root : Fin m := ⟨0, by have := j.isLt; omega⟩
  have hstart : G.commonStart < z.re := by
    rw [← G.common_start sign j]
    exact hz.1
  have hroot : (z.re : ℂ) ∈ (G.room sign root).domain :=
    G.root_ray root rfl sign z.re (by rwa [G.common_start])
  let γ : ℝ → ℂ := fun t => (z.re : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I
  have hγ0 : γ 0 = (z.re : ℂ) := by simp [γ]
  have hγ1 : γ 1 = z := by
    apply Complex.ext
    · simp [γ]
    · simp [γ]
  have hγre : ∀ t, (γ t).re = z.re := by intro t; simp [γ]
  let f : ℝ → ℝ := fun t =>
    if ht : t ∈ Icc (0 : ℝ) 1 then
      ((G.determination sign (Classical.choose (room_vertical_segment G hz ht))).logarithm l (γ t)).re
    else 0
  have hrootj : root ≤ j := by
    rw [Fin.le_iff_val_le_val]
    exact Nat.zero_le _
  have hagree : ∀ t, t ∈ Icc (0 : ℝ) 1 → ∀ j' : Fin m, j' ≤ j → γ t ∈ (G.room sign j').domain →
      f t = ((G.determination sign j').logarithm l (γ t)).re := by
    intro t ht j' hj' hmem
    have hseg := room_vertical_segment G hz ht
    have hf : f t =
        ((G.determination sign (Classical.choose hseg)).logarithm l (γ t)).re := by
      unfold f
      rw [dite_eq_left ht]
    rw [hf]
    exact congrArg Complex.re (logarithms_eq_of_background G hseg.choose_spec.2 hmem
      (fun r => (hrooms.1 sign hseg.choose (γ t) hseg.choose_spec.2 r).trans
        (hrooms.1 sign j' (γ t) hmem r).symm) l)
  have hf0 : f 0 = ((G.determination sign root).logarithm l (z.re : ℂ)).re := by
    rw [hagree 0 (by simp) root hrootj (by simpa [hγ0] using hroot), hγ0]
  have hf1 : f 1 = ((G.determination sign j).logarithm l z).re := by
    rw [hagree 1 (by simp) j le_rfl (by simpa [hγ1] using hz), hγ1]
  have hγderiv : ∀ t, HasDerivAt γ ((z.im : ℂ) * Complex.I) t := by
    intro t
    have hmul : HasDerivAt (fun s : ℝ => s * z.im) z.im t := hasDerivAt_mul_const z.im
    have hof : HasDerivAt (fun s : ℝ => ((s * z.im : ℝ) : ℂ)) (z.im : ℂ) t :=
      hmul.ofReal_comp
    simpa [γ] using (hof.mul_const Complex.I).const_add (z.re : ℂ)
  have hder : ∀ t ∈ Ioo (0 : ℝ) 1, |deriv f t| ≤ |z.im| * G.error.value z.re * T.path.rate l z.re := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨j', hj', hmem⟩ := room_vertical_segment G hz htI
    have hjl' : j' ≤ l := hj'.trans hjl
    let g : ℂ → ℝ := fun w => ((G.determination sign j').logarithm l w).re
    have hgd : DifferentiableAt ℝ g (γ t) :=
      Complex.reCLM.differentiableAt.comp _ (band_log_differentiable G hmem l)
    have hd := hgd.hasFDerivAt.comp_hasDerivAt t (hγderiv t)
    have heq : f =ᶠ[𝓝 t] fun s => g (γ s) := by
      have hopen := (bandRoom_domain_open (G.room sign j')).mem_nhds hmem
      have hnear := (hγderiv t).continuousAt.tendsto.eventually hopen
      have hinter := Ioo_mem_nhds ht.1 ht.2
      filter_upwards [hnear, hinter] with s hs hsI
      have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hsI.1.le, hsI.2.le⟩
      rw [hagree s hsIcc j' hj' hs]
    have hdf : HasDerivAt f (fderiv ℝ g (γ t) ((z.im : ℂ) * Complex.I)) t :=
      hd.congr_of_eventuallyEq heq
    rw [hdf.deriv]
    have hsmul : fderiv ℝ g (γ t) ((z.im : ℂ) * Complex.I) =
        z.im * fderiv ℝ g (γ t) Complex.I := by
      have hcast : (z.im : ℂ) * Complex.I = z.im • Complex.I := by
        rw [← Complex.coe_algebraMap, ← Algebra.smul_def]
      rw [hcast]
      simpa [smul_eq_mul] using (fderiv ℝ g (γ t)).map_smul z.im Complex.I
    rw [hsmul, abs_mul]
    have hs := G.vertical_real_speed sign j' l (γ t) hjl' hmem
    rw [hγre t] at hs
    have hs' : |z.im| * |(fderiv ℝ g (γ t)) Complex.I| ≤
        |z.im| * (G.error.value z.re * T.path.rate l z.re) :=
      mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    simpa [mul_assoc] using hs'
  have hcont : ContinuousOn f (Icc (0 : ℝ) 1) := by
    intro t ht
    obtain ⟨j', hj', hmem⟩ := room_vertical_segment G hz ht
    let g : ℂ → ℝ := fun w => ((G.determination sign j').logarithm l w).re
    have hγcont : Continuous γ := by
      unfold γ
      fun_prop
    have hdom := G.domain_inside sign j' hmem
    have hgAt : ContinuousAt g (γ t) :=
      (Complex.continuous_re.continuousAt).comp
        ((((G.determination sign j').logarithm_smooth l).continuousOn.continuousAt
          ((G.determination sign j').domain_open.mem_nhds hdom)))
    have hcw : ContinuousWithinAt (fun s => g (γ s)) (Icc (0 : ℝ) 1) t :=
      (hgAt.comp hγcont.continuousAt).continuousWithinAt
    have hloc : (fun s => g (γ s)) =ᶠ[𝓝[Icc (0 : ℝ) 1] t] f := by
      have hopen := (bandRoom_domain_open (G.room sign j')).mem_nhds hmem
      have hnear := hγcont.continuousAt.tendsto.eventually hopen
      filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with s hs hsI
      exact (hagree s hsI j' hj' hs).symm
    exact hcw.congr_of_eventuallyEq hloc.symm (hagree t ht j' hj' hmem)
  have hfd : DifferentiableOn ℝ f (Ioo (0 : ℝ) 1) := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨j', hj', hmem⟩ := room_vertical_segment G hz htI
    let g : ℂ → ℝ := fun w => ((G.determination sign j').logarithm l w).re
    have hgd : DifferentiableAt ℝ g (γ t) :=
      Complex.reCLM.differentiableAt.comp _ (band_log_differentiable G hmem l)
    have hd := hgd.hasFDerivAt.comp_hasDerivAt t (hγderiv t)
    have heq : f =ᶠ[𝓝 t] fun s => g (γ s) := by
      have hopen := (bandRoom_domain_open (G.room sign j')).mem_nhds hmem
      have hnear := (hγderiv t).continuousAt.tendsto.eventually hopen
      filter_upwards [hnear, Ioo_mem_nhds ht.1 ht.2] with s hs hsI
      have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨hsI.1.le, hsI.2.le⟩
      rw [hagree s hsIcc j' hj' hs]
    have hdf : HasDerivAt f (fderiv ℝ g (γ t) ((z.im : ℂ) * Complex.I)) t :=
      hd.congr_of_eventuallyEq heq
    exact hdf.differentiableAt.differentiableWithinAt
  have hCnonneg : 0 ≤ |z.im| * G.error.value z.re * T.path.rate l z.re := by
    have hroomStart : (G.room sign j).start < z.re := hz.1
    have hrate : 0 < T.path.rate l z.re := by
      have hlow := (G.real_rate_bounds sign j l z.re hroomStart).1
      have hpos : 0 < T.path.referenceLog l z.re / G.constant :=
        div_pos (by linarith [G.reference_positive sign j l z.re hroomStart]) G.constant_positive
      exact lt_of_lt_of_le hpos hlow
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (G.error.nonnegative _)) hrate.le
  have hinc := abs_increment_01 hCnonneg hcont hfd hder
  simpa [hf0, hf1] using hinc

private theorem norm_div_sub_div {a b c d : ℂ} (hb : b ≠ 0) (hd : d ≠ 0)
    (hbl : (7 / 8 : ℝ) ≤ ‖b‖) (hdl : (7 / 8 : ℝ) ≤ ‖d‖)
    (hcu : ‖c‖ ≤ (9 / 8 : ℝ)) (hdu : ‖d‖ ≤ (9 / 8 : ℝ)) :
    ‖a / b - c / d‖ ≤ (72 / 49) * (‖a - c‖ + ‖b - d‖) := by
  have hsplit : a * d - c * b = (a - c) * d + c * (d - b) := by ring
  have hnum : ‖a * d - c * b‖ ≤ (9 / 8) * (‖a - c‖ + ‖b - d‖) := by
    rw [hsplit]
    calc
      ‖(a - c) * d + c * (d - b)‖ ≤ ‖(a - c) * d‖ + ‖c * (d - b)‖ := norm_add_le _ _
      _ = ‖a - c‖ * ‖d‖ + ‖c‖ * ‖b - d‖ := by rw [norm_mul, norm_mul, norm_sub_rev d b]
      _ ≤ ‖a - c‖ * (9 / 8) + (9 / 8) * ‖b - d‖ := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left hdu (norm_nonneg _)
        · exact mul_le_mul_of_nonneg_right hcu (norm_nonneg _)
      _ = (9 / 8) * (‖a - c‖ + ‖b - d‖) := by ring
  have hid : a / b - c / d = (a * d - c * b) / (b * d) := by
    rw [div_sub_div a c hb hd, mul_comm b c]
  rw [hid, norm_div]
  have hbdpos : 0 < ‖b * d‖ := norm_pos_iff.mpr (mul_ne_zero hb hd)
  rw [div_le_iff₀ hbdpos]
  have hden : (49 / 64 : ℝ) ≤ ‖b * d‖ := by
    rw [norm_mul]
    calc (49 / 64 : ℝ) = (7 / 8) * (7 / 8) := by norm_num
      _ ≤ ‖b‖ * ‖d‖ := mul_le_mul hbl hdl (by norm_num) (by linarith)
  have hcoef : (9 / 8 : ℝ) ≤ (72 / 49) * ‖b * d‖ := by
    have hprod : (72 / 49) * (49 / 64) = (9 / 8 : ℝ) := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hden (by norm_num : (0 : ℝ) ≤ 72 / 49)
    rwa [hprod] at hmul
  calc ‖a * d - c * b‖ ≤ (9 / 8) * (‖a - c‖ + ‖b - d‖) := hnum
    _ ≤ ((72 / 49) * ‖b * d‖) * (‖a - c‖ + ‖b - d‖) :=
        mul_le_mul_of_nonneg_right hcoef (add_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (72 / 49) * (‖a - c‖ + ‖b - d‖) * ‖b * d‖ := by ring

/-- The argument of `unit · (1+Θn) / (1+Θd)` is at most `φ/24` when each correction is
inside the `1/8` disc and the three arguments are each a small fraction of `φ ≤ 2π`. -/
private theorem arg_ratio_factor {unit N D : ℂ} {φ : ℝ}
    (hunit : unit ≠ 0) (hN : N ≠ 0) (hD : D ≠ 0)
    (hNw : ‖N - 1‖ ≤ (1 / 8 : ℝ)) (hDw : ‖D - 1‖ ≤ (1 / 8 : ℝ))
    (hφpi : φ ≤ 2 * Real.pi)
    (hu : |Complex.arg unit| ≤ φ / 48)
    (hNi : |(N - 1).im| ≤ (7 / 768 : ℝ) * φ)
    (hDi : |(D - 1).im| ≤ (7 / 768 : ℝ) * φ) :
    |Complex.arg (unit * N / D)| ≤ φ / 24 := by
  have hNa : |Complex.arg N| ≤ φ / 96 := by
    rw [show N = (1 : ℂ) + (N - 1) by ring]
    calc |Complex.arg (1 + (N - 1))| ≤ (8 / 7) * |(N - 1).im| := abs_arg_one_add_le hNw
      _ ≤ (8 / 7) * ((7 / 768 : ℝ) * φ) := mul_le_mul_of_nonneg_left hNi (by norm_num)
      _ = φ / 96 := by ring
  have hDa : |Complex.arg D| ≤ φ / 96 := by
    rw [show D = (1 : ℂ) + (D - 1) by ring]
    calc |Complex.arg (1 + (D - 1))| ≤ (8 / 7) * |(D - 1).im| := abs_arg_one_add_le hDw
      _ ≤ (8 / 7) * ((7 / 768 : ℝ) * φ) := mul_le_mul_of_nonneg_left hDi (by norm_num)
      _ = φ / 96 := by ring
  have hpair : |Complex.arg N| + |Complex.arg D| ≤ Real.pi / 2 := by
    have : φ / 96 + φ / 96 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, hφpi]
    linarith
  have hdiv : |Complex.arg (N / D)| ≤ |Complex.arg N| + |Complex.arg D| :=
    abs_arg_div_le hN hD hpair
  have hsum : |Complex.arg unit| + |Complex.arg (N / D)| ≤ Real.pi / 2 := by
    have hnd : |Complex.arg (N / D)| ≤ φ / 48 := by linarith
    have : φ / 48 + φ / 48 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, hφpi]
    linarith
  have hmul := abs_arg_mul_le hunit (div_ne_zero hN hD) hsum
  have hnd : |Complex.arg (N / D)| ≤ φ / 48 := by linarith
  have hassoc : unit * N / D = unit * (N / D) := mul_div_assoc unit N D
  calc |Complex.arg (unit * N / D)| = |Complex.arg (unit * (N / D))| := by rw [hassoc]
    _ ≤ |Complex.arg unit| + |Complex.arg (N / D)| := hmul
    _ ≤ φ / 48 + φ / 48 := by linarith
    _ = φ / 24 := by ring

/-- An imaginary logarithm within a quarter of its phase stays within five quarters of that phase. -/
private theorem abs_im_log_le {ι s e : ℝ} (he : e ≤ 1 / 4) (hclose : |ι - s| ≤ e * |s|) :
    |ι| ≤ (5 / 4) * |s| := by
  have htri : |ι| ≤ |ι - s| + |s| := by
    have hid : |ι| = |(ι - s) + s| := by rw [sub_add_cancel]
    rw [hid]
    exact abs_add_le _ _
  have he' : |ι - s| ≤ (1 / 4) * |s| :=
    hclose.trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))
  linarith

/-- On the principal interval the argument of an exponential is the imaginary part. -/
private theorem arg_exp_eq_im {w : ℂ}
    (hθ : w.im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Complex.arg (Complex.exp w) = w.im := by
  rw [Complex.arg_exp]
  exact (toIocMod_eq_self Real.two_pi_pos).2
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩

/-- A positive-real complex number is the cast of its real part, and that part is the modulus. -/
private theorem ofReal_norm_of_im_zero {w : ℂ} (him : w.im = 0) (hre : 0 ≤ w.re) :
    w = (w.re : ℂ) ∧ w.re = ‖w‖ := by
  refine ⟨?_, ?_⟩
  · apply Complex.ext <;> simp [him]
  · have hw : w = (w.re : ℂ) := by apply Complex.ext <;> simp [him]
    calc w.re = |w.re| := (abs_of_nonneg hre).symm
      _ = ‖(w.re : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖w‖ := by rw [← hw]

/-- The real part of a product splits into a cosine defect and a modulus defect. -/
private theorem re_cos_split (μ : ℝ) (Z U : ℂ) (zr ur : ℝ) (hμ : 0 ≤ μ) :
    |μ * (Z * U).re - μ * (zr * ur)| ≤
      μ * ‖Z‖ * ‖U‖ * |Real.cos (Complex.arg Z + Complex.arg U) - 1| +
        μ * |‖Z‖ * ‖U‖ - zr * ur| := by
  have hre : (Z * U).re = ‖Z‖ * ‖U‖ * Real.cos (Complex.arg Z + Complex.arg U) :=
    re_mul_eq_norm_mul_cos Z U
  rw [hre]
  have hfac : μ * (‖Z‖ * ‖U‖ * Real.cos (Complex.arg Z + Complex.arg U)) - μ * (zr * ur) =
      μ * (‖Z‖ * ‖U‖ * Real.cos (Complex.arg Z + Complex.arg U) - zr * ur) := by ring
  rw [hfac]
  have hsub : ‖Z‖ * ‖U‖ * Real.cos (Complex.arg Z + Complex.arg U) - zr * ur =
      ‖Z‖ * ‖U‖ * (Real.cos (Complex.arg Z + Complex.arg U) - 1) +
        (‖Z‖ * ‖U‖ - zr * ur) := by ring
  rw [hsub, abs_mul, abs_of_nonneg hμ]
  have hA : |‖Z‖ * ‖U‖ * (Real.cos (Complex.arg Z + Complex.arg U) - 1)| =
      ‖Z‖ * ‖U‖ * |Real.cos (Complex.arg Z + Complex.arg U) - 1| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (norm_nonneg Z), abs_of_nonneg (norm_nonneg U)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hμ).trans ?_
  rw [hA, mul_add]
  have hEq :
      μ * (‖Z‖ * ‖U‖ * |Real.cos (Complex.arg Z + Complex.arg U) - 1|) +
        μ * |‖Z‖ * ‖U‖ - zr * ur| =
      μ * ‖Z‖ * ‖U‖ * |Real.cos (Complex.arg Z + Complex.arg U) - 1| +
        μ * |‖Z‖ * ‖U‖ - zr * ur| := by ring
  exact le_of_eq hEq

/-- A product of nonnegative reals moves by at most the sum of the two relative changes. -/
private theorem norm_prod_sub {a b c d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    |a * b - c * d| ≤ a * |b - d| + d * |a - c| := by
  have hsub : a * b - c * d = a * (b - d) + d * (a - c) := by ring
  rw [hsub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hd]

/-- Both correction factors stay in the annulus from `7/8` to `9/8` when their defects are at most `1/8`. -/
private theorem one_add_norm_bounds {w : ℂ} (hw : ‖w‖ ≤ (1 / 8 : ℝ)) :
    (7 / 8 : ℝ) ≤ ‖(1 : ℂ) + w‖ ∧ ‖(1 : ℂ) + w‖ ≤ (9 / 8 : ℝ) := by
  have hgap : |‖(1 : ℂ) + w‖ - 1| ≤ ‖w‖ := by
    simpa [norm_one, add_sub_cancel_left] using abs_norm_sub_norm_le ((1 : ℂ) + w) (1 : ℂ)
  have habs := abs_le.mp hgap
  have hhi : ‖(1 : ℂ) + w‖ ≤ 1 + ‖w‖ := by
    simpa [norm_one] using norm_add_le (1 : ℂ) w
  constructor
  · linarith
  · linarith

/-- The ratio factor stays between `c₁` and `c₁⁻¹` when the unit does and both corrections lie in the `1/8` disc. -/
private theorem ratio_factor_norm_bounds {unit N D : ℂ} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlo : c₀ ≤ ‖unit‖) (hhi : ‖unit‖ ≤ c₀⁻¹)
    (hN : ‖N - 1‖ ≤ (1 / 8 : ℝ)) (hD : ‖D - 1‖ ≤ (1 / 8 : ℝ)) :
    c₀ * (7 / 8) / (9 / 8) ≤ ‖unit * N / D‖ ∧
      ‖unit * N / D‖ ≤ (c₀ * (7 / 8) / (9 / 8))⁻¹ := by
  have hNb := one_add_norm_bounds hN
  have hDb := one_add_norm_bounds hD
  have hNid : (1 : ℂ) + (N - 1) = N := by ring
  have hDid : (1 : ℂ) + (D - 1) = D := by ring
  rw [hNid] at hNb
  rw [hDid] at hDb
  have hDpos : (0 : ℝ) < ‖D‖ := by linarith [hDb.1]
  have hDne : D ≠ 0 := by
    intro h
    simp [h] at hDpos
  rw [norm_div, norm_mul]
  have hfracLo : (7 / 8 : ℝ) / (9 / 8) ≤ ‖N‖ / ‖D‖ := by
    rw [div_le_div_iff₀ (by norm_num) hDpos]
    nlinarith [hNb.1, hDb.2]
  have hfracHi : ‖N‖ / ‖D‖ ≤ (9 / 8) / (7 / 8) := by
    rw [div_le_div_iff₀ hDpos (by norm_num)]
    nlinarith [hNb.2, hDb.1]
  constructor
  · calc c₀ * (7 / 8) / (9 / 8) = c₀ * ((7 / 8 : ℝ) / (9 / 8)) := by ring
      _ ≤ ‖unit‖ * (‖N‖ / ‖D‖) :=
        mul_le_mul hlo hfracLo (by norm_num) (norm_nonneg _)
      _ = ‖unit‖ * ‖N‖ / ‖D‖ := by ring
  · have hinv : (c₀ * (7 / 8) / (9 / 8))⁻¹ = c₀⁻¹ * ((9 / 8) / (7 / 8)) := by
      field_simp
    rw [hinv]
    calc ‖unit‖ * ‖N‖ / ‖D‖ = ‖unit‖ * (‖N‖ / ‖D‖) := by ring
      _ ≤ c₀⁻¹ * ((9 / 8) / (7 / 8)) :=
        mul_le_mul hhi hfracHi (div_nonneg (norm_nonneg _) hDpos.le)
          (inv_nonneg.mpr hc₀.le)

/-- The quadratic phase budget is at most `eta / 4` once the scale real part clears the fixed threshold. -/
private theorem quad_budget {c₁ R eta : ℝ} (hc : 0 < c₁) (hR : 0 < R) (hη : 0 < eta)
    (hRη : 128 * Real.pi ^ 2 / (9 * c₁ ^ 3 * eta) ≤ R) :
    32 * Real.pi ^ 2 / (9 * c₁ ^ 3 * R) ≤ eta / 4 := by
  have hden : 0 < 9 * c₁ ^ 3 * eta := by positivity
  rw [div_le_iff₀ hden] at hRη
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
  linarith

/-- The scale-modulus budget is at most `eta / 4` once the error is below the fixed fraction of `eta`. -/
private theorem scale_budget {c₁ c₁R εs eta : ℝ} (hc : 0 < c₁) (hcR : 0 < c₁R) (hη : 0 < eta)
    (hεs : εs ≤ eta * c₁ * c₁R / (8 * Real.pi * Real.exp 1)) :
    2 * Real.pi * Real.exp 1 * εs / (c₁ * c₁R) ≤ eta / 4 := by
  have hden : 0 < c₁ * c₁R := by positivity
  have h8 : 0 < 8 * Real.pi * Real.exp 1 := by positivity
  rw [le_div_iff₀ h8] at hεs
  rw [div_le_iff₀ hden]
  linarith

/-- Exponentials differ by at most the height factor times a bounded increment. -/
private theorem abs_exp_sub_exp_le (a b : ℝ) :
    |Real.exp a - Real.exp b| ≤ Real.exp a * |a - b| * Real.exp |a - b| := by
  have hmul : Real.exp b = Real.exp a * Real.exp (b - a) := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  rw [hmul]
  have hfac : Real.exp a - Real.exp a * Real.exp (b - a) =
      Real.exp a * (1 - Real.exp (b - a)) := by ring
  rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _), abs_sub_comm (1 : ℝ) (Real.exp (b - a))]
  have hinc := abs_exp_sub_one_le (b - a)
  have habs : |b - a| = |a - b| := by rw [abs_sub_comm]
  rw [habs] at hinc
  calc Real.exp a * |Real.exp (b - a) - 1|
      ≤ Real.exp a * (|a - b| * Real.exp |a - b|) :=
        mul_le_mul_of_nonneg_left hinc (Real.exp_pos _).le
    _ = Real.exp a * |a - b| * Real.exp |a - b| := by ring

private theorem one_twelfth_le_one : (1 / 12 : ℝ) ≤ 1 := by norm_num

/-- Widen both factors of a product bound without unfolding the factors. -/
private theorem abs_le_mul_expand {diff a d e t f : ℝ}
    (h : |diff| ≤ a * d * e) (hd : d ≤ t) (he : e ≤ f)
    (ha : 0 ≤ a) (he0 : 0 ≤ e) (ht : 0 ≤ t) :
    |diff| ≤ a * t * f := by
  have h1 : a * d * e ≤ a * t * e :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd ha) he0
  have h2 : a * t * e ≤ a * t * f :=
    mul_le_mul_of_nonneg_left he (mul_nonneg ha ht)
  exact h.trans (h1.trans h2)

private theorem im_eq_zero_of_arg_eq_zero {w : ℂ} (h : Complex.arg w = 0) : w.im = 0 :=
  (Complex.arg_eq_zero_iff.mp h).2

private theorem re_eq_norm_of_arg_eq_zero {w : ℂ} (h : Complex.arg w = 0) : w.re = ‖w‖ :=
  (ofReal_norm_of_im_zero (im_eq_zero_of_arg_eq_zero h)
    (Complex.arg_eq_zero_iff.mp h).1).2

/-- `a * b / c` is `(a * b) / c`, so the quotient factor has to be associated before it is rewritten. -/
private theorem mul_div_eq_ofReal {u n d : ℂ} {a b : ℝ}
    (hu : u = (a : ℂ)) (hq : n / d = (b : ℂ)) :
    u * n / d = ((a * b : ℝ) : ℂ) := by
  rw [mul_div_assoc, hq, hu, ← Complex.ofReal_mul]

private theorem mul_div_norm_ofReal {u n d : ℂ} {a b : ℝ}
    (hu : u = (a : ℂ)) (hq : n / d = (b : ℂ)) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖u * n / d‖ = a * b := by
  rw [mul_div_assoc, hq, hu, norm_mul, Complex.norm_of_nonneg ha, Complex.norm_of_nonneg hb]

private theorem ofReal_eq_cast_norm {a : ℝ} (ha : 0 ≤ a) : (a : ℂ) = (‖(a : ℂ)‖ : ℂ) := by
  rw [Complex.norm_of_nonneg ha]

private theorem one_third_le_one : (1 / 3 : ℝ) ≤ 1 := by norm_num

private theorem norm_mul_sub_mul (a b c d : ℂ) :
    ‖a * b - c * d‖ ≤ ‖a‖ * ‖b - d‖ + ‖d‖ * ‖a - c‖ := by
  have h : a * b - c * d = a * (b - d) + d * (a - c) := by ring
  rw [h]
  calc ‖a * (b - d) + d * (a - c)‖
      ≤ ‖a * (b - d)‖ + ‖d * (a - c)‖ := norm_add_le _ _
    _ = ‖a‖ * ‖b - d‖ + ‖d‖ * ‖a - c‖ := by rw [norm_mul, norm_mul]

private theorem mul_exp_sub_le {p : ℝ} {w₀ w₁ : ℂ} (hΔ : ‖w₁ - w₀‖ ≤ 1) :
    ‖(p : ℂ) * Complex.exp w₁ - (p : ℂ) * Complex.exp w₀‖ ≤
      ‖(p : ℂ) * Complex.exp w₀‖ * (2 * ‖w₁ - w₀‖) := by
  have hsum : w₀ + (w₁ - w₀) = w₁ := by ring
  have hmul : Complex.exp w₀ * Complex.exp (w₁ - w₀) = Complex.exp w₁ := by
    rw [← Complex.exp_add, hsum]
  have hfac : (p : ℂ) * Complex.exp w₁ - (p : ℂ) * Complex.exp w₀ =
      ((p : ℂ) * Complex.exp w₀) * (Complex.exp (w₁ - w₀) - 1) := by
    rw [← hmul]
    ring
  rw [hfac, norm_mul]
  exact mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le hΔ) (norm_nonneg _)

private theorem dist_through_ref {a b c : ℂ} {ε δ : ℝ}
    (ha : ‖a - c‖ ≤ ε) (hb : ‖b - c‖ ≤ δ) : ‖a - b‖ ≤ ε + δ := by
  have hid : a - b = (a - c) - (b - c) := by ring
  rw [hid]
  exact (norm_sub_le _ _).trans (add_le_add ha hb)

private theorem sub_sub_dist_le {a b c a₀ b₀ c₀ : ℂ} {ε : ℝ}
    (ha : ‖a - a₀‖ ≤ ε) (hb : ‖b - b₀‖ ≤ ε) (hc : ‖c - c₀‖ ≤ ε) :
    ‖(a - b - c) - (a₀ - b₀ - c₀)‖ ≤ 3 * ε := by
  have hid : (a - b - c) - (a₀ - b₀ - c₀) = (a - a₀) - (b - b₀) - (c - c₀) := by ring
  rw [hid]
  calc ‖(a - a₀) - (b - b₀) - (c - c₀)‖
      ≤ ‖(a - a₀) - (b - b₀)‖ + ‖c - c₀‖ := norm_sub_le _ _
    _ ≤ ‖a - a₀‖ + ‖b - b₀‖ + ‖c - c₀‖ :=
        add_le_add (norm_sub_le _ _) (le_refl _)
    _ ≤ ε + ε + ε := add_le_add (add_le_add ha hb) hc
    _ = 3 * ε := by ring

private theorem re_le_of_norm_sub_one {w : ℂ} (hw : ‖w - 1‖ ≤ (1 / 8 : ℝ)) :
    w.re ≤ (9 / 8 : ℝ) := by
  have hre : |(w - 1).re| ≤ 1 / 8 := (Complex.abs_re_le_norm _).trans hw
  have hsub : (w - 1).re = w.re - 1 := by simp
  rw [hsub] at hre
  linarith [(abs_le.mp hre).2]

private theorem div_re_le_nine_sevenths {a b : ℝ}
    (ha : a ≤ 9 / 8) (hb : (7 / 8 : ℝ) ≤ b) : a / b ≤ 9 / 7 := by
  have hb0 : 0 < b := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7 / 8) hb
  have h1 : a / b ≤ (9 / 8) / b := div_le_div_of_nonneg_right ha hb0.le
  have h2 : (9 / 8) / b ≤ (9 / 8) / (7 / 8) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0 : ℝ) < 7 / 8) hb
  have h3 : ((9 : ℝ) / 8) / ((7 : ℝ) / 8) = 9 / 7 := by norm_num
  exact h1.trans (h2.trans (le_of_eq h3))

private theorem ratioUnit_fast_form {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (y : ComplexSpace n) :
    g.ratioUnit (fastExtension D) y =
      ((g.leadingCoeff 1 / g.leadingCoeff 0 : ℝ) : ℂ) * Complex.exp
        ((fastExtension D).background y (g.leadingNode 1) -
          (fastExtension D).background y (g.leadingNode 0) -
          (fastExtension D).background y g.ratioNode) := by
  have hother : otherMixedClock (1 : Fin 2) = 0 := by simp [otherMixedClock]
  simp only [MixedUnbalancedGeometry.ratioUnit, hother]

private theorem complexOrdinaryPart_input {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext l
  simp [complexOrdinaryPart, PacketTest.input]

/-- Three backgrounds, each within `M` times the height of one real reference, move the unit exponent
by less than one once the band scale dominates `max(M, 1)`. -/
private theorem height_background_lt_one {M φ R c₁ : ℝ}
    (hc₁ : 0 < c₁) (hM : 0 ≤ M) (hφ : 0 ≤ φ)
    (hR : 6 * Real.pi * max M 1 / c₁ ≤ R)
    (hφR : φ < 2 * Real.pi / (c₁ * R)) :
    3 * M * φ < 1 := by
  set S : ℝ := max M 1
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hRS : 6 * Real.pi * S / c₁ ≤ R := by simpa [S] using hR
  have hden : c₁ * (6 * Real.pi * S / c₁) ≤ c₁ * R :=
    mul_le_mul_of_nonneg_left hRS hc₁.le
  have hfrac : 2 * Real.pi / (c₁ * R) ≤ 2 * Real.pi / (c₁ * (6 * Real.pi * S / c₁)) :=
    div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_nonneg)
      (mul_pos hc₁ (div_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 6) Real.pi_pos) hS) hc₁)) hden
  have hφS : φ < 2 * Real.pi / (c₁ * (6 * Real.pi * S / c₁)) := hφR.trans_le hfrac
  have hsimp : 2 * Real.pi / (c₁ * (6 * Real.pi * S / c₁)) = 1 / (3 * S) := by
    field_simp
    ring
  rw [hsimp] at hφS
  have h3 : 3 * S * φ < 1 := by
    rw [lt_div_iff₀ (mul_pos (by norm_num) hS)] at hφS
    simpa [mul_comm] using hφS
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_left M 1) (by norm_num)) hφ).trans_lt h3

/-- The unit drift, once the rate dominates `M / eta`, is below a quarter of the tolerance. -/
private theorem unit_drift_budget {A M η c₁ cR r : ℝ}
    (hη : 0 < η) (hc₁ : 0 < c₁) (hcR : 0 < cR) (hr : 0 < r)
    (hA0 : 0 ≤ A) (hA : A < 2 * Real.pi / c₁) (hM : 0 ≤ M)
    (hrate : 432 * Real.pi * max M 1 / (7 * c₁ * cR * η) ≤ r) :
    (9 / 7) * (cR⁻¹ * (6 * M * (A / r))) < η / 4 := by
  by_cases hM0 : M = 0
  · have hzero : (9 / 7) * (cR⁻¹ * (6 * M * (A / r))) = 0 := by
      rw [hM0]
      ring
    rw [hzero]
    exact div_pos hη (by norm_num)
  · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
    set S : ℝ := max M 1
    have hS : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hMS : M ≤ S := le_max_left _ _
    have hcoef : 0 < (9 / 7) * (cR⁻¹ * (6 * M / r)) := by positivity
    have hassoc : (9 / 7) * (cR⁻¹ * (6 * M * (A / r))) =
        ((9 / 7) * (cR⁻¹ * (6 * M / r))) * A := by ring
    have hstrict : ((9 / 7) * (cR⁻¹ * (6 * M / r))) * A <
        ((9 / 7) * (cR⁻¹ * (6 * M / r))) * (2 * Real.pi / c₁) :=
      mul_lt_mul_of_pos_left hA hcoef
    have hwide : ((9 / 7) * (cR⁻¹ * (6 * M / r))) * (2 * Real.pi / c₁) =
        108 * Real.pi * M / (7 * c₁ * cR * r) := by ring
    have hMle : 108 * Real.pi * M / (7 * c₁ * cR * r) ≤
        108 * Real.pi * S / (7 * c₁ * cR * r) := by
      have hden : 0 < 7 * c₁ * cR * r := by positivity
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hMS (mul_nonneg (by positivity) Real.pi_nonneg)) hden.le
    set Rstar : ℝ := 432 * Real.pi * S / (7 * c₁ * cR * η)
    have hRstar : Rstar ≤ r := by simpa [Rstar, S] using hrate
    have hRpos : 0 < Rstar := by
      dsimp [Rstar]
      exact div_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 432) Real.pi_pos) hS)
        (mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 7) hc₁) hcR) hη)
    have hKpos : 0 < 7 * c₁ * cR := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 7) hc₁) hcR
    have hdrop : 108 * Real.pi * S / (7 * c₁ * cR * r) ≤
        108 * Real.pi * S / (7 * c₁ * cR * Rstar) :=
      div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 108) Real.pi_nonneg) hS.le)
        (mul_pos hKpos hRpos)
        (mul_le_mul_of_nonneg_left hRstar hKpos.le)
    have hclosed : 108 * Real.pi * S / (7 * c₁ * cR * Rstar) = η / 4 := by
      dsimp [Rstar]
      field_simp
      ring
    rw [hassoc]
    exact ((hstrict.trans_eq hwide).trans_le hMle).trans_le hdrop |>.trans_eq hclosed

/-- A logarithm past `M * R` forces the rate past `R` once the path constant is at most `M`. -/
private theorem log_threshold_rate {c M R L ρ : ℝ}
    (hc : 0 < c) (hcM : c ≤ M) (hR : 0 ≤ R) (hL : M * R ≤ L) (hρ : L / c ≤ ρ) : R ≤ ρ := by
  have hstep : R * c ≤ L := by
    calc R * c ≤ R * M := mul_le_mul_of_nonneg_left hcM hR
      _ = M * R := by rw [mul_comm]
      _ ≤ L := hL
  exact (le_div_iff₀ hc).2 hstep |>.trans hρ

/-- The unit drift, written with the height over the rate, is the budget fed to `unit_drift_budget`. -/
private theorem unit_motion_form {μ Z im φ r M cR : ℝ} (hr : r ≠ 0) (hφ : im * r = φ) :
    μ * Z * (9 / 7) * (cR⁻¹ * (6 * M * im)) =
      (9 / 7) * (cR⁻¹ * (6 * M * ((μ * Z * φ) / r))) := by
  have him : im = φ / r := (eq_div_iff hr).2 hφ
  rw [him]
  ring

/-- A real-linear combination of imaginary-free slots stays within the weighted slot budget. -/
private theorem sum_slot_bounds {ι : Type*} [Fintype ι] (coeff coord : ι → ℂ) {ε B : ℝ}
    (hB : 0 < B) (hε : 0 ≤ ε) (hcoeffReal : ∀ t, (coeff t).im = 0)
    (hcoord : ∀ t, ‖coord t‖ ≤ ε / B ∧ (coord t).im = 0)
    (hsum : (∑ t, ‖coeff t‖) ≤ B) :
    ‖∑ t, coeff t * coord t‖ ≤ ε ∧ (∑ t, coeff t * coord t).im = 0 := by
  refine ⟨?_, ?_⟩
  · calc ‖∑ t, coeff t * coord t‖ ≤ ∑ t, ‖coeff t‖ * (ε / B) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hcoord t).1 (norm_nonneg _))
      _ = (∑ t, ‖coeff t‖) * (ε / B) := by rw [Finset.sum_mul]
      _ ≤ B * (ε / B) := mul_le_mul_of_nonneg_right hsum (div_nonneg hε hB.le)
      _ = ε := by rw [mul_div_cancel₀ _ hB.ne']
  · rw [Complex.im_sum]
    refine Finset.sum_eq_zero ?_
    intro t _
    rw [Complex.mul_im, hcoeffReal t, (hcoord t).2, zero_mul, mul_zero, add_zero]

private theorem norm_le_abs_re_add_abs_im (w : ℂ) : ‖w‖ ≤ |w.re| + |w.im| := by
  have h0 : 0 ≤ |w.re| + |w.im| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  apply le_of_sq_le_sq _ h0
  rw [Complex.sq_norm, Complex.normSq_apply]
  have hre : w.re * w.re = |w.re| ^ 2 := by rw [← sq, sq_abs]
  have him : w.im * w.im = |w.im| ^ 2 := by rw [← sq, sq_abs]
  rw [hre, him]
  nlinarith [mul_nonneg (abs_nonneg w.re) (abs_nonneg w.im)]

private theorem fderiv_re_apply {f : ℂ → ℂ} {z v : ℂ} (hf : DifferentiableAt ℝ f z) :
    (fderiv ℝ f z v).re = fderiv ℝ (fun w => (f w).re) z v := by
  have hcomp := Complex.reCLM.hasFDerivAt.comp z hf.hasFDerivAt
  have hfun : (fun w => (f w).re) = ⇑Complex.reCLM ∘ f := by
    funext w
    simp [Complex.reCLM_apply]
  rw [← hfun] at hcomp
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]

private theorem fderiv_im_apply {f : ℂ → ℂ} {z v : ℂ} (hf : DifferentiableAt ℝ f z) :
    (fderiv ℝ f z v).im = fderiv ℝ (fun w => (f w).im) z v := by
  have hcomp := Complex.imCLM.hasFDerivAt.comp z hf.hasFDerivAt
  have hfun : (fun w => (f w).im) = ⇑Complex.imCLM ∘ f := by
    funext w
    simp [Complex.imCLM_apply]
  rw [← hfun] at hcomp
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, Complex.imCLM_apply]

/-- The vertical derivative of a band logarithm is at most `(1 + 2 e) Λ`. -/
private theorem log_vertical_speed {W : PacketRequest m n k b} (T : PacketTest F n b W)
    {sign : Bool} {j i : Fin m} {z : ℂ}
    (hji : j ≤ i) (hz : z ∈ (T.geometry.room sign j).domain) :
    ‖fderiv ℝ ((T.geometry.determination sign j).logarithm i) z Complex.I‖ ≤
      (1 + 2 * T.geometry.error.value z.re) * T.path.rate i z.re := by
  have hdiff := band_log_differentiable T.geometry hz i
  set ℓ : ℂ → ℂ := (T.geometry.determination sign j).logarithm i
  have hre : |(fderiv ℝ ℓ z Complex.I).re| ≤
      T.geometry.error.value z.re * T.path.rate i z.re := by
    rw [fderiv_re_apply hdiff]
    exact T.geometry.vertical_real_speed sign j i z hji hz
  have hrate0 : 0 ≤ T.path.rate i z.re := by
    have hstart : (T.geometry.room sign i).start < z.re := by
      rw [T.geometry.common_start sign i, ← T.geometry.common_start sign j]
      exact hz.1
    exact (T.geometry.rates_positive sign i z.re hstart).le
  have him : |(fderiv ℝ ℓ z Complex.I).im| ≤
      (1 + T.geometry.error.value z.re) * T.path.rate i z.re := by
    rw [fderiv_im_apply hdiff]
    have hsub := T.geometry.angular_speed sign j i z hji hz
    calc |(fderiv ℝ (fun w => (ℓ w).im) z Complex.I)|
        = |(fderiv ℝ (fun w => (ℓ w).im) z Complex.I - T.path.rate i z.re) +
            T.path.rate i z.re| := by rw [sub_add_cancel]
      _ ≤ |fderiv ℝ (fun w => (ℓ w).im) z Complex.I - T.path.rate i z.re| +
            |T.path.rate i z.re| := abs_add_le _ _
      _ ≤ T.geometry.error.value z.re * T.path.rate i z.re + T.path.rate i z.re := by
          rw [abs_of_nonneg hrate0]
          exact add_le_add hsub le_rfl
      _ = (1 + T.geometry.error.value z.re) * T.path.rate i z.re := by ring
  have hsum : |(fderiv ℝ ℓ z Complex.I).re| + |(fderiv ℝ ℓ z Complex.I).im| ≤
      (1 + 2 * T.geometry.error.value z.re) * T.path.rate i z.re := by
    have happ := add_le_add hre him
    have heq : T.geometry.error.value z.re * T.path.rate i z.re +
        (1 + T.geometry.error.value z.re) * T.path.rate i z.re =
        (1 + 2 * T.geometry.error.value z.re) * T.path.rate i z.re := by ring
    exact happ.trans_eq heq
  exact (norm_le_abs_re_add_abs_im _).trans hsum

/-- The shift monomial `exp (-∑ ν Z)`, evaluated in direction `dir`. -/
private def verticalMonoDeriv {P : FreePath F} (G : AngularGeometry P) (sign : Bool)
    (j' : Fin m) (ν : Space m) (w dir : ℂ) : ℂ :=
  let det := G.determination sign j'
  let dsum := ∑ l, (ν l : ℂ) * (det.scale l w * fderiv ℝ (det.logarithm l) w dir)
  Complex.exp (-∑ l, (ν l : ℂ) * det.scale l w) * (-dsum)

private theorem hasDerivAt_verticalMono {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j' : Fin m} {ν : Space m} {γ : ℝ → ℂ} {t : ℝ} {dir : ℂ}
    (hγ : HasDerivAt γ dir t) (hmem : γ t ∈ (G.room sign j').domain) :
    HasDerivAt (fun s => Complex.exp (-∑ l, (ν l : ℂ) *
        (G.determination sign j').scale l (γ s)))
      (verticalMonoDeriv G sign j' ν (γ t) dir) t := by
  classical
  let det := G.determination sign j'
  have hlog (l : Fin m) : HasDerivAt (fun s => det.logarithm l (γ s))
      (fderiv ℝ (det.logarithm l) (γ t) dir) t :=
    (band_log_differentiable G hmem l).hasFDerivAt.comp_hasDerivAt t hγ
  have hscale (l : Fin m) : HasDerivAt (fun s => det.scale l (γ s))
      (det.scale l (γ t) * fderiv ℝ (det.logarithm l) (γ t) dir) t := by
    simpa [BandDetermination.scale] using (hlog l).cexp
  have hterm (l : Fin m) : HasDerivAt (fun s => (ν l : ℂ) * det.scale l (γ s))
      ((ν l : ℂ) * (det.scale l (γ t) * fderiv ℝ (det.logarithm l) (γ t) dir)) t := by
    have hsmul := (hscale l).const_smul (ν l)
    convert hsmul using 1
  have hsum0 := HasDerivAt.sum (fun l (_ : l ∈ Finset.univ) => hterm l)
  have hsumFun : (∑ l, fun s => (ν l : ℂ) * det.scale l (γ s)) =
      fun s => ∑ l, (ν l : ℂ) * det.scale l (γ s) := by
    funext s
    simp [Finset.sum_apply]
  have hsum : HasDerivAt (fun s => ∑ l, (ν l : ℂ) * det.scale l (γ s))
      (∑ l, (ν l : ℂ) * (det.scale l (γ t) *
        fderiv ℝ (det.logarithm l) (γ t) dir)) t := by
    simpa [hsumFun] using hsum0
  simpa [verticalMonoDeriv, det] using hsum.neg.cexp

/-- Primary decay of a shift monomial, from the leading real scale. -/
private theorem primary_mono_norm {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (ν : Space m) {f : Fin m} (hf : 0 < ν f) {sign : Bool} {j : Fin m} {z : ℂ}
    (hjf : j ≤ f) (hz : z ∈ (T.geometry.room sign j).domain)
    (hdom : ν f / 2 * ((T.geometry.determination sign j).scale f z).re ≤
      (∑ l, (ν l : ℂ) * (T.geometry.determination sign j).scale l z).re) :
    ‖Complex.exp (-∑ l, (ν l : ℂ) * (T.geometry.determination sign j).scale l z)‖ ≤
      Real.exp (-(ν f / 2 * (Real.exp (T.path.referenceLog f z.re) /
        (1 + T.path.referenceLog f z.re) ^ T.geometry.bufferPower))) := by
  let L := T.path.referenceLog f z.re
  let det := T.geometry.determination sign j
  have hL1 : 1 < L := T.geometry.reference_positive sign j f z.re hz.1
  have hbuf := T.geometry.retained_buffer sign j f z hjf hz
  have hlow : Real.exp L / (1 + L) ^ T.geometry.bufferPower ≤ (det.scale f z).re := by
    simpa [FreePath.scale, L, det] using hbuf
  have hhalf : ν f / 2 * (Real.exp L / (1 + L) ^ T.geometry.bufferPower) ≤
      (∑ l, (ν l : ℂ) * det.scale l z).re :=
    (mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ ν f / 2)).trans hdom
  have hw : (-∑ l, (ν l : ℂ) * det.scale l z).re =
      - (∑ l, (ν l : ℂ) * det.scale l z).re := by simp
  rw [Complex.norm_exp, hw]
  exact Real.exp_le_exp.mpr (by linarith)

/-- The vertical derivative of a primary monomial keeps the height and the primary decay. -/
private theorem verticalMonoDeriv_bound {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (ν : Space m) {f : Fin m} (hf : 0 < ν f)
    (hbefore : ∀ l : Fin m, l < f → ν l = 0)
    {sign : Bool} {j' : Fin m} {w : ℂ}
    (hj' : j' ≤ f) (hw : w ∈ (T.geometry.room sign j').domain)
    (he : T.geometry.error.value w.re ≤ 1)
    (hgap : ∀ l : Fin m, f < l → T.path.referenceLog l w.re ≤ T.path.referenceLog f w.re)
    (hdom : ν f / 2 * ((T.geometry.determination sign j').scale f w).re ≤
      (∑ l, (ν l : ℂ) * (T.geometry.determination sign j').scale l w).re)
    (him : ℝ) :
    ‖verticalMonoDeriv T.geometry sign j' ν w ((him : ℂ) * Complex.I)‖ ≤
      |him| * ((∑ l, |ν l|) * (3 * Real.exp (T.path.referenceLog f w.re + 1)) *
        T.path.rate f w.re) *
        Real.exp (-(ν f / 2 * (Real.exp (T.path.referenceLog f w.re) /
          (1 + T.path.referenceLog f w.re) ^ T.geometry.bufferPower))) := by
  let L := T.path.referenceLog f w.re
  let det := T.geometry.determination sign j'
  let S : ℝ := ∑ l, |ν l|
  have hmono := primary_mono_norm T ν hf hj' hw hdom
  have hratef0 : 0 ≤ T.path.rate f w.re := by
    have hstart : (T.geometry.room sign f).start < w.re := by
      rw [T.geometry.common_start sign f, ← T.geometry.common_start sign j']
      exact hw.1
    exact (T.geometry.rates_positive sign f w.re hstart).le
  have hterm (l : Fin m) :
      |ν l| * ‖det.scale l w‖ * ‖fderiv ℝ (det.logarithm l) w ((him : ℂ) * Complex.I)‖ ≤
        |ν l| * Real.exp (L + 1) * (|him| * (3 * T.path.rate f w.re)) := by
    by_cases hfl : f ≤ l
    · have hjl : j' ≤ l := hj'.trans hfl
      have hspeed := log_vertical_speed T hjl hw
      have hlin : fderiv ℝ (det.logarithm l) w ((him : ℂ) * Complex.I) =
          him • fderiv ℝ (det.logarithm l) w Complex.I := by
        have hcast : (him : ℂ) * Complex.I = him • Complex.I := by
          rw [← Complex.coe_algebraMap, ← Algebra.smul_def]
        rw [hcast]
        exact (fderiv ℝ (det.logarithm l) w).map_smul him Complex.I
      have hdir : ‖fderiv ℝ (det.logarithm l) w ((him : ℂ) * Complex.I)‖ ≤
          |him| * ((1 + 2 * T.geometry.error.value w.re) * T.path.rate l w.re) := by
        rw [hlin, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hspeed (abs_nonneg _)
      have hthree : (1 + 2 * T.geometry.error.value w.re) * T.path.rate l w.re ≤
          3 * T.path.rate f w.re := by
        have herr3 : 1 + 2 * T.geometry.error.value w.re ≤ 3 := by
          linarith [he, T.geometry.error.nonnegative w.re]
        have hratel : T.path.rate l w.re ≤ T.path.rate f w.re := by
          rcases hfl.eq_or_lt with rfl | hlt
          · exact le_rfl
          · have hstart : (T.geometry.room sign j').start < w.re := hw.1
            exact (T.geometry.real_rate_order sign j' f l w.re hstart hlt).le
        have hrl0 : 0 ≤ T.path.rate l w.re := by
          have hstart : (T.geometry.room sign l).start < w.re := by
            rw [T.geometry.common_start sign l, ← T.geometry.common_start sign j']
            exact hw.1
          exact (T.geometry.rates_positive sign l w.re hstart).le
        exact mul_le_mul herr3 hratel hrl0 (by norm_num)
      have hreal := T.geometry.angular_real sign j' l w hjl hw
      have hlog : (det.logarithm l w).re ≤ L + 1 := by
        have hup := (abs_le.mp hreal).2
        have href : T.path.referenceLog l w.re ≤ L := by
          rcases hfl.eq_or_lt with rfl | hlt
          · rfl
          · exact hgap l hlt
        linarith [he]
      have hscale : ‖det.scale l w‖ ≤ Real.exp (L + 1) := by
        rw [BandDetermination.scale, Complex.norm_exp]
        exact Real.exp_le_exp.mpr hlog
      have hstep : |ν l| * ‖det.scale l w‖ *
          ‖fderiv ℝ (det.logarithm l) w ((him : ℂ) * Complex.I)‖ ≤
          |ν l| * Real.exp (L + 1) * (|him| * ((1 + 2 * T.geometry.error.value w.re) *
            T.path.rate l w.re)) := by
        have h1 := mul_le_mul_of_nonneg_left hdir
          (mul_nonneg (abs_nonneg (ν l)) (norm_nonneg (det.scale l w)))
        have hmult : 0 ≤ |him| * ((1 + 2 * T.geometry.error.value w.re) * T.path.rate l w.re) := by
          apply mul_nonneg (abs_nonneg him)
          apply mul_nonneg
          · linarith [he, T.geometry.error.nonnegative w.re]
          · have hstart : (T.geometry.room sign l).start < w.re := by
              rw [T.geometry.common_start sign l, ← T.geometry.common_start sign j']
              exact hw.1
            exact (T.geometry.rates_positive sign l w.re hstart).le
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hscale (abs_nonneg (ν l))) hmult
        calc |ν l| * ‖det.scale l w‖ *
              ‖fderiv ℝ (det.logarithm l) w ((him : ℂ) * Complex.I)‖
            ≤ |ν l| * ‖det.scale l w‖ *
                (|him| * ((1 + 2 * T.geometry.error.value w.re) * T.path.rate l w.re)) := h1
          _ ≤ |ν l| * Real.exp (L + 1) *
                (|him| * ((1 + 2 * T.geometry.error.value w.re) * T.path.rate l w.re)) := h2
      have hthreeAbs : |him| * ((1 + 2 * T.geometry.error.value w.re) * T.path.rate l w.re) ≤
          |him| * (3 * T.path.rate f w.re) :=
        mul_le_mul_of_nonneg_left hthree (abs_nonneg him)
      exact hstep.trans (mul_le_mul_of_nonneg_left hthreeAbs
        (mul_nonneg (abs_nonneg (ν l)) (Real.exp_pos (L + 1)).le))
    · have h0 : ν l = 0 := hbefore l (lt_of_not_ge hfl)
      simp [h0, abs_zero, zero_mul]
  have hdsum : ‖∑ l, (ν l : ℂ) * (det.scale l w * fderiv ℝ (det.logarithm l) w
      ((him : ℂ) * Complex.I))‖ ≤
      S * Real.exp (L + 1) * (|him| * (3 * T.path.rate f w.re)) := by
    refine (norm_sum_le _ _).trans ?_
    have hs := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hterm l
    have hright : ∑ l, |ν l| * Real.exp (L + 1) * (|him| * (3 * T.path.rate f w.re)) =
        S * Real.exp (L + 1) * (|him| * (3 * T.path.rate f w.re)) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hleft : ∑ l, |ν l| * ‖det.scale l w‖ *
        ‖fderiv ℝ (det.logarithm l) w ((him : ℂ) * Complex.I)‖ =
        ∑ l, ‖(ν l : ℂ) * (det.scale l w * fderiv ℝ (det.logarithm l) w
          ((him : ℂ) * Complex.I))‖ := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      ring
    exact (hleft ▸ hs).trans_eq hright
  have hpre := hmono
  rw [verticalMonoDeriv]
  have hnorm : ‖Complex.exp (-∑ l, (ν l : ℂ) * det.scale l w) *
      (-∑ l, (ν l : ℂ) * (det.scale l w * fderiv ℝ (det.logarithm l) w
        ((him : ℂ) * Complex.I)))‖ =
      ‖Complex.exp (-∑ l, (ν l : ℂ) * det.scale l w)‖ *
        ‖∑ l, (ν l : ℂ) * (det.scale l w * fderiv ℝ (det.logarithm l) w
          ((him : ℂ) * Complex.I))‖ := by
    rw [norm_mul, norm_neg]
  rw [hnorm]
  have hmul := mul_le_mul hpre hdsum (norm_nonneg _) (Real.exp_pos _).le
  have hassoc : Real.exp (-(ν f / 2 * (Real.exp L / (1 + L) ^ T.geometry.bufferPower))) *
      (S * Real.exp (L + 1) * (|him| * (3 * T.path.rate f w.re))) =
      |him| * (S * (3 * Real.exp (L + 1)) * T.path.rate f w.re) *
        Real.exp (-(ν f / 2 * (Real.exp L / (1 + L) ^ T.geometry.bufferPower))) := by
    ring
  exact hmul.trans_eq hassoc

/-- A primary monomial changes by at most the height times its decayed vertical speed. -/
private theorem primary_shift_increment {W : PacketRequest m n k b} (T : PacketTest F n b W)
    {E : FlagChartExtension D} (hrooms : ChartTestRooms E T)
    (ν : Space m) {f : Fin m} (hf : 0 < ν f)
    (hbefore : ∀ l : Fin m, l < f → ν l = 0)
    {sign : Bool} {j : Fin m} {z : ℂ}
    (hjf : j ≤ f) (hz : z ∈ (T.geometry.room sign j).domain)
    (he : T.geometry.error.value z.re ≤ 1)
    (hgap : ∀ l : Fin m, f < l →
      T.path.referenceLog l z.re ≤ T.path.referenceLog f z.re)
    (hdom : ∀ (j' : Fin m) (w : ℂ), j' ≤ f → w ∈ (T.geometry.room sign j').domain →
      w.re = z.re →
      ν f / 2 * ((T.geometry.determination sign j').scale f w).re ≤
        (∑ l, (ν l : ℂ) * (T.geometry.determination sign j').scale l w).re) :
    ‖Complex.exp (-∑ l, (ν l : ℂ) * (T.geometry.determination sign j).scale l z) -
        Complex.exp (-∑ l, (ν l : ℂ) *
          (T.geometry.determination sign ⟨0, by have := j.isLt; omega⟩).scale l (z.re : ℂ))‖ ≤
      |z.im| * ((∑ l, |ν l|) * (3 * Real.exp (T.path.referenceLog f z.re + 1)) *
        T.path.rate f z.re) *
        Real.exp (-(ν f / 2 * (Real.exp (T.path.referenceLog f z.re) /
          (1 + T.path.referenceLog f z.re) ^ T.geometry.bufferPower))) := by
  classical
  let G := T.geometry
  let root : Fin m := ⟨0, by have := j.isLt; omega⟩
  let L := T.path.referenceLog f z.re
  let C : ℝ := |z.im| * ((∑ l, |ν l|) * (3 * Real.exp (L + 1)) * T.path.rate f z.re) *
    Real.exp (-(ν f / 2 * (Real.exp L / (1 + L) ^ G.bufferPower)))
  let γ : ℝ → ℂ := fun t => (z.re : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I
  have hγ0 : γ 0 = (z.re : ℂ) := by simp [γ]
  have hγ1 : γ 1 = z := by
    apply Complex.ext
    · simp [γ]
    · simp [γ]
  have hγre : ∀ t, (γ t).re = z.re := by intro t; simp [γ]
  have hγderiv : ∀ t, HasDerivAt γ ((z.im : ℂ) * Complex.I) t := by
    intro t
    have hmul : HasDerivAt (fun s : ℝ => s * z.im) z.im t := hasDerivAt_mul_const z.im
    have hof : HasDerivAt (fun s : ℝ => ((s * z.im : ℝ) : ℂ)) (z.im : ℂ) t := hmul.ofReal_comp
    simpa [γ] using (hof.mul_const Complex.I).const_add (z.re : ℂ)
  have hrootj : root ≤ j := by
    rw [Fin.le_iff_val_le_val]
    exact Nat.zero_le _
  have hroot : (z.re : ℂ) ∈ (G.room sign root).domain :=
    G.root_ray root rfl sign z.re (by
      rw [G.common_start sign root, ← G.common_start sign j]
      exact hz.1)
  let mono (j' : Fin m) (w : ℂ) : ℂ :=
    Complex.exp (-∑ l, (ν l : ℂ) * (G.determination sign j').scale l w)
  have hmono_agree : ∀ {t : ℝ} {j1 j2 : Fin m},
      γ t ∈ (G.room sign j1).domain → γ t ∈ (G.room sign j2).domain →
      mono j1 (γ t) = mono j2 (γ t) := by
    intro t j1 j2 h1 h2
    have hscale (l : Fin m) : (G.determination sign j1).scale l (γ t) =
        (G.determination sign j2).scale l (γ t) := by
      have hlog := logarithms_eq_of_background G h1 h2
        (fun r => (hrooms.1 sign j1 (γ t) h1 r).trans
          (hrooms.1 sign j2 (γ t) h2 r).symm) l
      simp [BandDetermination.scale, hlog]
    simp only [mono]
    congr 1
    apply congrArg Neg.neg
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hscale l]
  let path : ℝ → ℂ := fun t =>
    if ht : t ∈ Icc (0 : ℝ) 1 then
      mono (Classical.choose (room_vertical_segment G hz ht)) (γ t)
    else 0
  let path' : ℝ → ℂ := fun t =>
    if ht : t ∈ Icc (0 : ℝ) 1 then
      verticalMonoDeriv G sign (Classical.choose (room_vertical_segment G hz ht)) ν (γ t)
        ((z.im : ℂ) * Complex.I)
    else 0
  have hagree_room : ∀ t, t ∈ Icc (0 : ℝ) 1 → ∀ j' : Fin m, j' ≤ j →
      γ t ∈ (G.room sign j').domain → path t = mono j' (γ t) := by
    intro t ht j' _ hmem
    have hseg := room_vertical_segment G hz ht
    have hf : path t = mono (Classical.choose hseg) (γ t) := by
      unfold path
      rw [dite_eq_left ht]
    rw [hf]
    exact hmono_agree hseg.choose_spec.2 hmem
  have hf0 : path 0 = mono root (z.re : ℂ) := by
    rw [hagree_room 0 (by simp) root hrootj (by simpa [hγ0] using hroot), hγ0]
  have hf1 : path 1 = mono j z := by
    rw [hagree_room 1 (by simp) j le_rfl (by simpa [hγ1] using hz), hγ1]
  have hcont : ContinuousOn path (Icc (0 : ℝ) 1) := by
    intro t ht
    have hseg := room_vertical_segment G hz ht
    let j' := Classical.choose hseg
    have hspec := Classical.choose_spec hseg
    have hmonoc : ContinuousAt (fun s => mono j' (γ s)) t :=
      (hasDerivAt_verticalMono G (hγderiv t) hspec.2).continuousAt
    have hcw : ContinuousWithinAt (fun s => mono j' (γ s)) (Icc (0 : ℝ) 1) t :=
      hmonoc.continuousWithinAt
    have hloc : (fun s => mono j' (γ s)) =ᶠ[𝓝[Icc (0 : ℝ) 1] t] path := by
      have hopen := (bandRoom_domain_open (G.room sign j')).mem_nhds hspec.2
      have hnear := (hγderiv t).continuousAt.tendsto.eventually hopen
      filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with s hs hsI
      exact (hagree_room s hsI j' hspec.1 hs).symm
    exact hcw.congr_of_eventuallyEq hloc.symm (hagree_room t ht j' hspec.1 hspec.2)
  have hderiv : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt path (path' t) (Ici t) t := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hseg := room_vertical_segment G hz htI
    let j' := Classical.choose hseg
    have hspec := Classical.choose_spec hseg
    have hpt : path' t = verticalMonoDeriv G sign j' ν (γ t) ((z.im : ℂ) * Complex.I) := by
      unfold path'
      rw [dite_eq_left htI]
    have hsmooth : HasDerivAt (fun s => mono j' (γ s)) (path' t) t := by
      have h := hasDerivAt_verticalMono (ν := ν) G (hγderiv t) hspec.2
      simpa [mono, j', hpt] using h
    have hfeq : path t = mono j' (γ t) := hagree_room t htI j' hspec.1 hspec.2
    have hnear : (fun s => mono j' (γ s)) =ᶠ[𝓝[Ici t] t] path := by
      have hopen := (bandRoom_domain_open (G.room sign j')).mem_nhds hspec.2
      have hcontγ := (hγderiv t).continuousAt
      have hroom := hcontγ.tendsto.eventually hopen
      have hlt := Iio_mem_nhds ht.2
      filter_upwards [nhdsWithin_le_nhds hroom, nhdsWithin_le_nhds hlt, self_mem_nhdsWithin]
        with s hsRoom hsLt hsIci
      have hsIcc : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans ht.1 hsIci, hsLt.le⟩
      exact (hagree_room s hsIcc j' hspec.1 hsRoom).symm
    exact hsmooth.hasDerivWithinAt.congr_of_eventuallyEq hnear.symm hfeq
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖path' t‖ ≤ C := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hseg := room_vertical_segment G hz htI
    let j' := Classical.choose hseg
    have hspec := Classical.choose_spec hseg
    have hft : path' t = verticalMonoDeriv G sign j' ν (γ t) ((z.im : ℂ) * Complex.I) := by
      unfold path'
      rw [dite_eq_left htI]
    rw [hft]
    have hjf' : j' ≤ f := hspec.1.trans hjf
    have he' : G.error.value (γ t).re ≤ 1 := by simpa [hγre t, G] using he
    have hgap' : ∀ l : Fin m, f < l → T.path.referenceLog l (γ t).re ≤
        T.path.referenceLog f (γ t).re := by
      intro l hl
      simpa [hγre t] using hgap l hl
    have hdom' := hdom j' (γ t) hjf' hspec.2 (hγre t)
    have hbb := verticalMonoDeriv_bound T ν hf hbefore hjf' hspec.2 he' hgap' hdom' z.im
    simpa [C, L, G, γ] using hbb
  have hinc := norm_image_sub_le_of_norm_deriv_right_le_segment hcont hderiv hbound
    1 (by simp)
  simpa [C, L, G, hf0, hf1, mono, root] using hinc

/-- Both clock corrections move by an arbitrarily small multiple of the height on ready rooms. -/
private theorem correction_sum_motion {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (ρ : ℝ) (hρ : 0 < ρ)
    (hball : Metric.ball (complexify b) (4 * ρ) ⊆ (fastChartData A).ordinaryDomain)
    (W : PacketRequest m n k b)
    (hside : ∀ t (ht : flagFirstIndex
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) (1 : ℝ) (by norm_num)).exponent t) < m),
      2 + 4 * ∑ l, |if l = ⟨flagFirstIndex
          ((fastBasePres g (fastChartData A) (fastOmega_pos S) (1 : ℝ) (by norm_num)).exponent t), ht⟩
        then 0 else
        (fastBasePres g (fastChartData A) (fastOmega_pos S) (1 : ℝ) (by norm_num)).exponent t l /
          (fastBasePres g (fastChartData A) (fastOmega_pos S) (1 : ℝ) (by norm_num)).exponent t
            ⟨flagFirstIndex
              ((fastBasePres g (fastChartData A) (fastOmega_pos S) (1 : ℝ) (by norm_num)).exponent t),
              ht⟩| ≤ W.minimumSideWeight)
    (M : ℝ) (p : ℕ) (εm : VanishingModulus) (δ : ℝ) (hδ : 0 < δ) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ (T : PacketTest F n b W),
        ChartControlledTest ((fastExtension D).restrict ρ hρ)
          ((fastExtension D).restrict ρ hρ).domain M p εm T →
        ∀ (sign : Bool) (j : Fin m) (z : ℂ), j ≤ g.ratioNode →
          z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          ChartTestRooms ((fastExtension D).restrict ρ hρ) T → |z.im| ≤ 1 →
          ∀ c : Fin 2,
            ‖(∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
                ((fastBasePres g (fastChartData A) (fastOmega_pos S) (1 : ℝ) (by norm_num)).pointAt
                  j.val (T.input z)).1 t) -
              (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
                ((fastBasePres g (fastChartData A) (fastOmega_pos S) (1 : ℝ) (by norm_num)).pointAt
                  j.val (T.input (z.re : ℂ))).1 t)‖ ≤ δ * |z.im| := by
  classical
  by_cases hm : 0 < m
  · let P := fastBasePres g (fastChartData A) (fastOmega_pos S) (1 : ℝ) (by norm_num)
    let E := fastExtension D
    let fidx (t : Fin P.count) : Fin m :=
      ⟨flagFirstIndex (P.exponent t), flagFirstIndex_lt_of_pos (P.exponent_positive t)⟩
    let cb := Metric.closedBall (complexify b) (2 * ρ)
    have hcb : cb ⊆ P.ordinaryDomain :=
      (Metric.closedBall_subset_ball (by linarith : 2 * ρ < 4 * ρ)).trans hball
    choose Lfac hL0 hL using fun t =>
      RatioCorrections.lipschitz_on_closedBall hρ ((P.factor_analytic t).mono hball)
    choose Kfac hKfac using fun t =>
      (isCompact_closedBall (complexify b) (2 * ρ)).exists_bound_of_continuousOn
        ((P.factor_analytic t).continuousOn.mono hcb)
    have hpos (t : Fin P.count) : 0 < P.exponent t (fidx t) :=
      flagFirstIndex_pos (P.exponent_positive t)
    have hlow (t : Fin P.count) (l : Fin m) (hl : l < fidx t) : P.exponent t l = 0 :=
      flagFirstIndex_zero_of_lt l.isLt hl
    choose Hdom hHdom hdom using fun t =>
      chart_primary_dominance_of_start (P.exponent t) (fidx t) (hpos t) (hlow t) M p εm
    let Bsum : ℝ := 1 + ∑ t : Fin P.count,
      (‖fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1‖ +
        ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖)
    have hBsum : 0 < Bsum := by dsimp [Bsum]; positivity
    have hδs : 0 < δ / Bsum := div_pos hδ hBsum
    let Snu (t : Fin P.count) : ℝ := ∑ l, |P.exponent t l|
    let aNu (t : Fin P.count) : ℝ := P.exponent t (fidx t) / 2
    have haNu (t : Fin P.count) : 0 < aNu t := by dsimp [aNu]; exact div_pos (hpos t) (by norm_num)
    have hK0 (t : Fin P.count) : 0 ≤ Kfac t :=
      le_trans (norm_nonneg _) (hKfac t (complexify b) (Metric.mem_closedBall_self (by linarith)))
    let M1 : ℝ := |M| + 1
    have hM1 : 0 < M1 := by dsimp [M1]; positivity
    let Acoef (t : Fin P.count) : ℝ := Lfac t * M1
    let Bcoef (t : Fin P.count) : ℝ := Kfac t * Snu t * 3 * Real.exp 1 * M1
    let Btot (t : Fin P.count) : ℝ := Acoef t + Bcoef t + 1
    have hBtot (t : Fin P.count) : 0 < Btot t := by
      dsimp [Btot, Acoef, Bcoef]
      have hL := hL0 t
      have hK := hK0 t
      positivity
    obtain ⟨Rpoly, hRpoly⟩ := Filter.eventually_atTop.mp
      (RatioCorrections.eventually_polynomial_le_exp (1 : ℝ) (p + 1))
    choose Rdec hRdec using fun t => Filter.eventually_atTop.mp
      (RatioCorrections.eventually_decay_exp_le (aNu t) (Btot t) (δ / Bsum)
        (haNu t) (hBtot t) hδs p (2 : ℝ) (by norm_num))
    obtain ⟨U, hU⟩ : ∃ U, ∀ u ≥ U, εm.value u ≤ 1 :=
      Filter.mem_atTop_sets.mp (εm.tends_zero (Iic_mem_nhds zero_lt_one))
    let last : Fin m := ⟨m - 1, by omega⟩
    let Rball : ℝ := max (1 : ℝ) (2 * M1 ^ 2 / ρ)
    have hRball0 : 0 ≤ Rball := le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_left _ _)
    let H : RateThreshold m := ⟨
      (List.finRange P.count).flatMap (fun t => (Hdom t).comparisons) ++
      (List.finRange P.count).flatMap (fun t =>
        [(RateExpression.logarithm (fidx t), max 1 (max Rpoly (Rdec t)))]) ++
      [(RateExpression.logarithm last, Real.exp U),
        (RateExpression.logarithm g.ratioNode, M1 * Rball)] ++
      allGapComparisons m 0⟩
    refine ⟨H, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · rcases List.mem_append.mp he with he | he
          · rcases List.mem_flatMap.mp he with ⟨t, _, he⟩
            exact hHdom t e he
          · rcases List.mem_flatMap.mp he with ⟨t, _, he⟩
            simp only [List.mem_singleton] at he
            exact Or.inl ⟨fidx t, congrArg Prod.fst he⟩
        · rcases List.mem_cons.mp he with rfl | he
          · exact Or.inl ⟨last, rfl⟩
          · rcases List.mem_cons.mp he with rfl | he
            · exact Or.inl ⟨g.ratioNode, rfl⟩
            · cases he
      · obtain ⟨a, b, hab, rfl⟩ := mem_allGapComparisons.mp he
        exact Or.inr ⟨a, b, hab, rfl⟩
    · intro T hT sign j z hj hz hready hrooms him1 c
      obtain ⟨hbox, -, -, -, -, -, -, hcM, hbp, hpp, herr, -, hdrift⟩ := hT
      have hMpos : 0 < M := T.geometry.constant_positive.trans_le hcM
      have hM1le : M ≤ M1 := by
        dsimp [M1]
        have := abs_nonneg M
        linarith [le_abs_self M]
      have hconst1 : T.geometry.constant ≤ M1 := hcM.trans hM1le
      have hlogR : M1 * Rball ≤ T.path.referenceLog g.ratioNode z.re :=
        hready (RateExpression.logarithm g.ratioNode, M1 * Rball) (by
          simp [H, List.mem_append, List.mem_cons])
      have hrateNode : Rball ≤ T.path.rate g.ratioNode z.re :=
        log_threshold_rate T.geometry.constant_positive hconst1 hRball0 hlogR
          (T.geometry.real_rate_bounds sign j g.ratioNode z.re hz.1).1
      have hrj : T.path.rate g.ratioNode z.re ≤ T.path.rate j z.re := by
        rcases hj.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (T.geometry.real_rate_order sign j j g.ratioNode z.re hz.1 hlt).le
      have hrj0 : 0 < T.path.rate j z.re := T.geometry.rates_positive sign j z.re hz.1
      have hwidth : |z.im| * T.path.rate j z.re ≤ M :=
        ((le_div_iff₀ hrj0).mp (T.geometry.angular_width sign j z hz)).trans hcM
      have hRR : 2 * M ^ 2 / ρ ≤ T.path.rate j z.re := by
        have hsq : M ^ 2 ≤ M1 ^ 2 := by nlinarith [hM1le, hMpos.le]
        have hballR : 2 * M ^ 2 / ρ ≤ Rball := by
          have hdiv : 2 * M ^ 2 / ρ ≤ 2 * M1 ^ 2 / ρ := by
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) hρ.le
          exact hdiv.trans (le_max_right _ _)
        exact hballR.trans (hrateNode.trans hrj)
      have hdist : M * |z.im| ≤ ρ / 2 := by
        have hh := (div_le_iff₀ hρ).mp hRR
        have hprod : M * (2 * M * |z.im| - ρ) ≤ 0 := by
          have hh' := mul_le_mul_of_nonneg_right hh (abs_nonneg z.im)
          have hw' := mul_le_mul_of_nonneg_right hwidth hρ.le
          nlinarith
        by_contra hnot
        have hp : 0 < 2 * M * |z.im| - ρ := by linarith
        exact (not_le_of_gt (mul_pos hMpos hp)) hprod
      let v : Space n := T.ordinary.real_reference z.re
      have hordZ : ‖T.ordinary.value z - complexify v‖ ≤ M * |z.im| :=
        hdrift sign j z hz him1
      have hrealmem : (z.re : ℂ) ∈ (T.geometry.room sign ⟨0, by omega⟩).domain :=
        T.geometry.root_ray ⟨0, by omega⟩ rfl sign z.re (by
          rw [T.geometry.common_start sign ⟨0, by omega⟩, ← T.geometry.common_start sign j]
          exact hz.1)
      have hordR0 : ‖T.ordinary.value (z.re : ℂ) - complexify v‖ ≤ 0 := by
        have hraw := hdrift sign ⟨0, by omega⟩ (z.re : ℂ) hrealmem (by
          rw [Complex.ofReal_im, abs_zero]
          exact zero_le_one)
        rw [Complex.ofReal_im, abs_zero, mul_zero] at hraw
        exact hraw
      have hordR : T.ordinary.value (z.re : ℂ) = complexify v := by
        exact eq_of_sub_eq_zero (norm_eq_zero.mp (le_antisymm hordR0 (norm_nonneg _)))
      have hordDiff : ‖T.ordinary.value z - T.ordinary.value (z.re : ℂ)‖ ≤ M * |z.im| := by
        rw [hordR]
        exact hordZ
      have hwZ : T.ordinary.value z ∈ Metric.ball (complexify b) ρ :=
        E.restrict_domain ρ hρ (hbox sign j z hz)
      have hwR : T.ordinary.value (z.re : ℂ) ∈ Metric.closedBall (complexify b) (2 * ρ) := by
        rw [hordR, Metric.mem_closedBall, dist_eq_norm]
        rw [Metric.mem_ball, dist_eq_norm] at hwZ
        have htri := norm_add_le (complexify v - T.ordinary.value z)
          (T.ordinary.value z - complexify b)
        rw [sub_add_sub_cancel, norm_sub_rev (complexify v) (T.ordinary.value z)] at htri
        have hle : ‖complexify v - complexify b‖ ≤ ‖T.ordinary.value z - complexify v‖ +
            ‖T.ordinary.value z - complexify b‖ := by
          simpa [add_comm] using htri
        have hlt : ‖T.ordinary.value z - complexify b‖ < ρ := hwZ
        have hsum : ‖T.ordinary.value z - complexify v‖ + ‖T.ordinary.value z - complexify b‖ <
            ρ / 2 + ρ := by
          exact add_lt_add_of_le_of_lt (hordZ.trans (by linarith [hdist])) hlt
        have hcap : ρ / 2 + ρ ≤ 2 * ρ := by linarith [hρ.le]
        exact (hle.trans_lt hsum).le.trans hcap
      have hwZc : T.ordinary.value z ∈ Metric.closedBall (complexify b) (2 * ρ) :=
        Metric.ball_subset_closedBall
          ((Metric.ball_subset_ball (by linarith : ρ ≤ 2 * ρ)) hwZ)
      have hcoeffLe : (∑ t : Fin P.count, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) ≤
          Bsum := by
        have hterm (t : Fin P.count) : ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ ≤
            ‖fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1‖ +
              ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖ := by
          fin_cases c
          · exact le_add_of_nonneg_right (norm_nonneg _)
          · exact le_add_of_nonneg_left (norm_nonneg _)
        have hs := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hterm t
        dsimp [Bsum]
        linarith
      have hslot (t : Fin P.count) : ‖(P.pointAt j.val (T.input z)).1 t -
          (P.pointAt j.val (T.input (z.re : ℂ))).1 t‖ ≤ (δ / Bsum) * |z.im| := by
        by_cases hearly : P.Early j.val t
        · simp [FlagPresentation.pointAt, hearly, norm_zero]
          positivity
        · have hjf : j ≤ fidx t := by
            change ¬ flagFirstIndex (P.exponent t) < j.val at hearly
            exact Fin.le_def.mpr (not_lt.mp hearly)
          have hweight : 2 + 4 * ∑ l, |if l = fidx t then 0 else
              P.exponent t l / P.exponent t (fidx t)| ≤ T.geometry.sideWeight := by
            have hs := hside t (fidx t).isLt
            have htrans := hs.trans T.side_weight_guard
            simpa [P, fidx] using htrans
          have hDomReady : (Hdom t).Ready T.path z.re := by
            intro e he
            apply hready
            refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
              (List.mem_append.mpr (Or.inl ?_)))))
            exact List.mem_flatMap.mpr ⟨t, List.mem_finRange _, he⟩
          have hdom_all : ∀ (j' : Fin m) (w : ℂ), j' ≤ fidx t →
              w ∈ (T.geometry.room sign j').domain → w.re = z.re →
              P.exponent t (fidx t) / 2 *
                  ((T.geometry.determination sign j').scale (fidx t) w).re ≤
                (∑ l, (P.exponent t l : ℂ) *
                  (T.geometry.determination sign j').scale l w).re := by
            intro j' w hj' hw hre
            have hreadyw : (Hdom t).Ready T.path w.re := by simpa [hre] using hDomReady
            exact hdom t (E.restrict ρ hρ) T hrooms hweight hcM hbp hpp herr sign j' w hj' hw
              hreadyw
          have he1 : T.geometry.error.value z.re ≤ 1 := by
            have hlast : Real.exp U ≤ T.path.referenceLog last z.re :=
              hready (RateExpression.logarithm last, Real.exp U) (by
                simp [H, List.mem_append, List.mem_cons])
            have hstart : T.path.start < z.re := by
              have hs := hz.1
              rw [T.geometry.common_start] at hs
              exact lt_of_le_of_lt T.geometry.path_start hs
            have hsmall : last = T.path.smallestNode := by
              apply Fin.ext
              have := T.path.smallest_last
              simp only [last]
              omega
            rw [hsmall, T.path.smallest_log z.re hstart, Real.exp_le_exp] at hlast
            have hcs : T.geometry.commonStart ≤ z.re := by
              have hs := hz.1
              rw [T.geometry.common_start] at hs
              exact hs.le
            exact (herr z.re hcs).trans (hU z.re hlast)
          have hgapReady : ∀ l : Fin m, fidx t < l →
              T.path.referenceLog l z.re ≤ T.path.referenceLog (fidx t) z.re := by
            intro l hl
            have hmem : (gapExpression (fidx t) l, (0 : ℝ)) ∈ allGapComparisons m 0 :=
              mem_allGapComparisons.mpr ⟨fidx t, l, hl, rfl⟩
            have hg := hready (gapExpression (fidx t) l, 0) (by
              simp only [H, List.mem_append]
              exact Or.inr hmem)
            change 0 ≤ T.path.referenceLog (fidx t) z.re +
              -1 * T.path.referenceLog l z.re at hg
            linarith
          have hLready : max 1 (max Rpoly (Rdec t)) ≤ T.path.referenceLog (fidx t) z.re :=
            hready (RateExpression.logarithm (fidx t), max 1 (max Rpoly (Rdec t))) (by
              refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
                (List.mem_append.mpr (Or.inr ?_)))))
              exact List.mem_flatMap.mpr ⟨t, List.mem_finRange _, List.mem_singleton.mpr rfl⟩)
          let L := T.path.referenceLog (fidx t) z.re
          have hLpoly : Rpoly ≤ L :=
            (le_max_left _ _).trans ((le_max_right _ _).trans hLready)
          have hLdec : Rdec t ≤ L :=
            (le_max_right _ _).trans ((le_max_right _ _).trans hLready)
          have hL1 : 1 ≤ L := (le_max_left _ _).trans hLready
          have hratef : T.path.rate (fidx t) z.re ≤ M * (1 + L) ^ (p + 1) := by
            have hb := (T.geometry.real_rate_bounds sign j (fidx t) z.re hz.1).2
            have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
            have hlogle : 1 + Real.log L ≤ 1 + L := by
              linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < L)]
            have hp : (1 + Real.log L) ^ T.geometry.polylogPower ≤ (1 + L) ^ p :=
              (pow_le_pow_left₀ (by linarith) hlogle _).trans
                (pow_le_pow_right₀ (by linarith) hpp)
            calc T.path.rate (fidx t) z.re
                ≤ T.geometry.constant * L * (1 + Real.log L) ^ T.geometry.polylogPower := hb
              _ ≤ M * (1 + L) * (1 + L) ^ p := by gcongr <;> linarith
              _ = M * (1 + L) ^ (p + 1) := by rw [pow_succ]; ring
          have hbefore : ∀ l : Fin m, l < fidx t → P.exponent t l = 0 := fun l hl => hlow t l hl
          have hinc := primary_shift_increment T hrooms (P.exponent t) (hpos t) hbefore hjf hz
            he1 hgapReady hdom_all
          have hmono := primary_mono_norm T (P.exponent t) (hpos t) hjf hz
            (hdom_all j z hjf hz rfl)
          have hfac : ‖P.factor t (T.ordinary.value z) - P.factor t (T.ordinary.value (z.re : ℂ))‖ ≤
              Lfac t * M * |z.im| := by
            have hlip := hL t _ hwZc _ hwR
            have hmul := mul_le_mul_of_nonneg_left hordDiff (hL0 t)
            simpa [mul_assoc] using hlip.trans hmul
          have hKR : ‖P.factor t (T.ordinary.value (z.re : ℂ))‖ ≤ Kfac t := hKfac t _ hwR
          have harg (w : ℂ) {jw : Fin m} (hwj : w ∈ (T.geometry.room sign jw).domain) :
              P.argument t (T.input w) = Complex.exp (-∑ l, (P.exponent t l : ℂ) *
                (T.geometry.determination sign jw).scale l w) * P.factor t (T.ordinary.value w) := by
            unfold FlagPresentation.argument flagShiftFrom
            have hord : complexOrdinaryPart (T.input w) = T.ordinary.value w := by
              ext i
              simp [complexOrdinaryPart, PacketTest.input]
            rw [hord]
            congr 1
            apply congrArg (fun s => Complex.exp (-s))
            refine Finset.sum_congr rfl fun l _ => ?_
            simp only [Nat.zero_le, ite_true]
            have hbg : ∀ r : Fin m, (T.geometry.determination sign jw).background w r =
                E.background (T.ordinary.value w) r := by
              intro r
              simpa [FlagChartExtension.restrict] using hrooms.1 sign jw w hwj r
            rw [flagScales_input_eq_scale E T hwj hbg l]
          have hptZ : (P.pointAt j.val (T.input z)).1 t = P.argument t (T.input z) := by
            simp [FlagPresentation.pointAt, hearly]
          have hptR : (P.pointAt j.val (T.input (z.re : ℂ))).1 t =
              P.argument t (T.input (z.re : ℂ)) := by
            have hearlyR : ¬ P.Early j.val t := hearly
            simp [FlagPresentation.pointAt, hearlyR]
          rw [hptZ, hptR, harg z hz, harg (z.re : ℂ) hrealmem]
          set monoZ := Complex.exp (-∑ l, (P.exponent t l : ℂ) *
            (T.geometry.determination sign j).scale l z)
          set monoR := Complex.exp (-∑ l, (P.exponent t l : ℂ) *
            (T.geometry.determination sign ⟨0, by omega⟩).scale l (z.re : ℂ))
          set facZ := P.factor t (T.ordinary.value z)
          set facR := P.factor t (T.ordinary.value (z.re : ℂ))
          have hsplit : ‖monoZ * facZ - monoR * facR‖ ≤ ‖monoZ‖ * ‖facZ - facR‖ +
              ‖facR‖ * ‖monoZ - monoR‖ := by
            have hring : monoZ * facZ - monoR * facR =
                monoZ * (facZ - facR) + facR * (monoZ - monoR) := by ring
            rw [hring]
            calc ‖monoZ * (facZ - facR) + facR * (monoZ - monoR)‖
                ≤ ‖monoZ * (facZ - facR)‖ + ‖facR * (monoZ - monoR)‖ := norm_add_le _ _
              _ = ‖monoZ‖ * ‖facZ - facR‖ + ‖facR‖ * ‖monoZ - monoR‖ := by
                  rw [norm_mul, norm_mul]
          have hbound : ‖monoZ * facZ - monoR * facR‖ ≤ (δ / Bsum) * |z.im| := by
            have hinc' : ‖monoZ - monoR‖ ≤ |z.im| * (Snu t * (3 * Real.exp (L + 1)) *
                T.path.rate (fidx t) z.re) *
                Real.exp (-(aNu t * (Real.exp L / (1 + L) ^ T.geometry.bufferPower))) := by
              simpa [monoZ, monoR, Snu, aNu, L, P] using hinc
            have hmono' : ‖monoZ‖ ≤ Real.exp (-(aNu t * (Real.exp L /
                (1 + L) ^ T.geometry.bufferPower))) := by
              simpa [monoZ, aNu, L, P] using hmono
            have hstep1 : ‖monoZ‖ * ‖facZ - facR‖ + ‖facR‖ * ‖monoZ - monoR‖ ≤
                Real.exp (-(aNu t * (Real.exp L / (1 + L) ^ T.geometry.bufferPower))) *
                  (Lfac t * M * |z.im|) +
                Kfac t * (|z.im| * (Snu t * (3 * Real.exp (L + 1)) *
                  T.path.rate (fidx t) z.re) *
                  Real.exp (-(aNu t * (Real.exp L / (1 + L) ^ T.geometry.bufferPower)))) := by
              apply add_le_add
              · exact mul_le_mul hmono' hfac (norm_nonneg _) (Real.exp_pos _).le
              · exact mul_le_mul hKR hinc' (norm_nonneg _) (hK0 t)
            have hbuf : Real.exp (-(aNu t * (Real.exp L / (1 + L) ^ T.geometry.bufferPower))) ≤
                Real.exp (-(aNu t * (Real.exp L / (1 + L) ^ p))) := by
              apply Real.exp_le_exp.mpr
              apply neg_le_neg
              apply mul_le_mul_of_nonneg_left _ (haNu t).le
              exact div_le_div_of_nonneg_left (Real.exp_pos _).le
                (pow_pos (by linarith : (0 : ℝ) < 1 + L) _)
                (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + L) hbp)
            have hpoly : (1 + L) ^ (p + 1) ≤ Real.exp L := by
              simpa using hRpoly L hLpoly
            have hdec := hRdec t L hLdec
            have hexp2 : (1 : ℝ) ≤ Real.exp (2 * L) := Real.one_le_exp (by linarith)
            have hfacM : Lfac t * M ≤ Acoef t := by
              dsimp [Acoef]
              exact mul_le_mul_of_nonneg_left hM1le (hL0 t)
            have hexp1 : Real.exp (L + 1) = Real.exp 1 * Real.exp L := by
              rw [add_comm, Real.exp_add]
            have hspeed : Lfac t * M + Kfac t * (Snu t * (3 * Real.exp (L + 1)) *
                T.path.rate (fidx t) z.re) ≤ Btot t * Real.exp (2 * L) := by
              have hsecond : Kfac t * (Snu t * (3 * Real.exp (L + 1)) *
                  T.path.rate (fidx t) z.re) ≤ Bcoef t * Real.exp (2 * L) := by
                have hS0 : 0 ≤ Snu t := Finset.sum_nonneg fun _ _ => abs_nonneg _
                have h3 : (0 : ℝ) ≤ 3 := by norm_num
                have he1n : 0 ≤ Real.exp (1 : ℝ) := (Real.exp_pos (1 : ℝ)).le
                have heLn : 0 ≤ Real.exp L := (Real.exp_pos L).le
                have hcoef : 0 ≤ Kfac t * Snu t * 3 * Real.exp 1 :=
                  mul_nonneg (mul_nonneg (mul_nonneg (hK0 t) hS0) h3) he1n
                calc Kfac t * (Snu t * (3 * Real.exp (L + 1)) * T.path.rate (fidx t) z.re)
                    = Kfac t * Snu t * 3 * Real.exp (L + 1) * T.path.rate (fidx t) z.re := by ring
                  _ ≤ Kfac t * Snu t * 3 * (Real.exp 1 * Real.exp L) *
                        (M * (1 + L) ^ (p + 1)) := by
                      rw [hexp1]
                      exact mul_le_mul_of_nonneg_left hratef
                        (mul_nonneg (mul_nonneg (mul_nonneg (hK0 t) hS0) h3)
                          (mul_nonneg he1n heLn))
                  _ = (Kfac t * Snu t * 3 * Real.exp 1 * M) * ((1 + L) ^ (p + 1) * Real.exp L) := by
                      ring_nf
                  _ ≤ (Kfac t * Snu t * 3 * Real.exp 1 * M1) * (Real.exp L * Real.exp L) := by
                      apply mul_le_mul
                      · exact mul_le_mul_of_nonneg_left hM1le hcoef
                      · exact mul_le_mul_of_nonneg_right hpoly heLn
                      · exact mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + L) (p + 1)) heLn
                      · exact mul_nonneg hcoef hM1.le
                  _ = Bcoef t * Real.exp (2 * L) := by
                      rw [← Real.exp_add]
                      dsimp [Bcoef]
                      ring_nf
              have hfirst : Lfac t * M ≤ Acoef t * Real.exp (2 * L) :=
                hfacM.trans (le_mul_of_one_le_right (mul_nonneg (hL0 t) hM1.le) hexp2)
              calc Lfac t * M + Kfac t * (Snu t * (3 * Real.exp (L + 1)) *
                    T.path.rate (fidx t) z.re)
                  ≤ Acoef t * Real.exp (2 * L) + Bcoef t * Real.exp (2 * L) :=
                    add_le_add hfirst hsecond
                _ = (Acoef t + Bcoef t) * Real.exp (2 * L) := by ring
                _ ≤ Btot t * Real.exp (2 * L) := by
                    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
                    dsimp [Btot]
                    linarith
            have hparen : Real.exp (-(aNu t * (Real.exp L / (1 + L) ^ T.geometry.bufferPower))) *
                  (Lfac t * M * |z.im|) +
                Kfac t * (|z.im| * (Snu t * (3 * Real.exp (L + 1)) * T.path.rate (fidx t) z.re) *
                  Real.exp (-(aNu t * (Real.exp L / (1 + L) ^ T.geometry.bufferPower)))) =
                |z.im| * (Real.exp (-(aNu t * (Real.exp L / (1 + L) ^ T.geometry.bufferPower))) *
                  (Lfac t * M + Kfac t * (Snu t * (3 * Real.exp (L + 1)) *
                    T.path.rate (fidx t) z.re))) := by ring
            have hsmall : Real.exp (-(aNu t * (Real.exp L / (1 + L) ^ T.geometry.bufferPower))) *
                (Lfac t * M + Kfac t * (Snu t * (3 * Real.exp (L + 1)) *
                  T.path.rate (fidx t) z.re)) ≤ δ / Bsum := by
              have hnonneg : 0 ≤ Lfac t * M + Kfac t * (Snu t * (3 * Real.exp (L + 1)) *
                  T.path.rate (fidx t) z.re) := by
                have hS0 : 0 ≤ Snu t := Finset.sum_nonneg fun _ _ => abs_nonneg _
                have hrate0 : 0 ≤ T.path.rate (fidx t) z.re := by
                  have hstart : (T.geometry.room sign (fidx t)).start < z.re := by
                    rw [T.geometry.common_start sign (fidx t), ← T.geometry.common_start sign j]
                    exact hz.1
                  exact (T.geometry.rates_positive sign (fidx t) z.re hstart).le
                have hinner : 0 ≤ Snu t * (3 * Real.exp (L + 1)) *
                    T.path.rate (fidx t) z.re :=
                  mul_nonneg (mul_nonneg hS0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3)
                    (Real.exp_pos (L + 1)).le)) hrate0
                exact add_nonneg (mul_nonneg (hL0 t) hMpos.le) (mul_nonneg (hK0 t) hinner)
              calc Real.exp (-(aNu t * (Real.exp L / (1 + L) ^ T.geometry.bufferPower))) *
                    (Lfac t * M + Kfac t * (Snu t * (3 * Real.exp (L + 1)) *
                      T.path.rate (fidx t) z.re))
                  ≤ Real.exp (-(aNu t * (Real.exp L / (1 + L) ^ p))) *
                      (Btot t * Real.exp (2 * L)) := by
                      apply mul_le_mul hbuf hspeed hnonneg (Real.exp_pos _).le
                _ = Real.exp (-(aNu t * (Real.exp L / (1 + L) ^ p))) * Btot t *
                      Real.exp (2 * L) := by ring
                _ ≤ δ / Bsum := hdec
            have hscaled : |z.im| * (Real.exp (-(aNu t * (Real.exp L /
                  (1 + L) ^ T.geometry.bufferPower))) *
                (Lfac t * M + Kfac t * (Snu t * (3 * Real.exp (L + 1)) *
                  T.path.rate (fidx t) z.re))) ≤ |z.im| * (δ / Bsum) :=
              mul_le_mul_of_nonneg_left hsmall (abs_nonneg _)
            have hlast : |z.im| * (δ / Bsum) = (δ / Bsum) * |z.im| := by ring
            exact hsplit.trans (hstep1.trans (hparen ▸ hscaled.trans_eq hlast))
          exact hbound
      have hassemble : ‖(∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
            (P.pointAt j.val (T.input z)).1 t) -
          (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
            (P.pointAt j.val (T.input (z.re : ℂ))).1 t)‖ ≤ δ * |z.im| := by
        have hsub : (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
              (P.pointAt j.val (T.input z)).1 t) -
            (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
              (P.pointAt j.val (T.input (z.re : ℂ))).1 t) =
            ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
              ((P.pointAt j.val (T.input z)).1 t -
                (P.pointAt j.val (T.input (z.re : ℂ))).1 t) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          ring
        rw [hsub]
        calc ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
              ((P.pointAt j.val (T.input z)).1 t -
                (P.pointAt j.val (T.input (z.re : ℂ))).1 t)‖
            ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ *
                ‖(P.pointAt j.val (T.input z)).1 t -
                  (P.pointAt j.val (T.input (z.re : ℂ))).1 t‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => by rw [norm_mul])
          _ ≤ ∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ *
                ((δ / Bsum) * |z.im|) :=
              Finset.sum_le_sum fun t _ =>
                mul_le_mul_of_nonneg_left (hslot t) (norm_nonneg _)
          _ = (∑ t, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) *
                ((δ / Bsum) * |z.im|) := by rw [Finset.sum_mul]
          _ ≤ Bsum * ((δ / Bsum) * |z.im|) :=
              mul_le_mul_of_nonneg_right hcoeffLe (mul_nonneg (div_nonneg hδ.le hBsum.le) (abs_nonneg _))
          _ = δ * |z.im| := by
              rw [← mul_assoc, mul_div_cancel₀ _ hBsum.ne']
      simpa [P] using hassemble
  · refine ⟨⟨[]⟩, by simp, ?_⟩
    intro T _ sign j _ _ _ _ _ _
    have hj := j.isLt
    omega

/-- The quotient of two corrections, each moved by `δ` times the height, stays inside `η / 4`. -/
private theorem quotient_height_close {μ Zη unitN η c₀ c₁ rate im δ : ℝ} {NZ DZ NR DR : ℂ}
    (hμ : 0 ≤ μ) (hZ : 0 ≤ Zη) (hunit0 : 0 ≤ unitN) (hη : 0 < η) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hrate : 1 ≤ rate) (_him : 0 ≤ im)
    (hδ : δ = η * c₀ * c₁ * 49 / (1152 * Real.pi))
    (hphase : μ * Zη * (im * rate) < 2 * Real.pi / c₁)
    (hunit : unitN ≤ c₀⁻¹)
    (hN : ‖NZ - NR‖ ≤ δ * im) (hD : ‖DZ - DR‖ ≤ δ * im)
    (hDZ : (7 / 8 : ℝ) ≤ ‖DZ‖) (hDR : (7 / 8 : ℝ) ≤ ‖DR‖)
    (hNR : ‖NR‖ ≤ (9 / 8 : ℝ)) (hDRu : ‖DR‖ ≤ (9 / 8 : ℝ))
    (hDZne : DZ ≠ 0) (hDRne : DR ≠ 0) :
    μ * Zη * unitN * ‖NZ / DZ - NR / DR‖ ≤ η / 4 := by
  have hdiv := norm_div_sub_div (a := NZ) (b := DZ) (c := NR) (d := DR)
    hDZne hDRne hDZ hDR hNR hDRu
  have hsum : ‖NZ - NR‖ + ‖DZ - DR‖ ≤ (2 * δ) * im := by
    have happ := add_le_add hN hD
    linarith
  have hquot : ‖NZ / DZ - NR / DR‖ ≤ (144 / 49) * δ * im := by
    have hmul := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 72 / 49)
    have hnum : (72 / 49) * ((2 * δ) * im) = (144 / 49) * δ * im := by ring
    exact hdiv.trans (hmul.trans_eq hnum)
  have hδpos : 0 < δ := by
    rw [hδ]
    positivity
  have hcoef : 0 ≤ unitN * (144 / 49) * δ := by positivity
  have hprod : μ * Zη * unitN * ‖NZ / DZ - NR / DR‖ ≤
      unitN * (144 / 49) * δ * (μ * Zη * im) := by
    calc μ * Zη * unitN * ‖NZ / DZ - NR / DR‖
        ≤ μ * Zη * unitN * ((144 / 49) * δ * im) :=
          mul_le_mul_of_nonneg_left hquot (mul_nonneg (mul_nonneg hμ hZ) hunit0)
      _ = unitN * (144 / 49) * δ * (μ * Zη * im) := by ring
  have hrate0 : 0 < rate := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hrate
  have hid : μ * Zη * im = (μ * Zη * (im * rate)) / rate := by
    field_simp
  rw [hid] at hprod
  have hdivp : (μ * Zη * (im * rate)) / rate < (2 * Real.pi / c₁) / rate :=
    div_lt_div_of_pos_right hphase hrate0
  have hwide : (2 * Real.pi / c₁) / rate ≤ 2 * Real.pi / c₁ :=
    div_le_self (div_nonneg (mul_nonneg (by norm_num) Real.pi_nonneg) hc₁.le) hrate
  by_cases hzero : unitN * (144 / 49) * δ = 0
  · have hprod0 : unitN * (144 / 49) * δ * ((μ * Zη * (im * rate)) / rate) = 0 := by
      rw [hzero, zero_mul]
    rw [hprod0] at hprod
    exact hprod.trans (by positivity : (0 : ℝ) ≤ η / 4)
  · have hpos : 0 < unitN * (144 / 49) * δ := lt_of_le_of_ne hcoef (Ne.symm hzero)
    have hstrict : unitN * (144 / 49) * δ * ((μ * Zη * (im * rate)) / rate) <
        unitN * (144 / 49) * δ * ((2 * Real.pi / c₁) / rate) :=
      mul_lt_mul_of_pos_left hdivp hpos
    have hle2 : unitN * (144 / 49) * δ * ((2 * Real.pi / c₁) / rate) ≤
        unitN * (144 / 49) * δ * (2 * Real.pi / c₁) :=
      mul_le_mul_of_nonneg_left hwide hcoef
    have hunit' : unitN * (144 / 49) * δ * (2 * Real.pi / c₁) ≤
        c₀⁻¹ * (144 / 49) * δ * (2 * Real.pi / c₁) := by
      have hfac : 0 ≤ (144 / 49) * δ * (2 * Real.pi / c₁) := by positivity
      calc unitN * (144 / 49) * δ * (2 * Real.pi / c₁)
          = unitN * ((144 / 49) * δ * (2 * Real.pi / c₁)) := by ring
        _ ≤ c₀⁻¹ * ((144 / 49) * δ * (2 * Real.pi / c₁)) :=
            mul_le_mul_of_nonneg_right hunit hfac
        _ = c₀⁻¹ * (144 / 49) * δ * (2 * Real.pi / c₁) := by ring
    have hident : c₀⁻¹ * (144 / 49) * δ * (2 * Real.pi / c₁) = η / 4 := by
      rw [hδ]
      field_simp
      ring
    exact le_of_lt (hprod.trans_lt (hstrict.trans_le (hle2.trans (hunit'.trans_eq hident))))

set_option maxHeartbeats 4000000 in
/-- Real detuning persists at small imaginary parts on the rooms of tests with the chart rooms: where a fixed multiple of the retained ratio has imaginary part below one, its real part is within any prescribed distance of the real sweep at the same column, beyond common thresholds. Source: `08-mixed.tex:129–140,631–634`; `02-flags.tex:858–865`. -/
theorem fastPreChart_pole_complex_shift (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : Fin m),
      g.leadingNode 1 < j →
        j ≤ g.ratioNode →
          ∀ (W : PacketRequest m n k b),
            2 + fastExtraWeight g ≤ W.minimumSideWeight →
              ∀ (M : ℝ) (pw : ℕ) (εm : VanishingModulus) (eta : ℝ),
                0 < eta →
                  ∃ (H : RateThreshold m),
                    (∀ e ∈ H.comparisons, ChartComparison e) ∧
                      ∀ (T : PacketTest F n b W),
                        ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos) κ.box M pw εm T →
                          ∀ (sign : Bool),
                            ∀ z ∈ (T.geometry.room sign j).domain,
                              T.ordinary.start < z.re → |z.im| < T.ordinary.halfWidth → H.Ready T.path z.re →
                                ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
                                  ∀ (i : Fin (fastPoleLattices S ν).count),
                                    |(Complex.ofReal ((fastPoleLattices S ν).multiple i) *
                                              (fastPoleRatio g (fastExtension D)).value
                                                ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val
                                                  (T.input z))).im| <
                                        1 →
                                      |(Complex.ofReal ((fastPoleLattices S ν).multiple i) *
                                                (fastPoleRatio g (fastExtension D)).value
                                                  ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val
                                                    (T.input z))).re -
                                            (fastPoleLattices S ν).multiple i *
                                              ((fastPoleRatio g (fastExtension D)).value
                                                  ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j.val
                                                    (T.input (Complex.ofReal z.re)))).re| ≤
                                        eta := by
  classical
  intro ν hν j hlj hjk W hW M pw εm eta hη
  obtain ⟨c₀, hc₀, hunitShape⟩ := fastRatioUnit_shape g Φ κ j hjk
  let εu : ℝ := 1 / 48
  have hεu : (0 : ℝ) < εu := by norm_num
  obtain ⟨Hu, hHu, hunit⟩ := hunitShape W M pw εm εu hεu
  let εc : ℝ := 7 / 768
  have hεc : (0 : ℝ) < εc := by norm_num
  obtain ⟨Hc, hHc, hcorr⟩ := RatioCorrections.corrections_small g κ.radius κ.radius_pos
    κ.ball_inside W hW M pw εm εc hεc
  let root0 : Fin m := ⟨0, j.pos⟩
  have hroot0le : root0 ≤ g.ratioNode := by
    rw [Fin.le_iff_val_le_val]
    exact Nat.zero_le _
  obtain ⟨c₀R, hc₀R, hunitShapeR⟩ := fastRatioUnit_shape g Φ κ root0 hroot0le
  obtain ⟨HuR, hHuR, hunitR⟩ := hunitShapeR W M pw εm εu hεu
  let c₁ : ℝ := c₀ * (7 / 8) / (9 / 8)
  have hc₁ : 0 < c₁ := by
    unfold c₁
    exact div_pos (mul_pos hc₀ (by norm_num)) (by norm_num)
  let c₁R : ℝ := c₀R * (7 / 8) / (9 / 8)
  have hc₁R : 0 < c₁R := by
    unfold c₁R
    exact div_pos (mul_pos hc₀R (by norm_num)) (by norm_num)
  let R₀ : ℝ := max (1 : ℝ) (max (6 / c₁) (max (6 * Real.pi / c₁)
    (max (6 * Real.pi * max M 1 / c₁) (128 * Real.pi ^ 2 / (9 * c₁ ^ 3 * eta)))))
  have hR₀one : (1 : ℝ) ≤ R₀ := le_max_left _ _
  have hR₀pi : 6 * Real.pi / c₁ ≤ R₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hR₀eta : 128 * Real.pi ^ 2 / (9 * c₁ ^ 3 * eta) ≤ R₀ :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hR₀M : 6 * Real.pi * max M 1 / c₁ ≤ R₀ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨Hb, hHb, hband⟩ := bandScale_phase j g.ratioNode hjk W M pw εm R₀
  obtain ⟨Hr, hHr, hreg⟩ := fastPreChart_ratio_regular h g Φ κ word ν hν j hlj hjk W hW M pw εm
  let Bν := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν
  obtain ⟨K₁, hK₁⟩ := fastFactor_bound_restrict g Φ κ ν hν
  have hWbox : ∀ t (ht : flagFirstIndex (Bν.exponent t) < m),
      2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (Bν.exponent t), ht⟩ then 0
        else Bν.exponent t l / Bν.exponent t ⟨flagFirstIndex (Bν.exponent t), ht⟩| ≤
        W.minimumSideWeight := by
    intro t ht
    have := fastExtraWeight_bound g ν hν t ht
    linarith
  obtain ⟨Harg, hHarg, hargSmall⟩ := presentation_argument_small_box Bν
    ((fastExtension D).restrict κ.radius κ.radius_pos).domain W K₁ hK₁ hWbox M pw εm κ.slot_pos
  let B1 := fastBasePres g (fastChartData A) (fastOmega_pos S) (1 : ℝ) (by norm_num)
  let Bsum : ℝ := 1 + ∑ t : Fin B1.count,
    (‖fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1‖ +
      ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖)
  have hBsum : 0 < Bsum := by
    dsimp [Bsum]
    positivity
  have hside (t : Fin B1.count) (ht : flagFirstIndex (B1.exponent t) < m) :
      2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (B1.exponent t), ht⟩ then 0
        else B1.exponent t l / B1.exponent t ⟨flagFirstIndex (B1.exponent t), ht⟩| ≤
          W.minimumSideWeight := by
    have hh := RatioCorrections.slot_weight_bound g ((fastSlotEquiv g).symm t)
      ⟨flagFirstIndex (B1.exponent t), ht⟩
    have hh' : 4 * ∑ l, |if l = ⟨flagFirstIndex (B1.exponent t), ht⟩ then 0
        else B1.exponent t l / B1.exponent t ⟨flagFirstIndex (B1.exponent t), ht⟩| ≤
        fastExtraWeight g := by simpa [B1, fastBasePres] using hh
    linarith
  let δmot : ℝ := eta * c₀ * c₁ * 49 / (1152 * Real.pi)
  have hδmot : 0 < δmot := by positivity
  obtain ⟨Hcorr, hHcorr, hcorrMot⟩ := correction_sum_motion g κ.radius κ.radius_pos
    κ.ball_inside W hside M pw εm δmot hδmot
  obtain ⟨Hpres, hHpres, hpres⟩ := RatioCorrections.presentation_small B1 κ.radius κ.radius_pos
    κ.ball_inside
    (fun t x hx => RatioCorrections.slot_factor_real g (fastChartData A) (fastOmega S) (1 : ℝ)
      ((fastSlotEquiv g).symm t).1 x hx)
    g.ratioNode W hside M pw εm (εc / Bsum) (div_pos hεc hBsum)
  let εs : ℝ := min (1 / 4) (eta * c₁ * c₁R / (8 * Real.pi * Real.exp 1))
  have hεspos : 0 < εs := by
    have hfrac : 0 < eta * c₁ * c₁R / (8 * Real.pi * Real.exp 1) := by positivity
    exact lt_min (by norm_num) hfrac
  have hεsη : εs ≤ eta * c₁ * c₁R / (8 * Real.pi * Real.exp 1) := min_le_right _ _
  have hvan : ∀ᶠ u : ℝ in atTop, εm.value u < εs :=
    εm.tends_zero.eventually (isOpen_Iio.mem_nhds hεspos)
  obtain ⟨uE, huE⟩ := Filter.eventually_atTop.1 hvan
  let last : Fin m := ⟨m - 1, by have := j.isLt; omega⟩
  let He : RateThreshold m := ⟨[(RateExpression.logarithm last, Real.exp uE)]⟩
  have hHe : ∀ e ∈ He.comparisons, ChartComparison e := by
    intro e he
    have heq : e = (RateExpression.logarithm last, Real.exp uE) := by simpa [He] using he
    exact Or.inl ⟨last, congrArg Prod.fst heq⟩
  let Rmot : ℝ := 432 * Real.pi * max M 1 / (7 * c₁ * c₀R * eta)
  let Hmot : RateThreshold m :=
    ⟨[(RateExpression.logarithm g.ratioNode, max 1 (M * Rmot))]⟩
  have hHmot : ∀ e ∈ Hmot.comparisons, ChartComparison e := by
    intro e he
    have heq : e = (RateExpression.logarithm g.ratioNode, max 1 (M * Rmot)) := by
      simpa [Hmot] using he
    exact Or.inl ⟨g.ratioNode, congrArg Prod.fst heq⟩
  let H := thresholdJoin Hu (thresholdJoin HuR (thresholdJoin Hc (thresholdJoin Hb
    (thresholdJoin Hr (thresholdJoin Harg (thresholdJoin Hpres
      (thresholdJoin He (thresholdJoin Hmot Hcorr))))))))
  refine ⟨H, ?_, ?_⟩
  · exact thresholdJoin_comparisons hHu (thresholdJoin_comparisons hHuR
      (thresholdJoin_comparisons hHc (thresholdJoin_comparisons hHb
        (thresholdJoin_comparisons hHr (thresholdJoin_comparisons hHarg
          (thresholdJoin_comparisons hHpres
            (thresholdJoin_comparisons hHe (thresholdJoin_comparisons hHmot hHcorr))))))))
  intro T hT sign z hz hstart hwidth hready hrooms i him
  have hboxDomain : κ.box ⊆ ((fastExtension D).restrict κ.radius κ.radius_pos).domain := by
    intro w hw
    have hrestricted := ((fastChartData A).mem_restrict_ordinaryDomain κ.radius κ.radius_pos).mp
      (κ.box_sub hw).1
    change w ∈ (fastExtension D).domain ∩ Metric.ball (complexify b) κ.radius
    exact ⟨hrestricted.1.1.1.1, hrestricted.2⟩
  have hTd : ChartControlledTest ((fastExtension D).restrict κ.radius κ.radius_pos)
      ((fastExtension D).restrict κ.radius κ.radius_pos).domain M pw εm T := hT.mono hboxDomain
  have hready9 : Hu.Ready T.path z.re ∧ HuR.Ready T.path z.re ∧ Hc.Ready T.path z.re ∧
      Hb.Ready T.path z.re ∧ Hr.Ready T.path z.re ∧ Harg.Ready T.path z.re ∧
        Hpres.Ready T.path z.re ∧ He.Ready T.path z.re ∧ Hmot.Ready T.path z.re ∧
          Hcorr.Ready T.path z.re := by
    simpa [H, ready_thresholdJoin] using hready
  rcases hready9 with ⟨hRu, hRuR, hRc, hRb, hRr, hRa, hRp, hRe, hRmot, hRcorr⟩
  by_cases him0 : z.im = 0
  · have hz0 : z = (z.re : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using him0
    rw [hz0]
    simpa [sub_self, abs_zero] using hη.le
  · let kb : Fin m := g.ratioNode
    let μ : ℝ := (fastPoleLattices S ν).multiple i
    have hμpos : 0 < μ := (fastPoleLattices S ν).multiple_positive i
    have hμge : (1 : ℝ) ≤ μ := by
      change (1 : ℝ) ≤ (i.val : ℝ) + 1
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    let x := T.input z
    let xr := T.input (z.re : ℂ)
    let Q := fastPoleRatio g (fastExtension D)
    have hrootStart : (T.geometry.room sign root0).start < z.re := by
      rw [T.geometry.common_start sign root0, ← T.geometry.common_start sign j]
      exact hz.1
    have hroot : (z.re : ℂ) ∈ (T.geometry.room sign root0).domain :=
      T.geometry.root_ray root0 rfl sign z.re hrootStart
    have hlast : T.path.smallestNode = last := by
      apply Fin.ext
      have hsmallestLast := T.path.smallest_last
      simp only [last]
      omega
    have hpathStart : T.path.start < z.re :=
      lt_of_le_of_lt T.geometry.path_start (by
        rw [← T.geometry.common_start sign j]
        exact hz.1)
    have hlastLog : T.path.referenceLog last z.re = Real.exp z.re := by
      rw [← hlast]
      exact T.path.smallest_log z.re hpathStart
    obtain ⟨hconst, hbuf, hpoly, herr⟩ := hTd.testControls
    have hreadyLast : Real.exp uE ≤ T.path.referenceLog last z.re :=
      hRe (RateExpression.logarithm last, Real.exp uE) (by simp [He])
    have herror : T.geometry.error.value z.re ≤ εs := by
      have hu : uE ≤ z.re := by
        rw [hlastLog] at hreadyLast
        exact Real.exp_le_exp.mp hreadyLast
      exact (herr z.re (by rw [← T.geometry.common_start sign root0]; exact hrootStart.le)).trans
        (le_of_lt (huE z.re hu))
    have herrorQuarter : T.geometry.error.value z.re ≤ (1 / 4 : ℝ) :=
      herror.trans (min_le_left _ _)
    have hReg := hreg T hTd sign z hz hRr (Or.inl hrooms)
    have hshape := fastPoleRatio_value_pointAt g ν hν j.val
      (Fin.le_iff_val_le_val.mp hjk) x hReg
    let Z : ℂ := (T.geometry.determination sign j).scale kb z
    have hscale := flagScales_input_eq_scale
      ((fastExtension D).restrict κ.radius κ.radius_pos) T hz
      (fun l => hrooms.1 sign j z hz l) kb
    have hZflag : flagScales (fastExtension D) x kb = Z := by
      have hsame : flagScales ((fastExtension D).restrict κ.radius κ.radius_pos) x kb =
          flagScales (fastExtension D) x kb := rfl
      rw [← hsame]
      simpa [x, Z] using hscale
    have hslotR (t : Fin Bν.count) : ‖(Bν.pointAt j.val xr).1 t‖ ≤ 2 * κ.slot := by
      by_cases he : Bν.Early j.val t
      · have h0 : (Bν.pointAt j.val xr).1 t = 0 := by simp [FlagPresentation.pointAt, he]
        rw [h0, norm_zero]
        linarith [κ.slot_pos]
      · have hnot0 : ¬ Bν.Early root0.val t := fun hE => Nat.not_lt_zero _ hE
        have hpt : (Bν.pointAt j.val xr).1 t = Bν.argument t xr := by
          simp [FlagPresentation.pointAt, he]
        rw [hpt]
        have hδ := hargSmall T hrooms hTd.1 hconst hbuf hpoly herr sign root0 (z.re : ℂ)
          hroot hRa t hnot0
        linarith [κ.slot_pos]
    have hRegR := (fastRatio_norm_bounds g Φ κ ν hν j.val xr
      (Fin.le_iff_val_le_val.mp hjk) hslotR).1
    have hshapeR := fastPoleRatio_value_pointAt g ν hν j.val
      (Fin.le_iff_val_le_val.mp hjk) xr hRegR
    let Zr : ℂ := (T.geometry.determination sign root0).scale kb (z.re : ℂ)
    have hscaleR := flagScales_input_eq_scale
      ((fastExtension D).restrict κ.radius κ.radius_pos) T hroot
      (fun l => hrooms.1 sign root0 (z.re : ℂ) hroot l) kb
    have hZrflag : flagScales (fastExtension D) xr kb = Zr := by
      have hsame : flagScales ((fastExtension D).restrict κ.radius κ.radius_pos) xr kb =
          flagScales (fastExtension D) xr kb := rfl
      rw [← hsame]
      simpa [xr, Zr] using hscaleR
    let unitZ := g.ratioUnit (fastExtension D) (complexOrdinaryPart x)
    let NZ := 1 + ∑ t, Q.numerator t (complexOrdinaryPart x) * (Bν.pointAt j.val x).1 t
    let DZ := 1 + ∑ t, Q.denominator t (complexOrdinaryPart x) * (Bν.pointAt j.val x).1 t
    let U := unitZ * NZ / DZ
    let unitR := g.ratioUnit (fastExtension D) (complexOrdinaryPart xr)
    let NR := 1 + ∑ t, Q.numerator t (complexOrdinaryPart xr) * (Bν.pointAt j.val xr).1 t
    let DR := 1 + ∑ t, Q.denominator t (complexOrdinaryPart xr) * (Bν.pointAt j.val xr).1 t
    let Ur := unitR * NR / DR
    have hVz : Q.value (Bν.pointAt j.val x) = Z * U := by
      rw [hshape, hZflag]
    have hVr : Q.value (Bν.pointAt j.val xr) = Zr * Ur := by
      rw [hshapeR, hZrflag]
    have hsumCharge (c : Fin 2) (y : ComplexSpace (n + k)) :
        (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * (Bν.pointAt j.val y).1 t) =
          ∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * (B1.pointAt j.val y).1 t := by
      refine Finset.sum_congr rfl ?_
      intro t _
      simpa [B1] using RatioCorrections.correction_coord_eq g (fastChartData A) (fastOmega_pos S)
        ν hν c j.val y t
    have hnumId (y : ComplexSpace (n + k)) :
        (∑ t, Q.numerator t (complexOrdinaryPart y) * (Bν.pointAt j.val y).1 t) =
          ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * (B1.pointAt j.val y).1 t := by
      have hcoe : (∑ t, Q.numerator t (complexOrdinaryPart y) * (Bν.pointAt j.val y).1 t) =
          ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * (Bν.pointAt j.val y).1 t := by
        refine Finset.sum_congr rfl ?_
        intro t _
        have hc : Q.numerator t (complexOrdinaryPart y) =
            fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 := by simp [Q, fastPoleRatio]
        rw [hc]
      rw [hcoe]
      exact hsumCharge 1 y
    have hdenId (y : ComplexSpace (n + k)) :
        (∑ t, Q.denominator t (complexOrdinaryPart y) * (Bν.pointAt j.val y).1 t) =
          ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * (B1.pointAt j.val y).1 t := by
      have hcoe : (∑ t, Q.denominator t (complexOrdinaryPart y) * (Bν.pointAt j.val y).1 t) =
          ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * (Bν.pointAt j.val y).1 t := by
        refine Finset.sum_congr rfl ?_
        intro t _
        have hc : Q.denominator t (complexOrdinaryPart y) =
            fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 := by
          simp [Q, fastPoleRatio, otherMixedClock]
        rw [hc]
      rw [hcoe]
      exact hsumCharge 0 y
    have hNZ : ‖NZ - 1‖ ≤ εc ∧ |(NZ - 1).im| ≤ εc * |z.im| * T.path.rate kb z.re := by
      have hΘ := hcorr T hTd sign j z hjk hz hRc hrooms (1 : Fin 2)
      have hform : NZ - 1 =
          ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * (B1.pointAt j.val x).1 t := by
        simp only [NZ, add_sub_cancel_left, hnumId x]
      simpa [hform, B1, kb, x] using hΘ
    have hDZ : ‖DZ - 1‖ ≤ εc ∧ |(DZ - 1).im| ≤ εc * |z.im| * T.path.rate kb z.re := by
      have hΘ := hcorr T hTd sign j z hjk hz hRc hrooms (0 : Fin 2)
      have hform : DZ - 1 =
          ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * (B1.pointAt j.val x).1 t := by
        simp only [DZ, add_sub_cancel_left, hdenId x]
      simpa [hform, B1, kb, x] using hΘ
    have hcoeffLe (c : Fin 2) :
        (∑ t : Fin B1.count, ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖) ≤ Bsum := by
      have hterm (t : Fin B1.count) : ‖fastThetaCoeff g c ((fastSlotEquiv g).symm t).1‖ ≤
          ‖fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1‖ +
            ‖fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1‖ := by
        fin_cases c
        · exact le_add_of_nonneg_right (norm_nonneg _)
        · exact le_add_of_nonneg_left (norm_nonneg _)
      have hs := Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => hterm t)
      dsimp [Bsum] at hs ⊢
      linarith
    have hcoeffIm (c : Fin 2) (t : Fin B1.count) :
        (fastThetaCoeff g c ((fastSlotEquiv g).symm t).1).im = 0 := by
      cases hs : ((fastSlotEquiv g).symm t).1 <;>
        simp [fastThetaCoeff, apply_ite]
    have hcoordR (t : Fin B1.count) :
        ‖(B1.pointAt j.val xr).1 t‖ ≤ εc / Bsum ∧ ((B1.pointAt j.val xr).1 t).im = 0 := by
      by_cases he : B1.Early j.val t
      · have h0 : (B1.pointAt j.val xr).1 t = 0 := by simp [FlagPresentation.pointAt, he]
        rw [h0]
        refine ⟨?_, ?_⟩
        · rw [norm_zero]; positivity
        · simp
      · have hnot0 : ¬ B1.Early root0.val t := fun hE => Nat.not_lt_zero _ hE
        have harg := hpres T hTd hrooms sign root0 (z.re : ℂ) hroot0le hroot hRp t hnot0
        have hpt : (B1.pointAt j.val xr).1 t = B1.argument t xr := by
          simp [FlagPresentation.pointAt, he]
        rw [hpt]
        refine ⟨harg.1, ?_⟩
        have hzero : |(B1.argument t xr).im| ≤ 0 := by simpa using harg.2
        exact abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _))
    have hsumR (c : Fin 2) :
        ‖∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 * (B1.pointAt j.val xr).1 t‖ ≤ εc ∧
          (∑ t, fastThetaCoeff g c ((fastSlotEquiv g).symm t).1 *
            (B1.pointAt j.val xr).1 t).im = 0 :=
      sum_slot_bounds (fun t => fastThetaCoeff g c ((fastSlotEquiv g).symm t).1)
        (fun t => (B1.pointAt j.val xr).1 t) hBsum hεc.le (hcoeffIm c) hcoordR (hcoeffLe c)
    have hNR : ‖NR - 1‖ ≤ εc ∧ (NR - 1).im = 0 := by
      have hform : NR - 1 =
          ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 * (B1.pointAt j.val xr).1 t := by
        simp only [NR, add_sub_cancel_left, hnumId xr]
      simpa [hform] using hsumR 1
    have hDR : ‖DR - 1‖ ≤ εc ∧ (DR - 1).im = 0 := by
      have hform : DR - 1 =
          ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * (B1.pointAt j.val xr).1 t := by
        simp only [DR, add_sub_cancel_left, hdenId xr]
      simpa [hform] using hsumR 0
    have hunitZ := hunit T hTd sign z hz hRu
    have hunitReal := hunitR T hTd sign (z.re : ℂ) hroot hRuR
    have hεc18 : εc ≤ (1 / 8 : ℝ) := by norm_num
    have hUbounds := ratio_factor_norm_bounds hc₀ hunitZ.1 hunitZ.2.1
      (hNZ.1.trans hεc18) (hDZ.1.trans hεc18)
    have hUlo : c₁ ≤ ‖U‖ := by simpa [c₁, U, unitZ, NZ, DZ] using hUbounds.1
    have hUhi : ‖U‖ ≤ c₁⁻¹ := by simpa [c₁, U, unitZ, NZ, DZ] using hUbounds.2
    have hURbounds := ratio_factor_norm_bounds hc₀R hunitReal.1 hunitReal.2.1
      (hNR.1.trans hεc18) (hDR.1.trans hεc18)
    have hURhi : ‖Ur‖ ≤ c₁R⁻¹ := by simpa [c₁R, Ur, unitR, NR, DR] using hURbounds.2
    have hphase := hband T hTd.testControls sign z hz hRb
    let rate : ℝ := T.path.rate kb z.re
    let φ : ℝ := |z.im| * rate
    have hrate : 1 ≤ rate := by simpa [rate, kb] using hphase.2.1
    have hrate0 : 0 ≤ rate := le_trans (by norm_num : (0 : ℝ) ≤ 1) hrate
    have hφ0 : 0 ≤ φ := mul_nonneg (abs_nonneg _) hrate0
    have hφpos : 0 < φ := by
      have himpos : 0 < |z.im| := abs_pos.mpr him0
      exact mul_pos himpos (lt_of_lt_of_le (by norm_num) hrate)
    have hargHalf : φ / 2 ≤ |Complex.arg Z| := by simpa [φ, rate, kb] using hphase.2.2
    have hφ2π : φ ≤ 2 * Real.pi := by
      linarith [hargHalf, Complex.abs_arg_le_pi Z]
    have hunitNe : unitZ ≠ 0 := by
      intro hzero
      have : ‖unitZ‖ = 0 := by simp [hzero]
      linarith [hunitZ.1, hc₀]
    have hNone : NZ ≠ 0 := by
      intro hzero
      have hlo := (one_add_norm_bounds (hNZ.1.trans hεc18)).1
      simp [hzero] at hlo
      linarith
    have hDone : DZ ≠ 0 := by
      intro hzero
      have hlo := (one_add_norm_bounds (hDZ.1.trans hεc18)).1
      simp [hzero] at hlo
      linarith
    have hUarg : |Complex.arg U| ≤ φ / 24 := by
      have hu : |Complex.arg unitZ| ≤ φ / 48 := by
        have hraw : |Complex.arg unitZ| ≤ εu * |z.im| * rate := by
          simpa [unitZ, rate, kb] using hunitZ.2.2
        have heq : εu * |z.im| * rate = φ / 48 := by
          simp only [εu, φ]
          field_simp
        rw [← heq]
        exact hraw
      have hn : |(NZ - 1).im| ≤ (7 / 768 : ℝ) * φ := by
        have hraw := hNZ.2
        simp only [φ, εc, rate, kb] at hraw ⊢
        rw [mul_assoc] at hraw
        exact hraw
      have hd : |(DZ - 1).im| ≤ (7 / 768 : ℝ) * φ := by
        have hraw := hDZ.2
        simp only [φ, εc, rate, kb] at hraw ⊢
        rw [mul_assoc] at hraw
        exact hraw
      simpa [U, unitZ, NZ, DZ] using arg_ratio_factor hunitNe hNone hDone
        (hNZ.1.trans hεc18) (hDZ.1.trans hεc18) hφ2π hu hn hd
    have hU16 : |Complex.arg U| ≤ φ / 16 :=
      hUarg.trans (div_le_div_of_nonneg_left hφ0 (by norm_num : (0 : ℝ) < 16) (by norm_num))
    have hZre : 0 < Z.re :=
      lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hR₀one) hphase.1
    have hlower := im_mul_lower_norm (c := c₁) (φ := φ) hZre hUlo hc₁.le hφ0 hargHalf hU16
    have hμre (w : ℂ) : ((μ : ℂ) * w).re = μ * w.re := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    have hμim (w : ℂ) : ((μ : ℂ) * w).im = μ * w.im := by
      simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    have hμφ : μ * ‖Z‖ * φ < 2 * Real.pi / c₁ := by
      have himμ : |μ * (Z * U).im| < 1 := by
        rw [← hμim, ← hVz]
        simp only [μ, x, Q, Bν]
        exact him
      have hstep : μ * (c₁ * ‖Z‖ * (φ / (2 * Real.pi))) < 1 := by
        have hmul := mul_le_mul_of_nonneg_left hlower hμpos.le
        calc μ * (c₁ * ‖Z‖ * (φ / (2 * Real.pi))) ≤ μ * |(Z * U).im| := by
              simpa [mul_assoc] using hmul
          _ = |μ * (Z * U).im| := by rw [abs_mul, abs_of_pos hμpos]
          _ < 1 := himμ
      have hassoc : μ * (c₁ * ‖Z‖ * (φ / (2 * Real.pi))) =
          (μ * c₁ * ‖Z‖ * φ) / (2 * Real.pi) := by ring
      rw [hassoc, div_lt_one (by positivity : 0 < 2 * Real.pi)] at hstep
      have hrearr : μ * ‖Z‖ * φ * c₁ = μ * c₁ * ‖Z‖ * φ := by ring
      rw [lt_div_iff₀ hc₁, hrearr]
      exact hstep
    have hZnorm : R₀ ≤ ‖Z‖ :=
      le_trans hphase.1 ((le_abs_self Z.re).trans (Complex.abs_re_le_norm Z))
    have hφltZ : φ < 2 * Real.pi / (c₁ * ‖Z‖) := by
      have hge : ‖Z‖ * φ ≤ μ * ‖Z‖ * φ := by
        simpa [one_mul, mul_assoc] using
          mul_le_mul_of_nonneg_right hμge (mul_nonneg (norm_nonneg Z) hφ0)
      have hlt : ‖Z‖ * φ < 2 * Real.pi / c₁ := lt_of_le_of_lt hge hμφ
      have hposZ : 0 < c₁ * ‖Z‖ :=
        mul_pos hc₁ (lt_of_lt_of_le (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hR₀one) hZnorm)
      rw [lt_div_iff₀ hc₁] at hlt
      rw [lt_div_iff₀ hposZ]
      have hrearr : φ * (c₁ * ‖Z‖) = ‖Z‖ * φ * c₁ := by ring
      rw [hrearr]
      exact hlt
    have hφR : φ < 2 * Real.pi / (c₁ * R₀) := by
      have hden : 0 < c₁ * R₀ := mul_pos hc₁ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hR₀one)
      have hle : c₁ * R₀ ≤ c₁ * ‖Z‖ := mul_le_mul_of_nonneg_left hZnorm hc₁.le
      have hcmp : 2 * Real.pi / (c₁ * ‖Z‖) ≤ 2 * Real.pi / (c₁ * R₀) :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le) hden hle
      exact lt_of_lt_of_le hφltZ hcmp
    have hφthird : φ < 1 / 3 := by
      have hden : 0 < c₁ * R₀ := mul_pos hc₁ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hR₀one)
      have hsix : 6 * Real.pi ≤ c₁ * R₀ := by
        have h := hR₀pi
        rw [div_le_iff₀ hc₁, mul_comm R₀ c₁] at h
        exact h
      have hcmp : 2 * Real.pi / (c₁ * R₀) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 3), one_mul]
        have hthree : (2 : ℝ) * Real.pi * 3 = 6 * Real.pi := by ring
        rw [hthree]
        exact hsix
      exact lt_of_lt_of_le hφR hcmp
    let ℓ : ℂ := (T.geometry.determination sign j).logarithm kb z
    let ℓr : ℂ := (T.geometry.determination sign root0).logarithm kb (z.re : ℂ)
    have hΔ : |ℓ.re - ℓr.re| ≤ T.geometry.error.value z.re * φ := by
      have hraw := vertical_re_gap T hrooms (l := kb) hjk hz
      have hmul : |z.im| * T.geometry.error.value z.re * T.path.rate kb z.re =
          T.geometry.error.value z.re * φ := by
        simp only [φ, rate]
        rw [mul_comm (|z.im|) (T.geometry.error.value z.re), mul_assoc]
      rw [hmul] at hraw
      simp only [ℓ, ℓr, kb]
      exact hraw
    have hclose : |ℓ.im - z.im * rate| ≤ T.geometry.error.value z.re * |z.im * rate| := by
      have hang := T.geometry.angular_imaginary sign j kb z hjk hz
      simp only [ℓ, kb, rate] at hang ⊢
      rw [abs_mul, abs_of_nonneg hrate0]
      rw [mul_assoc] at hang
      exact hang
    have hι : |ℓ.im| ≤ (5 / 4) * φ := by
      have hs : |z.im * rate| = φ := by
        simp only [φ]
        rw [abs_mul, abs_of_nonneg hrate0]
      have happ := abs_im_log_le herrorQuarter hclose
      simpa [hs] using happ
    have hιpi : (5 / 4) * φ < Real.pi / 2 := by
      have hmul : (5 / 4) * φ < (5 / 4) * (1 / 3) :=
        mul_lt_mul_of_pos_left hφthird (by norm_num)
      have heq : (5 / 4 : ℝ) * (1 / 3) = 5 / 12 := by norm_num
      rw [heq] at hmul
      have h512 : (5 / 12 : ℝ) < 1 := by norm_num
      have hpi : (1 : ℝ) ≤ Real.pi / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul]
        exact Real.two_le_pi
      exact lt_of_lt_of_le (lt_trans hmul h512) hpi
    have hIoo : ℓ.im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      have habs : |ℓ.im| < Real.pi / 2 := lt_of_le_of_lt hι hιpi
      exact abs_lt.mp habs
    have hargZ : |Complex.arg Z| ≤ (5 / 4) * φ := by
      have harg : Complex.arg Z = ℓ.im := by
        simpa [Z, ℓ, BandDetermination.scale] using arg_exp_eq_im hIoo
      simpa [harg] using hι
    have hψ : |Complex.arg Z + Complex.arg U| ≤ (4 / 3) * φ := by
      refine (abs_add_le _ _).trans ((add_le_add hargZ hUarg).trans ?_)
      have hsplit : (5 / 4) * φ + φ / 24 = ((5 / 4) + 1 / 24) * φ := by
        rw [add_mul]
        congr 1
        rw [div_eq_mul_inv, one_div, mul_comm]
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right (by norm_num : (5 / 4 : ℝ) + 1 / 24 ≤ 4 / 3) hφ0
    have hcos : |Real.cos (Complex.arg Z + Complex.arg U) - 1| ≤ (8 / 9) * φ ^ 2 := by
      have hsq : (Complex.arg Z + Complex.arg U) ^ 2 ≤ ((4 / 3) * φ) ^ 2 := by
        rw [sq_le_sq]
        simpa [abs_of_nonneg (by positivity : 0 ≤ (4 / 3) * φ)] using hψ
      have hhalf : ((4 / 3) * φ) ^ 2 / 2 = (8 / 9) * φ ^ 2 := by ring
      calc |Real.cos (Complex.arg Z + Complex.arg U) - 1|
          ≤ (Complex.arg Z + Complex.arg U) ^ 2 / 2 :=
            abs_cos_sub_one_le (Complex.arg Z + Complex.arg U)
        _ ≤ ((4 / 3) * φ) ^ 2 / 2 :=
            div_le_div_of_nonneg_right hsq (by norm_num)
        _ = (8 / 9) * φ ^ 2 := hhalf
    have hquad : μ * ‖Z‖ * ‖U‖ * |Real.cos (Complex.arg Z + Complex.arg U) - 1| ≤ eta / 4 := by
      have hprod : (μ * ‖Z‖ * φ) * φ < (2 * Real.pi / c₁) * (2 * Real.pi / (c₁ * R₀)) :=
        mul_lt_mul hμφ (le_of_lt hφR) hφpos (by positivity)
      have hscaled : (8 / (9 * c₁)) * ((μ * ‖Z‖ * φ) * φ) <
          (8 / (9 * c₁)) * ((2 * Real.pi / c₁) * (2 * Real.pi / (c₁ * R₀))) :=
        mul_lt_mul_of_pos_left hprod (by positivity)
      have hleft : μ * ‖Z‖ * ‖U‖ * |Real.cos (Complex.arg Z + Complex.arg U) - 1| ≤
          (8 / (9 * c₁)) * ((μ * ‖Z‖ * φ) * φ) := by
        have hUinv : ‖U‖ ≤ c₁⁻¹ := hUhi
        calc μ * ‖Z‖ * ‖U‖ * |Real.cos (Complex.arg Z + Complex.arg U) - 1|
            ≤ μ * ‖Z‖ * c₁⁻¹ * ((8 / 9) * φ ^ 2) := by
              gcongr
            _ = (8 / (9 * c₁)) * ((μ * ‖Z‖ * φ) * φ) := by ring
      have hright : (8 / (9 * c₁)) * ((2 * Real.pi / c₁) * (2 * Real.pi / (c₁ * R₀))) =
          32 * Real.pi ^ 2 / (9 * c₁ ^ 3 * R₀) := by ring
      have hbudget := quad_budget hc₁ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hR₀one) hη hR₀eta
      have hlt := lt_of_le_of_lt hleft hscaled
      rw [hright] at hlt
      exact (le_of_lt hlt).trans hbudget
    have hℓrim : ℓr.im = 0 := by
      have hang := T.geometry.angular_imaginary sign root0 kb (z.re : ℂ) hroot0le hroot
      have hzero : |ℓr.im| ≤ 0 := by simpa [ℓr, kb] using hang
      exact abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _))
    have hZrOf : Zr = (Real.exp ℓr.re : ℂ) := by
      have hℓeq : ℓr = (ℓr.re : ℂ) := by
        apply Complex.ext
        · rfl
        · rw [hℓrim, Complex.ofReal_im]
      have hscale : Zr = Complex.exp ℓr := rfl
      rw [hscale, hℓeq]
      exact (Complex.ofReal_exp ℓr.re).symm
    have hZrIm : Zr.im = 0 := by rw [hZrOf, Complex.ofReal_im]
    have hZrRe : Zr.re = ‖Zr‖ := by
      have hre : 0 ≤ Zr.re := by
        rw [hZrOf, Complex.ofReal_re]
        exact Real.exp_nonneg _
      exact (ofReal_norm_of_im_zero hZrIm hre).2
    have hnormZ : ‖Z‖ = Real.exp ℓ.re := by
      dsimp only [Z, ℓ]
      rw [BandDetermination.scale, Complex.norm_exp]
    have hnormZr : ‖Zr‖ = Real.exp ℓr.re := by
      rw [hZrOf, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    have hmod : |‖Z‖ - ‖Zr‖| ≤ ‖Z‖ * |ℓ.re - ℓr.re| * Real.exp |ℓ.re - ℓr.re| := by
      rw [hnormZ, hnormZr]
      exact abs_exp_sub_exp_le _ _
    have hΔε : |ℓ.re - ℓr.re| ≤ εs * φ :=
      hΔ.trans (mul_le_mul_of_nonneg_right herror hφ0)
    have hΔ1 : |ℓ.re - ℓr.re| ≤ 1 := by
      have hsmall : |ℓ.re - ℓr.re| < 1 / 12 := by
        have hqu : |ℓ.re - ℓr.re| ≤ (1 / 4) * φ :=
          hΔ.trans (mul_le_mul_of_nonneg_right herrorQuarter hφ0)
        have hlt : (1 / 4) * φ < 1 / 12 := by
          have hmul : (1 / 4) * φ < (1 / 4) * (1 / 3) :=
            mul_lt_mul_of_pos_left hφthird (by norm_num)
          have heq : (1 / 4 : ℝ) * (1 / 3) = 1 / 12 := by norm_num
          rw [heq] at hmul
          exact hmul
        exact lt_of_le_of_lt hqu hlt
      exact hsmall.le.trans one_twelfth_le_one
    have hscaleLt : μ * ‖Ur‖ * |‖Z‖ - ‖Zr‖| < eta / 4 := by
      have hgrow : |‖Z‖ - ‖Zr‖| ≤ ‖Z‖ * (εs * φ) * Real.exp 1 :=
        abs_le_mul_expand hmod hΔε (Real.exp_le_exp.mpr hΔ1) (norm_nonneg Z)
          (le_of_lt (Real.exp_pos |ℓ.re - ℓr.re|)) (mul_nonneg hεspos.le hφ0)
      have hUr : ‖Ur‖ ≤ c₁R⁻¹ := hURhi
      have hmulU : ‖Ur‖ * |‖Z‖ - ‖Zr‖| ≤ c₁R⁻¹ * (‖Z‖ * (εs * φ) * Real.exp 1) :=
        mul_le_mul hUr hgrow (abs_nonneg _) (inv_nonneg.mpr hc₁R.le)
      have hstep : μ * ‖Ur‖ * |‖Z‖ - ‖Zr‖| ≤
          μ * (c₁R⁻¹ * (‖Z‖ * (εs * φ) * Real.exp 1)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hmulU hμpos.le
      have hbound : μ * ‖Ur‖ * |‖Z‖ - ‖Zr‖| ≤
          c₁R⁻¹ * Real.exp 1 * εs * (μ * ‖Z‖ * φ) := by
        have hring : μ * (c₁R⁻¹ * (‖Z‖ * (εs * φ) * Real.exp 1)) =
            c₁R⁻¹ * Real.exp 1 * εs * (μ * ‖Z‖ * φ) := by ring
        exact hstep.trans_eq hring
      have hstrict : c₁R⁻¹ * Real.exp 1 * εs * (μ * ‖Z‖ * φ) <
          c₁R⁻¹ * Real.exp 1 * εs * (2 * Real.pi / c₁) := by
        have hpos : 0 < c₁R⁻¹ * Real.exp 1 * εs :=
          mul_pos (mul_pos (inv_pos.mpr hc₁R) (Real.exp_pos _)) hεspos
        exact mul_lt_mul_of_pos_left hμφ hpos
      have hident : c₁R⁻¹ * Real.exp 1 * εs * (2 * Real.pi / c₁) =
          2 * Real.pi * Real.exp 1 * εs / (c₁ * c₁R) := by ring
      have hbudget := scale_budget hc₁ hc₁R hη hεsη
      have hlt := lt_of_le_of_lt hbound hstrict
      rw [hident] at hlt
      exact lt_of_lt_of_le hlt hbudget
    have hunitArg : Complex.arg unitR = 0 := by
      have hraw := hunitReal.2.2
      change |Complex.arg unitR| ≤
        εu * |(z.re : ℂ).im| * T.path.rate kb (z.re : ℂ).re at hraw
      rw [Complex.ofReal_im, abs_zero, mul_zero, zero_mul] at hraw
      exact abs_eq_zero.mp (le_antisymm hraw (abs_nonneg _))
    have hunitIm : unitR.im = 0 := im_eq_zero_of_arg_eq_zero hunitArg
    have hunitRe : unitR.re = ‖unitR‖ := re_eq_norm_of_arg_eq_zero hunitArg
    have hshiftRe {w : ℂ} (hw : ‖w - 1‖ ≤ (1 / 8 : ℝ)) : (7 / 8 : ℝ) ≤ w.re := by
      have hre : |(w - 1).re| ≤ ‖w - 1‖ := Complex.abs_re_le_norm (w - 1)
      have hsub : (w - 1).re = w.re - 1 := by simp
      have habs : |w.re - 1| ≤ (1 / 8 : ℝ) := by
        rw [← hsub]
        exact hre.trans hw
      have hlo : -(1 / 8 : ℝ) ≤ w.re - 1 := (abs_le.mp habs).1
      have hsum : 1 + (w.re - 1) = w.re := by ring
      have hnum : 1 + -(1 / 8 : ℝ) = 7 / 8 := by ring
      rw [← hnum, ← hsum]
      exact add_le_add_right hlo 1
    have hNre : (7 / 8 : ℝ) ≤ NR.re := hshiftRe (hNR.1.trans hεc18)
    have hDre : (7 / 8 : ℝ) ≤ DR.re := hshiftRe (hDR.1.trans hεc18)
    have hNim : NR.im = 0 := by simpa using hNR.2
    have hDim : DR.im = 0 := by simpa using hDR.2
    have hNof : NR = (NR.re : ℂ) := by apply Complex.ext <;> simp [hNim]
    have hDof : DR = (DR.re : ℂ) := by apply Complex.ext <;> simp [hDim]
    have hdiv : NR / DR = ((NR.re / DR.re : ℝ) : ℂ) := by
      rw [hNof, hDof, ← Complex.ofReal_div]
      rfl
    have hunitOf : unitR = (‖unitR‖ : ℂ) := by
      rw [← hunitRe]
      exact (ofReal_norm_of_im_zero hunitIm (by rw [hunitRe]; exact norm_nonneg _)).1
    have hUrOf : Ur = (‖Ur‖ : ℂ) := by
      have hratio : 0 ≤ NR.re / DR.re :=
        div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 7 / 8) hNre)
          (le_trans (by norm_num : (0 : ℝ) ≤ 7 / 8) hDre)
      have hprod : Ur = ((‖unitR‖ * (NR.re / DR.re) : ℝ) : ℂ) := by
        dsimp only [Ur]
        exact mul_div_eq_ofReal hunitOf hdiv
      rw [hprod]
      exact ofReal_eq_cast_norm (mul_nonneg (norm_nonneg _) hratio)
    have hUrIm : Ur.im = 0 := by rw [hUrOf, Complex.ofReal_im]
    have hUrRe : Ur.re = ‖Ur‖ := by
      have hre : 0 ≤ Ur.re := by rw [hUrOf, Complex.ofReal_re]; exact norm_nonneg _
      exact (ofReal_norm_of_im_zero hUrIm hre).2
    have hprodRe : (Zr * Ur).re = ‖Zr‖ * ‖Ur‖ := by
      rw [Complex.mul_re, hZrIm, hUrIm, hZrRe, hUrRe, zero_mul, sub_zero]
    have hmotion : μ * ‖Z‖ * ‖U - Ur‖ ≤ eta / 2 := by
      have hMnonneg : 0 ≤ M := le_trans T.geometry.constant_positive.le hconst
      have himφ : |z.im| ≤ φ := by
        have hmul : |z.im| * 1 ≤ |z.im| * rate :=
          mul_le_mul_of_nonneg_left hrate (abs_nonneg _)
        rw [mul_one] at hmul
        have hφeq : |z.im| * rate = φ := by dsimp only [φ]
        rwa [hφeq] at hmul
      have himle : |z.im| ≤ 1 := himφ.trans (hφthird.le.trans one_third_le_one)
      have hRmot0 : 0 ≤ Rmot := by
        dsimp only [Rmot]
        exact div_nonneg
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 432) Real.pi_nonneg)
            (le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_right M 1)))
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 7) hc₁.le) hc₀R.le) hη.le)
      have hrateRmot : Rmot ≤ rate := by
        have hreadyLog :=
          hRmot (RateExpression.logarithm g.ratioNode, max (1 : ℝ) (M * Rmot)) (by simp [Hmot])
        have hlog : M * Rmot ≤ T.path.referenceLog kb z.re :=
          (le_max_right (1 : ℝ) (M * Rmot)).trans hreadyLog
        exact log_threshold_rate T.geometry.constant_positive hconst hRmot0 hlog
          (T.geometry.real_rate_bounds sign j kb z.re hz.1).1
      let yZ : ComplexSpace n := T.ordinary.value z
      let yR : ComplexSpace n := T.ordinary.value (z.re : ℂ)
      let wZ : ℂ := (fastExtension D).background yZ (g.leadingNode 1) -
        (fastExtension D).background yZ (g.leadingNode 0) -
        (fastExtension D).background yZ g.ratioNode
      let wR : ℂ := (fastExtension D).background yR (g.leadingNode 1) -
        (fastExtension D).background yR (g.leadingNode 0) -
        (fastExtension D).background yR g.ratioNode
      have hunitZexp : unitZ =
          ((g.leadingCoeff 1 / g.leadingCoeff 0 : ℝ) : ℂ) * Complex.exp wZ := by
        dsimp only [unitZ, x, wZ, yZ]
        rw [complexOrdinaryPart_input T z]
        exact ratioUnit_fast_form g (T.ordinary.value z)
      have hunitRexp : unitR =
          ((g.leadingCoeff 1 / g.leadingCoeff 0 : ℝ) : ℂ) * Complex.exp wR := by
        dsimp only [unitR, xr, wR, yR]
        rw [complexOrdinaryPart_input T (z.re : ℂ)]
        exact ratioUnit_fast_form g (T.ordinary.value (z.re : ℂ))
      have hnode (l : Fin m) :
          ‖(fastExtension D).background yZ l - (fastExtension D).background yR l‖ ≤
            M * |z.im| := by
        dsimp only [yZ, yR]
        have hZ : ‖(fastExtension D).background (T.ordinary.value z) l -
            (T.path.referenceBackground z.re l : ℂ)‖ ≤ M * |z.im| := by
          obtain ⟨-, -, -, -, -, h6, -, -, -, -, -, -, -⟩ := hTd
          exact h6 sign j z hz himle l
        have hR : ‖(fastExtension D).background (T.ordinary.value (z.re : ℂ)) l -
            (T.path.referenceBackground z.re l : ℂ)‖ ≤ 0 := by
          obtain ⟨-, -, -, -, -, h6, -, -, -, -, -, -, -⟩ := hTd
          have hmem : |(z.re : ℂ).im| ≤ 1 := by
            rw [Complex.ofReal_im, abs_zero]
            exact zero_le_one
          have hraw := h6 sign root0 (z.re : ℂ) hroot hmem l
          rw [Complex.ofReal_im, abs_zero, mul_zero] at hraw
          exact hraw
        have hdist := dist_through_ref hZ hR
        rw [add_zero] at hdist
        exact hdist
      have hΔw : ‖wZ - wR‖ ≤ 3 * (M * |z.im|) := by
        dsimp only [wZ, wR]
        exact sub_sub_dist_le (hnode (g.leadingNode 1)) (hnode (g.leadingNode 0))
          (hnode g.ratioNode)
      have hΔlt : 3 * (M * |z.im|) < 1 := by
        have h3φ := height_background_lt_one hc₁ hMnonneg hφ0 hR₀M hφR
        have himM : M * |z.im| ≤ M * φ := mul_le_mul_of_nonneg_left himφ hMnonneg
        have h3 : 3 * (M * |z.im|) ≤ 3 * (M * φ) :=
          mul_le_mul_of_nonneg_left himM (by norm_num : (0 : ℝ) ≤ 3)
        rw [(mul_assoc (3 : ℝ) M φ).symm] at h3
        exact h3.trans_lt h3φ
      have hΔ1 : ‖wZ - wR‖ ≤ 1 := hΔw.trans hΔlt.le
      have hudiff : ‖unitZ - unitR‖ ≤ ‖unitR‖ * (2 * ‖wZ - wR‖) := by
        have h := mul_exp_sub_le (p := g.leadingCoeff 1 / g.leadingCoeff 0)
          (w₁ := wZ) (w₀ := wR) hΔ1
        rw [← hunitZexp, ← hunitRexp] at h
        exact h
      have hunitRhi : ‖unitR‖ ≤ c₀R⁻¹ := hunitReal.2.1
      have hsix : ‖unitZ - unitR‖ ≤ c₀R⁻¹ * (6 * M * |z.im|) := by
        have hgrow : 2 * ‖wZ - wR‖ ≤ 2 * (3 * (M * |z.im|)) :=
          mul_le_mul_of_nonneg_left hΔw (by norm_num : (0 : ℝ) ≤ 2)
        have hstep : ‖unitZ - unitR‖ ≤ ‖unitR‖ * (2 * (3 * (M * |z.im|))) :=
          hudiff.trans (mul_le_mul_of_nonneg_left hgrow (norm_nonneg _))
        have hnum : 2 * (3 * (M * |z.im|)) = 6 * M * |z.im| := by ring
        rw [hnum] at hstep
        exact hstep.trans (mul_le_mul_of_nonneg_right hunitRhi
          (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hMnonneg) (abs_nonneg _)))
      have hNreHi : NR.re ≤ 9 / 8 := re_le_of_norm_sub_one (hNR.1.trans hεc18)
      have hquotRe : NR.re / DR.re ≤ 9 / 7 := div_re_le_nine_sevenths hNreHi hDre
      have hquotNorm : ‖NR / DR‖ ≤ 9 / 7 := by
        have hnonneg : 0 ≤ NR.re / DR.re :=
          div_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 7 / 8) hNre)
            (le_trans (by norm_num : (0 : ℝ) ≤ 7 / 8) hDre)
        rw [hdiv, Complex.norm_of_nonneg hnonneg]
        exact hquotRe
      have hunitQuarter : μ * ‖Z‖ * ‖NR / DR‖ * ‖unitZ - unitR‖ ≤ eta / 4 := by
        have hprod : ‖NR / DR‖ * ‖unitZ - unitR‖ ≤ (9 / 7) * (c₀R⁻¹ * (6 * M * |z.im|)) :=
          mul_le_mul hquotNorm hsix (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 9 / 7)
        have hmul : μ * ‖Z‖ * (‖NR / DR‖ * ‖unitZ - unitR‖) ≤
            μ * ‖Z‖ * ((9 / 7) * (c₀R⁻¹ * (6 * M * |z.im|))) :=
          mul_le_mul_of_nonneg_left hprod (mul_nonneg hμpos.le (norm_nonneg _))
        have hleft : μ * ‖Z‖ * ‖NR / DR‖ * ‖unitZ - unitR‖ =
            μ * ‖Z‖ * (‖NR / DR‖ * ‖unitZ - unitR‖) :=
          mul_assoc (μ * ‖Z‖) ‖NR / DR‖ _
        have hright : μ * ‖Z‖ * (9 / 7) * (c₀R⁻¹ * (6 * M * |z.im|)) =
            μ * ‖Z‖ * ((9 / 7) * (c₀R⁻¹ * (6 * M * |z.im|))) :=
          mul_assoc (μ * ‖Z‖) (9 / 7) _
        rw [← hleft, ← hright] at hmul
        have hratepos : 0 < rate := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hrate
        have himr : |z.im| * rate = φ := by dsimp only [φ]
        have hform := unit_motion_form (μ := μ) (Z := ‖Z‖) (im := |z.im|) (φ := φ)
          (r := rate) (M := M) (cR := c₀R) hratepos.ne' himr
        have hrateHyp : 432 * Real.pi * max M 1 / (7 * c₁ * c₀R * eta) ≤ rate := by
          dsimp only [Rmot] at hrateRmot
          exact hrateRmot
        have hA0 : 0 ≤ μ * ‖Z‖ * φ :=
          mul_nonneg (mul_nonneg hμpos.le (norm_nonneg Z)) hφ0
        have hbud := unit_drift_budget hη hc₁ hc₀R hratepos hA0 hμφ hMnonneg hrateHyp
        exact le_of_lt ((hmul.trans_eq hform).trans_lt hbud)
      have hquotQuarter : μ * ‖Z‖ * ‖unitZ‖ * ‖NZ / DZ - NR / DR‖ ≤ eta / 4 := by
        have hNmot := hcorrMot T hTd sign j z hjk hz hRcorr hrooms himle (1 : Fin 2)
        have hDmot := hcorrMot T hTd sign j z hjk hz hRcorr hrooms himle (0 : Fin 2)
        have hNZid : NZ - NR =
            (∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 *
              (B1.pointAt j.val x).1 t) -
            (∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 *
              (B1.pointAt j.val xr).1 t) := by
          have hZ : NZ - 1 = ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 *
              (B1.pointAt j.val x).1 t := by
            simp only [NZ, add_sub_cancel_left]
            exact hnumId x
          have hRθ : NR - 1 = ∑ t, fastThetaCoeff g 1 ((fastSlotEquiv g).symm t).1 *
              (B1.pointAt j.val xr).1 t := by
            simp only [NR, add_sub_cancel_left]
            exact hnumId xr
          rw [show NZ - NR = (NZ - 1) - (NR - 1) by ring, hZ, hRθ]
        have hDZid : DZ - DR =
            (∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 *
              (B1.pointAt j.val x).1 t) -
            (∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 *
              (B1.pointAt j.val xr).1 t) := by
          have hZ : DZ - 1 = ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 *
              (B1.pointAt j.val x).1 t := by
            simp only [DZ, add_sub_cancel_left]
            exact hdenId x
          have hRθ : DR - 1 = ∑ t, fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 *
              (B1.pointAt j.val xr).1 t := by
            simp only [DR, add_sub_cancel_left]
            exact hdenId xr
          rw [show DZ - DR = (DZ - 1) - (DR - 1) by ring, hZ, hRθ]
        have hNΔ : ‖NZ - NR‖ ≤ δmot * |z.im| := by
          rw [hNZid]
          simpa [B1] using hNmot
        have hDΔ : ‖DZ - DR‖ ≤ δmot * |z.im| := by
          rw [hDZid]
          simpa [B1] using hDmot
        have hpack (w : ℂ) (hw : ‖w - 1‖ ≤ (1 / 8 : ℝ)) :
            (7 / 8 : ℝ) ≤ ‖w‖ ∧ ‖w‖ ≤ (9 / 8 : ℝ) := by
          have h := one_add_norm_bounds hw
          simpa [show (1 : ℂ) + (w - 1) = w by ring] using h
        have hNZb := hpack NZ (hNZ.1.trans hεc18)
        have hDZb := hpack DZ (hDZ.1.trans hεc18)
        have hNRb := hpack NR (hNR.1.trans hεc18)
        have hDRb := hpack DR (hDR.1.trans hεc18)
        have hDRne : DR ≠ 0 := by
          intro hzero
          have hlo := hDRb.1
          simp [hzero] at hlo
          linarith
        have hδeq : δmot = eta * c₀ * c₁ * 49 / (1152 * Real.pi) := rfl
        have hphase : μ * ‖Z‖ * (|z.im| * rate) < 2 * Real.pi / c₁ := by
          simpa [φ] using hμφ
        exact quotient_height_close (μ := μ) (Zη := ‖Z‖) (unitN := ‖unitZ‖)
          (η := eta) (c₀ := c₀) (c₁ := c₁) (rate := rate) (im := |z.im|) (δ := δmot)
          (NZ := NZ) (DZ := DZ) (NR := NR) (DR := DR)
          hμpos.le (norm_nonneg Z) (norm_nonneg unitZ) hη hc₀ hc₁ hrate (abs_nonneg _)
          hδeq hphase hunitZ.2.1 hNΔ hDΔ hDZb.1 hDRb.1 hNRb.2 hDRb.2 hDone hDRne
      have hsplit : ‖U - Ur‖ ≤ ‖unitZ‖ * ‖NZ / DZ - NR / DR‖ +
          ‖NR / DR‖ * ‖unitZ - unitR‖ := by
        have hU : U = unitZ * (NZ / DZ) := by
          dsimp only [U]
          exact mul_div_assoc _ _ _
        have hUrEq : Ur = unitR * (NR / DR) := by
          dsimp only [Ur]
          exact mul_div_assoc _ _ _
        rw [hU, hUrEq]
        exact norm_mul_sub_mul _ _ _ _
      have hle := mul_le_mul_of_nonneg_left hsplit (mul_nonneg hμpos.le (norm_nonneg Z))
      rw [mul_add] at hle
      have hqeq : μ * ‖Z‖ * ‖unitZ‖ * ‖NZ / DZ - NR / DR‖ =
          μ * ‖Z‖ * (‖unitZ‖ * ‖NZ / DZ - NR / DR‖) :=
        mul_assoc (μ * ‖Z‖) ‖unitZ‖ _
      have hueq : μ * ‖Z‖ * ‖NR / DR‖ * ‖unitZ - unitR‖ =
          μ * ‖Z‖ * (‖NR / DR‖ * ‖unitZ - unitR‖) :=
        mul_assoc (μ * ‖Z‖) ‖NR / DR‖ _
      have hquot' : μ * ‖Z‖ * (‖unitZ‖ * ‖NZ / DZ - NR / DR‖) ≤ eta / 4 := by
        rw [← hqeq]
        exact hquotQuarter
      have hunit' : μ * ‖Z‖ * (‖NR / DR‖ * ‖unitZ - unitR‖) ≤ eta / 4 := by
        rw [← hueq]
        exact hunitQuarter
      have hsum := add_le_add hquot' hunit'
      have hhalf : eta / 4 + eta / 4 ≤ eta / 2 := by
        have heq : eta / 4 + eta / 4 = eta / 2 := by ring
        exact le_of_eq heq
      exact (hle.trans hsum).trans hhalf
    have hgap : |μ * (Z * U).re - μ * (‖Zr‖ * ‖Ur‖)| ≤ eta := by
      have hsplit := re_cos_split μ Z U ‖Zr‖ ‖Ur‖ hμpos.le
      have hmodU : |‖U‖ - ‖Ur‖| ≤ ‖U - Ur‖ := abs_norm_sub_norm_le U Ur
      have hmove : μ * ‖Z‖ * |‖U‖ - ‖Ur‖| ≤ eta / 2 := by
        have hle : μ * ‖Z‖ * |‖U‖ - ‖Ur‖| ≤ μ * ‖Z‖ * ‖U - Ur‖ :=
          mul_le_mul_of_nonneg_left hmodU (mul_nonneg hμpos.le (norm_nonneg _))
        exact hle.trans hmotion
      have hscale : μ * ‖Ur‖ * |‖Z‖ - ‖Zr‖| ≤ eta / 4 := le_of_lt hscaleLt
      have hprod := norm_prod_sub (a := ‖Z‖) (b := ‖U‖) (c := ‖Zr‖) (d := ‖Ur‖)
        (norm_nonneg Z) (norm_nonneg Ur)
      have hsecond : μ * |‖Z‖ * ‖U‖ - ‖Zr‖ * ‖Ur‖| ≤
          μ * (‖Z‖ * |‖U‖ - ‖Ur‖| + ‖Ur‖ * |‖Z‖ - ‖Zr‖|) :=
        mul_le_mul_of_nonneg_left hprod hμpos.le
      have hsum : μ * ‖Z‖ * ‖U‖ * |Real.cos (Complex.arg Z + Complex.arg U) - 1| +
          μ * |‖Z‖ * ‖U‖ - ‖Zr‖ * ‖Ur‖| ≤
          eta / 4 + μ * (‖Z‖ * |‖U‖ - ‖Ur‖| + ‖Ur‖ * |‖Z‖ - ‖Zr‖|) :=
        add_le_add hquad hsecond
      have hassoc : eta / 4 + μ * (‖Z‖ * |‖U‖ - ‖Ur‖| + ‖Ur‖ * |‖Z‖ - ‖Zr‖|) =
          eta / 4 + (μ * ‖Z‖ * |‖U‖ - ‖Ur‖| + μ * ‖Ur‖ * |‖Z‖ - ‖Zr‖|) := by ring
      have htail : μ * ‖Z‖ * |‖U‖ - ‖Ur‖| + μ * ‖Ur‖ * |‖Z‖ - ‖Zr‖| ≤ eta / 2 + eta / 4 :=
        add_le_add hmove hscale
      calc |μ * (Z * U).re - μ * (‖Zr‖ * ‖Ur‖)|
          ≤ μ * ‖Z‖ * ‖U‖ * |Real.cos (Complex.arg Z + Complex.arg U) - 1| +
              μ * |‖Z‖ * ‖U‖ - ‖Zr‖ * ‖Ur‖| := hsplit
        _ ≤ eta / 4 + μ * (‖Z‖ * |‖U‖ - ‖Ur‖| + ‖Ur‖ * |‖Z‖ - ‖Zr‖|) := hsum
        _ = eta / 4 + (μ * ‖Z‖ * |‖U‖ - ‖Ur‖| + μ * ‖Ur‖ * |‖Z‖ - ‖Zr‖|) := hassoc
        _ ≤ eta / 4 + (eta / 2 + eta / 4) := add_le_add_right htail (eta / 4)
        _ = eta := by ring
    have hleft : ((μ : ℂ) * Q.value (Bν.pointAt j.val x)).re = μ * (Z * U).re := by
      rw [hVz, hμre]
    have hright : (Q.value (Bν.pointAt j.val xr)).re = ‖Zr‖ * ‖Ur‖ := by
      rw [hVr, hprodRe]
    simpa [hleft, hright, Q, Bν, μ, x, xr] using hgap

end Hilbert16.MixedLayers
