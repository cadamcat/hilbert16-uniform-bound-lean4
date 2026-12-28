import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ComparisonStripBackgrounds
import Hilbert16.CleanRoom.Calculus.PreparedEntireFreePath
import Hilbert16.CleanRoom.Calculus.PreparedNativeReferenceFloors
import Hilbert16.CleanRoom.Calculus.ReferenceBackgroundChange
import Hilbert16.CleanRoom.Calculus.StripTrialBackground
import Hilbert16.CleanRoom.Calculus.VerticalFreeJets
import Hilbert16.OneRateLayers.PathSupply.Pending.CauchyBound
import Hilbert16.OneRateLayers.PathSupply.SeedBackgrounds
import Hilbert16.OneRateLayers.Pending.FlagLogDependent
import Hilbert16.OneRateLayers.Pending.FlagLogFree
/-! # A free path with prescribed holomorphic backgrounds

Bounded holomorphic backgrounds on a strip, real on the real line, may be prescribed on a given free
path. The logarithms solve the triangular system with these backgrounds, and one constant controls
every background with a given bound.
Source: `02-flags.tex:289–364,389–404`; `04-calculus.tex:46–57,695–709,795–812`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open scoped ContDiff Topology

variable {m k : ℕ} {F : FlagSignature m k}

theorem isOpen_interpolationStrip (W : ℝ) : IsOpen (interpolationStrip W) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

theorem real_mem_interpolationStrip {W : ℝ} (width : 0 < W) (t : ℝ) : (t : ℂ) ∈ interpolationStrip W := by
  change |(t : ℂ).im| < W
  simpa using width

/-- One constant controls every holomorphic function on a strip with a given bound, on the inner half
of the strip. Source: `02-flags.tex:352–364`; `04-calculus.tex:46–57,705–711`. -/
theorem exists_stripControl (J : ℕ) {W size : ℝ} (width : 0 < W) (sizePos : 0 < size) :
    ∃ M : ℝ, 0 < M ∧ size ≤ M ∧ ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (interpolationStrip W) →
      (∀ z ∈ interpolationStrip W, ‖g z‖ ≤ size) →
      ∃ B : ControlledBackground J, B.domain = {z | |z.im| < W / 2} ∧ B.value = g ∧
        B.reference = (fun t : ℝ => g t) ∧ B.constant = M := by
  classical
  let D : Set ℂ := {z | |z.im| < W}
  let U : Set ℂ := {z | |z.im| < W / 2}
  let radius := W / 4
  have radPos : 0 < radius := by dsimp [radius]; positivity
  have openD : IsOpen D := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have openU : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  let growth := max 1 radius⁻¹
  have growth_ge : 1 ≤ growth := le_max_left _ _
  let M : ℝ := ((J + 1).factorial : ℝ) * size * growth ^ (J + 1)
  have facOne : (1 : ℝ) ≤ ((J + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (J + 1)
  have powOne : (1 : ℝ) ≤ growth ^ (J + 1) := one_le_pow₀ growth_ge
  have Mpos : 0 < M := by dsimp only [M]; positivity
  refine ⟨M, Mpos, ?_, ?_⟩
  · dsimp only [M]
    calc size = 1 * size * 1 := by ring
      _ ≤ _ := by gcongr
  intro g analyticG bounded
  let reference : ℝ → ℂ := fun t => g (t : ℂ)
  have belongs (z : ℂ) (hz : z ∈ U) : closedBall z radius ⊆ D := by
    intro w hw
    have d : ‖w - z‖ ≤ radius := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hw
    have imag := (Complex.abs_im_le_norm (w - z)).trans d
    rw [Complex.sub_im] at imag
    have delta : |w.im| ≤ |z.im| + radius :=
      (abs_sub_abs_le_abs_sub _ _).trans imag |> fun paid => by linarith
    change |z.im| < W / 2 at hz
    change |w.im| < W
    dsimp only [radius] at delta
    linarith
  have cauchy (a : ℕ) (ha : a ≤ J + 1) (z : ℂ) (hz : z ∈ U) : ‖iteratedDeriv a g z‖ ≤ M := by
    refine (norm_iteratedDeriv_le_of_closedBall radPos ((analyticG.mono (belongs z hz)).differentiableOn)
      (fun w hw => bounded w (belongs z hz hw)) a).trans ?_
    have fac : (a.factorial : ℝ) ≤ ((J + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_le ha
    have inv : radius⁻¹ ^ a ≤ growth ^ (J + 1) :=
      (pow_le_pow_left₀ (inv_nonneg.mpr radPos.le) (le_max_right _ _) _).trans
        (pow_le_pow_right₀ growth_ge ha)
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_right fac sizePos.le) inv (by positivity) (by positivity)
  have realPoint (t : ℝ) : (t : ℂ) ∈ U := by
    change |(t : ℂ).im| < W / 2
    simpa only [Complex.ofReal_im, abs_zero] using half_pos width
  have smoothRef : ContDiff ℝ (J + 1) reference := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    have point : (t : ℂ) ∈ D := belongs _ (realPoint t) (mem_closedBall_self radPos.le)
    exact (((analyticG _ point).restrictScalars (𝕜 := ℝ)).contDiffAt).comp t
      Complex.ofRealCLM.contDiff.contDiffAt
  have sub : U ⊆ D := fun z hz => belongs z hz (mem_closedBall_self radPos.le)
  refine ⟨{
    domain := U
    domain_open := openU
    reference := reference
    value := g
    smooth := ((analyticG.contDiffOn openD.uniqueDiffOn).restrict_scalars ℝ).mono sub
    reference_smooth := smoothRef
    constant := M
    constant_positive := Mpos
    comparison := ?_
    real_jet_bound := ?_ }, rfl, rfl, rfl, rfl⟩
  · intro a ha u v hv
    have height : |v| < W / 2 := by
      change |((u : ℂ) + Complex.I * v).im| < W / 2 at hv
      simpa using hv
    have segment (t : ℝ) (ht : t ∈ uIcc 0 v) : (u : ℂ) + Complex.I * t ∈ U := by
      have hb : |t| ≤ |v| := by
        rcases le_total 0 v with pos | neg
        · rw [uIcc_of_le pos] at ht
          rw [abs_of_nonneg ht.1, abs_of_nonneg pos]
          exact ht.2
        · rw [uIcc_of_ge neg] at ht
          rw [abs_of_nonpos ht.2, abs_of_nonpos neg]
          linarith [ht.1]
      change |((u : ℂ) + Complex.I * t).im| < W / 2
      simpa using hb.trans_lt height
    exact holomorphic_taylor_comparison openD analyticG.differentiableOn EventuallyEq.rfl J
      (fun t ht => sub (segment t ht)) (fun t ht => cauchy _ le_rfl _ (segment t ht)) a ha
  · intro a ha u _
    have point : ((0 : ℂ) + (u : ℂ) * 1) ∈ D := by simpa using sub (realPoint u)
    have jet := holomorphicLine_realJet openD analyticG u 1 0 a point
    simp only [one_pow, mul_one, zero_add, one_mul] at jet
    have same : realJet a reference u = iteratedDeriv a g (u : ℂ) := by
      simpa only [reference, mul_one, zero_add] using jet
    rw [same]
    exact cauchy a ha _ (realPoint u)

/-- The logarithms with holomorphic backgrounds are holomorphic. -/
private theorem flagLogIterate_analyticAt (P : FreePath F) {g : ℂ → ComplexSpace m} (d : ℕ) (i : Fin m) {z : ℂ}
    (inside : z ∈ P.domain) (analytic : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun w => (flagLogStep F (g w) (P.freeLog w))^[d] 0 i) z := by
  induction d generalizing i with
  | zero => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z)
  | succ d ih =>
    have step : (fun w => (flagLogStep F (g w) (P.freeLog w))^[d + 1] 0 i) = fun w =>
        flagLogStep F (g w) (P.freeLog w) ((flagLogStep F (g w) (P.freeLog w))^[d] 0) i := by
      funext w
      simp only [Function.iterate_succ_apply']
    rw [step]
    by_cases free : i ∈ range F.freeNode
    · have column : AnalyticAt ℂ (fun w => P.freeLog w (Classical.choose free)) z :=
        (analyticAt_pi_iff.mp (P.freeLog_analytic z inside)) (Classical.choose free)
      simpa [flagLogStep, free] using column
    · have terms (j : Fin m) : AnalyticAt ℂ (fun w => (F.coefficient i j : ℂ) *
          Complex.exp ((flagLogStep F (g w) (P.freeLog w))^[d] 0 j)) z :=
        analyticAt_const.mul (analyticAt_cexp.comp (ih j))
      have sum : AnalyticAt ℂ (fun w => ∑ j, (F.coefficient i j : ℂ) *
          Complex.exp ((flagLogStep F (g w) (P.freeLog w))^[d] 0 j)) z :=
        Finset.analyticAt_fun_sum _ fun j _ => terms j
      have all : AnalyticAt ℂ (fun w => (∑ j, (F.coefficient i j : ℂ) *
          Complex.exp ((flagLogStep F (g w) (P.freeLog w))^[d] 0 j)) + g w i) z :=
        sum.add (analyticAt_pi_iff.mp analytic i)
      simpa [flagLogStep, free] using all

/-- The determination of an entire free path with backgrounds holomorphic on a strip.
Source: `02-flags.tex:338–364`; `04-calculus.tex:141–173,795–812`. -/
def BandDetermination.ofHolomorphic (P : FreePath F) (whole : P.domain = univ) (g : ℂ → ComplexSpace m) (W : ℝ)
    (analytic : AnalyticOnNhd ℂ g (interpolationStrip W)) : BandDetermination P where
  domain := interpolationStrip W
  domain_open := isOpen_interpolationStrip W
  background := g
  background_smooth :=
    ((analytic.contDiffOn (isOpen_interpolationStrip W).uniqueDiffOn).restrict_scalars ℝ)
  logarithm := fun i z => flagLogVector F (g z) (P.freeLog z) i
  logarithm_smooth := fun i => by
    have logs : AnalyticOnNhd ℂ (fun z => flagLogVector F (g z) (P.freeLog z) i) (interpolationStrip W) :=
      fun z hz => flagLogIterate_analyticAt P m i (whole ▸ mem_univ z) (analytic z hz)
    exact (logs.contDiffOn (isOpen_interpolationStrip W).uniqueDiffOn).restrict_scalars ℝ
  free_identity := fun z _ i => flagLogVector_free F _ _ i
  dependency_identity := fun z _ _ hi => flagLogVector_dependent F _ _ hi

/-- The real part of a holomorphic background on the real line. -/
def realBackgroundOf (g : ℂ → ComplexSpace m) (t : ℝ) : Space m := fun l => (g t l).re

theorem realBackgroundOf_smooth {g : ℂ → ComplexSpace m} {W : ℝ} (width : 0 < W)
    (analytic : AnalyticOnNhd ℂ g (interpolationStrip W)) : ContDiff ℝ (⊤ : ℕ∞) (realBackgroundOf g) := by
  apply contDiff_pi.mpr
  intro l
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have column : AnalyticAt ℂ (fun z => g z l) (t : ℂ) :=
    analyticAt_pi_iff.mp (analytic _ (real_mem_interpolationStrip width t)) l
  exact (Complex.reCLM.analyticAt _ |>.comp
    ((column.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt t))).contDiffAt

/-- Bounded holomorphic backgrounds on a strip, real on the real line, are carried by a path over the
free path of `P`, with one constant for each bound.
Source: `02-flags.tex:289–364,389–404`; `04-calculus.tex:46–57,695–709,795–812`. -/
theorem exists_prescribedPath (J : ℕ) {W size : ℝ} (width : 0 < W) (large : 0 < size) :
    ∃ M : ℝ, 0 < M ∧ size ≤ M ∧ ∀ (P : FreePath F), FollowsFreeRules P →
      ∀ g : ℂ → ComplexSpace m, AnalyticOnNhd ℂ g (interpolationStrip W) →
        (∀ z ∈ interpolationStrip W, ∀ l, ‖g z l‖ ≤ size) → (∀ (t : ℝ) l, (g t l).im = 0) →
        ∃ (Q : FreePath F) (D : BandDetermination Q) (B : Fin m → ControlledBackground J),
          Q.domain = univ ∧ Q.freeLog = P.freeLog ∧ Q.start = P.start ∧ Q.anchor = P.anchor ∧
          Q.uncappedAnchor = P.uncappedAnchor ∧ FollowsFreeRules Q ∧
          (∀ l, Q.referenceLog (F.freeNode l) = P.referenceLog (F.freeNode l)) ∧
          D.domain = interpolationStrip W ∧ D.background = g ∧
          (∀ (t : ℝ) l, (Q.referenceBackground t l : ℂ) = g t l) ∧
          (∀ l, (B l).domain = {z | |z.im| < W / 2} ∧
            (B l).value = (fun z => D.background z l) ∧
            (B l).reference = (fun t => (Q.referenceBackground t l : ℂ)) ∧ (B l).constant ≤ M) ∧
          ∀ t l, |Q.referenceBackground t l| ≤ M ∧ |deriv (fun u => Q.referenceBackground u l) t| ≤ M := by
  obtain ⟨M, positive, larger, controls⟩ := exists_stripControl J width large
  refine ⟨M, positive, larger, fun P rules g analytic bounded real => ?_⟩
  have smooth := realBackgroundOf_smooth width analytic
  let entire := FreePath.entireContinuation P rules
  let Q := FreePath.withReferenceBackground entire (realBackgroundOf g) smooth
  have whole : Q.domain = univ := rfl
  have reference (t : ℝ) (l : Fin m) : (Q.referenceBackground t l : ℂ) = g t l := by
    apply Complex.ext
    · rfl
    · rw [real t l, Complex.ofReal_im]
  have columns (l : Fin m) := controls (fun z => g z l) (fun z hz => analyticAt_pi_iff.mp (analytic z hz) l)
    (fun z hz => bounded z hz l)
  choose B domain value ref const using columns
  refine ⟨Q, BandDetermination.ofHolomorphic Q whole g W analytic, B, whole, rfl, rfl, rfl, rfl,
    FreePath.withReferenceBackground_followsFreeRules entire _ smooth
      (FreePath.entireContinuation_followsFreeRules P rules),
    fun l => FreePath.withReferenceBackground_log_eq entire _ smooth (mem_range_self l), rfl, rfl, reference,
    fun l => ⟨domain l, value l, ?_, (const l).le⟩, fun t l => ?_⟩
  · rw [ref l]
    funext t
    exact (reference t l).symm
  · have ref' : (B l).reference = fun t => (Q.referenceBackground t l : ℂ) := by
      rw [ref l]; funext t; exact (reference t l).symm
    have realPoint : (t : ℂ) ∈ (B l).domain := by
      rw [domain l]
      change |(t : ℂ).im| < W / 2
      simpa only [Complex.ofReal_im, abs_zero] using half_pos width
    have values := ControlledBackground.real_value_rate_of_reference (B l) Q l ref' realPoint
    exact ⟨values.1.trans (const l).le, values.2.trans (const l).le⟩

#print axioms exists_stripControl
#print axioms exists_prescribedPath

end Hilbert16.CleanRoom
