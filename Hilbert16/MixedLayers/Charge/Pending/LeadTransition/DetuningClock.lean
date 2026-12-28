import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.ChartBounds
import Hilbert16.MixedLayers.Charge.InnerBox
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.PrimaryVerticalDecrease
import Hilbert16.MixedLayers.Charge.Plan
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.PlanRoom
/-! # Primary coefficients and ordinary offsets of signed real detunings -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The primary coefficients of `δ Re L + σ Re (W - c₀ L)`. -/
def signedClockCoefficients (A : PrimitiveFlagMap (.mixed S C) D) (c₀ δ σ : ℝ) (l : Fin m) : ℝ :=
  δ * clockCoefficients (A.clockExpression 0) l +
    σ * (clockCoefficients (A.clockExpression 1) l - c₀ * clockCoefficients (A.clockExpression 0) l)

theorem signedClockCoefficients_before (X : MixedChargeChart G c₀ word A) (δ σ : ℝ)
    (l : Fin m) (hl : l < mixedLeadNode A) : signedClockCoefficients A c₀ δ σ l = 0 := by
  simp only [signedClockCoefficients, X.clock_lead 0 l hl, X.clock_lead 1 l hl,
    mul_zero, sub_zero, add_zero]

theorem signedClockCoefficients_leading (X : MixedChargeChart G c₀ word A) (δ σ : ℝ) :
    signedClockCoefficients A c₀ δ σ (mixedLeadNode A) = δ * mixedLeadCoeff A := by
  unfold signedClockCoefficients
  rw [X.clock_ratio, sub_self, mul_zero, add_zero]
  rw [(mixed_first_clock_primary A).choose_spec]
  rfl

/-- The ordinary offset in the same signed real detuning. -/
def signedClockOffset (X : MixedChargeChart G c₀ word A) (δ σ : ℝ) (w : ComplexSpace n) : ℝ :=
  δ * ((X.baseData.clock 0).value w).re +
    σ * (((X.baseData.clock 1).value w).re - c₀ * ((X.baseData.clock 0).value w).re)

/-- Clock evaluation agrees with its primary real scale sum plus the ordinary offset on
every original room carrying an evaluation. -/
theorem signed_clock_re_eq (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (Ev : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain)
    (δ σ : ℝ) :
    δ * ((X.data.point (T.input z)).1.1).re +
        σ * ((X.data.point (T.input z)).1.2 - (c₀ : ℂ) * (X.data.point (T.input z)).1.1).re =
      primaryRealScale T.geometry sign j (signedClockCoefficients A c₀ δ σ) z +
        signedClockOffset X δ σ (T.ordinary.value z) := by
  have hbg := chartBackground_of_evaluation (X.jet array) X.nodes_pos Ev sign j z hz
  have hscale : ∀ l, flagScales X.extension (T.input z) l =
      (T.geometry.determination sign j).scale l z :=
    flagScales_input_eq_scale X.extension T hz hbg
  have hOrd : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext l
    simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]
  have hclock (i : Fin 2) :
      (flagComplexClock X.extension (A.clockExpression i) (X.data.clock i) (T.input z)).re =
        primaryRealScale T.geometry sign j (clockCoefficients (A.clockExpression i)) z +
          ((X.baseData.clock i).value (T.ordinary.value z)).re := by
    simp only [flagComplexClock, Complex.add_re, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hscale, hOrd]
    rfl
  change δ * (flagComplexClock X.extension (A.clockExpression 0) (X.data.clock 0) (T.input z)).re +
      σ * (flagComplexClock X.extension (A.clockExpression 1) (X.data.clock 1) (T.input z) -
        (c₀ : ℂ) * flagComplexClock X.extension (A.clockExpression 0) (X.data.clock 0) (T.input z)).re = _
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hclock]
  simp only [primaryRealScale, signedClockCoefficients, signedClockOffset, add_mul,
    sub_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- A uniform bound for the two ordinary clocks bounds every fixed signed real detuning. -/
theorem abs_signedClockOffset_le (X : MixedChargeChart G c₀ word A) (δ σ : ℝ)
    {w : ComplexSpace n} {M : ℝ} (hM : ∀ i, ‖(X.baseData.clock i).value w‖ ≤ M) :
    |signedClockOffset X δ σ w| ≤ (|δ| + |σ| * (1 + |c₀|)) * M := by
  have h₀ : |((X.baseData.clock 0).value w).re| ≤ M :=
    (Complex.abs_re_le_norm _).trans (hM 0)
  have h₁ : |((X.baseData.clock 1).value w).re| ≤ M :=
    (Complex.abs_re_le_norm _).trans (hM 1)
  have hdet : |((X.baseData.clock 1).value w).re - c₀ * ((X.baseData.clock 0).value w).re| ≤
      (1 + |c₀|) * M := by
    calc
      _ ≤ |((X.baseData.clock 1).value w).re| + |c₀ * ((X.baseData.clock 0).value w).re| :=
        abs_sub _ _
      _ = |((X.baseData.clock 1).value w).re| + |c₀| * |((X.baseData.clock 0).value w).re| := by
        rw [abs_mul]
      _ ≤ M + |c₀| * M := add_le_add h₁ (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _))
      _ = _ := by ring
  calc
    _ ≤ |δ * ((X.baseData.clock 0).value w).re| +
        |σ * (((X.baseData.clock 1).value w).re - c₀ * ((X.baseData.clock 0).value w).re)| :=
      abs_add_le _ _
    _ ≤ |δ| * M + |σ| * ((1 + |c₀|) * M) := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hdet (abs_nonneg _))
    _ = _ := by ring

theorem exists_signedClockOffset_bound (X : MixedChargeChart G c₀ word A) (δ σ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ X.boxRoom, |signedClockOffset X δ σ w| ≤ M := by
  obtain ⟨M₀, hM₀⟩ := X.exists_clock_bound
  let M := max 0 M₀
  refine ⟨(|δ| + |σ| * (1 + |c₀|)) * M, by dsimp [M]; positivity, ?_⟩
  intro w hw
  apply abs_signedClockOffset_le X δ σ
  intro i
  apply (hM₀ w _ i).trans (le_max_right 0 M₀)
  exact (Metric.ball_subset_ball (by linarith [X.radius_pos])) (X.boxRoom_sub hw).1.2

/-- The working plan already keeps every original-room ordinary evaluation in the box room. -/
theorem original_room_ordinary_mem_box (X : MixedChargeChart G c₀ word A)
    (array : PairedArray m n b) (R : PacketRequest m n k b)
    (T : PacketTest F n b (X.plan array R).working)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    T.ordinary.value z ∈ X.boxRoom := by
  exact (fitPlanRoom_inside _ _ (X.isOpen_planRoom array _)
    (X.germ_mem_planRoom array _) ((T.room_ordinary_range hz).2)).1

end Hilbert16.MixedLayers.ChargeLeadTransition
