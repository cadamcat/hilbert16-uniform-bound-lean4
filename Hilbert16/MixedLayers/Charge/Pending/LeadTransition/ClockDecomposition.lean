import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.ClockMotion
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.DetuningClock
import Hilbert16.MixedLayers.Charge.RawJet
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.EvaluationChartBackground
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
/-! # Evaluated complex affine clocks and bounded effective remainders -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Both full complex clocks are their evaluated affine scale sums plus ordinary offsets. -/
theorem evaluated_clock_eq (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (Ev : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) (i : Fin 2) :
    flagComplexClock X.extension (A.clockExpression i) (X.data.clock i) (T.input z) =
      (∑ l, (clockCoefficients (A.clockExpression i) l : ℂ) *
        (T.geometry.determination sign j).scale l z) +
      (X.baseData.clock i).value (T.ordinary.value z) := by
  have hbg := chartBackground_of_evaluation (X.jet array) X.nodes_pos Ev sign j z hz
  have hscale := flagScales_input_eq_scale X.extension T hz hbg
  have hOrd : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext l
    simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]
  simp only [flagComplexClock, hscale, hOrd]
  rfl

/-- The actual detuning coefficients vanish through the leading node. -/
theorem detuning_coeff_zero (X : MixedChargeChart G c₀ word A) (l : Fin m)
    (hl : l ≤ mixedLeadNode A) :
    clockCoefficients (A.clockExpression 1) l - c₀ * clockCoefficients (A.clockExpression 0) l = 0 := by
  rcases lt_or_eq_of_le hl with hl | rfl
  · rw [X.clock_lead 0 l hl, X.clock_lead 1 l hl]
    ring
  · rw [X.clock_ratio]
    ring

/-- Detuning has only later primary scales and its ordinary clock offset. -/
theorem evaluated_detuning_eq (X : MixedChargeChart G c₀ word A) (array : PairedArray m n b)
    {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (Ev : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    (X.data.point (T.input z)).1.2 - (c₀ : ℂ) * (X.data.point (T.input z)).1.1 =
      (∑ l, ((clockCoefficients (A.clockExpression 1) l -
          c₀ * clockCoefficients (A.clockExpression 0) l : ℝ) : ℂ) *
        (T.geometry.determination sign j).scale l z) +
      ((X.baseData.clock 1).value (T.ordinary.value z) -
        (c₀ : ℂ) * (X.baseData.clock 0).value (T.ordinary.value z)) := by
  change flagComplexClock X.extension (A.clockExpression 1) (X.data.clock 1) (T.input z) -
    (c₀ : ℂ) * flagComplexClock X.extension (A.clockExpression 0) (X.data.clock 0) (T.input z) = _
  rw [evaluated_clock_eq X array T Ev hz 0, evaluated_clock_eq X array T Ev hz 1]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, sub_mul, mul_assoc,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Full clock motion may be charged to a bounded ordinary remainder while all primary
scales remain those at the centre. -/
theorem effective_remainder_norm_le {L L₀ S o : ℂ} {r : ℝ}
    (hcentre : L₀ = S + o) (hmotion : ‖L - L₀‖ ≤ r) : ‖L - S‖ ≤ r + ‖o‖ := by
  have heq : L - S = (L - L₀) + o := by rw [hcentre]; ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hmotion le_rfl)

end Hilbert16.MixedLayers.ChargeLeadTransition
