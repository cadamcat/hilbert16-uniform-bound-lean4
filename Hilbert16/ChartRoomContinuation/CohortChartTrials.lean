import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.ChartBackgroundLipschitz
import Hilbert16.ChartRoomContinuation.ChartTrialCompactRange
import Hilbert16.ChartRoomContinuation.InitialChartTrials
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FarStart
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
/-! # The common chart range and background errors of initial trial tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.LocalElimination
  Hilbert16.InversePackets.DatumEstimates
open scoped Topology

/-- The selected ordinary values lie in one compact chart range. A uniform
vertical window estimate then gives a background estimate of the same order.
Source `04-calculus.tex:46–57,751–817`. -/
theorem chartTrial_background_comparison_on_range
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R₀ : PacketRequest (m + 1) n k b} {ι : Type}
    (A : ControlledPacketTests F b R₀ ι) (rooms : FixedChartRooms E A.test)
    (Q : OrdinaryInterpolationRequest n b)
    (range : ChartInterpolationRange E Q.room)
    (width : Q.width = 1) (S : OrdinaryInterpolationScheme Q)
    (ω : VanishingModulus) (Lordinary : ℝ) (ordinaryNonnegative : 0 ≤ Lordinary)
    (q : ℕ) (order : 1 ≤ q) :
    ∃ (heightThreshold : RateThreshold (m + 1)) (η L : ℝ),
      0 < η ∧ 0 ≤ L ∧
      (∀ e ∈ heightThreshold.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ (points : ι → ℂ) (I : OrdinaryInterpolationFamilyInput S ι)
        (selected : ∀ i, LowerJetInterpolant Q (I.datum i) S.scale (I.bumpScale i) S.constant),
        I.small = ω → (∀ i, (I.datum i).anchor = (points i).re) →
        (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
        (∀ i, heightThreshold.Ready (A.test i).path (points i).re) →
        (∀ i sign j (w : ℂ) (ρ : ℝ), w.re = (points i).re →
          w ∈ ((A.test i).geometry.room sign j).domain →
          (4 / 3 : ℝ) * |(points i).im| ≤ ρ → |w.im| ≤ ρ → ρ ≤ 1 → ρ < Q.width →
          ‖(A.test i).ordinary.value w - (selected i).test.value w‖ ≤ Lordinary * ρ ^ q) →
        (∀ i, MapsTo (selected i).test.value (interpolationStrip 1) range.carrier) ∧
        ∀ i sign j (w : ℂ) (ρ : ℝ), w.re = (points i).re →
          w ∈ ((A.test i).geometry.room sign j).domain →
          (4 / 3 : ℝ) * |(points i).im| ≤ ρ → |w.im| ≤ ρ → ρ ≤ η →
          ∀ l, ‖E.background ((selected i).test.value w) l -
            ((A.test i).geometry.determination sign j).background w l‖ ≤ L * ρ ^ q := by
  obtain ⟨δ, Lchart, δPositive, chartNonnegative, chartBound⟩ :=
    chartBackground_lipschitz_near_compact E range.compact range.chart
  let factor := ((Q.matchOrder + 3 : ℕ) : ℝ) * S.constant
  have factorNonnegative : 0 ≤ factor := by
    dsimp [factor]
    exact mul_nonneg (Nat.cast_nonneg _) S.constant_positive.le
  have small : Tendsto (fun u => factor * ω.value u) atTop (𝓝 0) := by
    simpa only [mul_zero] using ω.tends_zero.const_mul factor
  obtain ⟨start, pastStart⟩ := eventually_atTop.mp (small.eventually (gt_mem_nhds range.tolerance_positive))
  obtain ⟨heightThreshold, heightShapes, heightReady⟩ := far_start_threshold A 0 start
  let η := min (1 / 2) (δ / (Lordinary + 1))
  have denominator : 0 < Lordinary + 1 := by linarith
  have ηPositive : 0 < η := lt_min (by norm_num) (div_pos δPositive denominator)
  have radiusBudget : η * (Lordinary + 1) ≤ δ :=
    (le_div_iff₀ denominator).mp (min_le_right _ _)
  refine ⟨heightThreshold, η, Lchart * Lordinary,
    ηPositive, mul_nonneg chartNonnegative ordinaryNonnegative, heightShapes, ?_⟩
  intro points I selected smallEq datum anchors ready residual
  have far (i : ι) : start ≤ (points i).re :=
    heightReady i (points i).re (anchors i) (ready i)
  have strip (i : ι) : MapsTo (selected i).test.value (interpolationStrip 1) range.carrier := by
    intro z hz
    have amplitude : interpolationAmplitude (I.datum i) (I.bumpScale i) ≤ ω.value (points i).re := by
      simpa only [smallEq, datum i] using I.amplitude_bound i
    have budget : factor * interpolationAmplitude (I.datum i) (I.bumpScale i) < range.tolerance :=
      (mul_le_mul_of_nonneg_left amplitude factorNonnegative).trans_lt (pastStart _ (far i))
    have height : |z.im| < 1 := hz
    exact range.contains Q rfl S (I.datum i) (I.bumpScale i) (I.bump_positive i) (I.bump_le i)
      (selected i) budget z (by rwa [width]) height.le
  refine ⟨strip, ?_⟩
  intro i sign j w ρ column inOld primaryHeight window radius l
  have ρnonnegative := (abs_nonneg w.im).trans window
  have smallRadius : ρ ≤ 1 / 2 := radius.trans (min_le_left _ _)
  have unit : ρ ≤ 1 := smallRadius.trans (by norm_num)
  have narrow : ρ < Q.width := by rw [width]; exact smallRadius.trans_lt (by norm_num)
  have oldError := residual i sign j w ρ column inOld primaryHeight window unit narrow
  have close : ‖(A.test i).ordinary.value w - (selected i).test.value w‖ ≤ δ := by
    calc
      _ ≤ Lordinary * ρ ^ q := oldError
      _ ≤ Lordinary * ρ := by
        exact mul_le_mul_of_nonneg_left
          (by simpa only [pow_one] using pow_le_pow_of_le_one ρnonnegative unit order) ordinaryNonnegative
      _ ≤ Lordinary * η := mul_le_mul_of_nonneg_left radius ordinaryNonnegative
      _ ≤ η * (Lordinary + 1) := by linarith [ηPositive.le]
      _ ≤ δ := radiusBudget
  have inStrip : w ∈ interpolationStrip 1 := window.trans_lt (smallRadius.trans_lt (by norm_num))
  have bg := (chartBound _ (strip i inStrip) _ close).2
  rw [(rooms.1 i).1 sign j w inOld l, norm_sub_rev]
  exact (norm_le_pi_norm _ l).trans
    (bg.trans ((mul_le_mul_of_nonneg_left oldError chartNonnegative).trans_eq (mul_assoc _ _ _).symm))

theorem chartTrial_background_comparison_on_room
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R₀ : PacketRequest (m + 1) n k b} {ι : Type}
    (A : ControlledPacketTests F b R₀ ι) (rooms : FixedChartRooms E A.test)
    (Q : OrdinaryInterpolationRequest n b)
    (realInside : ∀ t : Space n, complexify t ∈ Q.room.larger → t ∈ Metric.ball b E.radius)
    (width : Q.width = 1) (S : OrdinaryInterpolationScheme Q)
    (ω : VanishingModulus) (Lordinary : ℝ) (ordinaryNonnegative : 0 ≤ Lordinary)
    (q : ℕ) (order : 1 ≤ q) :
    ∃ (heightThreshold : RateThreshold (m + 1)) (compactRange : Set (ComplexSpace n)) (η L : ℝ),
      IsCompact compactRange ∧ compactRange ⊆ E.domain ∧ compactRange ⊆ Q.room.larger ∧
      0 < η ∧ 0 ≤ L ∧
      (∀ e ∈ heightThreshold.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ (points : ι → ℂ) (I : OrdinaryInterpolationFamilyInput S ι)
        (selected : ∀ i, LowerJetInterpolant Q (I.datum i) S.scale (I.bumpScale i) S.constant),
        I.small = ω → (∀ i, (I.datum i).anchor = (points i).re) →
        (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
        (∀ i, heightThreshold.Ready (A.test i).path (points i).re) →
        (∀ i sign j (w : ℂ) (ρ : ℝ), w.re = (points i).re →
          w ∈ ((A.test i).geometry.room sign j).domain →
          (4 / 3 : ℝ) * |(points i).im| ≤ ρ → |w.im| ≤ ρ → ρ ≤ 1 → ρ < Q.width →
          ‖(A.test i).ordinary.value w - (selected i).test.value w‖ ≤ Lordinary * ρ ^ q) →
        (∀ i, MapsTo (selected i).test.value (interpolationStrip 1) compactRange) ∧
        ∀ i sign j (w : ℂ) (ρ : ℝ), w.re = (points i).re →
          w ∈ ((A.test i).geometry.room sign j).domain →
          (4 / 3 : ℝ) * |(points i).im| ≤ ρ → |w.im| ≤ ρ → ρ ≤ η →
          ∀ l, ‖E.background ((selected i).test.value w) l -
            ((A.test i).geometry.determination sign j).background w l‖ ≤ L * ρ ^ q := by
  obtain ⟨range⟩ := chartInterpolationRange_exists E Q.room realInside
  obtain ⟨threshold, η, L, positive, nonnegative, supported, compare⟩ :=
    chartTrial_background_comparison_on_range E A rooms Q range width S ω Lordinary
      ordinaryNonnegative q order
  exact ⟨threshold, range.carrier, η, L, range.compact, range.chart, range.in_room,
    positive, nonnegative, supported, compare⟩

#print axioms chartTrial_background_comparison_on_range

#print axioms chartTrial_background_comparison_on_room

end Hilbert16.FramePolynomial.ChartRoomAssembly
