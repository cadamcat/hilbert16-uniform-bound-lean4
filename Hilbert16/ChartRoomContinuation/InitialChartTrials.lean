import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.OrdinaryInterpolationFamilyInput
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OriginalTrialData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.ChartBackgroundLipschitz
import Hilbert16.ChartRoomContinuation.InitialCompactRange
import Hilbert16.ChartRoomContinuation.InitialOrdinaryAffineFields
import Hilbert16.ChartRoomContinuation.InitialOrdinarySelection
import Hilbert16.ChartRoomContinuation.InitialOrdinarySideSelection
import Hilbert16.ChartRoomContinuation.InitialSideTargetUnique
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FarStart
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputRooms
import Hilbert16.TerminalAtlas.InitialChartCore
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
private theorem chartTrial_background_comparison
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R₀ : PacketRequest (m + 1) n k b} {ι : Type}
    (A : ControlledPacketTests F b R₀ ι) (rooms : FixedChartRooms E A.test)
    (R : PacketRequest (m + 1) n k b) (Q : OrdinaryInterpolationRequest n b)
    (roomEq : Q.room = ((initialChartRetainedData C (Nat.succ_pos m) E).plan R).working.ordinary)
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
  let D := initialChartRetainedData C (Nat.succ_pos m) E
  have realInside (t : Space n) (inside : complexify t ∈ Q.room.larger) :
      t ∈ Metric.ball b E.radius := by
    apply D.ordinary_room R t
    change complexify t ∈ ((initialChartRetainedData C (Nat.succ_pos m) E).plan R).working.ordinary.larger
    rwa [← roomEq]
  obtain ⟨compactRange, compact, chart, larger, tolerance, tolerancePositive, compactBound⟩ :=
    chartInterpolation_compact_region_of_room E Q.room realInside
  obtain ⟨δ, Lchart, δPositive, chartNonnegative, chartBound⟩ :=
    chartBackground_lipschitz_near_compact E compact chart
  let factor := ((Q.matchOrder + 3 : ℕ) : ℝ) * S.constant
  have factorNonnegative : 0 ≤ factor := by
    dsimp [factor]
    exact mul_nonneg (Nat.cast_nonneg _) S.constant_positive.le
  have small : Tendsto (fun u => factor * ω.value u) atTop (𝓝 0) := by
    simpa only [mul_zero] using ω.tends_zero.const_mul factor
  obtain ⟨start, pastStart⟩ := eventually_atTop.mp (small.eventually (gt_mem_nhds tolerancePositive))
  obtain ⟨heightThreshold, heightShapes, heightReady⟩ := far_start_threshold A 0 start
  let η := min (1 / 2) (δ / (Lordinary + 1))
  have denominator : 0 < Lordinary + 1 := by linarith
  have ηPositive : 0 < η := lt_min (by norm_num) (div_pos δPositive denominator)
  have radiusBudget : η * (Lordinary + 1) ≤ δ :=
    (le_div_iff₀ denominator).mp (min_le_right _ _)
  refine ⟨heightThreshold, compactRange, η, Lchart * Lordinary, compact, chart, larger,
    ηPositive, mul_nonneg chartNonnegative ordinaryNonnegative, heightShapes, ?_⟩
  intro points I selected smallEq datum anchors ready residual
  have far (i : ι) : start ≤ (points i).re :=
    heightReady i (points i).re (anchors i) (ready i)
  have strip (i : ι) : MapsTo (selected i).test.value (interpolationStrip 1) compactRange := by
    intro z hz
    have amplitude : interpolationAmplitude (I.datum i) (I.bumpScale i) ≤ ω.value (points i).re := by
      simpa only [smallEq, datum i] using I.amplitude_bound i
    have budget : factor * interpolationAmplitude (I.datum i) (I.bumpScale i) < tolerance :=
      (mul_le_mul_of_nonneg_left amplitude factorNonnegative).trans_lt (pastStart _ (far i))
    have height : |z.im| < 1 := hz
    exact compactBound Q rfl S (I.datum i) (I.bumpScale i) (I.bump_positive i) (I.bump_le i)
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

/-- In the initial chart, the ordinary trial family has one compact chart
range and one background comparison bound, chosen before the samples.
Source: `04-calculus.tex:46–57,695–745,751–817`. -/
theorem initialChartTrial_backgrounds
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R₀ : PacketRequest (m + 1) n k b} {ι : Type}
    (A : ControlledPacketTests F b R₀ ι) (rooms : FixedChartRooms E A.test)
    (H : OrdinaryTaylorControl A R₀.taylorOrder) (R : PacketRequest (m + 1) n k b)
    (lower derivatives : ℕ) (order : lower + 6 ≤ R₀.taylorOrder) (μ : VanishingModulus) (floor : ℝ) :
    let D := initialChartRetainedData C (Nat.succ_pos m) E
    let room := (D.plan R).working.ordinary
    let Q := sourceAuxiliaryTrialRequest H room lower derivatives order
    ∃ (S : OrdinaryInterpolationScheme Q) (ω : VanishingModulus) (threshold : RateThreshold (m + 1))
      (compactRange : Set (ComplexSpace n)) (η L : ℝ),
      IsCompact compactRange ∧ compactRange ⊆ E.domain ∧ compactRange ⊆ room.larger ∧
      0 < η ∧ 0 ≤ L ∧
      (∀ e ∈ threshold.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ points : ι → ℂ,
        (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
        (∀ i j a, 0 < a → a ≤ R₀.taylorOrder →
          ‖realJet a (fun u => ((A.test i).ordinary.real_reference u j : ℂ)) (points i).re‖ ≤ μ.value (points i).re) →
        (∀ i, threshold.Ready (A.test i).path (points i).re) →
        (∀ i, (points i).im ≠ 0) →
        (∀ i, ∃ sign j, points i ∈ ((A.test i).geometry.room sign j).domain) →
        (∀ i, (fun j => ((A.test i).ordinary.real_reference (points i).re j : ℂ)) ∈ room.smaller) →
        ∃ (I : OrdinaryInterpolationFamilyInput S ι) (selected : ∀ i,
            LowerJetInterpolant Q (I.datum i) S.scale (I.bumpScale i) S.constant),
          I.small = ω ∧ (∀ i, floor ≤ (points i).re) ∧
          (∀ i, (I.datum i).anchor = (points i).re ∧ (I.datum i).height = (points i).im ∧
            (I.datum i).target = (A.test i).ordinary.value (points i) ∧
            ∀ a, a ≤ lower → (I.datum i).jet a = (A.test i).ordinary.sourceJet a (points i).re) ∧
          (∀ i sign j, InLowerGoodHalf (A.test i) (points i) sign j →
            let w := atHeight sign (points i).re (((A.test i).geometry.room sign j).good (points i).re)
            (selected i).test.value w = (A.test i).ordinary.value w) ∧
          (∀ i, MapsTo (selected i).test.value (interpolationStrip 1) compactRange) ∧
          ∀ i sign j (w : ℂ) (ρ : ℝ), w.re = (points i).re →
            w ∈ ((A.test i).geometry.room sign j).domain →
            (4 / 3 : ℝ) * |(points i).im| ≤ ρ → |w.im| ≤ ρ → ρ ≤ η →
            ∀ l, ‖E.background ((selected i).test.value w) l -
              ((A.test i).geometry.determination sign j).background w l‖ ≤ L * ρ ^ (Q.errorOrder - 3) := by
  let D := initialChartRetainedData C (Nat.succ_pos m) E
  let room := (D.plan R).working.ordinary
  let Q := sourceAuxiliaryTrialRequest H room lower derivatives order
  obtain ⟨S, ω, selectThreshold, Lordinary, ordinaryNonnegative, selectShapes, select⟩ :=
    initialAuxiliaryTrialSelection_on_vertical_window E A rooms H 0 room lower derivatives order μ floor
  have errorOrder : Q.errorOrder = R₀.taylorOrder + 1 := rfl
  obtain ⟨heightThreshold, compactRange, η, L, compact, chart, larger, ηPositive, Lnonnegative,
      heightShapes, lift⟩ :=
    chartTrial_background_comparison E A rooms R Q rfl rfl S ω Lordinary ordinaryNonnegative
      (Q.errorOrder - 3) (by omega)
  let threshold : RateThreshold (m + 1) :=
    ⟨selectThreshold.comparisons ++ heightThreshold.comparisons⟩
  have shapes : ∀ e ∈ threshold.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e mem
    rcases List.mem_append.mp mem with left | right
    · exact selectShapes e left
    · exact heightShapes e right
  refine ⟨S, ω, threshold, compactRange, η, L, compact, chart, larger, ηPositive, Lnonnegative, shapes, ?_⟩
  intro points anchors jets ready nonreal inRooms realRoom
  have selectReady (i : ι) : selectThreshold.Ready (A.test i).path (points i).re :=
    fun e mem => ready i e (List.mem_append_left _ mem)
  have heightReady (i : ι) : heightThreshold.Ready (A.test i).path (points i).re :=
    fun e mem => ready i e (List.mem_append_right _ mem)
  obtain ⟨I, selected, smallEq, late, datum, good, residual⟩ :=
    select points anchors jets selectReady nonreal inRooms realRoom
  have ⟨strip, background⟩ :=
    lift points I selected smallEq (fun i => (datum i).1) anchors heightReady
      (fun i sign j w ρ => residual i sign j (w := w) (ρ := ρ))
  exact ⟨I, selected, smallEq, late, datum, good, strip, background⟩

/-- The common compact range and background bound for the selector that
also matches the original side. Source `04-calculus.tex:46–57,695–745,751–817`. -/
theorem initialChartTrial_backgrounds_with_side_targets
    {m n k : ℕ} {F : FlagSignature (m + 1) k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R₀ : PacketRequest (m + 1) n k b} {ι : Type}
    (A : ControlledPacketTests F b R₀ ι) (rooms : FixedChartRooms E A.test)
    (H : OrdinaryTaylorControl A R₀.taylorOrder) (R : PacketRequest (m + 1) n k b)
    (lower derivatives : ℕ) (order : lower + 10 ≤ R₀.taylorOrder) (μ : VanishingModulus) (floor : ℝ)
    (half : ∀ i j, (A.test i).geometry.epsilon j ≤ 1 / 2) :
    let D := initialChartRetainedData C (Nat.succ_pos m) E
    let room := (D.plan R).working.ordinary
    let Q := sourceAuxiliaryTrialRequest H room lower derivatives (by omega)
    ∃ (S : OrdinaryInterpolationScheme Q) (ω : VanishingModulus) (threshold : RateThreshold (m + 1))
      (compactRange : Set (ComplexSpace n)) (η L : ℝ),
      IsCompact compactRange ∧ compactRange ⊆ E.domain ∧ compactRange ⊆ room.larger ∧
      0 < η ∧ 0 ≤ L ∧
      (∀ e ∈ threshold.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ points : ι → ℂ,
        (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
        (∀ i j a, 0 < a → a ≤ R₀.taylorOrder →
          ‖realJet a (fun u => ((A.test i).ordinary.real_reference u j : ℂ)) (points i).re‖ ≤ μ.value (points i).re) →
        (∀ i, threshold.Ready (A.test i).path (points i).re) →
        (∀ i, (points i).im ≠ 0) →
        (∀ i, ∃ sign j, points i ∈ ((A.test i).geometry.room sign j).domain) →
        (∀ i, (fun j => ((A.test i).ordinary.real_reference (points i).re j : ℂ)) ∈ room.smaller) →
        ∃ (I : OrdinaryInterpolationFamilyInput S ι) (selected : ∀ i,
            LowerJetInterpolant Q (I.datum i) S.scale (I.bumpScale i) S.constant),
          I.small = ω ∧ (∀ i, floor ≤ (points i).re) ∧
          (∀ i, (I.datum i).anchor = (points i).re ∧ (I.datum i).height = (points i).im ∧
            (I.datum i).target = (A.test i).ordinary.value (points i) ∧
            ∀ a, a ≤ lower → (I.datum i).jet a = (A.test i).ordinary.sourceJet a (points i).re) ∧
          (∀ i sign j, InLowerGoodHalf (A.test i) (points i) sign j →
            let w := atHeight sign (points i).re (((A.test i).geometry.room sign j).good (points i).re)
            (selected i).test.value w = (A.test i).ordinary.value w) ∧
          (∀ i sign j, NearOriginalSide (A.test i) (points i) sign j →
            let w := atHeight sign (points i).re (((A.test i).geometry.room sign j).side (points i).re)
            (selected i).test.value w = (A.test i).ordinary.value w) ∧
          (∀ i, PreservesOrdinaryAffineEquations b (A.test i).ordinary.value (selected i).test.value) ∧
          (∀ i, MapsTo (selected i).test.value (interpolationStrip 1) compactRange) ∧
          ∀ i sign j (w : ℂ) (ρ : ℝ), w.re = (points i).re →
            w ∈ ((A.test i).geometry.room sign j).domain →
            (4 / 3 : ℝ) * |(points i).im| ≤ ρ → |w.im| ≤ ρ → ρ ≤ η →
            ∀ l, ‖E.background ((selected i).test.value w) l -
              ((A.test i).geometry.determination sign j).background w l‖ ≤ L * ρ ^ (Q.errorOrder - 7) := by
  let D := initialChartRetainedData C (Nat.succ_pos m) E
  let room := (D.plan R).working.ordinary
  let Q := sourceAuxiliaryTrialRequest H room lower derivatives (by omega)
  let S := auxiliaryTrialScheme Q
  obtain ⟨ω, selectThreshold, Lordinary, ordinaryNonnegative, selectShapes, select⟩ :=
    initialAuxiliaryTrialSelection_with_side_targets E A rooms H 0 room lower derivatives order μ floor half
  have errorOrder : Q.errorOrder = R₀.taylorOrder + 1 := rfl
  obtain ⟨heightThreshold, compactRange, η, L, compact, chart, larger, ηPositive, Lnonnegative,
      heightShapes, lift⟩ :=
    chartTrial_background_comparison E A rooms R Q rfl rfl S ω Lordinary ordinaryNonnegative
      (Q.errorOrder - 7) (by omega)
  let threshold : RateThreshold (m + 1) :=
    ⟨selectThreshold.comparisons ++ heightThreshold.comparisons⟩
  have shapes : ∀ e ∈ threshold.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e mem
    rcases List.mem_append.mp mem with left | right
    · exact selectShapes e left
    · exact heightShapes e right
  refine ⟨S, ω, threshold, compactRange, η, L, compact, chart, larger, ηPositive, Lnonnegative, shapes, ?_⟩
  intro points anchors jets ready nonreal inRooms realRoom
  have selectReady (i : ι) : selectThreshold.Ready (A.test i).path (points i).re :=
    fun e mem => ready i e (List.mem_append_left _ mem)
  have heightReady (i : ι) : heightThreshold.Ready (A.test i).path (points i).re :=
    fun e mem => ready i e (List.mem_append_right _ mem)
  obtain ⟨I, selected, smallEq, late, datum, good, side, rows, residual⟩ :=
    select points anchors jets selectReady nonreal inRooms realRoom
  have ⟨strip, background⟩ :=
    lift points I selected smallEq (fun i => (datum i).1) anchors heightReady
      (fun i sign j w ρ => residual i sign j (w := w) (ρ := ρ))
  exact ⟨I, selected, smallEq, late, datum, good, side, rows, strip, background⟩

#print axioms initialChartTrial_backgrounds
#print axioms initialChartTrial_backgrounds_with_side_targets

end Hilbert16.FramePolynomial.ChartRoomAssembly
