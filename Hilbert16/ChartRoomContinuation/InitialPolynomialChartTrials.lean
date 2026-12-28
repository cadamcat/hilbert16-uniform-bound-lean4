import Hilbert16.Blueprint.Controls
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
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialChartTrials
import Hilbert16.ChartRoomContinuation.InitialOrdinaryAffineFields
import Hilbert16.ChartRoomContinuation.InitialOrdinaryPolynomialSideSelection
import Hilbert16.ChartRoomContinuation.InitialOrdinarySelection
import Hilbert16.ChartRoomContinuation.InitialOrdinarySideSelection
import Hilbert16.ChartRoomContinuation.InitialPastHalfOriginalSide
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.ChartLocality
import Hilbert16.LocalElimination.Source.Pending.ChartReplay.InitialCore.Laws.RetainedInputRooms
import Hilbert16.TerminalAtlas.InitialChartCore
/-! # The common chart range for interpolation with polynomial side targets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.LocalElimination
  Hilbert16.InversePackets.DatumEstimates
open scoped Topology
open private chartTrial_background_comparison from Hilbert16.ChartRoomContinuation.InitialChartTrials

/-- The common compact range and background bound for the selector that
also matches the original side. Source `04-calculus.tex:46–57,695–745,751–817`. -/
theorem initialChartTrial_backgrounds_with_polynomial_side_targets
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
          (∀ i sign j, PastHalfOriginalSide (A.test i) (points i) sign j →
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
    initialAuxiliaryTrialSelection_with_polynomial_side_targets E A rooms H 0 room lower derivatives order μ floor half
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

#print axioms initialChartTrial_backgrounds_with_polynomial_side_targets

end Hilbert16.FramePolynomial.ChartRoomAssembly
