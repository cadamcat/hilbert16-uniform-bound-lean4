import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialChartVerticalSegments
import Hilbert16.ChartRoomContinuation.InitialFreeInputJetsOfChart
import Hilbert16.ChartRoomContinuation.InitialFreeVerticalPolynomial
import Hilbert16.ChartRoomContinuation.InitialVerticalAngularErrors
import Hilbert16.ChartRoomContinuation.InitialVerticalJetColumns
import Hilbert16.ChartRoomContinuation.InitialVerticalLogGapJets
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.FlagPaths.VertCalc
/-! # The common vertical and free-input controls of selected columns -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths

/-- The selected chart's second vertical jets and the finite horizontal
free-input jets have common estimates. All constants are chosen before
the selected member and its real column.
Source: `02-flags.tex:338–424,426–492` and `04-calculus.tex:46–57`. -/
theorem initialVerticalControls_exists {m k : ℕ} {F : FlagSignature m k}
    (V : FlagSequence F) (fraction : Fin m → ℝ)
    (fractionBounds : ∀ i, 0 < fraction i ∧ fraction i ≤ 1) {J M : ℝ}
    (realCap : 0 ≤ J) (backgroundCap : 0 ≤ M) (p N : ℕ) :
    ∃ (C floor U : ℝ) (power : ℕ), 0 ≤ C ∧ 1 ≤ floor ∧
      ∀ (P : FreePath F) (D : BandDetermination P) (u : ℝ), U ≤ u →
        InitialVerticalJetColumn P D u J M p fraction →
        (∀ l, floor ≤ P.referenceLog l u) →
        (∀ l s, l < s → floor ≤ P.referenceLog l u - P.referenceLog s u) →
        (∀ l s, l < s → (P.referenceLog l u - P.referenceLog s u) / 2 ≤ P.rate l u - P.rate s u) →
        let L := fun i => initialVerticalLog D i u
        let W := fun i => initialVerticalSegment P i u
        (∀ i, VJ 2 (C * P.referenceLog i u * plog power (P.referenceLog i u)) (L i) (W i)) ∧
        (∀ i l, i < l → VJ 2 (C * (P.referenceLog i u - P.referenceLog l u) *
          plog power (P.referenceLog i u - P.referenceLog l u))
            (fun v => L i v - L l v) (W i)) ∧
        ∀ (j : Fin m) (a : Fin k) (r : ℕ) (w : ℝ), j ≤ F.freeNode a → r ≤ N → w ∈ W j →
          ‖realJet r (fun v => Complex.exp (P.freeLog ((v : ℂ) + Complex.I * w) a)) u‖ ≤
            Real.exp (3 * P.referenceLog (F.freeNode a) u) := by
  obtain ⟨C, lowFloor, power, nonnegative, lowOne, low⟩ :=
    initialVerticalLogGap_jets_exists V fraction fractionBounds realCap backgroundCap p
  let order := max 1 N
  obtain ⟨B, highFloor, q, BNonnegative, _, high⟩ :=
    initialFreeVertical_polynomial_exists F realCap nonnegative order p power (le_max_left _ _)
  obtain ⟨jetFloor, jet⟩ := initialFreeInput_jets_of_chart_vertical_exists BNonnegative order q
  obtain ⟨ω, angular⟩ := initialVerticalAngular_errors_exists nonnegative power
  obtain ⟨U, late⟩ := eventually_atTop.mp (ω.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  let floor := max lowFloor (max highFloor (max 1 jetFloor))
  have lowLe : lowFloor ≤ floor := le_max_left _ _
  have highLe : highFloor ≤ floor := (le_max_left _ _).trans (le_max_right _ _)
  have jetLe : max 1 jetFloor ≤ floor := (le_max_right _ _).trans (le_max_right _ _)
  have one := lowOne.trans lowLe
  refine ⟨C, floor, U, power, nonnegative, one, ?_⟩
  intro P D u after column logs gaps gapRates L W
  obtain ⟨nodes, orderedGaps⟩ := low P D u column (fun l => lowLe.trans (logs l))
    (fun l s ls => lowLe.trans (gaps l s ls))
  have polynomial := high P D u M fraction column (fun l => highLe.trans (logs l))
    (fun l s ls => highLe.trans (gaps l s ls)) nodes
  have real (a : Fin k) (w : ℝ) (hw : w ∈ W (F.freeNode a)) :
      (L (F.freeNode a) w).re ≤ P.referenceLog (F.freeNode a) u + 1 := by
    have err := (angular P D u J M p fraction column (fun i => one.trans (logs i))
      (fun i j ij => ⟨one.trans (gaps i j ij), gapRates i j ij⟩) nodes orderedGaps (F.freeNode a) w hw).1
    have bound := (abs_le.mp err).2
    linarith only [bound, (late u after).le]
  refine ⟨nodes, orderedGaps, ?_⟩
  intro j a r w ja rN hw
  exact jet P D u J M p fraction column (fun l => jetLe.trans (logs l)) polynomial real
    j a r w ja (rN.trans (le_max_right _ _)) hw

#print axioms initialVerticalControls_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
