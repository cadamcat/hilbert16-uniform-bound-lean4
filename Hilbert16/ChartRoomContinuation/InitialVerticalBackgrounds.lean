import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.InitialSampleBackgroundBounds
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.FlagPaths.TaylorPoly
import Hilbert16.FlagPaths.VertCalc
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.StripBackgrounds
import Hilbert16.TerminalAtlas.Pending.InitialChartData.ChartCap
/-! # Common vertical background jets on the selected chart strip -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.FlagPaths
  Hilbert16.InversePackets.DatumEstimates Hilbert16.TerminalAtlas

/-- The compact chart cap gives common vertical jet bounds on the half strip.
The bound is fixed before the interpolant, path, real column, and segment.
Source: `02-flags.tex:338–364,389–406`, `04-calculus.tex:46–57,751–786`. -/
theorem initialSelectedChart_verticalBackgroundBound_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) (J : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {N : ℕ} (ordinary : OrdinaryTest n b N) (P : FreePath F),
      ordinary.domain = interpolationStrip 1 →
      MapsTo ordinary.value (interpolationStrip 1) (initialChartClosedCap E) →
      (∀ u, P.start < u → ∀ j, (P.referenceBackground u j : ℂ) = E.background (ordinary.value u) j) →
      ∀ j u, P.start < u → VJ J B
        (fun v => E.background (ordinary.value ((u : ℂ) + Complex.I * v)) j) (Ioo (-(1 / 2)) (1 / 2)) := by
  obtain ⟨B, positive, controls⟩ := chartPath_controlledBackgrounds_of_compact_strip E
    (initialChartClosedCap_compact E) (initialChartClosedCap_subset E) J
  refine ⟨(J + 2) * B, by positivity, ?_⟩
  intro N ordinary P domain range reference j u past
  obtain ⟨bg, bgDomain, bgValue, _, bgBound⟩ := controls ordinary.value P
    (domain ▸ ordinary.holomorphic) range reference j
  intro w hw r hr hrJ
  have inside : (u : ℂ) + Complex.I * w ∈ bg.domain := by
    rw [bgDomain]
    exact ⟨by simpa using past, by simpa using abs_lt.mpr hw⟩
  have cmp := bg.comparison r hrJ u w inside
  have wOne : |w| ≤ 1 := (abs_lt.mpr hw).le.trans (by norm_num)
  have tail : |w| ^ (J + 1 - r) ≤ 1 := pow_le_one₀ (abs_nonneg _) wOne
  have taylor := norm_realJet_realTaylor_le J bg.reference u r wOne (C := bg.constant)
    (fun h hh => bg.real_jet_bound h (by omega) u ⟨w, inside⟩)
  have same : (fun v : ℝ => bg.value ((u : ℂ) + Complex.I * v)) =
      (fun v : ℝ => E.background (ordinary.value ((u : ℂ) + Complex.I * v)) j) := by
    rw [bgValue]
  rw [← realJet_eq_iteratedDeriv, ← same]
  have difference := norm_le_insert'
    (realJet r (fun v => bg.value ((u : ℂ) + Complex.I * v)) w)
    (realJet r (realTaylor J bg.reference u) w)
  calc
    _ ≤ ‖realJet r (fun v => bg.value ((u : ℂ) + Complex.I * v)) w -
          realJet r (realTaylor J bg.reference u) w‖ +
        ‖realJet r (realTaylor J bg.reference u) w‖ := by linarith only [difference]
    _ ≤ bg.constant * 1 + (J + 1) * bg.constant :=
      add_le_add (cmp.trans (mul_le_mul_of_nonneg_left tail bg.constant_positive.le)) taylor
    _ = (J + 2) * bg.constant := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bgBound (by positivity)

#print axioms initialSelectedChart_verticalBackgroundBound_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
