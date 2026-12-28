import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.StripBackgrounds
/-! # Real background bounds on compact ranges of selected chart tests -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.FlagPaths Hilbert16.InversePackets.DatumEstimates

/-- One compact range of the ordinary interpolants gives one bound for all
real background derivatives through the requested order. The range and
the bound can be chosen before the samples.
Source: `02-flags.tex:338–364`, `04-calculus.tex:46–57,751–786`. -/
theorem selectedChart_realBackgroundBound_of_compact_range
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
    (E : FlagChartExtension C) {range : Set (ComplexSpace n)}
    (compact : IsCompact range) (chart : range ⊆ E.domain) (J : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {N : ℕ} (ordinary : OrdinaryTest n b N) (P : FreePath F),
      ordinary.domain = interpolationStrip 1 →
      Set.MapsTo ordinary.value (interpolationStrip 1) range →
      (∀ u, P.start < u → ∀ j, (P.referenceBackground u j : ℂ) = E.background (ordinary.value u) j) →
      ∀ j a u, a ≤ J + 1 → P.start < u →
        |iteratedDeriv a (fun v => P.referenceBackground v j) u| ≤ B := by
  obtain ⟨B, positive, controls⟩ := chartPath_controlledBackgrounds_of_compact_strip E compact chart J
  refine ⟨B, positive, ?_⟩
  intro N ordinary P domain values reference j a u order past
  obtain ⟨bg, bgDomain, _, bgReference, bgBound⟩ := controls ordinary.value P
    (domain ▸ ordinary.holomorphic) values reference j
  have atReal : ∃ v : ℝ, (u : ℂ) + Complex.I * v ∈ bg.domain := by
    refine ⟨0, ?_⟩
    rw [bgDomain]
    simpa using past
  have smooth : Smooth (fun v => P.referenceBackground v j) := fun r =>
    (contDiff_pi.mp P.referenceBackground_smooth j).of_le (by exact_mod_cast le_top)
  have bound := (bg.real_jet_bound a order u atReal).trans bgBound
  rwa [funext bgReference, realJet_eq_iteratedDeriv, norm_iteratedDeriv_ofReal smooth] at bound

#print axioms selectedChart_realBackgroundBound_of_compact_range

end Hilbert16.FramePolynomial.ChartRoomAssembly
