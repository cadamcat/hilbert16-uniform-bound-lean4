import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.StripBackgrounds
/-! # Real background jets on a selected chart path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.InversePackets.DatumEstimates

/-- A compact range for the selected ordinary interpolant bounds every
fixed finite order of real background jets on the forward ray, with one
constant for the finitely many chart backgrounds.
Source: `02-flags.tex:338–364,419–424`, `04-calculus.tex:746–786`. -/
theorem interpolatedPath_background_jet_bound
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (I : InterpolatedMember E t) (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (l : Fin m) (r : ℕ), r ≤ N + 1 →
      ∀ u, t.path.start < u →
        |iteratedDeriv r (fun v => t.path.referenceBackground v l) u| ≤ B := by
  have domain : I.formula.test.domain = interpolationStrip 1 :=
    I.formula.domain.trans (congrArg interpolationStrip I.strip_width)
  have analytic : AnalyticOnNhd ℂ I.formula.test.value (interpolationStrip 1) :=
    domain ▸ I.formula.test.holomorphic
  obtain ⟨B, positive, controls⟩ :=
    chartPath_controlledBackgrounds_of_compact_strip E I.compact I.chart N
  refine ⟨B, positive, fun l r hr u hu => ?_⟩
  obtain ⟨bg, bgDomain, _, bgReference, bound⟩ :=
    controls I.formula.test.value t.path analytic I.maps I.reference l
  let β (v : ℝ) := t.path.referenceBackground v l
  have smooth : Smooth β := fun a =>
    (contDiff_pi.mp t.path.referenceBackground_smooth l).of_le (by exact_mod_cast le_top)
  have ref : bg.reference = fun v => (β v : ℂ) := funext bgReference
  have jet := bg.real_jet_bound r hr u ⟨0, by rw [bgDomain]; simpa using hu⟩
  rw [ref, realJet_eq_iteratedDeriv, norm_iteratedDeriv_ofReal smooth] at jet
  exact jet.trans bound

#print axioms interpolatedPath_background_jet_bound

end Hilbert16.FramePolynomial.ChartRoomAssembly
