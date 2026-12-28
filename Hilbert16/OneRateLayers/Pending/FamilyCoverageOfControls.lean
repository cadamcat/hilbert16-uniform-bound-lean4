import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.PacketTestControls
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
/-! # Family coverage from common finite controls -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C} {J : FlagRawJet A word array E}

/- Fix the request, family and chart rooms. Obtain M, p and the modulus from
hcontrols before asking hcov for its threshold. Keep that threshold and its
allowed comparisons, and apply its pointwise clause to every family member
using the supplied controls and chart rooms. Source: 04-calculus.tex:46–70;
08-mixed.tex:1227–1238. -/
/-- Common finite controls chosen for a family before its threshold turn controlled-test
coverage into family coverage. -/
theorem ChartFamilyCoverage.of_controls (hm : 0 < m) (box : Set (ComplexSpace n))
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (J.toCore hm) R)
    (hcov : ChartControlledCoverage J hm box plan)
    (hcontrols : ∀ (R : PacketRequest m n k b) {ι : Type}
      (Tf : ControlledPacketTests F b (plan R).working ι),
      (∀ i, ChartTestRooms E (Tf.test i)) →
      ∃ (M : ℝ) (p : ℕ) (εm : VanishingModulus), ∀ i,
        Hilbert16.MixedLayers.PacketTestControls E.background box M p εm (Tf.test i)) :
    ChartFamilyCoverage J hm plan := by
  intro R ι Tf hrooms
  -- Common controls are fixed before the coverage threshold.
  obtain ⟨M, p, εm, hmem⟩ := hcontrols R Tf hrooms
  obtain ⟨H, hallowed, htest⟩ := hcov R M p εm
  refine ⟨H, hallowed, fun i => ?_⟩
  exact htest (Tf.test i) (hmem i) (hrooms i)

end Hilbert16.OneRateLayers
