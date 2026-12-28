import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.StartRestrictedGeometry
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
/-! # Coverage after moving the room starts -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C} {J : FlagRawJet A word array E}

/- A new window point is an old window point once the anchor moves no earlier; new owner
regions lie in the old ones, so the main demand passes back. Apply the old coverage and keep
its representative, rewriting its tag by h.path and its domain membership by h.input.
Source: 03-separation.tex:91–147; 04-calculus.tex:46–77,90–158. -/
/-- Coverage is preserved when only the room starts are cut and the working anchor moves
no earlier. -/
theorem ChartCovered.of_startRestriction
    {R : PacketRequest m n k b} {T U : PacketTest F n b R} {s anchor : ℝ}
    {H : RateThreshold m} (h : PacketTestStartRestriction T U s anchor)
    (hanchor : T.workingAnchor ≤ anchor)
    (hcov : ChartCovered J T H) : ChartCovered J U H := by
  intro sign α z hwin hdem
  have hwinT : T.InWindow H z.re := by
    refine ⟨?_, ?_⟩
    · have h1 := hwin.1
      rw [h.anchor] at h1
      linarith
    · have h2 := hwin.2
      rw [h.path] at h2
      exact h2
  obtain ⟨r, htag, hin⟩ := hcov sign α z hwinT
    (PacketTest.mainDemandAt_mono (fun sign j r => h.ownerRegion_subset sign j r) hdem)
  refine ⟨r, ?_, ?_⟩
  · rw [h.path]
    exact htag
  · rw [h.input]
    exact hin

end Hilbert16.OneRateLayers
