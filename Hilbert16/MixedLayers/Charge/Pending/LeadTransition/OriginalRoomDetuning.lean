import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Charge.Pending.JetIdentityCentralJetEq
import Hilbert16.MixedLayers.Charge.Pending.LeadTransition.VerticalRoom
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.PassageSetup
/-! # Signed real detunings in the central domain -/

noncomputable section

namespace Hilbert16.MixedLayers.ChargeLeadTransition

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
  Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- Inner comparable-clock membership makes both signed real detunings positive. -/
theorem signed_detunings_pos_of_central (X : MixedChargeChart G c₀ word A)
    {x : ComplexSpace (n + k)} (hx : x ∈ mixedCentralDomain X.passage X.data) :
    0 < X.passage.ratioRadius * ((X.data.point x).1.1).re +
        ((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1).re ∧
      0 < X.passage.ratioRadius * ((X.data.point x).1.1).re -
        ((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1).re := by
  have hdet : |((X.data.point x).1.2 - (c₀ : ℂ) * (X.data.point x).1.1).re| <
      X.passage.ratioRadius * ((X.data.point x).1.1).re := hx.2.1.2.2
  exact ⟨by linarith [(abs_lt.mp hdet).1], by linarith [(abs_lt.mp hdet).2]⟩

end Hilbert16.MixedLayers.ChargeLeadTransition
