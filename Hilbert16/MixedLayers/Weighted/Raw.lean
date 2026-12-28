import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Raw functions of a weighted charge chart

Up to the leading node the raw functions are the central passage jets; after it, for a label of
nonnegative charge `ν`, the bin-weighted sum `∑_p ψ_p(|Z_k|) · extract(pres ν stage p)` of the
extractions of the presentations of the band's stage. On the open dyadic annulus `p` of `|Z_k|` only the
bins `p - 1, p, p + 1` have nonzero weights, so the weighted value is defined (and smooth) where these
three extractions are.

Source: `08-mixed.tex:1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- A lifted function with one representative per tag, given by a single smooth function on an open
domain. -/
def smoothLifted (T : Type) (d : ℕ) (U : Set (ComplexSpace d)) (f : ComplexSpace d → ℂ)
    (hopen : IsOpen U) (hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) f U) : LiftedFunction T d where
  Representative := T
  tag := fun t => t
  domain := fun _ => U
  domain_open := fun _ => hopen
  value := fun _ => f
  smooth := fun _ => hsmooth
  overlap := fun _ _ _ _ _ => rfl

namespace MixedWeightedChart

variable {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}
variable (X : MixedWeightedChart word A)

/-- The weighted value of a label after the leading node. -/
def weightedValue (ν : ℝ) (hν : 0 ≤ ν) (s : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (x : ComplexSpace (n + k)) : ℂ :=
  ∑ᶠ p : ℤ, (X.weight p x : ℂ) * (X.rawPres ν hν s p).extract j hj α x

/-- The open dyadic annulus `p` of the bin modulus over the chart domain. -/
def binAnnulus (p : ℤ) : Set (ComplexSpace (n + k)) :=
  {x | complexOrdinaryPart x ∈ X.extension.domain ∧ binModulus X.extension X.binNode x ∈ binOpen p}

/-- The domain of the weighted value: points of an annulus in the extraction domains of the three bins
meeting it. -/
def weightedDomain (ν : ℝ) (hν : 0 ≤ ν) (s : Bool) (j : ℕ) : Set (ComplexSpace (n + k)) :=
  ⋃ p : ℤ, X.binAnnulus p ∩ (X.rawPres ν hν s (p - 1)).extractDomain j ∩
    (X.rawPres ν hν s p).extractDomain j ∩ (X.rawPres ν hν s (p + 1)).extractDomain j

/-- The central lifted function. -/
def centralLifted : LiftedFunction (FlagLift F) (n + k) :=
  ExactZeroCharts.holomorphicLiftedFunction (FlagLift F) (n + k) X.centralDomain X.centralValue
    X.centralDomain_open X.central_analytic

end MixedWeightedChart

end Hilbert16.MixedLayers
