import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ExactZeroCharts.CentralLift
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageAnalytic
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageOpen
/-!
# Definitions for the raw atlas of a layer jet

The complex clock of a flag map is its primary combination of complex flag
scales plus the holomorphic extension of its ordinary remainder; the complex
bounded arguments are the holomorphic extensions of the bounded arguments,
read through the complexified layout. On the passage domain the central
function is the complex jet of the passage output along the ambient word.
Terminal labels carry holomorphic representatives of their coefficient germs,
absent children are zero.

Source: `07-regular.tex:62–136,433–509`; `04-calculus.tex:90–158`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The coefficient vector of a clock expression (zero for an ordinary clock). -/
def clockCoefficients {r : ℕ} {primary : Fin r → PrimaryCombination D} :
    ClockExpression D r primary → Space m
  | .primary i => (primary i).coefficient
  | .ordinary _ => 0

/-- The ordinary remainder of a clock expression. -/
def clockOrdinaryPart {r : ℕ} {primary : Fin r → PrimaryCombination D} :
    ClockExpression D r primary → Space n → ℝ
  | .primary i => (primary i).ordinary.value
  | .ordinary v => v.value

/-- The complex clock: the clock coefficients times the complex flag scales,
plus the holomorphic extension of the ordinary remainder. -/
def flagComplexClock (E : FlagChartExtension D) {r : ℕ} {primary : Fin r → PrimaryCombination D}
    (c : ClockExpression D r primary) (o : FlagOrdinaryExtension E (clockOrdinaryPart c))
    (x : ComplexSpace (n + k)) : ℂ :=
  ∑ l, (clockCoefficients c l : ℂ) * flagScales E x l + o.value (complexOrdinaryPart x)

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {a : ℕ} {K : ScalarKernel a}

/-- The complexified clock and bounded components of an ambient direction. -/
def layerDirection (v : LayerArguments S.left.count S.right.count S.ordinaryDimension) :
    ℂ × LayerBoundedPoint S :=
  ((v.1 : ℂ), layerBoundedDirection v)

/-- The complexified layout of a complex ambient argument. -/
def layerComplexLayout (C : LayerCertificate K S) (y : ComplexSpace a) : ℂ × LayerBoundedPoint S :=
  ∑ j, y j • layerDirection (C.layout (Pi.single j 1))

/-- The complex jet of the passage output along an ambient word, in the
complexified layout directions (outermost letter last applied). -/
def layerComplexJet (Φ : LayerComplexPassage B) (C : LayerCertificate K S) :
    List (Fin a) → ℂ × LayerBoundedPoint S → ℂ
  | [] => Function.uncurry Φ.output
  | j :: rest => fun p =>
      fderiv ℂ (layerComplexJet Φ C rest) p (layerDirection (C.layout (Pi.single j 1)))

/-- The holomorphic ordinary data of a layer flag map: its clock remainder and
its bounded arguments, extended near the closed ordinary ball. -/
structure LayerChartData {C : LayerCertificate K S} (A : PrimitiveFlagMap (.layer S C) D)
    (E : FlagChartExtension D) where
  clock : FlagOrdinaryExtension E (clockOrdinaryPart (A.clockExpression 0))
  bounded : ∀ j : Fin a, FlagOrdinaryExtension E (fun t => A.boundedArguments t j)

namespace LayerChartData

variable {C : LayerCertificate K S} {A : PrimitiveFlagMap (.layer S C) D} {E : FlagChartExtension D}

/-- The common complex ordinary domain of the chart data. -/
def ordinaryDomain (Y : LayerChartData A E) : Set (ComplexSpace n) :=
  E.domain ∩ Y.clock.domain ∩ ⋂ j, (Y.bounded j).domain

/-- The complex passage point of a complex independent point. -/
def point (Y : LayerChartData A E) (x : ComplexSpace (n + k)) : ℂ × LayerBoundedPoint S :=
  (flagComplexClock E (A.clockExpression 0) Y.clock x,
    (layerComplexLayout C (fun j => (Y.bounded j).value (complexOrdinaryPart x))).2)

end LayerChartData

/-- The domain of the continued passage. -/
def layerPassageDomain (Φ : LayerComplexPassage B) : Set (ℂ × LayerBoundedPoint S) :=
  clockSector Φ.sectorThreshold Φ.sectorSlope ×ˢ
    layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)

/-- The passage points of the central labels: the clock sector times the `3/2` box, which lies with positive
distance inside the passage domain, where the jets of the continued passage are bounded
(`LayerComplexPassage.exists_jet_bound`). Source: `04-calculus.tex:46–53` (the request's box lies with positive
distance in the labels' argument domains). -/
def layerCentralPassageDomain (Φ : LayerComplexPassage B) : Set (ℂ × LayerBoundedPoint S) :=
  clockSector Φ.sectorThreshold Φ.sectorSlope ×ˢ
    layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius)

theorem layerCentralPassageDomain_subset (Φ : LayerComplexPassage B) :
    layerCentralPassageDomain Φ ⊆ layerPassageDomain Φ := by
  rintro p ⟨hs, h1, h2, h3, h4⟩
  exact ⟨hs, by linarith [B.amplitude_positive], by linarith [B.amplitude_positive],
    by linarith [B.input_positive], by linarith [B.parameter_positive]⟩

/-- The domain of the central function: ordinary part in the data's domain and
passage point in the central passage domain. -/
def layerCentralDomain (Φ : LayerComplexPassage B) {C : LayerCertificate K S}
    {A : PrimitiveFlagMap (.layer S C) D} {E : FlagChartExtension D} (Y : LayerChartData A E) :
    Set (ComplexSpace (n + k)) :=
  {x | complexOrdinaryPart x ∈ Y.ordinaryDomain ∧ Y.point x ∈ layerCentralPassageDomain Φ}

/-- The label's last entry is not a child of its prefix. -/
def labelAbsent (T : PacketTree m n b) (sign : Bool) (α : PacketLabel m) : Prop :=
  ∃ (j : Fin m) (h : j.val + 1 = α.1.val),
    α.2 ⟨j.val, by omega⟩ ∉ T.children sign j (fun i => α.2 ⟨i.val, by omega⟩)

/-- The exponent tuple of a terminal label. -/
def leafExponent (α : PacketLabel m) (h : α.1 = Fin.last m) : Space m :=
  fun i => α.2 ⟨i.val, by rw [h]; exact i.isLt⟩

/-- A holomorphic representative of an ordinary coefficient, as a function of
the ordinary part. -/
def ordinaryCoefficientLift {g : ComplexOrdinaryGerm b} (c : OrdinaryCoefficient n b g)
    (Tag : Type) : LiftedFunction Tag (n + k) :=
  ExactZeroCharts.holomorphicLiftedFunction Tag (n + k) {x | complexOrdinaryPart x ∈ c.domain}
    (fun x => c.value (complexOrdinaryPart x)) (isOpen_complexOrdinaryPreimage c.domain_open)
    (analyticOnNhd_comp_complexOrdinaryPart c.analytic)

/-- The zero lifted function. -/
def zeroLifted (Tag : Type) (d : ℕ) : LiftedFunction Tag d :=
  ExactZeroCharts.holomorphicLiftedFunction Tag d univ (fun _ => 0) isOpen_univ analyticOnNhd_const

end Hilbert16.OneRateLayers
