import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Hilbert16.Separation.ComplexCorrectionPackage
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
import Hilbert16.PackageProofs.WeightedMaximum.BandAngles
import Hilbert16.PackageProofs.WeightedMaximum.NamedPieces

/-!
# `Hilbert16.Blueprint.FlagCalculus.WeightedMaximum`, part 1

Lines 25–186 of `Hilbert16.Blueprint.FlagCalculus.WeightedMaximum`, split so that the modules of the development form an acyclic import graph.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter MeasureTheory
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

def leftProxyHeights (B : CoupledProxyFamily G) (i : ι) (left : ℝ) : Set ℝ :=
  {x | ∃ z ∈ closure (B.domain i), z.re = left ∧ x = B.x i z}

/-- A safe left column is chosen individually, within the available fixed
backstep, before weighting. It supplies a bound on the entire column.
Source: 03-separation.tex:807–817,825–832,888–898. -/
structure CoupledLeftColumns (G : CoupledFamily A E p ell) (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) where
  column : ι → ℝ
  backstep : ∀ i, (A.test i).workingAnchor - R.backstep ≤ column i
  /-- The cut lies beyond the left endpoint required for the coupled growth estimate.
  See 03-separation.tex:149–172,435–448,1380–1392. -/
  commonStart_backstep : ∀ i,
    (A.test i).workingAnchor - R.backstep + growth.backstep ≤ column i
  before_anchor : ∀ i, column i ≤ (A.test i).workingAnchor
  /-- The holomorphic proxy gauge is regular on the chosen cut, including
  its frontier. Source: 03-separation.tex:43–53,321–433,825–848. -/
  barrier_regular : ∀ i, DiffContOnCl ℂ (B.barrier i)
    (B.domain i ∩ {w : ℂ | column i < w.re})
  reference_backstep : ∀ i, 4 * (A.test i).path.referenceLog p (column i) ≤
    (A.test i).path.referenceLog p (A.test i).workingAnchor
  ready_forward : ∀ i u, column i ≤ u → growth.far.threshold.Ready (A.test i).path u
  safe_growth : ∀ i z, z ∈ closure (B.domain i) → z.re = column i →
    logPlusNorm (B.value i z) ≤ growth.constant * (B.scale i p z).re
  heights_bounded : ∀ i, BddAbove (leftProxyHeights B i (column i))
  heights_nonempty : ∀ i, (leftProxyHeights B i (column i)).Nonempty
  height_nonnegative : ∀ i, 0 ≤ sSup (leftProxyHeights B i (column i))
  frontier : ∀ i z,
    z ∈ frontier (B.domain i ∩ {w | column i < w.re}) → z.re = column i ∨ B.x i z = 0

/-- Arbitrary-order real decay on each path. Neither its constants nor its
starting times are uniform over orders or over the members of the family.
Source: 03-separation.tex:799–806. -/
def PreliminaryCoupledDecay (G : CoupledFamily A E p ell) (B : CoupledProxyFamily G) : Prop :=
  ∀ i (N : ℝ), 0 < N → ∃ M start : ℝ, 0 < M ∧ ∀ u : ℝ, start ≤ u →
    (u : ℂ) ∈ B.domain i →
    ‖B.value i u‖ ≤ M * Real.exp (-N * (A.test i).path.scale p u)

/-- Source heights retain the spare half-cost. The inserted zero makes the
supremum nonnegative once boundedness has been proved. -/
def weightedSourceHeights (B : CoupledProxyFamily G) (i : ι)
    (left H c : ℝ) : Set ℝ :=
  {0} ∪ {v | ∃ (sign : Bool) (q : Fin (G.packet i sign).sourceCount) (z : ℂ),
    z ∈ coupledDomain (B.narrowing i).geometry sign p ∧ left < z.re ∧
    ((G.packet i sign).source q).value z ≠ 0 ∧
    v = H * B.x i z - c / 2 * ((G.packet i sign).source q).cost z}

def coupledWeightedValue (B : CoupledProxyFamily G) (i : ι) (H D : ℝ) (z : ℂ) : ℂ :=
  B.value i z * Complex.exp ((H : ℂ) * B.barrier i z - (D : ℂ) * B.scale i p z)

/-- The actual anti-Cauchy–Riemann defect, extended by zero outside the cut
full domain. With this convention its area correction has factor I/2. -/
def coupledWeightedSource (B : CoupledProxyFamily G) (i : ι)
    (left H D : ℝ) : ℂ → ℂ :=
  (B.domain i ∩ {w | left < w.re}).indicator (fun z =>
    fderiv ℝ (coupledWeightedValue B i H D) z Complex.I -
      Complex.I * fderiv ℝ (coupledWeightedValue B i H D) z 1)

/-- The norm form of the weighted logarithmic inequality also includes zeros
of the actual function. All displayed constants precede the weight H.
Source: 03-separation.tex:799–899,1396–1407. -/
structure WeightedCoupledEstimate (G : CoupledFamily A E p ell) (B : CoupledProxyFamily G)
    {growth : CoupledProxyGrowth G B} (L : CoupledLeftColumns G B growth) where
  growthCoefficient : ℝ
  growthCoefficient_positive : 0 < growthCoefficient
  additiveConstant : ℝ
  additiveConstant_nonnegative : 0 ≤ additiveConstant
  precision : ℝ
  precision_positive : 0 < precision
  precision_le : precision ≤ G.sourcePrecision
  correctionConstant : ℝ
  correctionConstant_positive : 0 < correctionConstant
  source_heights_bounded : ∀ i H, 0 < H →
    BddAbove (weightedSourceHeights B i (L.column i) H precision)
  source_integrable : ∀ i H, 0 < H →
    Integrable (coupledWeightedSource B i (L.column i) H growthCoefficient)
  correction_bound : ∀ i H, 0 < H → ∀ z : ℂ,
    ‖(Complex.I / 2) * Separation.areaCauchyTransform
      (coupledWeightedSource B i (L.column i) H growthCoefficient) z‖ ≤
      correctionConstant * Real.exp (sSup (weightedSourceHeights B i (L.column i) H precision))
  corrected_holomorphic : ∀ i H, 0 < H →
    DifferentiableOn ℂ (fun z => coupledWeightedValue B i H growthCoefficient z -
      (Complex.I / 2) * Separation.areaCauchyTransform
        (coupledWeightedSource B i (L.column i) H growthCoefficient) z)
      (B.domain i ∩ {w | L.column i < w.re})
  bound : ∀ i H, 0 < H → ∀ z ∈ B.domain i, L.column i < z.re →
    ‖B.value i z‖ ≤ Real.exp (additiveConstant + growthCoefficient * (B.scale i p z).re +
      max (H * sSup (leftProxyHeights B i (L.column i)))
        (sSup (weightedSourceHeights B i (L.column i) H precision)) - H * B.x i z)
  root_zero : p.val = 0 → ∀ i z, z ∈ B.domain i → L.column i < z.re →
    sSup (leftProxyHeights B i (L.column i)) < B.x i z → B.value i z = 0

namespace Packages
