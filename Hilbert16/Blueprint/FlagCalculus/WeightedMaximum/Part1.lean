import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.PackageProofs.WeightedMaximum.FinalBounds
import Hilbert16.PackageProofs.WeightedMaximum.FiniteAreaCorrection
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum
import Hilbert16.PackageProofs.WeightedMaximum.NonnegativeScale
import Hilbert16.PackageProofs.WeightedMaximum.SourceHeights
import Hilbert16.PackageProofs.WeightedMaximum.WeightedDefect
import Hilbert16.Separation.Cauchy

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

/-- Correct the weighted supported sources with a spare negative half-cost,
prove boundedness separately for each weight, and remove the arbitrary
preliminary real constants by the full-domain maximum principle.
Source: 03-separation.tex:799–899,1396–1407. -/
theorem separation_weighted_maximum (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B) (L : CoupledLeftColumns G B growth)
    (preliminary : PreliminaryCoupledDecay G B) :
    Nonempty (WeightedCoupledEstimate G B L) := by
  obtain ⟨K, hK, hcorrection⟩ := Hilbert16.PackageProofs.WeightedMaximum.exists_finite_area_correction Q B ratios
  have hscale (i : ι) (z : ℂ) (hz : z ∈ B.domain i ∩ {w : ℂ | L.column i < w.re}) :
      0 ≤ (B.scale i p z).re := by
    apply Hilbert16.PackageProofs.WeightedMaximum.proxy_scale_re_nonneg_on_cut_closure B growth i (L.column i)
      (L.commonStart_backstep i) (L.ready_forward i) ?_ (subset_closure hz)
    intro w hw
    exact Hilbert16.PackageProofs.WeightedMaximum.proxy_scale_re_nonneg_on_cut_frontier B growth i (L.column i)
      (L.commonStart_backstep i) (L.ready_forward i) (L.safe_growth i) (L.frontier i) hw
  have hactual (i : ι) (H : ℝ) (hH : 0 < H) :=
    hcorrection i (L.column i) H growth.constant hH growth.constant_positive.le
      (L.barrier_regular i).1 (L.backstep i) (hscale i)
  let additive := Real.log (1 + 2 * K)
  have hadditive : 0 ≤ additive := Real.log_nonneg (by linarith)
  have hbound (i : ι) (H : ℝ) (hH : 0 < H) (z : ℂ)
      (hz : z ∈ B.domain i) (hleft : L.column i < z.re) :
      ‖B.value i z‖ ≤ Real.exp (additive + growth.constant * (B.scale i p z).re +
        max (H * sSup (leftProxyHeights B i (L.column i)))
          (sSup (weightedSourceHeights B i (L.column i) H G.sourcePrecision)) - H * B.x i z) := by
    apply Hilbert16.PackageProofs.WeightedMaximum.norm_proxy_value_le_of_weighted_bound B i H growth.constant K
      (sSup (leftProxyHeights B i (L.column i)))
      (sSup (weightedSourceHeights B i (L.column i) H G.sourcePrecision)) hK.le
    apply Hilbert16.PackageProofs.WeightedMaximum.weightedValue_le_of_fixed_cut_data Q B growth ratios i (L.column i) H
      (sSup (leftProxyHeights B i (L.column i)))
      (K * Real.exp (sSup (weightedSourceHeights B i (L.column i) H G.sourcePrecision)))
      hH (L.height_nonnegative i) (mul_nonneg hK.le (Real.exp_pos _).le)
      (L.commonStart_backstep i) (L.ready_forward i) (L.barrier_regular i)
      (L.safe_growth i) (L.frontier i) ?_ (preliminary i) (hactual i H hH).2.2 ⟨hz, hleft⟩
    intro w hw hcolumn
    exact le_csSup (L.heights_bounded i) (show B.x i w ∈ leftProxyHeights B i (L.column i) from
      ⟨w, hw, hcolumn, rfl⟩)
  refine ⟨{
    growthCoefficient := growth.constant
    growthCoefficient_positive := growth.constant_positive
    additiveConstant := additive
    additiveConstant_nonnegative := hadditive
    precision := G.sourcePrecision
    precision_positive := G.sourcePrecision_positive
    precision_le := le_rfl
    correctionConstant := K
    correctionConstant_positive := hK
    source_heights_bounded := fun i H hH =>
      Hilbert16.PackageProofs.WeightedMaximum.sourceHeightSet_bddAbove B ratios i (L.column i) H G.sourcePrecision hH G.sourcePrecision_positive
    source_integrable := fun i H hH => (hactual i H hH).1
    correction_bound := fun i H hH => (hactual i H hH).2.2
    corrected_holomorphic := fun i H hH => (hactual i H hH).2.1
    bound := hbound
    root_zero := ?_
  }⟩
  intro hp i z hz hleft hgap
  apply Hilbert16.PackageProofs.WeightedMaximum.eq_zero_of_all_positive_weight_bounds hgap
  intro H hH
  have h := hbound i H hH z hz hleft
  have hroot : weightedSourceHeights B i (L.column i) H G.sourcePrecision = {0} :=
    Hilbert16.PackageProofs.WeightedMaximum.sourceHeightSet_eq_singleton_of_root B hp i (L.column i) H G.sourcePrecision
  rw [hroot, csSup_singleton,
    max_eq_left (mul_nonneg hH.le (L.height_nonnegative i))] at h
  exact h
