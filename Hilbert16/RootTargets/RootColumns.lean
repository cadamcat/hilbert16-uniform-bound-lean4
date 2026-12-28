import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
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
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum
import Hilbert16.RootTargets.RootAnalytic
import Hilbert16.RootTargets.RootColumnGap
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootFamily
import Hilbert16.RootTargets.RootGrowth
/-
Safe left columns for a first-band proxy.

Readiness on the fixed search interval produces a column. When the backstep
dominates `constant * log 4` plus that length, the column is strictly before
the anchor and the reference logarithm grows by a factor four. Regularity of
the proxy barrier and the left-height bounds stay with the column.
Source: 03-separation.tex:807–817,888–898.
-/
noncomputable section

namespace Hilbert16.RootTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Readiness and a factor-four backstep for one first-band proxy. -/
structure FirstBandColumnSearch
    (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    {p : Fin m} (hp : p.val = 0)
    (B : DifferentiatedPacketBounds A E)
    (U : FirstBandUniformData A E B)
    (P : RootAnalyticPackage A E hp B U) where
  gap : ∃ K : ℝ, 0 < K ∧
    (∀ i (j : Fin m) u, (A.test i).geometry.commonStart < u →
      (A.test i).path.referenceLog j u ≤ K * (A.test i).path.rate j u) ∧
    K * Real.log 4 + R.safeIntervalLength + 1 ≤ R.backstep
  readiness : ∀ i u, u ∈ Set.Icc ((A.test i).workingAnchor - R.backstep + 1)
      ((A.test i).workingAnchor - R.backstep + 1 + R.safeIntervalLength) →
    P.growth.far.threshold.Ready (A.test i).path u

/-- Barrier regularity and left heights at an already chosen column. -/
structure FirstBandColumnShape
    (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i))
    {p : Fin m} (hp : p.val = 0)
    (B : DifferentiatedPacketBounds A E)
    (U : FirstBandUniformData A E B)
    (P : RootAnalyticPackage A E hp B U)
    (column : ι → ℝ) where
  barrier_regular : ∀ i, DiffContOnCl ℂ (P.proxy.barrier i)
    (P.proxy.domain i ∩ {w : ℂ | column i < w.re})
  ready_forward : ∀ i u, column i ≤ u →
    P.growth.far.threshold.Ready (A.test i).path u
  heights_bounded : ∀ i, BddAbove (leftProxyHeights P.proxy i (column i))
  heights_nonempty : ∀ i, (leftProxyHeights P.proxy i (column i)).Nonempty
  height_nonnegative : ∀ i, 0 ≤ sSup (leftProxyHeights P.proxy i (column i))
  frontier : ∀ i z,
    z ∈ frontier (P.proxy.domain i ∩ {w : ℂ | column i < w.re}) →
      z.re = column i ∨ P.proxy.x i z = 0

variable
    {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {hp : p.val = 0}
    {B : DifferentiatedPacketBounds A E}
    {U : FirstBandUniformData A E B}
    {P : RootAnalyticPackage A E hp B U}

/-- The search length fits strictly inside a factor-four backstep. -/
theorem safe_length_lt_backstep (S : FirstBandColumnSearch A E hp B U P) (i : ι) :
    R.safeIntervalLength + 1 < R.backstep := by
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨K, hK, -, hgap⟩ := S.gap
  have hpos : 0 < K * Real.log 4 := mul_pos hK hlog
  linarith

theorem root_commonStart_backstep_le (P : RootAnalyticPackage A E hp B U) (i : ι) :
    (A.test i).workingAnchor - R.backstep + P.growth.backstep ≤
      (A.test i).workingAnchor - R.backstep := by
  rw [P.growth.backstep_root hp, add_zero]

theorem rootColumn_exists (S : FirstBandColumnSearch A E hp B U P) (i : ι) :
    ∃ u ∈ Set.Icc ((A.test i).workingAnchor - R.backstep + 1)
      ((A.test i).workingAnchor - R.backstep + 1 + R.safeIntervalLength),
      ∀ z ∈ closure (P.proxy.domain i), z.re = u →
        logPlusNorm (P.proxy.value i z) ≤
          P.growth.constant * (P.proxy.scale i p z).re :=
  P.growth.safe_columns i ((A.test i).workingAnchor - R.backstep + 1)
    ((root_commonStart_backstep_le P i).trans (by linarith)) (S.readiness i)

/-- One safe column in the fixed search interval. -/
noncomputable def rootColumn (S : FirstBandColumnSearch A E hp B U P) : ι → ℝ :=
  fun i => Classical.choose (rootColumn_exists S i)

theorem rootColumn_spec (S : FirstBandColumnSearch A E hp B U P) (i : ι) :
    rootColumn S i ∈ Set.Icc ((A.test i).workingAnchor - R.backstep + 1)
      ((A.test i).workingAnchor - R.backstep + 1 + R.safeIntervalLength) ∧
    ∀ z ∈ closure (P.proxy.domain i), z.re = rootColumn S i →
      logPlusNorm (P.proxy.value i z) ≤
        P.growth.constant * (P.proxy.scale i p z).re :=
  Classical.choose_spec (rootColumn_exists S i)

theorem rootColumn_lt_anchor (S : FirstBandColumnSearch A E hp B U P) (i : ι) :
    rootColumn S i < (A.test i).workingAnchor := by
  have hmem := (rootColumn_spec S i).1
  rw [mem_Icc] at hmem
  have hlen := safe_length_lt_backstep S i
  linarith

/-- The factor-four estimate on the search interval one unit inside the window.
Source: 03-separation.tex:321–343,807–848. -/
theorem rootColumn_reference_gap (S : FirstBandColumnSearch A E hp B U P) (i : ι) :
    4 * (A.test i).path.referenceLog p (rootColumn S i) ≤
      (A.test i).path.referenceLog p (A.test i).workingAnchor := by
  have hmem := (rootColumn_spec S i).1
  obtain ⟨K, hK, hrate, hgap⟩ := S.gap
  exact safe_interval_factor_four_of_rate (A.test i).geometry p
    (anchor := (A.test i).workingAnchor) (backstep := R.backstep - 1)
    (length := R.safeIntervalLength) (column := rootColumn S i) hK (hrate i p)
    (by rw [(A.test i).geometry_backstep]; linarith) (by linarith)
    (by linarith [hmem.1]) (by linarith [hmem.2])

/-- Left columns for the first-band proxy, with the factor-four reference gap. -/
def rootLeftColumns (S : FirstBandColumnSearch A E hp B U P)
    (H : FirstBandColumnShape A E hp B U P (rootColumn S)) :
    CoupledLeftColumns (rootCoupledFamily A E hp U.raw_root B) P.proxy P.growth where
  column := rootColumn S
  backstep := by
    intro i
    linarith [(rootColumn_spec S i).1.1]
  commonStart_backstep := by
    intro i
    linarith [root_commonStart_backstep_le P i, (rootColumn_spec S i).1.1]
  before_anchor := by
    intro i
    exact (rootColumn_lt_anchor S i).le
  barrier_regular := H.barrier_regular
  reference_backstep := rootColumn_reference_gap S
  ready_forward := H.ready_forward
  safe_growth := by
    intro i z hz hre
    exact (rootColumn_spec S i).2 z hz hre
  heights_bounded := H.heights_bounded
  heights_nonempty := H.heights_nonempty
  height_nonnegative := H.height_nonnegative
  frontier := H.frontier

/-- The factor-four inequality passes to the left endpoint of the search
interval by translating the column and the anchor together to the right. -/
private theorem reference_gap_closed {f : ℝ → ℝ} (hf : Continuous f) {c a : ℝ}
    (h : ∀ t : ℝ, 0 < t → 4 * f (c + t) ≤ f (a + t)) : 4 * f c ≤ f a := by
  have hc : Continuous (fun t => 4 * f (c + t)) :=
    continuous_const.mul (hf.comp (continuous_const.add continuous_id))
  have ha : Continuous (fun t => f (a + t)) := hf.comp (continuous_const.add continuous_id)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, 4 * f (c + t) ≤ f (a + t) :=
    Filter.Eventually.mono self_mem_nhdsWithin h
  simpa only [add_zero] using le_of_tendsto_of_tendsto
    (hc.continuousWithinAt (s := Ioi 0) (x := 0))
    (ha.continuousWithinAt (s := Ioi 0) (x := 0)) he

/-- For a single band, the coupled node is the last free clock, so a gap
of `log 4` already multiplies the reference logarithm by four, with no
geometry constant. -/
theorem weak_reference_backstep (column : ι → ℝ) (i : ι)
    (hmem : column i ∈ Set.Icc ((A.test i).workingAnchor - R.backstep)
      ((A.test i).workingAnchor - R.backstep + R.safeIntervalLength))
    (hgap : Real.log 4 + R.safeIntervalLength ≤ R.backstep)
    (hm : m = 1) (hp0 : p.val = 0) :
    4 * (A.test i).path.referenceLog p (column i) ≤
      (A.test i).path.referenceLog p (A.test i).workingAnchor := by
  have hsmall : (A.test i).path.smallestNode = p := by
    apply Fin.ext
    have hlast := (A.test i).path.smallest_last
    omega
  rw [← hsmall]
  apply reference_gap_closed ((A.test i).path.referenceLog_smooth _).continuous
  intro t ht
  exact smallest_interval_factor_four (A.test i).path
    (by linarith [(A.test i).path_backstep]) hgap
    (by linarith [hmem.1]) (by linarith [hmem.2])

/-- Left columns from a directly supplied placement and a numeric gap.
This bypasses `FirstBandColumnSearch.gap`: for a single band the weak
gap above suffices, and the column, placement, safe growth and shape
fields are all taken as inputs. -/
def rootLeftColumnsWeak (column : ι → ℝ)
    (hplace : ∀ i, column i ∈ Set.Icc ((A.test i).workingAnchor - R.backstep)
      ((A.test i).workingAnchor - R.backstep + R.safeIntervalLength))
    (hsafe : ∀ i z, z ∈ closure (P.proxy.domain i) → z.re = column i →
      logPlusNorm (P.proxy.value i z) ≤
        P.growth.constant * (P.proxy.scale i p z).re)
    (H : FirstBandColumnShape A E hp B U P column)
    (hgap : Real.log 4 + R.safeIntervalLength ≤ R.backstep)
    (hm : m = 1) :
    CoupledLeftColumns (rootCoupledFamily A E hp U.raw_root B) P.proxy P.growth where
  column := column
  backstep := by
    intro i
    exact (Set.mem_Icc.mp (hplace i)).1
  commonStart_backstep := by
    intro i
    exact (root_commonStart_backstep_le P i).trans (Set.mem_Icc.mp (hplace i)).1
  before_anchor := by
    intro i
    have hmem := (Set.mem_Icc.mp (hplace i)).2
    have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hle : R.safeIntervalLength ≤ R.backstep := by
      linarith [hgap]
    linarith
  barrier_regular := H.barrier_regular
  reference_backstep := by
    intro i
    exact weak_reference_backstep column i (hplace i) hgap hm hp
  ready_forward := H.ready_forward
  safe_growth := hsafe
  heights_bounded := H.heights_bounded
  heights_nonempty := H.heights_nonempty
  height_nonnegative := H.height_nonnegative
  frontier := H.frontier

/-- Forward readiness on a placed column follows from backstep eligibility:
a column inside the requested window lies on the eligible ray. -/
theorem shape_ready_forward_of_eligible (column : ι → ℝ)
    (hplace : ∀ i, (A.test i).workingAnchor - R.backstep ≤ column i)
    (helig : ∀ i, (A.test i).BackstepEligible P.growth.far.threshold) :
    ∀ i u, column i ≤ u → P.growth.far.threshold.Ready (A.test i).path u := by
  intro i u hu
  exact (helig i).2 u (by have h := hplace i; linarith)

#print axioms safe_length_lt_backstep
#print axioms rootColumn_exists
#print axioms rootColumn_spec
#print axioms rootColumn_lt_anchor
#print axioms rootLeftColumns
#print axioms weak_reference_backstep
#print axioms rootLeftColumnsWeak
#print axioms shape_ready_forward_of_eligible

end Hilbert16.RootTargets
