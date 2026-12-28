import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Columns.Regularity
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.SourceEnvelope.Top.JoinEnvelope
import Hilbert16.PackageProofs.WeightedMaximum.ProxyLogarithms
/-!
# Uniform regularity on all original forward cuts

Source: 03-separation.tex:321–433,807–848,1335–1374.
-/

noncomputable section

namespace Hilbert16.PackageProofs.ZeroRootTargetFamilies

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

open Hilbert16.PackageProofs.HolomorphicProxies
open Hilbert16.PackageProofs.WeightedMaximum

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

variable {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A permitted common numerical threshold places every retained proxy
logarithm in the positive real half-plane. -/
theorem exists_proxy_logarithm_positive_threshold (G : CoupledFamily A E p ell)
    (B : CoupledProxyFamily G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → B.far.threshold.Ready (A.test i).path u) ∧
      ∀ i r z, p ≤ r → z ∈ B.domain i → far.threshold.Ready (A.test i).path z.re →
        1 ≤ (B.logarithm i r z).re := by
  obtain ⟨base, hbase, hgeometry⟩ := exists_coupled_threshold_error_and_height B.far zero_lt_one
  obtain ⟨U, hU⟩ := eventually_atTop.mp (B.error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  let level := max 4 (Real.exp U)
  let far := enlargeCoupledFarThreshold base level
  refine ⟨far, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i r z hpr hz hready
  obtain ⟨sign, hsign⟩ := hz
  have hdom : z ∈ B.domain i := ⟨sign, hsign⟩
  have hpath := Hilbert16.PackageProofs.SourceEnvelope.path_start_lt_of_coupledDomain_mem (B.narrowing i).geometry hsign
  have hgeom := (hgeometry i z.re (raiseComparisonThreshold_ready_base hready)
    ((A.test i).geometry.commonStart_lt_of_mem_coupledDomain ((B.narrowing i).coupled_subset sign hsign))).1
  let P := (A.test i).path
  have hu : U ≤ z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons P.smallestNode
    have hclock := raiseComparisonThreshold_level hready he
    rw [hexpr] at hclock
    change level ≤ P.referenceLog P.smallestNode z.re at hclock
    rw [P.smallest_log z.re hpath] at hclock
    exact Real.exp_le_exp.mp ((le_max_right _ _).trans hclock)
  have herr := (hU z.re hu).le
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons r
  have href := raiseComparisonThreshold_level hready he
  rw [hexpr] at href
  change level ≤ P.referenceLog r z.re at href
  have hf : 4 ≤ P.referenceLog r z.re := (le_max_left _ _).trans href
  have hlog := proxy_logarithm_re_lower B hpr hdom
  linarith

/-- Under uniform forward thresholds, proxy barrier cut regularity holds on a
single tail `∀ᶠ i in atTop` for all cuts `left` at or after
`(A.test i).workingAnchor - backstep`, for a backstep within the request's
prescribed backstep plus one. -/
theorem eventually_barrier_regular
    {A : ControlledPacketTests F b R ℕ} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (B : CoupledProxyFamily G) (forward : A.UniformForwardThresholds) (backstep : ℝ)
    (hbackstep : backstep ≤ R.backstep + 1) :
    ∀ᶠ i in atTop, ∀ left : ℝ, (A.test i).workingAnchor - backstep ≤ left →
      DiffContOnCl ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}) := by
  obtain ⟨far, _, hpositive⟩ :=
    exists_proxy_logarithm_positive_threshold G B
  filter_upwards [eventually_atTop.mpr (forward far.threshold far.expressions backstep hbackstep)]
    with i hstart left hleft
  apply Hilbert16.PackageProofs.FirstLeafIsolation.LeftColumns.diffContOnCl_proxy_barrier_cut_of_log_re_pos
  intro z hz
  have hzB : z ∈ closure (B.domain i) := closure_mono inter_subset_left hz
  have hcont : ContinuousAt (fun w => (B.logarithm i p w).re) z :=
    Complex.continuous_re.continuousAt.comp
      (B.logarithm_holomorphic i p (Or.inl le_rfl) z hzB).continuousAt
  have hge : (1 : ℝ) ≤ (B.logarithm i p z).re :=
    ContinuousWithinAt.closure_le hz continuousWithinAt_const hcont.continuousWithinAt
      (fun w hw => hpositive i p w le_rfl hw.1
        (hstart w.re (hleft.trans hw.2.le)))
  exact zero_lt_one.trans_le hge


end Hilbert16.PackageProofs.ZeroRootTargetFamilies
