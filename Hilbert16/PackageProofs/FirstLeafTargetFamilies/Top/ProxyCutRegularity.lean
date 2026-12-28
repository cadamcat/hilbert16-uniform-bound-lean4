import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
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
import Hilbert16.PackageProofs.WeightedMaximum.ProxyLogarithms
/-!
# One numerical start for regular proxy barriers

The common geometry and proxy errors are small beyond one real start.
The original positive reference logarithm then keeps the corrected
logarithm in the principal-log slit plane on each cut closure.
Source: 03-separation.tex:321–433,825–848,1335–1379.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.WeightedMaximum
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Slit-plane admission at the actual closure point gives regularity. -/
theorem leaf_proxy_barrier_differentiable (B : CoupledProxyFamily G)
    {i : ι} {z : ℂ} (hz : z ∈ closure (B.domain i))
    (hslit : B.logarithm i p z ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (B.barrier i) z := by
  have hscale (l : Fin m) (hl : p ≤ l) :=
    (B.scale_holomorphic i l hl z hz).differentiableAt
  have hlog := (B.logarithm_holomorphic i p (Or.inl le_rfl) z hz).differentiableAt
  have hden := ((hlog.clog hslit).const_mul
    ((B.narrowing i).geometry.sidePower : ℂ)).cexp
  have hsum : DifferentiableAt ℂ
      (fun w => ∑ l ∈ Finset.univ.filter (p < ·), B.scale i l w) z :=
    DifferentiableAt.fun_sum (fun l hl => hscale l (Finset.mem_filter.mp hl).2.le)
  exact ((hscale p le_rfl).sub
    (hsum.const_mul ((B.narrowing i).geometry.sideWeight : ℂ))).sub
      ((hscale p le_rfl).div hden (Complex.exp_ne_zero _))

/-- The numerical regularity start is common to all members and cuts. -/
theorem leaf_proxy_cut_regularity (B : CoupledProxyFamily G) :
    ∃ T : ℝ, ∀ i left, T ≤ left →
      DiffContOnCl ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}) := by
  obtain ⟨Tgeom, hgeom⟩ := eventually_atTop.mp (A.geometry_error.tends_zero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨Tproxy, hproxy⟩ := eventually_atTop.mp (B.error.tends_zero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  refine ⟨max Tgeom Tproxy, ?_⟩
  intro i left hleft
  have hhalf (w : ℂ) (hw : w ∈ B.domain i ∩ {w : ℂ | left < w.re}) :
      (1 / 2 : ℝ) ≤ (B.logarithm i p w).re := by
    obtain ⟨sign, j, hj, hband, hstop⟩ := hw.1
    have hold := (B.narrowing i).coupled_subset sign ⟨j, hj, hband, hstop⟩
    obtain ⟨j', -, hband', -⟩ := hold
    have href := (A.test i).geometry.reference_positive sign j' p w.re hband'.1
    have hg := (A.geometry_error_bound i w.re ((A.test i).cut_le_re_of_mem_room hband')).trans_lt
      (hgeom w.re ((le_max_left _ _).trans (hleft.trans hw.2.le)))
    have hp := hproxy w.re ((le_max_right _ _).trans (hleft.trans hw.2.le))
    have hlower := proxy_logarithm_re_lower B (r := p) le_rfl hw.1
    linarith
  have hdiff (z : ℂ) (hz : z ∈ closure (B.domain i ∩ {w : ℂ | left < w.re})) :
      DifferentiableAt ℂ (B.barrier i) z := by
    have hzB : z ∈ closure (B.domain i) := closure_mono inter_subset_left hz
    have hc := Complex.continuous_re.continuousAt.comp
      (B.logarithm_holomorphic i p (Or.inl le_rfl) z hzB).continuousAt
    have hge : (1 / 2 : ℝ) ≤ (B.logarithm i p z).re :=
      ContinuousWithinAt.closure_le hz continuousWithinAt_const hc.continuousWithinAt hhalf
    exact leaf_proxy_barrier_differentiable B hzB
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith)))
  exact ⟨fun z hz => (hdiff z (subset_closure hz)).differentiableWithinAt,
    fun z hz => (hdiff z hz).continuousAt.continuousWithinAt⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
