import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ForwardSafeCuts
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ProxyCutFrontier
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ProxyCutRegularity
/-!
# Safe cuts within one common allowance of the original anchors

The common narrowing-start allowance and full forward readiness place
one search interval for each member within a common finite distance
of its working anchor. The selected columns remain individual choices.
Source: 03-separation.tex:91–112,799–817,1380–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The actual safe columns have one common upper allowance, with all
regularity, nonemptiness and growth obligations discharged on those cuts. -/
theorem probe_bounded_safe_cuts (Q : CoupledQuantitativeControl G) (hp : 0 < p.val)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (K : ℝ) (starts : ∀ i,
      (B.narrowing i).geometry.commonStart ≤ (A.test i).workingAnchor + K) :
    ∃ (M : ℝ) (left : ι → ℝ), 0 ≤ M ∧ ∀ i,
      (A.test i).workingAnchor - R.backstep ≤ left i ∧
      left i ≤ (A.test i).workingAnchor + M ∧
      (A.test i).workingAnchor - R.backstep + growth.backstep ≤ left i ∧
      (B.narrowing i).geometry.commonStart < left i ∧
      (∀ u, left i ≤ u → growth.far.threshold.Ready (A.test i).path u) ∧
      DiffContOnCl ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left i < w.re}) ∧
      (∀ z ∈ closure (B.domain i), z.re = left i →
        logPlusNorm (B.value i z) ≤ growth.constant * (B.scale i p z).re) ∧
      BddAbove (leftProxyHeights B i (left i)) ∧
      (leftProxyHeights B i (left i)).Nonempty ∧
      0 ≤ sSup (leftProxyHeights B i (left i)) ∧
      ∀ z ∈ frontier (B.domain i ∩ {w : ℂ | left i < w.re}),
        z.re = left i ∨ B.x i z = 0 := by
  classical
  obtain ⟨T, hT⟩ := probe_proxy_cut_regularity B
  obtain ⟨Tf, hTf⟩ := Q.forward_ready hp growth.far.threshold growth.far.expressions
  -- one fixed distance after the working anchor: past the far position and the clock positions
  let readyOffset : ℝ := growth.far.threshold.largestValue + |Tf| + |A.anchorFloor|
  have hready : ∀ i u, (A.test i).workingAnchor + readyOffset ≤ u →
      growth.far.threshold.Ready (A.test i).path u := by
    intro i u hu
    have hro : readyOffset = growth.far.threshold.largestValue + |Tf| + |A.anchorFloor| := rfl
    have hcw := (A.test i).commonStart_lt_workingAnchor
    have haw := (A.test i).working_anchor_after_tuning
    have hfl := A.anchor_floor i
    have hT₁ := le_abs_self Tf
    have hF₁ := le_abs_self A.anchorFloor
    have hV0 := growth.far.threshold.largestValue_nonneg
    have hTa := abs_nonneg Tf
    have hFa := abs_nonneg A.anchorFloor
    exact hTf i u (by linarith) (by linarith)
      (fun e he _ => by linarith [growth.far.threshold.le_largestValue he])
  let s := max 0 (max growth.backstep (max (K + 1) (max (T + A.anchorFloor) readyOffset)))
  have hs0 : 0 ≤ s := le_max_left _ _
  have hsg : growth.backstep ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hsn : K + 1 ≤ s :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hsT : T + A.anchorFloor ≤ s := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hsr : readyOffset ≤ s := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have common (i : ι) : (A.test i).geometry.commonStart ≤ (A.test i).workingAnchor := by
    exact (A.test i).commonStart_lt_workingAnchor.le
  have hsearch (i : ι) : ∃ col ∈ Icc ((A.test i).workingAnchor + s)
      ((A.test i).workingAnchor + s + R.safeIntervalLength),
      ∀ z ∈ closure (B.domain i), z.re = col →
        logPlusNorm (B.value i z) ≤ growth.constant * (B.scale i p z).re := by
    apply growth.safe_columns i ((A.test i).workingAnchor + s)
      (by linarith [R.backstep_nonnegative])
    intro u hu
    apply hready i u
    linarith [common i, hu.1]
  choose left hleft hsafe using hsearch
  refine ⟨s + R.safeIntervalLength, left,
    add_nonneg hs0 R.safeIntervalLength_positive.le, fun i => ?_⟩
  have hnarrow : (B.narrowing i).geometry.commonStart < left i := by
    linarith [starts i, (hleft i).1]
  have hreal : (left i : ℂ) ∈ B.domain i :=
    ⟨true, real_mem_coupled_domain (B.narrowing i).geometry true p (left i) hnarrow⟩
  have hbdd : BddAbove (leftProxyHeights B i (left i)) := by
    refine ⟨B.comparison * (A.test i).path.scale p (left i), ?_⟩
    rintro x ⟨z, hz, hre, rfl⟩
    simpa only [CoupledProxyFamily.x, CoupledProxyFamily.barrier, hre] using B.barrier_bound i z hz
  refine ⟨by linarith [R.backstep_nonnegative, (hleft i).1], by linarith [(hleft i).2],
    by linarith [R.backstep_nonnegative, (hleft i).1], hnarrow, ?_, ?_, hsafe i, hbdd,
    ⟨B.x i (left i : ℂ), (left i : ℂ), subset_closure hreal, by simp, rfl⟩,
    (B.positive i (left i : ℂ) hreal).le.trans
      (le_csSup hbdd ⟨(left i : ℂ), subset_closure hreal, by simp, rfl⟩),
    probe_proxy_cut_frontier B i (left i) hnarrow.le⟩
  · intro u hu
    apply hready i u
    linarith [common i, (hleft i).1]
  · apply hT i (left i)
    have ha := (A.anchor_floor i).trans (A.test i).working_anchor_after_tuning
    linarith [(hleft i).1]

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
