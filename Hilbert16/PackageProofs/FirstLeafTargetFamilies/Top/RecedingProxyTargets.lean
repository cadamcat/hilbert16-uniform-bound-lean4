import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ForwardEligibility
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.BoundedCutHeights
import Hilbert16.PackageProofs.WeightedMaximum.ProxyPhaseStrip
/-!
# Receding real targets beyond the bounded proxy cuts

A common cut allowance preserves recession from the actual targets.
The same proxy domain then contains those targets, and its vanishing
absolute logarithm error puts them in the central angular region.
Source: 03-separation.tex:321–433,807–817,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.WeightedMaximum
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {A : ControlledPacketTests F b R ℕ} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Original receding targets eventually lie in the same central proxy domain. -/
theorem leaf_receding_real_proxy_targets (B : CoupledProxyFamily G)
    (left center : ℕ → ℝ) (M : ℝ)
    (hnarrow : ∀ q, (B.narrowing q).geometry.commonStart < left q)
    (hupper : ∀ q, left q ≤ (A.test q).workingAnchor + M)
    (hcenter : Tendsto center atTop atTop)
    (hrelative : Tendsto (fun q => center q - (A.test q).workingAnchor) atTop atTop) :
    Tendsto (fun q => center q - left q) atTop atTop ∧
      ∀ᶠ q in atTop, (center q : ℂ) ∈ centralCoupledTargets B q := by
  have hcut : Tendsto (fun q => center q - left q) atTop atTop := by
    rw [tendsto_atTop]
    intro x
    filter_upwards [hrelative.eventually_ge_atTop (x + M)] with q hq
    linarith [hupper q]
  obtain ⟨Tg, hg⟩ := eventually_atTop.mp (A.geometry_error.tends_zero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨Tp, hp⟩ := eventually_atTop.mp (B.error.tends_zero.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < Real.pi / 4)))
  refine ⟨hcut, ?_⟩
  filter_upwards [hcut.eventually_ge_atTop 1, hcenter.eventually_ge_atTop Tg,
    hcenter.eventually_ge_atTop Tp] with q hq hqg hqp
  have hleft : left q < center q := by linarith
  have hz : (center q : ℂ) ∈ B.domain q :=
    ⟨true, real_mem_coupled_domain (B.narrowing q).geometry true p (center q)
      ((hnarrow q).trans hleft)⟩
  have hcutq : (A.test q).workingAnchor - R.backstep ≤ center q := by
    obtain ⟨sign, hz'⟩ := hz
    obtain ⟨j, _, hband, _⟩ := (B.narrowing q).coupled_subset sign hz'
    simpa using (A.test q).cut_le_re_of_mem_room hband
  have herr : (A.test q).geometry.error.value (center q) ≤ 1 :=
    ((A.geometry_error_bound q (center q) hcutq).trans_lt (hg _ hqg)).le
  have him := proxy_logarithm_angular_imaginary B le_rfl hz
    (by simpa only [Complex.ofReal_re] using herr)
  simp only [Complex.ofReal_im, Complex.ofReal_re, zero_mul, mul_zero, sub_zero,
    abs_zero, zero_add] at him
  exact ⟨hz, him.trans (hp _ hqp).le⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
