import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.NormalizedDefect
import Hilbert16.PackageProofs.TerminalIsolation.NormalizedSourceCost
import Hilbert16.PackageProofs.TerminalIsolation.NormalizedSources
import Hilbert16.PackageProofs.TerminalIsolation.SourceDomainRestriction
/-!
# Global source identities after terminal normalization

The original coupled values and all quantitative source data are kept.
Restricting the old source extensions before normalization makes the product
identity valid at every complex point, while retaining whole-band estimates.
Source: 03-separation.tex:174–205,270–294,1065–1116,1226–1238.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Construct native sources whose global values are the exact products. -/
theorem leaf_globally_normalized_packet_sources (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (last : p.val + 1 = m)
    {lf : Fin k} (hlf : F.freeNode lf = p) (a : ℝ) :
    let next := coupledFamilySourceRestriction G
    ∃ far : CoupledFarThreshold next,
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∃ source : ∀ i sign (q : Fin (next.packet i sign).sourceCount),
          PacketSource (E i) sign ((next.packet i sign).sourceBand q) far.threshold,
        (∀ i sign q z, (source i sign q).value z =
            ((next.packet i sign).source q).value z * terminalNormalizer (A.test i).path lf a z) ∧
        (∀ i sign q,
          (source i sign q).mechanism = ((next.packet i sign).source q).mechanism ∧
          (source i sign q).cost = ((next.packet i sign).source q).cost ∧
          (source i sign q).costLower = ((next.packet i sign).source q).costLower ∧
          (source i sign q).prefactor = ((next.packet i sign).source q).prefactor ∧
          (source i sign q).precision = ((next.packet i sign).source q).precision / 2) ∧
        (∀ i sign q,
          next.sourcePrecision / 2 ≤ (source i sign q).precision ∧
          next.sourcePrecision ≤ (source i sign q).costLower ∧
          (source i sign q).prefactor ≤ next.commonBound) ∧
        (∀ i sign z, z ∈ coupledDomain (A.test i).geometry sign p →
          (A.test i).workingAnchor - R.backstep ≤ z.re →
          far.threshold.Ready (A.test i).path z.re →
          fderiv ℝ (fun w => (next.packet i sign).value w *
            terminalNormalizer (A.test i).path lf a w) z Complex.I -
            Complex.I * fderiv ℝ (fun w => (next.packet i sign).value w *
              terminalNormalizer (A.test i).path lf a w) z 1 =
            ∑ q, (source i sign q).value z) := by
  classical
  let next := coupledFamilySourceRestriction G
  let control : CoupledQuantitativeControl next := coupledControlSourceRestriction Q
  obtain ⟨far, hfar, hnorm⟩ := exists_normalizer_log_le_source_cost next control last hlf a
    (next.sourcePrecision / 2) (div_pos next.sourcePrecision_positive zero_lt_two)
  refine ⟨far, hfar, normalizedPacketSource next far lf a hnorm, ?_, ?_, ?_, ?_⟩
  · intro i sign q z
    change (if z ∈ coupledDomain (A.test i).geometry sign p then
      ((next.packet i sign).source q).value z * terminalNormalizer (A.test i).path lf a z
      else 0) = _
    by_cases hz : z ∈ coupledDomain (A.test i).geometry sign p
    · exact if_pos hz
    · rw [if_neg hz]
      change 0 = (if z ∈ coupledDomain (A.test i).geometry sign p then
        ((G.packet i sign).source q).value z else 0) * terminalNormalizer (A.test i).path lf a z
      rw [if_neg hz, zero_mul]
  · intro i sign q
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro i sign q
    exact ⟨div_le_div_of_nonneg_right (next.source_precision i sign q) (by norm_num),
      next.source_cost i sign q, next.source_prefactor i sign q⟩
  · intro i sign z hz hanchor hready
    rw [normalized_coupled_defect next i sign lf a hz ⟨hanchor, far.packet_ready i z.re hready⟩]
    apply Finset.sum_congr rfl
    intro q _
    change _ = if z ∈ coupledDomain (A.test i).geometry sign p then _ else 0
    rw [if_pos hz]

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
