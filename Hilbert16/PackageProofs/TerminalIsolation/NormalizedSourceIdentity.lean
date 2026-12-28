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
import Hilbert16.PackageProofs.TerminalIsolation.NormalizedSources
import Hilbert16.PackageProofs.TerminalIsolation.SourceDomainRestriction
/-!
# Exact normalized sources at a retained threshold

A source restricted to the coupled domain vanishes on its complement.
At the already selected normalization threshold, this makes the normalized
source the global product, with its original mechanism and cost and half
its precision. The finite source sum is the actual normalized defect.
Source: 03-separation.tex:174–205,1065–1116,1226–1238.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

theorem restricted_coupled_source_zero (G : CoupledFamily A E p ell)
    (i : ι) (sign : Bool) (q : Fin (G.packet i sign).sourceCount) (z : ℂ)
    (hz : z ∉ coupledDomain (A.test i).geometry sign p) :
    (((coupledFamilySourceRestriction G).packet i sign).source q).value z = 0 := by
  classical
  change (if z ∈ coupledDomain (A.test i).geometry sign p then _ else 0) = 0
  exact if_neg hz

/-- All normalized source properties for the same family and threshold. -/
theorem normalizedPacketSource_properties (G : CoupledFamily A E p ell)
    (far : CoupledFarThreshold G) (lf : Fin k) (a : ℝ)
    (hnorm : ∀ i sign (q : Fin (G.packet i sign).sourceCount) z,
      z ∈ coupledDomain (A.test i).geometry sign p →
      far.threshold.Ready (A.test i).path z.re → ((G.packet i sign).source q).value z ≠ 0 →
      logPlusNorm (terminalNormalizer (A.test i).path lf a z) ≤
        G.sourcePrecision / 2 * ((G.packet i sign).source q).cost z)
    (hzero : ∀ i sign (q : Fin (G.packet i sign).sourceCount) z,
      z ∉ coupledDomain (A.test i).geometry sign p → ((G.packet i sign).source q).value z = 0) :
    let source := normalizedPacketSource G far lf a hnorm
    (∀ i sign q z, (source i sign q).value z =
      ((G.packet i sign).source q).value z * terminalNormalizer (A.test i).path lf a z) ∧
    (∀ i sign q,
      (source i sign q).mechanism = ((G.packet i sign).source q).mechanism ∧
      (source i sign q).cost = ((G.packet i sign).source q).cost ∧
      (source i sign q).costLower = ((G.packet i sign).source q).costLower ∧
      (source i sign q).prefactor = ((G.packet i sign).source q).prefactor ∧
      (source i sign q).precision = ((G.packet i sign).source q).precision / 2) ∧
    (∀ i sign q,
      G.sourcePrecision / 2 ≤ (source i sign q).precision ∧
      G.sourcePrecision ≤ (source i sign q).costLower ∧
      (source i sign q).prefactor ≤ G.commonBound) ∧
    (∀ i sign z, z ∈ coupledDomain (A.test i).geometry sign p →
      (A.test i).workingAnchor - R.backstep ≤ z.re →
      far.threshold.Ready (A.test i).path z.re →
      fderiv ℝ (fun w => (G.packet i sign).value w *
        terminalNormalizer (A.test i).path lf a w) z Complex.I -
      Complex.I * fderiv ℝ (fun w => (G.packet i sign).value w *
        terminalNormalizer (A.test i).path lf a w) z 1 =
      ∑ q, (source i sign q).value z) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i sign q z
    change (if z ∈ coupledDomain (A.test i).geometry sign p then _ else 0) = _
    by_cases hz : z ∈ coupledDomain (A.test i).geometry sign p
    · exact if_pos hz
    · rw [if_neg hz, hzero i sign q z hz, zero_mul]
  · intro i sign q
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro i sign q
    exact ⟨div_le_div_of_nonneg_right (G.source_precision i sign q) (by norm_num),
      G.source_cost i sign q, G.source_prefactor i sign q⟩
  · intro i sign z hz hanchor hready
    rw [normalized_coupled_defect G i sign lf a hz ⟨hanchor, far.packet_ready i z.re hready⟩]
    apply Finset.sum_congr rfl
    intro q _
    change _ = if z ∈ coupledDomain (A.test i).geometry sign p then _ else 0
    rw [if_pos hz]

end Hilbert16.PackageProofs.TerminalIsolation
