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
import Hilbert16.PackageProofs.TerminalIsolation.SourceMultiplier
/-!
# Actual supported sources for the terminal normalized function

The finite old source indices and all cost data are retained. Normalized
sources are zero off the original coupled domain, so their native estimates
hold on their entire owning bands as required by the source record.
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

/-- Multiply the original source on the coupled domain and retain its cost. -/
noncomputable def normalizedPacketSource (G : CoupledFamily A E p ell)
    (far : CoupledFarThreshold G) (lf : Fin k) (a : ℝ)
    (hnorm : ∀ i sign (q : Fin (G.packet i sign).sourceCount) z,
      z ∈ coupledDomain (A.test i).geometry sign p →
      far.threshold.Ready (A.test i).path z.re → ((G.packet i sign).source q).value z ≠ 0 →
      logPlusNorm (terminalNormalizer (A.test i).path lf a z) ≤
        G.sourcePrecision / 2 * ((G.packet i sign).source q).cost z)
    (i : ι) (sign : Bool) (q : Fin (G.packet i sign).sourceCount) :
    PacketSource (E i) sign ((G.packet i sign).sourceBand q) far.threshold := by
  classical
  let s := (G.packet i sign).source q
  let value := fun z => if z ∈ coupledDomain (A.test i).geometry sign p then
    s.value z * terminalNormalizer (A.test i).path lf a z else 0
  have hold : ∀ z, value z ≠ 0 → s.value z ≠ 0 := by
    intro z h hzero
    by_cases hz : z ∈ coupledDomain (A.test i).geometry sign p
    · exact h (by simp [value, hz, hzero])
    · exact h (by simp [value, hz])
  refine {
    mechanism := s.mechanism
    value := value
    support := fun z hz => s.support (hold z hz)
    cost := s.cost
    costLower := s.costLower
    costLower_positive := s.costLower_positive
    cost_comparison := fun z hz hready hnz =>
      s.cost_comparison z hz (far.packet_ready i z.re hready) (hold z hnz)
    cost_positive := fun z hz hready hnz =>
      s.cost_positive z hz (far.packet_ready i z.re hready) (hold z hnz)
    prefactor := s.prefactor
    prefactor_positive := s.prefactor_positive
    precision := s.precision / 2
    precision_positive := div_pos s.precision_positive zero_lt_two
    estimate := ?_ }
  intro z hz hready
  by_cases hc : z ∈ coupledDomain (A.test i).geometry sign p
  · by_cases hzero : s.value z = 0
    · simp only [value, hc, ite_true, hzero, zero_mul, norm_zero]
      exact mul_nonneg s.prefactor_positive.le (Real.exp_pos _).le
    · have hb := normalized_source_estimate G far lf a hnorm i sign q hc hready hzero
      simpa only [value, hc, ite_true, mul_comm] using hb
  · simp only [value, hc, ite_false, norm_zero]
    exact mul_nonneg s.prefactor_positive.le (Real.exp_pos _).le

/-- One common threshold constructs all native normalized sources and their exact defect in the
forward window. Source: 03-separation.tex:91–112,1065–1116,1226–1238. -/
theorem exists_normalized_packet_sources (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (last : p.val + 1 = m)
    {lf : Fin k} (hlf : F.freeNode lf = p) (a : ℝ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∃ source : ∀ i sign (q : Fin (G.packet i sign).sourceCount),
          PacketSource (E i) sign ((G.packet i sign).sourceBand q) far.threshold,
        (∀ i sign q z, z ∈ coupledDomain (A.test i).geometry sign p →
          (source i sign q).value z =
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
  obtain ⟨far, hfar, hnorm⟩ := exists_normalizer_log_le_source_cost G Q last hlf a
    (G.sourcePrecision / 2) (div_pos G.sourcePrecision_positive zero_lt_two)
  refine ⟨far, hfar, normalizedPacketSource G far lf a hnorm, ?_, ?_, ?_, ?_⟩
  · intro i sign q z hz
    change (if z ∈ coupledDomain (A.test i).geometry sign p then _ else 0) = _
    rw [if_pos hz]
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
