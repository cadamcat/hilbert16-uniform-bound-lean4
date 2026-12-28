import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.CutoffExponentialCost
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
import Hilbert16.PackageProofs.TerminalIsolation.NormalizerBounds
/-!
# The terminal multiplier on original cutoff sources

For each fixed exponent and each positive loss allowance, one permitted
threshold pays the multiplier on all members and original cutoff sources.
The multiplier requires no additional normalization request.
Source: 03-separation.tex:379–411,1065–1116,1226–1238.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The same normalizer costs an arbitrarily small fraction of every cutoff cost. -/
theorem exists_normalizer_log_le_cutoff_source_cost (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (last : p.val + 1 = m)
    {lf : Fin k} (hlf : F.freeNode lf = p) (a eta : ℝ) (heta : 0 < eta) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (q : Fin (G.packet i sign).sourceCount) (rule : C.Cutoff) (r : Fin m)
        (hrj : r < (G.packet i sign).sourceBand q) (hr : r ∉ Set.range F.freeNode)
        (hbefore : ∀ l, l < (G.packet i sign).sourceBand q → F.coefficient r l = 0)
        (cosineNode : Option (Fin m))
        (hlater : ∀ l, cosineNode = some l → (G.packet i sign).sourceBand q ≤ l),
        ((G.packet i sign).source q).mechanism = .cutoff rule r hrj hr hbefore cosineNode hlater →
        ∀ z, z ∈ coupledDomain (A.test i).geometry sign p →
          far.threshold.Ready (A.test i).path z.re → ((G.packet i sign).source q).value z ≠ 0 →
          logPlusNorm (terminalNormalizer (A.test i).path lf a z) ≤
            eta * ((G.packet i sign).source q).cost z := by
  let B := Real.log (|a| / eta + 1)
  have hfactor_positive : 0 < |a| / eta + 1 := by positivity
  have hfactor : |a| ≤ eta * Real.exp B := by
    dsimp only [B]
    rw [Real.exp_log hfactor_positive, mul_add, mul_one,
      mul_div_cancel₀ _ heta.ne']
    linarith
  obtain ⟨far, hfar, hcost⟩ := exists_terminal_cutoff_exponential_cost G Q last
    A.commonBound B A.commonBound_positive.le
  refine ⟨far, hfar, ?_⟩
  intro i sign q rule r hrj hr hbefore cosineNode hlater hmechanism z hz hready hnonzero
  have hband := (G.packet i sign).source_in_band q hnonzero
  have hfp : 0 ≤ (A.test i).path.referenceLog p z.re :=
    (zero_lt_one.trans ((A.test i).geometry.reference_positive sign
      ((G.packet i sign).sourceBand q) p z.re hband.1)).le
  calc
    logPlusNorm (terminalNormalizer (A.test i).path lf a z) ≤
        |a| * Real.exp ((A.test i).geometry.constant *
          (A.test i).path.referenceLog p z.re) :=
      normalizer_log_bound (A.test i).geometry hlf a sign
        ((G.packet i sign).sourceBand q) ((G.packet i sign).sourceBand_le q) hband
    _ ≤ |a| * Real.exp (A.commonBound * (A.test i).path.referenceLog p z.re) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (A.geometry_bound i) hfp)) (abs_nonneg a)
    _ ≤ (eta * Real.exp B) * Real.exp (A.commonBound *
        (A.test i).path.referenceLog p z.re) :=
      mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le
    _ = eta * Real.exp (A.commonBound * (A.test i).path.referenceLog p z.re + B) := by
      rw [Real.exp_add]
      ring
    _ ≤ eta * ((G.packet i sign).source q).cost z :=
      mul_le_mul_of_nonneg_left (hcost i sign q rule r hrj hr hbefore cosineNode hlater
        hmechanism z hz hready hnonzero) heta.le

end Hilbert16.PackageProofs.TerminalIsolation
