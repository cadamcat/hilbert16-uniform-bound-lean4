import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.SourceEnvelope.Top.JoinEnvelope
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
/-!
# Uniform escape against the exponential

Source: 03-separation.tex:549–550,776–786.
-/

noncomputable section
namespace Hilbert16.PackageProofs.SourceRatios
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A double exponential eventually dominates every fixed multiple of the
exponential. -/
theorem mul_exp_le_exp_mul_exp {L c u : ℝ} (hc : 0 < c)
    (hu : Real.log (2 * |L| / c ^ 2 + 1) < u) :
    L * Real.exp u ≤ Real.exp (c * Real.exp u) := by
  set t := Real.exp u with ht
  have hpos : 0 < 2 * |L| / c ^ 2 + 1 := by positivity
  have htlarge : 2 * |L| / c ^ 2 + 1 < t := by
    rw [ht, ← Real.exp_log hpos]
    exact Real.exp_lt_exp.mpr hu
  have htpos : 0 < t := Real.exp_pos u
  have hquad : (c * t) ^ 2 / 2 ≤ Real.exp (c * t) := by
    have := Real.pow_div_factorial_le_exp _ (mul_pos hc htpos).le 2
    simpa using this
  have hLt : 2 * |L| ≤ c ^ 2 * t := by
    have h1 : 2 * |L| / c ^ 2 ≤ t := by linarith
    have hc2 : 0 < c ^ 2 := by positivity
    calc 2 * |L| = (2 * |L| / c ^ 2) * c ^ 2 := by field_simp
      _ ≤ t * c ^ 2 := mul_le_mul_of_nonneg_right h1 hc2.le
      _ = c ^ 2 * t := by ring
  calc L * t ≤ |L| * t := mul_le_mul_of_nonneg_right (le_abs_self L) htpos.le
    _ ≤ (c * t) ^ 2 / 2 := by nlinarith
    _ ≤ Real.exp (c * t) := hquad

/-- Uniform escape against the exponential, from the common double-exponential
source envelope. Source: 03-separation.tex:549–550, 776–786. -/
theorem exists_source_escape_exponential (G : CoupledFamily A E p ell)
    (S : CoupledSourceEnvelope G) (B : CoupledProxyFamily G)
    (far : CoupledFarThreshold G) :
    ∀ L : ℝ, 0 < L → ∃ H : CoupledFarThreshold G,
      (∀ i u, H.threshold.Ready (A.test i).path u → far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign q z, z ∈ coupledDomain (B.narrowing i).geometry sign p →
        H.threshold.Ready (A.test i).path z.re →
        ((G.packet i sign).source q).value z ≠ 0 →
        L * Real.exp z.re ≤ ((G.packet i sign).source q).cost z := by
  intro L _
  obtain ⟨H, hbase, hfloor⟩ := Hilbert16.PackageProofs.HolomorphicProxies.exists_coupled_threshold_real_floor
    (combineCoupledFarThreshold far S.far)
    (Real.log (2 * |L| / S.costConstant ^ 2 + 1))
  refine ⟨H, fun i u h => (combineCoupledFarThreshold_ready (hbase i u h)).1, ?_⟩
  intro i sign q z hz hready hnonzero
  have hold := (B.narrowing i).coupled_subset sign hz
  have hstart := path_start_lt_of_coupledDomain_mem (A.test i).geometry hold
  have hboth := combineCoupledFarThreshold_ready (hbase i z.re hready)
  exact (mul_exp_le_exp_mul_exp S.costConstant_positive
    (hfloor i z.re hstart.le hready)).trans
      (S.double_exponential i sign q z hold hboth.2 hnonzero)

end Hilbert16.PackageProofs.SourceRatios
