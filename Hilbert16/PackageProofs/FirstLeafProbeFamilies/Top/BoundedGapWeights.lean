import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CentralWeightedOptimization
/-!
# Uniform escape of the bounded-slope weight

The original angular gap-speed estimate has one common polynomial majorant.
Exponential growth then makes the bounded-slope weight exceed any fixed
coefficient after a numerical threshold on the original preceding gap.
Source: 02-flags.tex:366–407;03-separation.tex:921–942,1396–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The original common geometry controls majorize the preceding gap speed
by one polynomial in the gap at every point of the actual proxy domain. -/
theorem probe_gap_speed_polynomial_bound (B : CoupledProxyFamily G)
    (i : ι) (hp : 0 < p.val) {a : ℂ} (ha : a ∈ B.domain i)
    (hgap : 1 ≤ precedingGap (A.test i).path p hp a.re) :
    precedingGapSpeed (A.test i).path p hp a.re ≤
      A.commonBound * precedingGap (A.test i).path p hp a.re ^ (A.polylogBound + 1) := by
  let g := precedingGap (A.test i).path p hp a.re
  have hg : 1 ≤ g := hgap
  obtain ⟨sign, j, hj, hroom, hstop⟩ := ha
  have hold := (B.narrowing i).domains sign j hroom
  have hbase : 1 + Real.log g ≤ g := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < g)]
  have hbase0 : 0 ≤ 1 + Real.log g := by linarith [Real.log_nonneg hg]
  have hpow : (1 + Real.log g) ^ (A.test i).geometry.polylogPower ≤ g ^ A.polylogBound :=
    (pow_le_pow_left₀ hbase0 hbase _).trans (pow_le_pow_right₀ hg (A.polylog_bound i))
  have hmajor := ((A.test i).geometry.real_gap_bounds sign j (previousLevel p hp) p
    a.re hold.1 (by change p.val - 1 < p.val; omega)).2
  change precedingGapSpeed (A.test i).path p hp a.re ≤
    (A.test i).geometry.constant * g * (1 + Real.log g) ^ (A.test i).geometry.polylogPower at hmajor
  calc
    _ ≤ (A.test i).geometry.constant * g * (1 + Real.log g) ^ (A.test i).geometry.polylogPower := hmajor
    _ ≤ (A.commonBound * g) * g ^ A.polylogBound :=
      mul_le_mul (mul_le_mul_of_nonneg_right (A.geometry_bound i) (by linarith)) hpow
        (pow_nonneg hbase0 _) (mul_nonneg A.commonBound_positive.le (by linarith))
    _ = _ := by rw [pow_succ]; ring

/-- Exponential growth pays every positive denominator under a fixed
polynomial majorant, uniformly in the denominator and the target. -/
theorem probe_exponential_over_polynomial_weight (C c L : ℝ) (N : ℕ)
    (hC : 0 < C) (hc : 0 < c) (hL : 0 ≤ L) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ g d : ℝ, U ≤ g → 0 < d → d ≤ C * g ^ N →
      L ≤ c * Real.exp g / d := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((Real.tendsto_exp_div_pow_atTop N).eventually_ge_atTop (L * C / c))
  refine ⟨max 1 T, le_max_left _ _, ?_⟩
  intro g d hg hd hmajor
  have hg0 : 0 < g := by linarith [le_max_left (1 : ℝ) T]
  have hquot := (le_div_iff₀ (pow_pos hg0 N)).mp (hT g ((le_max_right _ _).trans hg))
  have hpaid : L * (C * g ^ N) ≤ c * Real.exp g := by
    have h := mul_le_mul_of_nonneg_left hquot hc.le
    have hid : c * (L * C / c * g ^ N) = L * (C * g ^ N) := by
      field_simp
    rwa [hid] at h
  exact (le_div_iff₀ hd).mpr ((mul_le_mul_of_nonneg_left hmajor hL).trans hpaid)

/-- One gap threshold makes the actual bounded-slope weight pay a fixed
common coefficient throughout the original proxy family. -/
theorem probe_bounded_weight_threshold (B : CoupledProxyFamily G) (hp : 0 < p.val)
    (precision c L : ℝ) (hprecision : 0 < precision) (hc : 0 < c) (hL : 0 ≤ L) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ i a, a ∈ B.domain i →
      U ≤ precedingGap (A.test i).path p hp a.re →
      L ≤ precision / 2 * (c * Real.exp (precedingGap (A.test i).path p hp a.re) /
        precedingGapSpeed (A.test i).path p hp a.re) := by
  obtain ⟨U, hU, hweight⟩ := probe_exponential_over_polynomial_weight
    A.commonBound (precision / 2 * c) L (A.polylogBound + 1)
    A.commonBound_positive (mul_pos (by linarith) hc) hL
  refine ⟨U, hU, ?_⟩
  intro i a ha hgap
  have h := hweight (precedingGap (A.test i).path p hp a.re)
    (precedingGapSpeed (A.test i).path p hp a.re) hgap
    (probe_preceding_gap_speed_positive B i hp ha)
    (probe_gap_speed_polynomial_bound B i hp ha (hU.trans hgap))
  convert h using 1 <;> ring

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
