import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.BoundedGapWeights
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CentralWeightedOptimization
/-!
# Lower heights on bounded preceding fringes

The original gap and real-speed controls give a polynomial lower bound
for the preceding slope. The fringe comparison then bounds the target
height from below, uniformly over all positive slopes below a fixed bound.
Source: 02-flags.tex:366–407;03-separation.tex:901–942,1376–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- One common polynomial bounds the real speed on the actual proxy domain. -/
theorem probe_real_speed_polynomial_bound (B : CoupledProxyFamily G)
    (i : ι) {a : ℂ} (ha : a ∈ B.domain i) :
    0 < (A.test i).path.rate p a.re ∧
      (A.test i).path.rate p a.re ≤ A.commonBound *
        (A.test i).path.referenceLog p a.re ^ (A.polylogBound + 1) := by
  obtain ⟨sign, j, hj, hroom, hstop⟩ := ha
  have hold := (B.narrowing i).domains sign j hroom
  let f := (A.test i).path.referenceLog p a.re
  have hf : 1 ≤ f := ((A.test i).geometry.reference_positive sign j p a.re hold.1).le
  have hbase : 1 + Real.log f ≤ f := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < f)]
  have hbase0 : 0 ≤ 1 + Real.log f := by linarith [Real.log_nonneg hf]
  have hpow : (1 + Real.log f) ^ (A.test i).geometry.polylogPower ≤ f ^ A.polylogBound :=
    (pow_le_pow_left₀ hbase0 hbase _).trans (pow_le_pow_right₀ hf (A.polylog_bound i))
  have hr := (A.test i).geometry.real_rate_bounds sign j p a.re hold.1
  refine ⟨(div_pos (by change 0 < f; linarith)
    (A.test i).geometry.constant_positive).trans_le hr.1, ?_⟩
  calc
    _ ≤ (A.test i).geometry.constant * f * (1 + Real.log f) ^
        (A.test i).geometry.polylogPower := hr.2
    _ ≤ (A.commonBound * f) * f ^ A.polylogBound :=
      mul_le_mul (mul_le_mul_of_nonneg_right (A.geometry_bound i) (by linarith)) hpow
        (pow_nonneg hbase0 _) (mul_nonneg A.commonBound_positive.le (by linarith))
    _ = _ := by rw [pow_succ]; ring

/-- A gap of at least one prevents the bounded preceding slope from
decaying faster than a common reciprocal polynomial in the current log. -/
theorem probe_preceding_slope_polynomial_lower (B : CoupledProxyFamily G)
    (i : ι) (hp : 0 < p.val) {a : ℂ} (ha : a ∈ B.domain i)
    (hgap : 1 ≤ precedingGap (A.test i).path p hp a.re) :
    1 / (A.commonBound ^ 2 * (A.test i).path.referenceLog p a.re ^
      (A.polylogBound + 1)) ≤ precedingSlope (A.test i).path p hp a.re := by
  have hr := probe_real_speed_polynomial_bound B i ha
  obtain ⟨sign, j, hj, hroom, hstop⟩ := ha
  have hold := (B.narrowing i).domains sign j hroom
  have hf := (A.test i).geometry.reference_positive sign j p a.re hold.1
  have hd := ((A.test i).geometry.real_gap_bounds sign j (previousLevel p hp) p
    a.re hold.1 (by change p.val - 1 < p.val; omega)).1
  change precedingGap (A.test i).path p hp a.re / (A.test i).geometry.constant ≤
    precedingGapSpeed (A.test i).path p hp a.re at hd
  have hdmin : 1 / A.commonBound ≤ precedingGapSpeed (A.test i).path p hp a.re := by
    calc
      _ ≤ 1 / (A.test i).geometry.constant :=
        div_le_div_of_nonneg_left (by norm_num) (A.test i).geometry.constant_positive
          (A.geometry_bound i)
      _ ≤ precedingGap (A.test i).path p hp a.re / (A.test i).geometry.constant :=
        div_le_div_of_nonneg_right hgap (A.test i).geometry.constant_positive.le
      _ ≤ _ := hd
  have hpoly : 0 < A.commonBound * (A.test i).path.referenceLog p a.re ^
      (A.polylogBound + 1) := mul_pos A.commonBound_positive (pow_pos (by linarith) _)
  calc
    _ = (1 / A.commonBound) / (A.commonBound *
        (A.test i).path.referenceLog p a.re ^ (A.polylogBound + 1)) := by
      field_simp
    _ ≤ precedingGapSpeed (A.test i).path p hp a.re /
        (A.commonBound * (A.test i).path.referenceLog p a.re ^ (A.polylogBound + 1)) :=
      div_le_div_of_nonneg_right hdmin hpoly.le
    _ ≤ _ := div_le_div_of_nonneg_left
      (probe_preceding_gap_speed_positive B i hp ⟨sign, j, hj, hroom, hstop⟩).le hr.1 hr.2

/-- The original fringe height has one exponential-over-polynomial lower
bound for every slope below a fixed positive upper bound. -/
theorem probe_bounded_fringe_height_lower (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (M : ℝ) (hM : 0 < M)
    (i : ι) (sign : Bool) (hp : 0 < p.val) {a : ℂ}
    (ha : a ∈ precedingFringeTargets B i sign hp)
    (hr : ratios.far.threshold.Ready (A.test i).path a.re)
    (hgap : 1 ≤ precedingGap (A.test i).path p hp a.re)
    (hslope : precedingSlope (A.test i).path p hp a.re ≤ M) :
    Real.exp ((A.test i).path.referenceLog p a.re) /
      (A.commonBound ^ 2 * (1 + M) * ratios.comparison *
        (A.test i).path.referenceLog p a.re ^ (A.polylogBound + 1)) ≤ B.x i a := by
  have hdomain : a ∈ B.domain i := ⟨sign, ha.1⟩
  have hlower := probe_preceding_slope_polynomial_lower B i hp hdomain hgap
  have hspeed := probe_real_speed_polynomial_bound B i hdomain
  have hslope0 : 0 < precedingSlope (A.test i).path p hp a.re :=
    div_pos (probe_preceding_gap_speed_positive B i hp hdomain) hspeed.1
  have hcompare := (ratios.fringe_comparison i sign hp a ha hr).1
  let f := (A.test i).path.referenceLog p a.re
  let r := precedingSlope (A.test i).path p hp a.re
  have hpos : 0 < 1 + r := by dsimp only [r]; linarith
  calc
    _ = (Real.exp f * (1 / (A.commonBound ^ 2 * f ^ (A.polylogBound + 1)))) /
        (1 + M) / ratios.comparison := by dsimp only [f]; field_simp
    _ ≤ (Real.exp f * r) / (1 + M) / ratios.comparison :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlower (Real.exp_pos _).le) (by linarith))
          ratios.comparison_positive.le
    _ ≤ (Real.exp f * r) / (1 + r) / ratios.comparison :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_left
        (mul_pos (Real.exp_pos _) hslope0).le hpos (by dsimp only [r]; linarith))
          ratios.comparison_positive.le
    _ ≤ _ := hcompare

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
