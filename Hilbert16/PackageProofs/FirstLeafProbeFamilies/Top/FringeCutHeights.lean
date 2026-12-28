import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.BoundedGapWeights
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CutClockThresholds
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FringeHeightBounds
/-!
# Fractional left heights on bounded preceding fringes

The quarter-size log on the actual left cuts is absorbed by the
exponential-over-polynomial target height. All thresholds use the original
log, gap and anchor-clock comparisons, with one choice for the whole family.
Source: 03-separation.tex:807–817,909–942,1380–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- A fixed polynomial loss is smaller than the exponential gain between
the quarter-log left height and the full-log target height. -/
theorem probe_quarter_height_absorption (K L ρ : ℝ) (N : ℕ)
    (hK : 0 < K) (hL : 0 ≤ L) (hρ : 0 < ρ) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ f : ℝ, U ≤ f →
      L * Real.exp (f / 4) ≤ ρ * (Real.exp f / (K * f ^ N)) := by
  obtain ⟨T, hT, hpay⟩ := probe_exponential_over_polynomial_weight
    ((4 / 3 : ℝ) ^ N) ρ (L * K) N (pow_pos (by norm_num) _) hρ
      (mul_nonneg hL hK.le)
  refine ⟨max 1 ((4 / 3 : ℝ) * T), le_max_left _ _, ?_⟩
  intro f hf
  have hfpos : 0 < f := by linarith [le_max_left (1 : ℝ) ((4 / 3 : ℝ) * T)]
  have hscaled : T ≤ (3 / 4 : ℝ) * f := by
    linarith [le_max_right (1 : ℝ) ((4 / 3 : ℝ) * T)]
  have hmajor : f ^ N ≤ (4 / 3 : ℝ) ^ N * ((3 / 4 : ℝ) * f) ^ N := by
    rw [← mul_pow]
    have heq : (4 / 3 : ℝ) * ((3 / 4 : ℝ) * f) = f := by ring
    rw [heq]
  have hpaid := (le_div_iff₀ (pow_pos hfpos N)).mp
    (hpay ((3 / 4 : ℝ) * f) (f ^ N) hscaled (pow_pos hfpos N) hmajor)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (mul_pos hK (pow_pos hfpos N))).mpr
  calc
    _ = ((L * K) * f ^ N) * Real.exp (f / 4) := by ring
    _ ≤ (ρ * Real.exp ((3 / 4 : ℝ) * f)) * Real.exp (f / 4) :=
      mul_le_mul_of_nonneg_right hpaid (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The original bounded cuts have negligible left height on every
preceding-fringe target with slope below a fixed positive bound. -/
theorem probe_bounded_fringe_cut_height_fraction (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (hp : 0 < p.val) (left : ι → ℝ)
    (hnonempty : ∀ i, (leftProxyHeights B i (left i)).Nonempty)
    (M ρ : ℝ) (hM : 0 < M) (hρ : 0 < ρ) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign a, a ∈ precedingFringeTargets B i sign hp →
        H.Ready (A.test i).path a.re →
        precedingSlope (A.test i).path p hp a.re ≤ M →
        4 * (A.test i).path.referenceLog p (left i) ≤ (A.test i).path.referenceLog p a.re →
        sSup (leftProxyHeights B i (left i)) ≤ ρ * B.x i a := by
  let K := A.commonBound ^ 2 * (1 + M) * ratios.comparison
  have hK : 0 < K := mul_pos (mul_pos (sq_pos_of_pos A.commonBound_positive)
    (by linarith)) ratios.comparison_positive
  obtain ⟨U, hU, habsorb⟩ := probe_quarter_height_absorption K B.comparison ρ
    (A.polylogBound + 1) hK B.comparison_positive.le hρ
  let gap : RateExpression m := .add (.logarithm (previousLevel p hp))
    (.mul (.constant (-1)) (.logarithm p))
  let H : RateThreshold m := ⟨ratios.far.threshold.comparisons ++
    [(RateExpression.logarithm p, U), (gap, 1)]⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact ratios.far.expressions e he
    rcases List.mem_cons.mp he with he | he
    · subst e
      obtain ⟨t, ht, heq⟩ := A.logarithm_comparisons p
      exact ⟨t, ht, heq.symm⟩
    · have heq : e = (gap, 1) := List.mem_singleton.mp he
      subst e
      obtain ⟨t, ht, heq⟩ := A.gap_comparisons (previousLevel p hp) p
        (by change p.val - 1 < p.val; omega)
      exact ⟨t, ht, heq.symm⟩
  · intro i sign a ha hr hslope hquarter
    have hbase : ratios.far.threshold.Ready (A.test i).path a.re :=
      fun e he => hr e (List.mem_append_left _ he)
    have hlog : U ≤ (A.test i).path.referenceLog p a.re :=
      hr (RateExpression.logarithm p, U) (List.mem_append_right _ (by simp))
    have hgap : 1 ≤ precedingGap (A.test i).path p hp a.re := by
      have h := hr (gap, 1) (List.mem_append_right _ (by simp))
      simpa only [gap, RateExpression.eval, precedingGap, neg_mul, one_mul,
        ← sub_eq_add_neg] using h
    have hsup : sSup (leftProxyHeights B i (left i)) ≤
        B.comparison * Real.exp ((A.test i).path.referenceLog p a.re / 4) := by
      apply csSup_le (hnonempty i)
      rintro v ⟨w, hw, hre, rfl⟩
      have h := B.barrier_bound i w hw
      simp only [CoupledProxyFamily.x, CoupledProxyFamily.barrier, hre, FreePath.scale] at h
      exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
        B.comparison_positive.le)
    exact hsup.trans ((habsorb _ hlog).trans (mul_le_mul_of_nonneg_left
      (probe_bounded_fringe_height_lower B ratios M hM i sign hp ha hbase hgap hslope) hρ.le))

/-- One allowed threshold also places all fringe targets beyond the actual
cuts, retaining a common left-height fraction down to slope zero. -/
theorem probe_fringe_cut_clock_threshold (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (hp : 0 < p.val) (left : ι → ℝ)
    (hnonempty : ∀ i, (leftProxyHeights B i (left i)).Nonempty)
    (L : ℝ) (gap : ∀ i u, (A.test i).workingAnchor + L ≤ u → left i < u ∧
      4 * (A.test i).path.referenceLog p (left i) ≤ (A.test i).path.referenceLog p u)
    (offset : ℝ) (hanchor : ∀ i, (A.test i).workingAnchor ≤ (A.test i).path.anchor + offset)
    (clock : ∃ t ∈ A.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (M ρ : ℝ) (hM : 0 < M) (hρ : 0 < ρ) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign a, a ∈ precedingFringeTargets B i sign hp →
        H.Ready (A.test i).path a.re → precedingSlope (A.test i).path p hp a.re ≤ M →
        left i < a.re ∧ sSup (leftProxyHeights B i (left i)) ≤ ρ * B.x i a := by
  obtain ⟨H₀, hexpr₀, hfrac⟩ :=
    probe_bounded_fringe_cut_height_fraction B ratios hp left hnonempty M ρ hM hρ
  obtain ⟨H₁, hexpr₁, hplace⟩ := probe_cut_clock_threshold A offset L hanchor clock
  let H : RateThreshold m := ⟨H₀.comparisons ++ H₁.comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hexpr₀ e he
    · exact hexpr₁ e he
  · intro i sign a ha hr hslope
    have h₀ : H₀.Ready (A.test i).path a.re := fun e he => hr e (List.mem_append_left _ he)
    have h₁ : H₁.Ready (A.test i).path a.re := fun e he => hr e (List.mem_append_right _ he)
    have hg := gap i a.re (hplace i a.re h₁)
    exact ⟨hg.1, hfrac i sign a ha h₀ hslope hg.2⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
