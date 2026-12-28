import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ReferenceBackstep
/-!
# Reference gaps and fractional heights after the bounded safe cuts

One fixed interval after the cut allowance gives the factor-four reference
gap. On central targets a further finite numerical threshold makes every
left-column height smaller than a prescribed fraction of the target height.
Source: 03-separation.tex:807–817,888–898,1380–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Every target after one common interval has the actual reference gap
from the chosen bounded cuts. -/
theorem probe_bounded_cut_reference_gap (B : CoupledProxyFamily G)
    (growth : CoupledProxyGrowth G B) (hp : 0 < p.val) (M : ℝ) (hM : 0 ≤ M)
    (left : ι → ℝ)
    (hstart : ∀ i, (A.test i).workingAnchor - R.backstep + growth.backstep ≤ left i)
    (hupper : ∀ i, left i ≤ (A.test i).workingAnchor + M) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i u, (A.test i).workingAnchor + L ≤ u →
      left i < u ∧ 4 * (A.test i).path.referenceLog p (left i) ≤
        (A.test i).path.referenceLog p u := by
  let L := M + A.commonBound * Real.log 4 + 1
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hproduct : 0 < A.commonBound * Real.log 4 := mul_pos A.commonBound_positive hlog
  refine ⟨L, by dsimp only [L]; linarith, ?_⟩
  intro i u hu
  have hlt : left i < u := by dsimp only [L] at hu; linarith [hupper i]
  refine ⟨hlt, probe_reference_backstep_of_window i (left i) u ?_ hlt ?_⟩
  · linarith [(A.test i).geometry_backstep, hstart i, growth.backstep_pos hp]
  · have hg := mul_le_mul_of_nonneg_right (A.geometry_bound i) hlog.le
    dsimp only [L] at hu
    linarith [hupper i]

/-- A target on the central region has a uniformly dominating height
once it is beyond the actual cuts and their common reference gap. -/
theorem probe_bounded_cut_height_fraction (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (left : ι → ℝ)
    (hnonempty : ∀ i, (leftProxyHeights B i (left i)).Nonempty)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i z, z ∈ centralCoupledTargets B i → H.Ready (A.test i).path z.re →
        4 * (A.test i).path.referenceLog p (left i) ≤ (A.test i).path.referenceLog p z.re →
        sSup (leftProxyHeights B i (left i)) ≤ ρ * B.x i z := by
  let c := ρ / (B.comparison * ratios.comparison)
  have hc : 0 < c := div_pos hρ (mul_pos B.comparison_positive ratios.comparison_positive)
  let level := -(4 / 3 : ℝ) * Real.log c
  let H : RateThreshold m :=
    ⟨ratios.far.threshold.comparisons ++ [(RateExpression.logarithm p, level)]⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact ratios.far.expressions e he
    · have heq : e = (RateExpression.logarithm p, level) := by simpa only [List.mem_singleton] using he
      subst e
      obtain ⟨t, ht, heq⟩ := A.logarithm_comparisons p
      exact ⟨t, ht, heq.symm⟩
  · intro i z hz hready hgap
    have hbase : ratios.far.threshold.Ready (A.test i).path z.re :=
      fun e he => hready e (List.mem_append_left _ he)
    have hlevel : level ≤ (A.test i).path.referenceLog p z.re :=
      hready (RateExpression.logarithm p, level) (List.mem_append_right _ (by simp))
    have hsup : sSup (leftProxyHeights B i (left i)) ≤
        B.comparison * (A.test i).path.scale p (left i) := by
      apply csSup_le (hnonempty i)
      rintro v ⟨w, hw, hre, rfl⟩
      simpa only [CoupledProxyFamily.x, CoupledProxyFamily.barrier, hre] using B.barrier_bound i w hw
    let f := (A.test i).path.referenceLog p z.re
    have hquarter : sSup (leftProxyHeights B i (left i)) ≤ B.comparison * Real.exp (f / 4) := by
      refine hsup.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) B.comparison_positive.le)
      dsimp only [f]
      linarith
    have hexp : Real.exp (f / 4) ≤ c * Real.exp f := by
      calc
        _ ≤ Real.exp (Real.log c + f) := Real.exp_le_exp.mpr (by dsimp only [level, f] at *; linarith)
        _ = _ := by rw [Real.exp_add, Real.exp_log hc]
    have hcentral := (ratios.central_comparison i z hz hbase).1
    calc
      sSup (leftProxyHeights B i (left i)) ≤ B.comparison * Real.exp (f / 4) := hquarter
      _ ≤ B.comparison * (c * Real.exp f) := mul_le_mul_of_nonneg_left hexp B.comparison_positive.le
      _ = ρ * ((A.test i).path.scale p z.re / ratios.comparison) := by
        dsimp only [c, f, FreePath.scale]
        field_simp [ne_of_gt B.comparison_positive, ne_of_gt ratios.comparison_positive]
      _ ≤ ρ * B.x i z := mul_le_mul_of_nonneg_left hcentral hρ.le

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
