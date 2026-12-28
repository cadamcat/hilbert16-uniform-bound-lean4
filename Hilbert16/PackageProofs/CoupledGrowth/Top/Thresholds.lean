import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Uniform numerical thresholds for growth

Source: 03-separation.tex:149–172,435–500,1376–1394.
-/

noncomputable section

namespace Hilbert16.PackageProofs.CoupledGrowth

open Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators

/-- Retain the old threshold and increase every named reference comparison. -/
noncomputable def raiseComparisonThreshold {m : ℕ}
    (base reference : RateThreshold m) (level : ℝ) : RateThreshold m :=
  ⟨base.comparisons ++ reference.comparisons.map (fun e => (e.1, max e.2 level))⟩

theorem raiseComparisonThreshold_ready_base {m k : ℕ} {F : FlagSignature m k}
    {base reference : RateThreshold m} {level : ℝ} {P : FreePath F} {u : ℝ}
    (h : (raiseComparisonThreshold base reference level).Ready P u) : base.Ready P u := by
  intro e he
  exact h e (List.mem_append_left _ he)

theorem raiseComparisonThreshold_level {m k : ℕ} {F : FlagSignature m k}
    {base reference : RateThreshold m} {level : ℝ} {P : FreePath F} {u : ℝ}
    (h : (raiseComparisonThreshold base reference level).Ready P u)
    {e : RateExpression m × ℝ} (he : e ∈ reference.comparisons) :
    level ≤ e.1.eval P u := by
  have hmem : (e.1, max e.2 level) ∈ (raiseComparisonThreshold base reference level).comparisons :=
    List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  exact (le_max_right _ _).trans (h _ hmem)


variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Increasing the original named comparisons preserves packet and room
readiness and introduces no new comparison expression. -/
noncomputable def enlargeCoupledFarThreshold (base : CoupledFarThreshold G) (level : ℝ) :
    CoupledFarThreshold G where
  threshold := raiseComparisonThreshold base.threshold A.threshold level
  expressions := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact base.expressions e he
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
      exact ⟨t, ht, rfl⟩
  packet_ready := fun i u h => base.packet_ready i u (raiseComparisonThreshold_ready_base h)


/-- Smooth reference logarithms extend the smallest-log clock identity
to the left endpoint of the real path ray. -/
theorem smallest_log_of_start_le (P : FreePath F) {u : ℝ} (hu : P.start ≤ u) :
    P.referenceLog P.smallestNode u = Real.exp u := by
  have h : EqOn (P.referenceLog P.smallestNode) Real.exp (Ioi P.start) :=
    fun v hv => P.smallest_log v hv
  apply h.closure (P.referenceLog_smooth P.smallestNode).continuous Real.continuous_exp
  simpa only [closure_Ioi, mem_Ici] using hu


/-- Every prescribed numerical floor can be imposed by the existing
smallest-log comparison, uniformly even at a path's left endpoint. -/
theorem exists_coupled_threshold_real_floor (base : CoupledFarThreshold G) (U : ℝ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i u, (A.test i).path.start ≤ u →
        far.threshold.Ready (A.test i).path u → U < u := by
  let far := enlargeCoupledFarThreshold base (Real.exp (U + 1))
  refine ⟨far, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i u hstart hready
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons (A.test i).path.smallestNode
  have hclock := raiseComparisonThreshold_level hready he
  rw [hexpr] at hclock
  change Real.exp (U + 1) ≤ (A.test i).path.referenceLog (A.test i).path.smallestNode u at hclock
  rw [smallest_log_of_start_le (A.test i).path hstart] at hclock
  have hu := Real.exp_le_exp.mp hclock
  linarith


/-- An exponential divided by a fixed polynomial eventually dominates
every fixed affine function, with a numerical threshold. -/
theorem exists_exp_div_pow_ge_affine (a d L B : ℝ) (P : ℕ)
    (ha : 0 < a) (hd : 0 < d) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ f : ℝ, T ≤ f →
      L * f + B ≤ a * Real.exp f / (d * (1 + f) ^ P) := by
  let M := |L| + |B| + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  let D := d * (2 : ℝ) ^ P * M
  have hD : 0 < D := mul_pos (mul_pos hd (pow_pos (by norm_num) _)) hM
  have hpoly := ((isLittleO_pow_exp_pos_mul_atTop (P + 1) zero_lt_one).const_mul_left D).bound ha
  obtain ⟨T, hT⟩ := eventually_atTop.mp hpoly
  refine ⟨max 1 T, le_max_left _ _, ?_⟩
  intro f hf
  have hf1 : 1 ≤ f := (le_max_left _ _).trans hf
  have hf0 : 0 ≤ f := zero_le_one.trans hf1
  have hb := hT f ((le_max_right _ _).trans hf)
  rw [Real.norm_of_nonneg (mul_nonneg hD.le (pow_nonneg hf0 _)),
    Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at hb
  have hpow : (1 + f) ^ P ≤ (2 : ℝ) ^ P * f ^ P := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hlinear : L * f + B ≤ M * f := by
    have hL := mul_le_mul_of_nonneg_right (le_abs_self L) hf0
    have hB := mul_le_mul_of_nonneg_left hf1 (abs_nonneg B)
    dsimp only [M]
    nlinarith [le_abs_self B]
  apply hlinear.trans
  apply (le_div_iff₀ (mul_pos hd (pow_pos (by linarith) _))).mpr
  calc
    M * f * (d * (1 + f) ^ P) ≤ M * f * (d * ((2 : ℝ) ^ P * f ^ P)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hd.le) (mul_nonneg hM.le hf0)
    _ = D * f ^ (P + 1) := by dsimp only [D]; rw [pow_succ]; ring
    _ ≤ a * Real.exp f := hb


end Hilbert16.PackageProofs.CoupledGrowth
