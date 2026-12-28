import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.SlopeWeights
/-!
Reference logarithms increase on the closed real ray of an angular
geometry. The fixed backstep therefore bounds the entire safe left-column
height by a quarter-reference exponential at each forward target. Central
target comparisons absorb that height uniformly, as in §3, lines 909–942.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The actual reference logarithms increase strictly even when the
starting endpoint is included. -/
theorem strictMonoOn_referenceLog (geometry : AngularGeometry P) (j : Fin m) :
    StrictMonoOn (P.referenceLog j) (Ici geometry.commonStart) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact (P.referenceLog_smooth j).continuous.continuousOn
  · intro u hu
    have hu' : geometry.commonStart < u := by simpa only [interior_Ici, mem_Ioi] using hu
    exact geometry.rates_positive true j u (by rwa [geometry.common_start])

/-- The reference lower bound extends continuously to the starting
endpoint of the geometry. -/
theorem one_le_referenceLog_of_commonStart_le (geometry : AngularGeometry P)
    (j : Fin m) {u : ℝ} (hu : geometry.commonStart ≤ u) : 1 ≤ P.referenceLog j u := by
  have hclosed : IsClosed {v : ℝ | 1 ≤ P.referenceLog j v} :=
    isClosed_le continuous_const (P.referenceLog_smooth j).continuous
  have hsub : Ioi geometry.commonStart ⊆ {v : ℝ | 1 ≤ P.referenceLog j v} := by
    intro v hv
    exact (geometry.reference_positive true j j v (by rwa [geometry.common_start])).le
  exact closure_minimal hsub hclosed (by simpa only [closure_Ioi, mem_Ici] using hu)

variable {Tag : Type} {n : ℕ} {b : Space n} {C : PacketCore Tag F n b}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- The fixed left column belongs to the original closed geometry ray. -/
theorem commonStart_le_left_column (B : CoupledProxyFamily G)
    {growth : CoupledProxyGrowth G B} (L : CoupledLeftColumns G B growth) (i : ι) :
    (A.test i).geometry.commonStart ≤ L.column i := by
  exact (le_of_eq (A.test i).geometry_backstep).trans (L.backstep i)

/-- The reference backstep forces a strict margin before the anchor. -/
theorem left_column_lt_workingAnchor (B : CoupledProxyFamily G)
    {growth : CoupledProxyGrowth G B} (L : CoupledLeftColumns G B growth) (i : ι) :
    L.column i < (A.test i).workingAnchor := by
  have hone := one_le_referenceLog_of_commonStart_le (A.test i).geometry p
    (commonStart_le_left_column B L i)
  have hne : L.column i ≠ (A.test i).workingAnchor := by
    intro heq
    have hback := L.reference_backstep i
    rw [← heq] at hback
    linarith
  exact lt_of_le_of_ne (L.before_anchor i) hne

/-- Every forward target retains the full reference backstep. -/
theorem reference_backstep_le_target (B : CoupledProxyFamily G)
    {growth : CoupledProxyGrowth G B} (L : CoupledLeftColumns G B growth)
    {i : ι} {u : ℝ} (hu : (A.test i).workingAnchor ≤ u) :
    4 * (A.test i).path.referenceLog p (L.column i) ≤ (A.test i).path.referenceLog p u := by
  have hanchor : (A.test i).geometry.commonStart ≤ (A.test i).workingAnchor :=
    (commonStart_le_left_column B L i).trans (L.before_anchor i)
  exact (L.reference_backstep i).trans
    ((strictMonoOn_referenceLog (A.test i).geometry p).monotoneOn hanchor (hanchor.trans hu) hu)

/-- The entire fixed-column height has a quarter-reference exponential
bound at every forward target. -/
theorem leftProxyHeights_le_quarter_exp (B : CoupledProxyFamily G)
    {growth : CoupledProxyGrowth G B} (L : CoupledLeftColumns G B growth)
    {i : ι} {u : ℝ} (hu : (A.test i).workingAnchor ≤ u) :
    sSup (leftProxyHeights B i (L.column i)) ≤
      B.comparison * Real.exp ((A.test i).path.referenceLog p u / 4) := by
  refine (leftProxyHeights_le_reference_scale B L i).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) B.comparison_positive.le)
  have hback := reference_backstep_le_target B L hu
  linarith

/-- A common threshold makes the actual left-column height smaller than
any fixed positive fraction of every central target barrier. -/
theorem exists_central_left_height_fraction (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B)
    {growth : CoupledProxyGrowth G B} (L : CoupledLeftColumns G B growth)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u →
        ratios.far.threshold.Ready (A.test i).path u) ∧
      ∀ i a, a ∈ centralCoupledTargets B i → (A.test i).workingAnchor ≤ a.re →
        far.threshold.Ready (A.test i).path a.re → L.column i < a.re ∧
        sSup (leftProxyHeights B i (L.column i)) ≤ ρ * B.x i a := by
  let c := ρ / (B.comparison * ratios.comparison)
  have hc : 0 < c := div_pos hρ (mul_pos B.comparison_positive ratios.comparison_positive)
  obtain ⟨T, hT1, hT⟩ := exists_exp_half_le_scaled_exp_div_of_polylog 1 c 0 zero_lt_one hc
  let far := enlargeCoupledFarThreshold ratios.far T
  refine ⟨far, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i a ha hanchor hready
  refine ⟨(left_column_lt_workingAnchor B L i).trans_le hanchor, ?_⟩
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
  have hfT := raiseComparisonThreshold_level hready he
  rw [hexpr] at hfT
  change T ≤ (A.test i).path.referenceLog p a.re at hfT
  let f := (A.test i).path.referenceLog p a.re
  have hf1 : 1 ≤ f := hT1.trans hfT
  have hexp : Real.exp (f / 4) ≤ c * Real.exp f := by
    calc
      _ ≤ Real.exp (f / 2) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ _ := by
        simpa only [mul_one, pow_zero, div_one] using
          (hT f 1 hfT zero_lt_one (by simpa using hf1))
  have hcomparison := (ratios.central_comparison i a ha
    (raiseComparisonThreshold_ready_base hready)).1
  calc
    _ ≤ B.comparison * Real.exp (f / 4) := leftProxyHeights_le_quarter_exp B L hanchor
    _ ≤ B.comparison * (c * Real.exp f) :=
      mul_le_mul_of_nonneg_left hexp B.comparison_positive.le
    _ = ρ * ((A.test i).path.scale p a.re / ratios.comparison) := by
      dsimp only [c, f, FreePath.scale]
      field_simp [ne_of_gt B.comparison_positive, ne_of_gt ratios.comparison_positive]
    _ ≤ ρ * B.x i a := mul_le_mul_of_nonneg_left hcomparison hρ.le

end Hilbert16.Separation

#print axioms Hilbert16.Separation.strictMonoOn_referenceLog
#print axioms Hilbert16.Separation.one_le_referenceLog_of_commonStart_le
#print axioms Hilbert16.Separation.commonStart_le_left_column
#print axioms Hilbert16.Separation.left_column_lt_workingAnchor
#print axioms Hilbert16.Separation.reference_backstep_le_target
#print axioms Hilbert16.Separation.leftProxyHeights_le_quarter_exp
#print axioms Hilbert16.Separation.exists_central_left_height_fraction
