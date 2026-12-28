import Hilbert16.AdditiveB.SlowParts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowArguments
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCenter
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPartial
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowWorkingPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBTailRequest
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Dimension
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Entry
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.Index
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialJetWeight
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.PrimitiveModels
/-! # Single-entry estimates from the fixed-side tail estimates -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Split `e.index = Fin.append m n` with `m := fun i => e.index (Fin.castAdd _ i)`,
`n := fun i => e.index (Fin.natAdd _ i)` (`Fin.append_left`/`append_right`, `funext` with
`Fin.addCases`), and take the request `r := AdditiveBTailRequest.left m`, so that
`r.index n = e.index` and `⟨e.transform, r.index n, e.stateOrder⟩ = e` (structure eta).
Let `ρ := F.fastRadius > 0` and `w₀ := ρ ^ additiveFastDegree n > 0`.
Bound: from `F.lateral_bound e.transform r e.stateOrder D` get `K, M` with
`M n * w₀ ≤ ∑' ν, M ν * ρ^|ν| ≤ K` (`le_tsum` with nonnegative terms), so `M n ≤ K / w₀`;
use `K₁ := K / w₀ + 1`. Remainder: from `F.lateral_remainder …` get `K, c, M` with
`M J n ≤ K ^ (J+1) * J! / w₀ ≤ (K * max 1 w₀⁻¹) ^ (J+1) * J!`; use `K₂ := K * max 1 w₀⁻¹ + 1`
(monotonicity of `x ↦ x^(J+1)`), same `c`. Neighbour: from `F.neighbor_comparison …` get
`K, c, M` with `M n ≤ K / w₀`; use `K₃ := K / w₀ + 1`, same `c`. -/

/-- One nonnegative term of a summable weighted majorant is at most the sum divided by its weight. -/
private theorem single_tail_coeff_le {k : ℕ} {M : (Fin k → ℕ) → ℝ} {ρ K : ℝ} {n : Fin k → ℕ}
    (hρ : 0 < ρ) (hM : ∀ ν, 0 ≤ M ν)
    (hsum : Summable fun ν => M ν * ρ ^ additiveFastDegree ν)
    (hK : (∑' ν, M ν * ρ ^ additiveFastDegree ν) ≤ K) :
    M n ≤ K / ρ ^ additiveFastDegree n := by
  have hw : 0 < ρ ^ additiveFastDegree n := pow_pos hρ _
  have hterm : M n * ρ ^ additiveFastDegree n ≤ ∑' ν, M ν * ρ ^ additiveFastDegree ν :=
    hsum.le_tsum n fun ν _ => mul_nonneg (hM ν) (pow_nonneg hρ.le _)
  exact (le_div_iff₀ hw).2 (hterm.trans hK)

/-- `K ^ (J + 1) / w ≤ (K · max(1, w⁻¹) + 1) ^ (J + 1)` for `K ≥ 0` and `w > 0`. -/
private theorem gevrey_const_inflate {K w : ℝ} {J : ℕ} (hK : 0 ≤ K) (_hw : 0 < w) :
    K ^ (J + 1) / w ≤ (K * max 1 w⁻¹ + 1) ^ (J + 1) := by
  let t : ℝ := max 1 w⁻¹
  have ht1 : 1 ≤ t := le_max_left _ _
  have htw : w⁻¹ ≤ t := le_max_right _ _
  have ht0 : 0 ≤ t := le_trans zero_le_one ht1
  have hpow : t ≤ t ^ (J + 1) := le_self_pow₀ ht1 (Nat.succ_ne_zero J)
  have hKpow : 0 ≤ K ^ (J + 1) := pow_nonneg hK _
  have hbase : 0 ≤ K * t := mul_nonneg hK ht0
  calc
    K ^ (J + 1) / w = K ^ (J + 1) * w⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ K ^ (J + 1) * t ^ (J + 1) :=
      mul_le_mul_of_nonneg_left (le_trans htw hpow) hKpow
    _ = (K * t) ^ (J + 1) := by rw [mul_pow]
    _ ≤ (K * t + 1) ^ (J + 1) :=
      pow_le_pow_left₀ hbase (le_add_of_nonneg_right zero_le_one) _

/-- The same comparison, multiplied by the nonnegative factorial weight. -/
private theorem gevrey_term_inflate {K w : ℝ} {J : ℕ} (hK : 0 ≤ K) (hw : 0 < w) :
    K ^ (J + 1) * (J.factorial : ℝ) / w ≤
      (K * max 1 w⁻¹ + 1) ^ (J + 1) * (J.factorial : ℝ) := by
  calc
    K ^ (J + 1) * (J.factorial : ℝ) / w
        = (K ^ (J + 1) / w) * (J.factorial : ℝ) := by rw [mul_div_right_comm]
    _ ≤ (K * max 1 w⁻¹ + 1) ^ (J + 1) * (J.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right (gevrey_const_inflate hK hw) (Nat.cast_nonneg _)

/-- Every residual entry has the single-entry lateral estimates, for every jet length.
Source: `06-additive.tex:296–316,381–389`. -/
theorem residual_entry_estimates {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    (F : AdditiveBFormalCoefficients T) (e : AdditiveBSlowEntry S) (D : ℕ) :
    ResidualEntryEstimates F e D := by
  let m : Fin S.left.count → ℕ := fun i => e.index (Fin.castAdd S.right.count i)
  let n : Fin S.right.count → ℕ := fun i => e.index (Fin.natAdd S.left.count i)
  have hindex : (AdditiveBTailRequest.left m).index n = e.index := by
    unfold AdditiveBTailRequest.index
    simpa [m, n] using Fin.append_castAdd_natAdd (f := e.index)
  have hentry :
      (⟨e.transform, (AdditiveBTailRequest.left m).index n, e.stateOrder⟩ : AdditiveBSlowEntry S) =
        e := by
    rw [hindex]
  have hρ : 0 < F.fastRadius := F.fastRadius_positive
  let w₀ : ℝ := F.fastRadius ^ additiveFastDegree n
  have hw₀ : 0 < w₀ := pow_pos hρ _
  constructor
  · obtain ⟨K, M, hK, hMnn, hsum, hsumle, hjet⟩ :=
      F.lateral_bound e.transform (.left m) e.stateOrder D
    refine ⟨K / w₀ + 1, add_pos_of_pos_of_nonneg (div_pos hK hw₀) zero_le_one, ?_⟩
    intro upper q R qArg w z word hq h4q hlen hpt
    have hMn : M n ≤ K / w₀ := single_tail_coeff_le hρ hMnn hsum hsumle
    have hjet' := hjet upper q R qArg w z word n hq h4q hlen hpt
    rw [hentry] at hjet'
    exact hjet'.trans <| mul_le_mul_of_nonneg_right
      (hMn.trans <| le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg (norm_nonneg w) _)
  constructor
  · obtain ⟨K, c, M, hK, hc, hMnn, hsum, hsumle, hjet⟩ :=
      F.lateral_remainder e.transform (.left m) e.stateOrder D
    refine ⟨K * max 1 w₀⁻¹ + 1, c,
      add_pos_of_nonneg_of_pos
        (mul_nonneg hK.le (le_trans zero_le_one (le_max_left (1 : ℝ) w₀⁻¹))) zero_lt_one,
      hc, ?_⟩
    intro upper q R qArg w z word J hq h4q hlen hJ hJw hpt
    have hMn : M J n ≤ K ^ (J + 1) * (J.factorial : ℝ) / w₀ :=
      single_tail_coeff_le hρ (fun ν => hMnn J ν) (hsum J) (hsumle J)
    have hjet' := hjet upper q R qArg w z word J n hq h4q hlen hJ hJw hpt
    rw [hentry] at hjet'
    exact hjet'.trans <| mul_le_mul_of_nonneg_right
      (hMn.trans (gevrey_term_inflate hK.le hw₀))
      (Real.rpow_nonneg (norm_nonneg w) _)
  · obtain ⟨K, c, M, hK, hc, hMnn, hsum, hsumle, hjet⟩ :=
      F.neighbor_comparison e.transform (.left m) e.stateOrder D
    refine ⟨K / w₀ + 1, c, add_pos_of_pos_of_nonneg (div_pos hK hw₀) zero_le_one, hc, ?_⟩
    intro upper q R R' w z word hq h4q hRR hR2 hwmem hlen hz
    have hMn : M n ≤ K / w₀ := single_tail_coeff_le hρ hMnn hsum hsumle
    have hjet' := hjet upper q R R' w z word n hq h4q hRR hR2 hwmem hlen hz
    rw [hentry] at hjet'
    exact hjet'.trans <| mul_le_mul_of_nonneg_right
      (hMn.trans <| le_add_of_nonneg_right zero_le_one) (Real.exp_nonneg _)

end Hilbert16.AdditiveB
