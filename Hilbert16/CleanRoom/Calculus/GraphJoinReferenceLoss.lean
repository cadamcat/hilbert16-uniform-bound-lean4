import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.JoinDecay
/-! # A vanishing reference-logarithm loss at the actual joins -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.PackageProofs.FirstLeafTargetFamilies
open scoped Topology

/-- The buffered join cost pays a fixed multiple of its reference
logarithm, even after multiplication by the smallest logarithmic clock.
A common finite rate and gap threshold suffices on all the original
band domains. Source: 02-flags.tex:355–360,581–597;
03-separation.tex:270–294,379–411. -/
theorem exists_graphJoin_referenceLoss {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) {D : ℝ} (Dpos : 0 ≤ D) :
    ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).domain →
        H.Ready (A.test i).path z.re →
        D * (A.test i).path.referenceLog j z.re ≤ Real.exp (-z.re) * (A.test i).path.joinCost j z.re := by
  classical
  let N := A.polylogBound + 1
  let M := D * A.commonBound * (2 : ℝ) ^ N
  obtain ⟨L, floor⟩ := eventually_atTop.mp
    ((Real.tendsto_exp_div_pow_atTop (N + 2)).eventually_ge_atTop M)
  let logs := List.ofFn (fun j : Fin m => (RateExpression.logarithm j, L))
  let gaps := (A.threshold.comparisons.filter (fun t => decide (RateGapExpression t.1))).map
    (fun t => (t.1, (0 : ℝ)))
  let H : RateThreshold m := ⟨logs ++ gaps⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with logsMem | gapsMem
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp logsMem
      exact Or.inl ⟨j, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp gapsMem
      exact of_decide_eq_true (List.mem_filter.mp hv).2
  intro i sign j z inside ready
  let T := A.test i
  let f := T.path.referenceLog j z.re
  have high : L ≤ f := ready _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
  have f1 : 1 < f := T.geometry.reference_positive sign j j z.re inside.1
  have fpos : 0 < f := zero_lt_one.trans f1
  have numerator := (le_div_iff₀ (pow_pos fpos (N + 2))).mp (floor f high)
  have powers : (1 + f) ^ N ≤ (2 : ℝ) ^ N * f ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have cost : D * f ^ 2 ≤ T.path.joinCost j z.re := by
    refine le_trans ?_ (leaf_join_cost_lower A i sign j z inside)
    apply (le_div_iff₀ (mul_pos A.commonBound_positive (pow_pos (by linarith : 0 < 1 + f) N))).mpr
    calc
      _ ≤ D * f ^ 2 * (A.commonBound * ((2 : ℝ) ^ N * f ^ N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left powers A.commonBound_positive.le)
          (mul_nonneg Dpos (sq_nonneg _))
      _ = M * f ^ (N + 2) := by dsimp [M]; rw [pow_add f N 2]; ring
      _ ≤ _ := numerator
  have smallest : j ≤ T.path.smallestNode := by
    have last := T.path.smallest_last
    exact Fin.le_def.mpr (by have := j.isLt; omega)
  have below : T.path.referenceLog T.path.smallestNode z.re ≤ f := by
    rcases lt_or_eq_of_le smallest with later | eq
    · obtain ⟨v, hv, same⟩ := A.gap_comparisons j T.path.smallestNode later
      have named : RateGapExpression v.1 := Or.inr (Or.inr (Or.inl ⟨j, T.path.smallestNode, later, same⟩))
      have check := ready (v.1, 0) (List.mem_append_right _
        (List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, decide_eq_true named⟩, rfl⟩))
      rw [same] at check
      simp only [RateExpression.eval] at check
      dsimp [f]
      linarith
    · rw [← eq]
  have start : T.path.start < z.re := T.geometry.path_start.trans_lt
    ((T.geometry.common_start sign j).symm.trans_lt inside.1)
  rw [T.path.smallest_log z.re start] at below
  rw [Real.exp_neg, ← div_eq_inv_mul]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  calc
    _ ≤ D * f * f := mul_le_mul_of_nonneg_left below (mul_nonneg Dpos fpos.le)
    _ = D * f ^ 2 := by ring
    _ ≤ _ := cost

#print axioms exists_graphJoin_referenceLoss

end Hilbert16.CleanRoom
