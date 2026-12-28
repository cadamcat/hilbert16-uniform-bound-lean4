import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.LeftSlackSteps
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.Targets
/-! # Common far thresholds on later real rays

Large logarithms and gaps increase along the ray. The rate bounds then
keep every required rate and gap comparison ready from the recut on.
Source: 02-flags.tex:352–364,389–419;
03-separation.tex:91–112; 04-calculus.tex:42–77.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {W : PacketRequest m n k b} {ι : Type}

/-- Increase a finite rate and gap threshold once so that its comparisons
remain ready on the later ray, even when a speed is not monotone. -/
theorem exists_commonFar_onForwardRays (A : ControlledPacketTests F b W ι)
    (H : RateThreshold m) (common : CommonFar A H) (first : Fin m) :
    ∃ G : RateThreshold m, CommonFar A G ∧
      ∀ i u, (A.test i).geometry.commonStart < u → G.Ready (A.test i).path u →
        ∀ v, u ≤ v → H.Ready (A.test i).path v := by
  obtain ⟨floor, pay⟩ := exists_level_ready (F := F) common
  let L := max floor 1
  let M := max L (A.commonBound * L)
  refine ⟨rateGapLevelThreshold m M, rateGapLevelThreshold_commonFar A M, ?_⟩
  intro i u past ready v later
  let T := A.test i
  have starts (t : ℝ) (after : T.geometry.commonStart < t) : (T.geometry.room true first).start < t := by
    rwa [T.geometry.common_start]
  have logMono (j : Fin m) : MonotoneOn (T.path.referenceLog j) (Ioi T.geometry.commonStart) := by
    have smooth := T.path.referenceLog_smooth j
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _) smooth.continuous.continuousOn
      (smooth.differentiable (by simp)).differentiableOn ?_
    intro t ht
    rw [isOpen_Ioi.interior_eq] at ht
    have positive : 0 < T.path.referenceLog j t :=
      zero_lt_one.trans (T.geometry.reference_positive true first j t (starts t ht))
    exact (div_pos positive T.geometry.constant_positive).le.trans
      (T.geometry.real_rate_bounds true first j t (starts t ht)).1
  have gapMono (j l : Fin m) (order : j < l) :
      MonotoneOn (fun t => T.path.referenceLog j t - T.path.referenceLog l t) (Ioi T.geometry.commonStart) := by
    have smooth := (T.path.referenceLog_smooth j).sub (T.path.referenceLog_smooth l)
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _) smooth.continuous.continuousOn
      (smooth.differentiable (by simp)).differentiableOn ?_
    intro t ht
    rw [isOpen_Ioi.interior_eq] at ht
    change 0 ≤ deriv (T.path.referenceLog j - T.path.referenceLog l) t
    rw [deriv_sub ((T.path.referenceLog_smooth j).differentiable (by simp) t)
      ((T.path.referenceLog_smooth l).differentiable (by simp) t)]
    exact sub_nonneg.mpr (T.geometry.real_rate_order true first j l t (starts t ht) order).le
  have after : T.geometry.commonStart < v := past.trans_le later
  have logs (j : Fin m) : M ≤ T.path.referenceLog j v := by
    exact (ready (.logarithm j, M)
      (List.mem_map.mpr ⟨.logarithm j, mem_allRateGapExpressions (.inl ⟨j, rfl⟩), rfl⟩)).trans
      (logMono j past after later)
  have gaps (j l : Fin m) (order : j < l) : M ≤ T.path.referenceLog j v - T.path.referenceLog l v := by
    have h := ready (.add (.logarithm j) (.mul (.constant (-1)) (.logarithm l)), M)
      (List.mem_map.mpr ⟨_, mem_allRateGapExpressions (.inr (.inr (.inl ⟨j, l, order, rfl⟩))), rfl⟩)
    simp only [RateExpression.eval, neg_one_mul, ← sub_eq_add_neg] at h
    exact h.trans (gapMono j l order past after later)
  have mulBound : T.geometry.constant * L ≤ M :=
    (mul_le_mul_of_nonneg_right (A.geometry_bound i) ((show (0 : ℝ) ≤ 1 by norm_num).trans (le_max_right _ _))).trans
      (le_max_right _ _)
  have rate (j : Fin m) : L ≤ T.path.rate j v :=
    ((le_div_iff₀ T.geometry.constant_positive).mpr (by
      rw [mul_comm]
      exact mulBound.trans (logs j))).trans (T.geometry.real_rate_bounds true first j v (starts v after)).1
  have speedGap (j l : Fin m) (order : j < l) : L ≤ T.path.rate j v - T.path.rate l v :=
    ((le_div_iff₀ T.geometry.constant_positive).mpr (by
      rw [mul_comm]
      exact mulBound.trans (gaps j l order))).trans (T.geometry.real_gap_bounds true first j l v (starts v after) order).1
  apply pay L (le_max_left _ _) T.path v
  intro e he
  obtain ⟨d, mem, rfl⟩ := List.mem_map.mp he
  rcases rateGap_of_mem_allRateGapExpressions mem with ⟨j, rfl⟩ | ⟨j, rfl⟩ |
    ⟨j, l, order, rfl⟩ | ⟨j, l, order, rfl⟩
  · exact (le_max_left _ _).trans (logs j)
  · exact rate j
  · simpa only [RateExpression.eval, neg_one_mul, ← sub_eq_add_neg] using (le_max_left L (A.commonBound * L)).trans (gaps j l order)
  · simpa only [RateExpression.eval, neg_one_mul, ← sub_eq_add_neg] using speedGap j l order

#print axioms exists_commonFar_onForwardRays

end Hilbert16.CleanRoom
