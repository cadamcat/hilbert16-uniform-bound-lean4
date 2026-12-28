import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphLogPhase
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.GoodSlope
import Hilbert16.PackageProofs.WeightedMaximum.BandAngles
/-! # A common good-contour slope bound from the actual graph bounds -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.FirstLeafTargetFamilies
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- The selected graph sources control the good-contour slopes on one
common rate and gap threshold in the response window. The given request's
upper ceilings already bound the epsilon parameters of all its tests.
Source: 02-flags.tex:581–597; 03-separation.tex:270–294; 04-calculus.tex:101–127. -/
theorem exists_graphGoodSlope (B : DifferentiatedPacketBounds A E)
    (empty : [] ∈ R.derivatives) :
    ∃ (H : RateThreshold m) (d : ℝ), CommonFar A H ∧ 0 < d ∧
      ∀ i sign (j : Fin m) u, ((A.test i).geometry.room sign j).start < u →
        (A.test i).InWindow B.threshold u → H.Ready (A.test i).path u →
        (A.test i).geometry.error.value u ≤ 1 / 2 ∧
          |deriv ((A.test i).geometry.room sign j).good u| ≤
            Real.exp (d * (A.test i).path.referenceLog j u) := by
  classical
  obtain ⟨d, dpos, phase⟩ := graph_horizontal_phase_on_served_bands B empty
  obtain ⟨U, late⟩ := eventually_atTop.mp
    ((tendsto_order.mp A.geometry_error.tends_zero).2 (1 / 2) (by norm_num))
  let times := List.ofFn (fun j : Fin m => (RateExpression.logarithm j, Real.exp U))
  let speeds := List.ofFn (fun j : Fin m => (RateExpression.speed j, 2 * R.maximumJoinEpsilon j))
  let gaps := (A.threshold.comparisons.filter (fun t => decide (RateGapExpression t.1))).map
    (fun t => (t.1, (0 : ℝ)))
  let H : RateThreshold m := ⟨(times ++ speeds) ++ gaps⟩
  let ε := ∑ j : Fin m, R.maximumJoinEpsilon j
  have εpos : 0 ≤ ε := Finset.sum_nonneg fun j _ => (R.maximumJoinEpsilon_positive j).le
  let M := 2 * A.commonBound * (ε + 1)
  have Mpos : 0 < M := by dsimp [M]; positivity [A.commonBound_positive]
  refine ⟨H, d + |Real.log M| + 1, ?_, by linarith [abs_nonneg (Real.log M)], ?_⟩
  · intro e he
    rcases List.mem_append.mp he with es | es
    · rcases List.mem_append.mp es with es | es
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp es
        exact Or.inl ⟨j, rfl⟩
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp es
        exact Or.inr (Or.inl ⟨j, rfl⟩)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp es
      exact of_decide_eq_true (List.mem_filter.mp hv).2
  intro i sign j u past window ready
  let T := A.test i
  let z := atHeight sign u ((T.geometry.room sign j).good u)
  have time : z.re = u := Hilbert16.PackageProofs.WeightedMaximum.atHeight_re _ _ _
  have point : z ∈ (T.geometry.room sign j).domain :=
    Hilbert16.PackageProofs.WeightedMaximum.good_height_mem_band _ past
  have below : z ∈ (T.geometry.room sign j).belowSide := by
    refine ⟨point, ?_⟩
    have order := (T.geometry.room sign j).ordered u past
    have width := (T.geometry.room sign j).collar_positive u past
    have outer := (T.geometry.room sign j).side_positive u past
    simp only [z, Hilbert16.PackageProofs.WeightedMaximum.atHeight_re,
      Hilbert16.PackageProofs.WeightedMaximum.signedHeight_atHeight]
    linarith [order.2.1]
  have clock : U ≤ u := by
    have start : T.path.start < u := T.geometry.path_start.trans_lt (by rwa [← T.geometry.common_start sign j])
    have log : Real.exp U ≤ T.path.referenceLog T.path.smallestNode u :=
      ready _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨_, rfl⟩)))
    rwa [T.path.smallest_log u start, Real.exp_le_exp] at log
  have error : T.geometry.error.value u ≤ 1 / 2 :=
    (A.geometry_error_bound i u window.1).trans (late u clock).le
  have εle : T.geometry.epsilon j ≤ R.maximumJoinEpsilon j := T.join_epsilon_guard j
  have speed : 2 * T.geometry.epsilon j ≤ T.path.rate j u :=
    (mul_le_mul_of_nonneg_left εle (by norm_num)).trans
      (ready _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))))
  have gap (l : Fin m) (kept : j ≤ l) : T.path.referenceLog l z.re ≤ T.path.referenceLog j z.re := by
    rcases lt_or_eq_of_le kept with later | rfl
    · obtain ⟨v, hv, eq⟩ := A.gap_comparisons j l later
      have named : RateGapExpression v.1 := Or.inr (Or.inr (Or.inl ⟨j, l, later, eq⟩))
      have check := ready (v.1, 0) (List.mem_append_right _
        (List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, decide_eq_true named⟩, rfl⟩))
      rw [eq] at check
      simp only [RateExpression.eval] at check
      rw [time]
      linarith
    · exact le_rfl
  have phaseBound := phase i sign j z below (by rwa [time])
    (by rw [time]; exact error.trans (by norm_num)) gap
  rw [time] at phaseBound
  let x := T.path.referenceLog j u
  have xone : 1 ≤ x := (T.geometry.reference_positive sign j j u past).le
  have scale : 1 ≤ Real.exp (d * x) := Real.one_le_exp (mul_nonneg dpos.le (zero_le_one.trans xone))
  have εsmall : T.geometry.epsilon j ≤ ε := εle.trans
    (Finset.single_le_sum (fun p _ => (R.maximumJoinEpsilon_positive p).le) (Finset.mem_univ j))
  have cost : T.geometry.epsilon j + |fderiv ℝ (fun w => ((T.geometry.determination sign j).logarithm j w).im)
      z 1| ≤ (ε + 1) * Real.exp (d * x) := by
    have raised := εsmall.trans (le_mul_of_one_le_right εpos scale)
    nlinarith only [raised, phaseBound]
  refine ⟨error, ?_⟩
  refine (leaf_good_slope_bound T.geometry sign j u past error speed).trans ?_
  calc
    _ ≤ (2 * A.commonBound) * ((ε + 1) * Real.exp (d * x)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (A.geometry_bound i) (by norm_num)) cost
      · exact add_nonneg (T.geometry.epsilon_positive j).le (abs_nonneg _)
      · positivity [A.commonBound_positive]
    _ = Real.exp (Real.log M + d * x) := by rw [Real.exp_add, Real.exp_log Mpos]; dsimp [M]; ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have log := (le_abs_self (Real.log M)).trans (le_mul_of_one_le_right (abs_nonneg _) xone)
      nlinarith only [log, xone]

#print axioms exists_graphGoodSlope

end Hilbert16.CleanRoom
