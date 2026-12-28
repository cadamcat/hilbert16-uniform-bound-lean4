import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideContinuous
import Hilbert16.CleanRoom.Tools.JointLawRaisedSidePhase
import Hilbert16.CleanRoom.Tools.JointLawRaisedSideSlope
import Hilbert16.FlagContours.Band
import Hilbert16.FlagContours.Slice
/-! # Common numerical margins for the inward side slope -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Hilbert16.Blueprint Hilbert16.FlagContours Set
open scoped Topology BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- One finite threshold controls the raised barrier slope at each
point of the original room with a positive sine margin. The gap
threshold bounds later scales on those same determinations.
Source: 02-flags.tex:352–364,581–630,659–697;
03-separation.tex:91–112,142–147. -/
theorem raisedSide_later_threshold (A : ControlledPacketTests F b R ι) {w : ℝ} (weight : 0 ≤ w) (floor : ℝ) :
    ∃ ratio : ℝ, 0 ≤ ratio ∧ w * m * ratio ≤ 1 / 32 ∧ ∃ start : ℝ, ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign j u, start ≤ u → ((A.test i).geometry.room sign j).start < u → H.Ready (A.test i).path u →
        floor ≤ (A.test i).path.referenceLog j u ∧
        (A.test i).geometry.error.value u ≤ 1 / 100 ∧
        (A.test i).geometry.epsilon j / (A.test i).path.rate j u ≤ 1 / 2 ∧
        ∀ t, atHeight sign u t ∈ ((A.test i).geometry.room sign j).domain → ∀ l, j < l →
          Real.exp (rl ((A.test i).geometry.determination sign j) sign l u t) ≤
            ratio * Real.exp (rl ((A.test i).geometry.determination sign j) sign j u t) := by
  classical
  let c := w * (m : ℝ)
  have cNonnegative : 0 ≤ c := by dsimp [c]; positivity
  let ratio := (1 / 32) / (c + 1)
  have ratioPos : 0 < ratio := by dsimp [ratio]; positivity
  have budget : c * ratio ≤ 1 / 32 := by
    calc
      _ ≤ (c + 1) * ratio := mul_le_mul_of_nonneg_right (by linarith) ratioPos.le
      _ = _ := by dsimp [ratio]; field_simp
  let logs : List (RateExpression m × ℝ) := List.ofFn (fun j => (.logarithm j, floor))
  let rates : List (RateExpression m × ℝ) := List.ofFn (fun j => (.speed j, 2 * R.maximumJoinEpsilon j))
  let pairs : Finset (Fin m × Fin m) := Finset.univ.filter (fun pair => pair.1 < pair.2)
  let gap (j l : Fin m) : RateExpression m := .add (.logarithm j) (.mul (.constant (-1)) (.logarithm l))
  let gaps := pairs.toList.map (fun pair => (gap pair.1 pair.2, 2 - Real.log ratio))
  let H : RateThreshold m := ⟨(logs ++ rates) ++ gaps⟩
  obtain ⟨start, small⟩ := eventually_atTop.mp
    (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)))
  refine ⟨ratio, ratioPos.le, budget, start, H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with basic | difference
    · rcases List.mem_append.mp basic with logsMem | ratesMem
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp logsMem
        exact .inl ⟨j, rfl⟩
      · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ratesMem
        exact .inr (.inl ⟨j, rfl⟩)
    · obtain ⟨⟨j, l⟩, included, rfl⟩ := List.mem_map.mp difference
      exact .inr (.inr (.inl ⟨j, l, (Finset.mem_filter.mp (Finset.mem_toList.mp included)).2, rfl⟩))
  · intro i sign j u late past ready
    let T := A.test i
    let G := T.geometry
    let L := G.determination sign j
    have startLe : T.workingAnchor - R.backstep ≤ u := by
      rw [← T.geometry_backstep, ← G.common_start sign j]
      exact past.le
    have error := (A.geometry_error_bound i u startLe).trans (small u late).le
    have logFloor : floor ≤ T.path.referenceLog j u := ready (.logarithm j, floor)
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
    have speedFloor : 2 * R.maximumJoinEpsilon j ≤ T.path.rate j u := ready (.speed j, 2 * R.maximumJoinEpsilon j)
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
    have cosine : G.epsilon j / T.path.rate j u ≤ 1 / 2 := by
      apply (div_le_iff₀ (G.rates_positive sign j u past)).mpr
      linarith [T.join_epsilon_guard j]
    have shrink (t : ℝ) (inside : atHeight sign u t ∈ (G.room sign j).domain) (l : Fin m) (later : j < l) :
        Real.exp (rl L sign l u t) ≤ ratio * Real.exp (rl L sign j u t) := by
      have gapFloor := ready (gap j l, 2 - Real.log ratio) (List.mem_append_right _
        (List.mem_map.mpr ⟨⟨j, l⟩, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, later⟩), rfl⟩))
      change 2 - Real.log ratio ≤ T.path.referenceLog j u + (-1) * T.path.referenceLog l u at gapFloor
      have own := G.angular_real sign j j (atHeight sign u t) le_rfl inside
      have after := G.angular_real sign j l (atHeight sign u t) later.le inside
      simp only [atHeight_re] at own after
      rw [← Real.exp_log ratioPos, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      change (L.logarithm l (atHeight sign u t)).re ≤ Real.log ratio + (L.logarithm j (atHeight sign u t)).re
      linarith only [(abs_le.mp own).1, (abs_le.mp after).2, gapFloor, error]
    exact ⟨logFloor, error, cosine, shrink⟩

/-- The rate and gap thresholds also bound the side barrier derivative. -/
theorem raisedSide_derivative_threshold (A : ControlledPacketTests F b R ι) {w : ℝ} (weight : 0 ≤ w) :
    ∃ start : ℝ, ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign j u, start ≤ u → ((A.test i).geometry.room sign j).start < u → H.Ready (A.test i).path u →
        11 ≤ (A.test i).path.referenceLog j u ∧
        (A.test i).geometry.error.value u ≤ 1 / 100 ∧
        (A.test i).geometry.epsilon j / (A.test i).path.rate j u ≤ 1 / 2 ∧
        ∀ t, atHeight sign u t ∈ ((A.test i).geometry.room sign j).domain →
          w * (∑ l ∈ Finset.univ.filter (j < ·),
            (((A.test i).geometry.determination sign j).scale l (atHeight sign u t)).re) ≤
              Real.exp (rl ((A.test i).geometry.determination sign j) sign j u t) / 32 ∧
          (1 / 2 ≤ Real.sin (th ((A.test i).geometry.determination sign j) sign j u t) →
            ∃ d, HasDerivAt (fun v => (((A.test i).geometry.determination sign j).barrier j w
              (A.test i).geometry.sidePower (atHeight sign u v)).re) d t ∧
              -(3 * Real.exp ((A.test i).path.referenceLog j u + 1) * (A.test i).path.rate j u) ≤ d ∧ d < 0) := by
  classical
  obtain ⟨ratio, ratioPos, budget, start, H, names, payments⟩ := raisedSide_later_threshold A weight 11
  refine ⟨start, H, names, fun i sign j u late past ready => ?_⟩
  let T := A.test i
  let G := T.geometry
  let L := G.determination sign j
  obtain ⟨logFloor, error, cosine, shrink⟩ := payments i sign j u late past ready
  refine ⟨logFloor, error, cosine, fun t inside => ⟨?_, ?_⟩⟩
  · let E := Real.exp (rl L sign j u t)
    let terms := Finset.univ.filter (j < ·)
    have card : (terms.card : ℝ) ≤ m := by
      have h := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (j < ·)
      rw [Finset.card_univ, Fintype.card_fin] at h
      exact_mod_cast h
    calc
      _ ≤ w * ∑ _l ∈ terms, ratio * E := by
        apply mul_le_mul_of_nonneg_left _ weight
        apply Finset.sum_le_sum
        intro l included
        have h := shrink t inside l (Finset.mem_filter.mp included).2
        rw [scale_re_eq]
        exact (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)).trans h
      _ = (w * (terms.card : ℝ) * ratio) * E := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (1 / 32) * E := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left card weight) ratioPos).trans budget
      _ = _ := by ring
  · intro sine
    obtain ⟨d, deriv, lower, upper⟩ := raisedSide_barrier_derivative_bounds G past weight ratioPos budget
      error logFloor inside sine (fun l later => shrink t inside l later)
    have realPart := (abs_le.mp (G.angular_real sign j j (atHeight sign u t) le_rfl inside)).2
    simp only [atHeight_re] at realPart
    have expBound : Real.exp (rl L sign j u t) ≤ Real.exp (T.path.referenceLog j u + 1) := by
      apply Real.exp_le_exp.mpr
      change (L.logarithm j (atHeight sign u t)).re ≤ _
      linarith
    have speed := G.rates_positive sign j u past
    have comparison := mul_le_mul_of_nonneg_right expBound speed.le
    have strict := mul_pos (Real.exp_pos (rl L sign j u t)) speed
    exact ⟨d, deriv, by linarith only [lower, comparison], by linarith only [upper, strict]⟩

/-- The raised side barrier strictly decreases on the segment from
each original good contour to its side at the common numerical cut.
Source: 02-flags.tex:581–630,659–697. -/
theorem raisedSide_slope_threshold (A : ControlledPacketTests F b R ι) {w : ℝ} (weight : 0 ≤ w) :
    ∃ start : ℝ, ∃ H : RateThreshold m, CommonFar A H ∧
      ∀ i sign j u, start ≤ u → ((A.test i).geometry.room sign j).start < u → H.Ready (A.test i).path u →
        (A.test i).geometry.error.value u ≤ 1 / 100 ∧
        StrictAntiOn (fun t => (((A.test i).geometry.determination sign j).barrier j w
          (A.test i).geometry.sidePower (atHeight sign u t)).re)
          (Icc (((A.test i).geometry.room sign j).good u) (((A.test i).geometry.room sign j).side u)) := by
  obtain ⟨start, H, names, estimates⟩ := raisedSide_derivative_threshold A weight
  refine ⟨start, H, names, fun i sign j u late past ready => ?_⟩
  let G := (A.test i).geometry
  let B := G.room sign j
  obtain ⟨_, error, cosine, derivatives⟩ := estimates i sign j u late past ready
  have onSegment (t : ℝ) (included : t ∈ Icc (B.good u) (B.side u)) :=
    (derivatives t (goodSideSegment_inside G sign j u past included)).2
      (raisedSide_phase_on_goodSide G sign j u past (by linarith) cosine t included).2
  refine ⟨error, ?_⟩
  apply strictAntiOn_of_deriv_neg (convex_Icc (B.good u) (B.side u))
  · intro t included
    obtain ⟨_, derivative, _⟩ := onSegment t included
    exact derivative.continuousAt.continuousWithinAt
  · intro t inside
    rw [interior_Icc] at inside
    obtain ⟨_, derivative, _, negative⟩ := onSegment t (Ioo_subset_Icc_self inside)
    rw [derivative.deriv]
    exact negative

#print axioms raisedSide_later_threshold
#print axioms raisedSide_derivative_threshold
#print axioms raisedSide_slope_threshold

end Hilbert16.CleanRoom.JointGrowth
