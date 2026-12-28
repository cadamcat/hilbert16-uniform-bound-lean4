import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.StateArgumentBalls
import Hilbert16.ScalarSubdivision.StateFieldDerivatives
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StateRootRooms
/-! # Nonvanishing and regular-root terminal argument rooms -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

structure StateTerminalRoom {n r : ℕ} (E : BoundedAnalyticField (n + r + 1)) (ε : ℝ) where
  center : ComplexSpace (n + r + 1)
  radius : ℝ
  radius_positive : 0 < radius
  larger_room : Metric.ball center (2 * radius) ⊆ E.domain
  profile_small : ∀ y X z, complexify (stateProfileArguments y X z) ∈ Metric.ball center radius →
    ∀ j, |X j| < ε
  alternative :
    (∃ c : ℝ, 0 < c ∧ ∀ y X z,
      complexify (stateProfileArguments y X z) ∈ Metric.ball center radius →
        c ≤ |stateFieldValue E y X z|) ∨
    (∃ (root : Space n → Space r → ℝ) (c : ℝ), 0 < c ∧
      (∀ y X z, complexify (stateProfileArguments y X z) ∈ Metric.ball center radius →
        stateFieldValue E y X (root y X) = 0 ∧
          c ≤ |deriv (stateFieldValue E y X) (root y X)| ∧ |z - root y X| < ε ∧
          stateFieldValue E y 0 (root y 0) = 0 ∧
          c ≤ |deriv (stateFieldValue E y 0) (root y 0)|) ∧
      (∃ profileRadius : ℝ, 0 < profileRadius ∧ ∀ y X z Y,
        complexify (stateProfileArguments y X z) ∈ Metric.ball center radius →
          ‖Y - X‖ < profileRadius →
            stateFieldValue E y Y (root y Y) = 0 ∧
              c ≤ |deriv (stateFieldValue E y Y) (root y Y)|))

def StateRootRoom.toTerminalRoom {n r : ℕ} {E : BoundedAnalyticField (n + r + 1)}
    {ε : ℝ} (R : StateRootRoom E ε) : StateTerminalRoom E ε where
  center := R.center
  radius := R.radius
  radius_positive := R.radius_positive
  larger_room := R.larger_room
  profile_small := R.profile_small
  alternative := Or.inr ⟨R.root, R.margin, R.margin_positive, R.root_data,
    ⟨R.profileRadius, R.profileRadius_positive, R.profile_root⟩⟩

/-- A nonzero baseline field value gives an argument room with a uniform
positive lower bound and spare complex room.
Source: 09-subdivision.tex:365–401. -/
theorem exists_stateNozeroRoom {n r : ℕ} (E : BoundedAnalyticField (n + r + 1))
    (q : Space n × ℝ)
    (hD : complexify (stateProfileArguments q.1 (0 : Space r) q.2) ∈ E.domain)
    (hne : stateFieldValue E q.1 0 q.2 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : StateTerminalRoom E ε,
      R.center = complexify (stateProfileArguments q.1 (0 : Space r) q.2) := by
  let c := |stateFieldValue E q.1 0 q.2| / 2
  have hc : 0 < c := half_pos (abs_pos.mpr hne)
  obtain ⟨a, ha, hroom⟩ := Metric.isOpen_iff.mp E.domain_open _ hD
  obtain ⟨b, hb, hvalue⟩ := Metric.continuousAt_iff.mp
    (stateFieldValue_analytic E ((q.1, 0), q.2) hD).continuousAt c hc
  let ρ := min (a / 4) (min b ε)
  have hρ : 0 < ρ := lt_min (by positivity) (lt_min hb hε)
  have hρb : ρ ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hρε : ρ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨{
    center := complexify (stateProfileArguments q.1 (0 : Space r) q.2)
    radius := ρ
    radius_positive := hρ
    larger_room := ?_
    profile_small := ?_
    alternative := Or.inl ⟨c, hc, ?_⟩ }, rfl⟩
  · apply (Metric.ball_subset_ball ?_).trans hroom
    have h := min_le_left (a / 4) (min b ε)
    change 2 * min (a / 4) (min b ε) ≤ a
    linarith
  · intro y X z hz j
    have hX := ((stateProfileArguments_ball_iff y q.1 X z q.2 hρ).mp hz).2.1
    have hj : |X j| ≤ ‖X‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm X j
    exact hj.trans_lt (hX.trans_le hρε)
  · intro y X z hz
    obtain ⟨hy, hX, hstate⟩ := (stateProfileArguments_ball_iff y q.1 X z q.2 hρ).mp hz
    have hd : dist ((y, X), z) ((q.1, (0 : Space r)), q.2) < b := by
      simp only [Prod.dist_eq, dist_zero_right, Real.dist_eq, max_lt_iff]
      exact ⟨⟨hy.trans_le hρb, hX.trans_le hρb⟩, hstate.trans_le hρb⟩
    have hdiff : |stateFieldValue E y X z - stateFieldValue E q.1 0 q.2| < c := by
      simpa only [Real.dist_eq] using hvalue hd
    have ht : |stateFieldValue E q.1 0 q.2| ≤
        |stateFieldValue E y X z - stateFieldValue E q.1 0 q.2| + |stateFieldValue E y X z| := by
      simpa only [sub_zero, abs_sub_comm] using
        abs_sub_le (stateFieldValue E q.1 0 q.2) (stateFieldValue E y X z) 0
    dsimp only [c] at hdiff ⊢
    linarith

/-- A compact-baseline point with a regular state derivative has either
a nonvanishing room or a coherent simple-root room.
Source: 09-subdivision.tex:365–401. -/
theorem exists_stateTerminalRoom {n r : ℕ} (E : BoundedAnalyticField (n + r + 1))
    (q : Space n × ℝ)
    (hD : complexify (stateProfileArguments q.1 (0 : Space r) q.2) ∈ E.domain)
    {c : ℝ} (hc : 0 < c) (hm : c ≤ |stateFieldDerivative E ((q.1, 0), q.2)|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : StateTerminalRoom E ε,
      R.center = complexify (stateProfileArguments q.1 (0 : Space r) q.2) := by
  by_cases hz : stateFieldValue E q.1 0 q.2 = 0
  · obtain ⟨R, hR⟩ := exists_stateRootRoom E q hD hz hc hm hε
    exact ⟨R.toTerminalRoom, hR⟩
  · exact exists_stateNozeroRoom E q hD hz hε

#print axioms exists_stateNozeroRoom
#print axioms exists_stateTerminalRoom

end Hilbert16.ScalarSubdivision
