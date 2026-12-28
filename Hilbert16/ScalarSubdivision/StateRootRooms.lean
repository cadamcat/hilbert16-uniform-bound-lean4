import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.LocalStateRootCharts
import Hilbert16.ScalarSubdivision.StateArgumentBalls
import Hilbert16.ScalarSubdivision.StateFieldDerivatives
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StateRootSelection
/-! # Analytic argument rooms with coherent regular root choices -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

structure StateRootRoom {n r : ℕ} (E : BoundedAnalyticField (n + r + 1)) (ε : ℝ) where
  center : ComplexSpace (n + r + 1)
  radius : ℝ
  radius_positive : 0 < radius
  larger_room : Metric.ball center (2 * radius) ⊆ E.domain
  root : Space n → Space r → ℝ
  margin : ℝ
  margin_positive : 0 < margin
  profile_small : ∀ y X z, complexify (stateProfileArguments y X z) ∈ Metric.ball center radius →
    ∀ j, |X j| < ε
  root_data : ∀ y X z, complexify (stateProfileArguments y X z) ∈ Metric.ball center radius →
    stateFieldValue E y X (root y X) = 0 ∧
      margin ≤ |deriv (stateFieldValue E y X) (root y X)| ∧ |z - root y X| < ε ∧
      stateFieldValue E y 0 (root y 0) = 0 ∧ margin ≤ |deriv (stateFieldValue E y 0) (root y 0)|
  profileRadius : ℝ
  profileRadius_positive : 0 < profileRadius
  profile_root : ∀ y X z Y, complexify (stateProfileArguments y X z) ∈ Metric.ball center radius →
    ‖Y - X‖ < profileRadius →
      stateFieldValue E y Y (root y Y) = 0 ∧
        margin ≤ |deriv (stateFieldValue E y Y) (root y Y)|

/-- A fixed root interval gives one coherent root choice per argument
room, including the zero profile, with spare complex room for the field.
Source: 09-subdivision.tex:365–401. -/
theorem exists_stateRootRoom {n r : ℕ} (E : BoundedAnalyticField (n + r + 1))
    (q : Space n × ℝ)
    (hD : complexify (stateProfileArguments q.1 (0 : Space r) q.2) ∈ E.domain)
    (hzero : stateFieldValue E q.1 0 q.2 = 0)
    {c : ℝ} (hc : 0 < c) (hm : c ≤ |stateFieldDerivative E ((q.1, 0), q.2)|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : StateRootRoom E ε, R.center = complexify (stateProfileArguments q.1 (0 : Space r) q.2) := by
  obtain ⟨ρ, δ, hρ, hρε, hδ, hchart⟩ := local_state_root_chart E q hD hzero hc hm hε
  obtain ⟨a, ha, hroom⟩ := Metric.isOpen_iff.mp E.domain_open _ hD
  let b := min (a / 4) (min (δ / 2) (min ρ ε))
  have hb : 0 < b := lt_min (by positivity) (lt_min (half_pos hδ) (lt_min hρ hε))
  have hbδ2 : b ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hbδ : b ≤ δ := hbδ2.trans (half_le_self (le_of_lt hδ))
  have hbρ : b ≤ ρ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hbε : b ≤ ε := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hspare : Metric.ball (complexify (stateProfileArguments q.1 (0 : Space r) q.2)) (2 * b) ⊆
      E.domain := by
    apply (Metric.ball_subset_ball ?_).trans hroom
    have h := min_le_left (a / 4) (min (δ / 2) (min ρ ε))
    change 2 * min (a / 4) (min (δ / 2) (min ρ ε)) ≤ a
    linarith
  have hroot (y : Space n) (hy : dist y q.1 < δ) (Y : Space r) (hY : ‖Y‖ < δ) :
      stateFieldValue E y Y (selectedStateRoot E (fun _ => q.2) ρ (c / 2) y Y) = 0 ∧
        c / 2 ≤ |deriv (stateFieldValue E y Y) (selectedStateRoot E (fun _ => q.2) ρ (c / 2) y Y)| ∧
        |selectedStateRoot E (fun _ => q.2) ρ (c / 2) y Y - q.2| < ρ := by
    obtain ⟨z, hz, hzeroY, hmY, _⟩ := (hchart y hy Y hY).2
    exact selectedStateRoot_spec E (fun _ => q.2) ρ (c / 2) y Y ⟨z, hz, hzeroY, hmY⟩
  refine ⟨{
    center := complexify (stateProfileArguments q.1 (0 : Space r) q.2)
    radius := b
    radius_positive := hb
    larger_room := hspare
    root := selectedStateRoot E (fun _ => q.2) ρ (c / 2)
    margin := c / 2
    margin_positive := half_pos hc
    profile_small := ?_
    root_data := ?_
    profileRadius := b
    profileRadius_positive := hb
    profile_root := ?_ }, rfl⟩
  · intro y X z hz j
    have hX := ((stateProfileArguments_ball_iff y q.1 X z q.2 hb).mp hz).2.1
    have hj : |X j| ≤ ‖X‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm X j
    exact hj.trans_lt (hX.trans_le hbε)
  · intro y X z hz
    obtain ⟨hy, hX, hstate⟩ := (stateProfileArguments_ball_iff y q.1 X z q.2 hb).mp hz
    have hactual := hroot y (hy.trans_le hbδ) X (hX.trans_le hbδ)
    have hbase := hroot y (hy.trans_le hbδ) 0 (by simpa only [norm_zero] using hδ)
    refine ⟨hactual.1, hactual.2.1, ?_, hbase.1, hbase.2.1⟩
    have htri := abs_sub_le z q.2 (selectedStateRoot E (fun _ => q.2) ρ (c / 2) y X)
    rw [abs_sub_comm q.2] at htri
    have hnear := hstate.trans_le hbρ
    linarith [hactual.2.2]
  · intro y X z Y hball hY
    obtain ⟨hy, hX, _⟩ := (stateProfileArguments_ball_iff y q.1 X z q.2 hb).mp hball
    have hYnorm : ‖Y‖ < δ := by
      calc ‖Y‖ ≤ ‖Y - X‖ + ‖X‖ := by simpa only [sub_add_cancel] using norm_add_le (Y - X) X
        _ < b + b := add_lt_add hY hX
        _ ≤ δ := by linarith [hbδ2]
    have hactual := hroot y (hy.trans_le hbδ) Y hYnorm
    exact ⟨hactual.1, hactual.2.1⟩

#print axioms exists_stateRootRoom

end Hilbert16.ScalarSubdivision
