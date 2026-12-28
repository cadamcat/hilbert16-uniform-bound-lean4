import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.RealRootMargins
import Hilbert16.ScalarSubdivision.StateArgumentBalls
import Hilbert16.ScalarSubdivision.StateFieldDerivatives
import Hilbert16.ScalarSubdivision.StateProfileArguments
import Hilbert16.ScalarSubdivision.StateRootRooms
import Hilbert16.ScalarSubdivision.StateRootSelection
import Hilbert16.ScalarSubdivision.StateScalarFactors
import Hilbert16.ScalarSubdivision.StateTerminalRooms
import Hilbert16.ScalarSubdivision.TerminalRoomSubdivision
import Hilbert16.ScalarSubdivision.TerminalStateProfiles
/-! # Argument rooms with a state room for the simple root

A regular baseline root fixes a state interval on which the state
derivative keeps half its margin, before the argument room is chosen. The
factor ball is taken of the size of that interval, while points are
selected from a smaller ball; then the whole real state window between the
root and an admitted state stays in the factor ball and keeps the derivative
margin. Source: 09-subdivision.tex:370–378.
-/

noncomputable section

namespace Hilbert16.RegularSubdivision

open Set Hilbert16.Blueprint Hilbert16.ScalarSubdivision
open Hilbert16.Preparation (GloballySubanalyticOn)

/-- A regular baseline root gives a fixed state interval and an ordinary and
profile neighborhood on which the state derivative keeps half its margin and
the root is regular, together with complex room of twice the interval size.
Source: 09-subdivision.tex:370–378. -/
theorem local_state_root_chart_room {n r : ℕ} (E : BoundedAnalyticField (n + r + 1))
    (q : Space n × ℝ)
    (hD : complexify (stateProfileArguments q.1 (0 : Space r) q.2) ∈ E.domain)
    (hzero : stateFieldValue E q.1 0 q.2 = 0)
    {c : ℝ} (hc : 0 < c) (hm : c ≤ |stateFieldDerivative E ((q.1, 0), q.2)|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ δ : ℝ, 0 < ρ ∧ 2 * ρ < ε ∧ 0 < δ ∧ δ ≤ ρ ∧
      Metric.ball (complexify (stateProfileArguments q.1 (0 : Space r) q.2)) (2 * ρ) ⊆
        E.domain ∧
      ∀ y : Space n, dist y q.1 < δ → ∀ X : Space r, ‖X‖ < δ →
        (∀ t ∈ Icc (q.2 - ρ) (q.2 + ρ), c / 2 ≤ |stateFieldDerivative E ((y, X), t)|) ∧
        ∃ z ∈ Ioo (q.2 - ρ) (q.2 + ρ), stateFieldValue E y X z = 0 ∧
          c / 2 ≤ |stateFieldDerivative E ((y, X), z)| := by
  obtain ⟨a, ha, hroom⟩ := Metric.isOpen_iff.mp E.domain_open _ hD
  obtain ⟨b, hb, hderiv⟩ := Metric.continuousAt_iff.mp
    (stateFieldDerivative_continuousAt E ((q.1, 0), q.2) hD) (c / 2) (half_pos hc)
  let R := min a b
  have hR : 0 < R := lt_min ha hb
  let ρ := min (R / 4) (ε / 4)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρR : ρ < R := (min_le_left _ _).trans_lt (by linarith)
  have hρa : 2 * ρ ≤ a := by
    have h1 : ρ ≤ R / 4 := min_le_left _ _
    have h2 : R ≤ a := min_le_left _ _
    linarith
  have hρε : 2 * ρ < ε := by
    have h := min_le_right (R / 4) (ε / 4)
    change 2 * min (R / 4) (ε / 4) < ε
    linarith
  obtain ⟨d, hd, hvalue⟩ := Metric.continuousAt_iff.mp
    (stateFieldValue_analytic E ((q.1, 0), q.2) hD).continuousAt
    ((c / 2) * ρ) (mul_pos (half_pos hc) hρ)
  let δ := min ρ (d / 2)
  have hδ : 0 < δ := lt_min hρ (half_pos hd)
  have hδρ : δ ≤ ρ := min_le_left _ _
  have hδd : δ < d := (min_le_right _ _).trans_lt (half_lt_self hd)
  refine ⟨ρ, δ, hρ, hρε, hδ, hδρ, (Metric.ball_subset_ball hρa).trans hroom, ?_⟩
  intro y hy X hX
  have hdist (t : ℝ) (ht : t ∈ Icc (q.2 - ρ) (q.2 + ρ)) :
      dist ((y, X), t) ((q.1, (0 : Space r)), q.2) < R := by
    simp only [Prod.dist_eq, dist_zero_right, Real.dist_eq, max_lt_iff]
    exact ⟨⟨(hy.trans_le hδρ).trans hρR, (hX.trans_le hδρ).trans hρR⟩,
      (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans_lt hρR⟩
  have hdom (t : ℝ) (ht : t ∈ Icc (q.2 - ρ) (q.2 + ρ)) :
      complexify (stateProfileArguments y X t) ∈ E.domain := by
    apply hroom
    have h := hdist t ht
    simp only [Prod.dist_eq, dist_zero_right, Real.dist_eq, max_lt_iff] at h
    have hRa : R ≤ a := min_le_left _ _
    exact (stateProfileArguments_ball_iff y q.1 X t q.2 ha).mpr
      ⟨h.1.1.trans_le hRa, h.1.2.trans_le hRa, h.2.trans_le hRa⟩
  have hvar (t : ℝ) (ht : t ∈ Icc (q.2 - ρ) (q.2 + ρ)) :
      |stateFieldDerivative E ((y, X), t) - stateFieldDerivative E ((q.1, 0), q.2)| < c / 2 := by
    simpa only [Real.dist_eq] using hderiv ((hdist t ht).trans_le (min_le_right _ _))
  have hsmall : |stateFieldValue E y X q.2| < (c / 2) * ρ := by
    have hdist₀ : dist ((y, X), q.2) ((q.1, (0 : Space r)), q.2) < d := by
      simp only [Prod.dist_eq, dist_zero_right, dist_self, max_lt_iff]
      exact ⟨⟨hy.trans hδd, hX.trans hδd⟩, hd⟩
    simpa only [Real.dist_eq, hzero, sub_zero] using hvalue hdist₀
  have hsign : (∀ t ∈ Icc (q.2 - ρ) (q.2 + ρ), c / 2 ≤ stateFieldDerivative E ((y, X), t)) ∨
      (∀ t ∈ Icc (q.2 - ρ) (q.2 + ρ), stateFieldDerivative E ((y, X), t) ≤ -(c / 2)) := by
    by_cases hs : 0 ≤ stateFieldDerivative E ((q.1, 0), q.2)
    · left
      rw [abs_of_nonneg hs] at hm
      intro t ht
      linarith [(abs_lt.mp (hvar t ht)).1]
    · right
      rw [abs_of_neg (lt_of_not_ge hs)] at hm
      intro t ht
      linarith [(abs_lt.mp (hvar t ht)).2]
  have hbound : ∀ t ∈ Icc (q.2 - ρ) (q.2 + ρ), c / 2 ≤ |stateFieldDerivative E ((y, X), t)| := by
    intro t ht
    rcases hsign with h | h
    · exact (h t ht).trans (le_abs_self _)
    · have := h t ht
      rw [abs_of_neg (by linarith)]
      linarith
  obtain ⟨z, hz, hroot, hmargin, _hdist, _huniq⟩ :=
    exists_unique_root_of_derivative_margin hρ (half_pos hc)
      (fun t ht => stateFieldValue_hasDerivAt E y X t (hdom t ht)) hsign hsmall
  exact ⟨hbound, z, hz, hroot, hmargin⟩

/-- A simple-root argument room whose factor ball, of the size of the root
interval, contains the whole real state window between the selected root and
every admitted state, with half the derivative margin on that window.
Source: 09-subdivision.tex:370–399. -/
structure RegularStateRootRoom {n r : ℕ} (E : BoundedAnalyticField (n + r + 1)) (ε : ℝ) where
  center : ComplexSpace (n + r + 1)
  radius : ℝ
  factorRadius : ℝ
  radius_positive : 0 < radius
  radius_le : radius ≤ factorRadius
  larger_room : Metric.ball center (2 * factorRadius) ⊆ E.domain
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
  state_room : ∀ y X z, complexify (stateProfileArguments y X z) ∈ Metric.ball center radius →
    ∀ w ∈ uIcc (root y X) z,
      complexify (stateProfileArguments y X w) ∈ Metric.ball center factorRadius ∧
        margin / 2 ≤ |deriv (stateFieldValue E y X) w|

/-- A point of a real interval between two points within `ρ` of `q` is within
`ρ` of `q`. -/
theorem abs_sub_lt_of_mem_uIcc {u v w q ρ : ℝ} (hu : |u - q| < ρ) (hv : |v - q| < ρ)
    (hw : w ∈ uIcc u v) : |w - q| < ρ := by
  rcases mem_uIcc.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hu).1], by linarith [(abs_lt.mp hv).2]⟩
  · exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hv).1], by linarith [(abs_lt.mp hu).2]⟩

/-- A regular baseline root has a simple-root room with a state room.
Source: 09-subdivision.tex:365–401. -/
theorem exists_regularStateRootRoom {n r : ℕ} (E : BoundedAnalyticField (n + r + 1))
    (q : Space n × ℝ)
    (hD : complexify (stateProfileArguments q.1 (0 : Space r) q.2) ∈ E.domain)
    (hzero : stateFieldValue E q.1 0 q.2 = 0)
    {c : ℝ} (hc : 0 < c) (hm : c ≤ |stateFieldDerivative E ((q.1, 0), q.2)|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : RegularStateRootRoom E ε,
      R.center = complexify (stateProfileArguments q.1 (0 : Space r) q.2) := by
  obtain ⟨ρ, δ, hρ, hρε, hδ, hδρ, hspare, hchart⟩ :=
    local_state_root_chart_room E q hD hzero hc hm hε
  let b := min (δ / 2) ε
  have hb : 0 < b := lt_min (half_pos hδ) hε
  have hbδ2 : b ≤ δ / 2 := min_le_left _ _
  have hbδ : b ≤ δ := hbδ2.trans (half_le_self hδ.le)
  have hbρ : b ≤ ρ := hbδ.trans hδρ
  have hbε : b ≤ ε := min_le_right _ _
  have hroot (y : Space n) (hy : dist y q.1 < δ) (Y : Space r) (hY : ‖Y‖ < δ) :
      stateFieldValue E y Y (selectedStateRoot E (fun _ => q.2) ρ (c / 2) y Y) = 0 ∧
        c / 2 ≤ |deriv (stateFieldValue E y Y) (selectedStateRoot E (fun _ => q.2) ρ (c / 2) y Y)| ∧
        |selectedStateRoot E (fun _ => q.2) ρ (c / 2) y Y - q.2| < ρ := by
    obtain ⟨z, hz, hzeroY, hmY⟩ := (hchart y hy Y hY).2
    exact selectedStateRoot_spec E (fun _ => q.2) ρ (c / 2) y Y ⟨z, hz, hzeroY, hmY⟩
  refine ⟨{
    center := complexify (stateProfileArguments q.1 (0 : Space r) q.2)
    radius := b
    factorRadius := ρ
    radius_positive := hb
    radius_le := hbρ
    larger_room := hspare
    root := selectedStateRoot E (fun _ => q.2) ρ (c / 2)
    margin := c / 2
    margin_positive := half_pos hc
    profile_small := ?_
    root_data := ?_
    profileRadius := b
    profileRadius_positive := hb
    profile_root := ?_
    state_room := ?_ }, rfl⟩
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
    linarith [hactual.2.2]
  · intro y X z Y hball hY
    obtain ⟨hy, hX, _⟩ := (stateProfileArguments_ball_iff y q.1 X z q.2 hb).mp hball
    have hYnorm : ‖Y‖ < δ := by
      calc ‖Y‖ ≤ ‖Y - X‖ + ‖X‖ := by simpa only [sub_add_cancel] using norm_add_le (Y - X) X
        _ < b + b := add_lt_add hY hX
        _ ≤ δ := by linarith [hbδ2]
    have hactual := hroot y (hy.trans_le hbδ) Y hYnorm
    exact ⟨hactual.1, hactual.2.1⟩
  · intro y X z hz w hw
    obtain ⟨hy, hX, hstate⟩ := (stateProfileArguments_ball_iff y q.1 X z q.2 hb).mp hz
    have hactual := hroot y (hy.trans_le hbδ) X (hX.trans_le hbδ)
    have hwq : |w - q.2| < ρ := abs_sub_lt_of_mem_uIcc hactual.2.2 (hstate.trans_le hbρ) hw
    refine ⟨(stateProfileArguments_ball_iff y q.1 X w q.2 hρ).mpr
      ⟨hy.trans_le hbρ, hX.trans_le hbρ, hwq⟩, ?_⟩
    have hwI : w ∈ Icc (q.2 - ρ) (q.2 + ρ) :=
      ⟨by linarith [(abs_lt.mp hwq).1], by linarith [(abs_lt.mp hwq).2]⟩
    have h := (hchart y (hy.trans_le hbδ) X (hX.trans_le hbδ)).1 w hwI
    change c / 2 / 2 ≤ |stateFieldDerivative E ((y, X), w)|
    linarith

/-- A nonvanishing or simple-root argument room; the simple-root branch keeps
its state room inside the factor ball. Source: 09-subdivision.tex:365–401. -/
structure RegularStateTerminalRoom {n r : ℕ} (E : BoundedAnalyticField (n + r + 1)) (ε : ℝ) where
  center : ComplexSpace (n + r + 1)
  radius : ℝ
  factorRadius : ℝ
  radius_positive : 0 < radius
  radius_le : radius ≤ factorRadius
  larger_room : Metric.ball center (2 * factorRadius) ⊆ E.domain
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
              c ≤ |deriv (stateFieldValue E y Y) (root y Y)|) ∧
      (∀ y X z, complexify (stateProfileArguments y X z) ∈ Metric.ball center radius →
        ∀ w ∈ uIcc (root y X) z,
          complexify (stateProfileArguments y X w) ∈ Metric.ball center factorRadius ∧
            c / 2 ≤ |deriv (stateFieldValue E y X) w|))

/-- A regular simple-root room is a regular terminal room. -/
def RegularStateRootRoom.toTerminalRoom {n r : ℕ} {E : BoundedAnalyticField (n + r + 1)}
    {ε : ℝ} (R : RegularStateRootRoom E ε) : RegularStateTerminalRoom E ε where
  center := R.center
  radius := R.radius
  factorRadius := R.factorRadius
  radius_positive := R.radius_positive
  radius_le := R.radius_le
  larger_room := R.larger_room
  profile_small := R.profile_small
  alternative := Or.inr ⟨R.root, R.margin, R.margin_positive, R.root_data,
    ⟨R.profileRadius, R.profileRadius_positive, R.profile_root⟩, R.state_room⟩

/-- A nonzero baseline field value gives a regular nonvanishing room.
Source: 09-subdivision.tex:365–401. -/
theorem exists_regularStateNozeroRoom {n r : ℕ} (E : BoundedAnalyticField (n + r + 1))
    (q : Space n × ℝ)
    (hD : complexify (stateProfileArguments q.1 (0 : Space r) q.2) ∈ E.domain)
    (hne : stateFieldValue E q.1 0 q.2 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : RegularStateTerminalRoom E ε,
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
    factorRadius := ρ
    radius_positive := hρ
    radius_le := le_rfl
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

/-- A compact-baseline point with a regular state derivative has a regular
nonvanishing room or a regular simple-root room.
Source: 09-subdivision.tex:365–401. -/
theorem exists_regularStateTerminalRoom {n r : ℕ} (E : BoundedAnalyticField (n + r + 1))
    (q : Space n × ℝ)
    (hD : complexify (stateProfileArguments q.1 (0 : Space r) q.2) ∈ E.domain)
    {c : ℝ} (hc : 0 < c) (hm : c ≤ |stateFieldDerivative E ((q.1, 0), q.2)|)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : RegularStateTerminalRoom E ε,
      R.center = complexify (stateProfileArguments q.1 (0 : Space r) q.2) := by
  by_cases hz : stateFieldValue E q.1 0 q.2 = 0
  · obtain ⟨R, hR⟩ := exists_regularStateRootRoom E q hD hz hc hm hε
    exact ⟨R.toTerminalRoom, hR⟩
  · exact exists_regularStateNozeroRoom E q hD hz hε

end Hilbert16.RegularSubdivision
