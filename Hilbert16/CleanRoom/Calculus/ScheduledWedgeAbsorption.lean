import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.ScheduledScaleWindow
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Separation.InnerBarrier
import Hilbert16.Separation.InnerBarrierAngle
/-! # Absorbing the small entering exceptional term

On the entire earlier wedge a later scale keeps a cosine margin
controlled by its own speed. The polynomial bound for this speed
makes the real part of that scale dominate the threshold for the
safe entering estimate.
Source: `02-flags.tex:581–630`, `03-separation.tex:435–499,1335–1374`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}
  {T : PacketTest F n b R} {p q : Fin m} {a : ℝ} {S : ℂ → ℂ}

private theorem absorptionPrice {x y d K c r θ : ℝ}
    (c0 : 0 < c) (K0 : 0 < K) (rate : 0 < r) (one : 1 ≤ x) (shift : 5 ≤ d)
    (floor : Real.exp 1 * (1 + K) / c ≤ x) (speed : r ≤ K * x ^ 2)
    (close : x - 1 ≤ y) (margin : c / (1 + r) ≤ Real.cos θ) :
    Real.exp x / Real.rpow x d ≤ Real.exp y * Real.cos θ := by
  have x0 := zero_lt_one.trans_le one
  have denom : x ^ 5 ≤ Real.rpow x d := by
    exact (show x ^ 5 = Real.rpow x (5 : ℝ) by norm_num).trans_le
      (Real.rpow_le_rpow_of_exponent_le one shift)
  have pay : Real.exp 1 * (1 + r) ≤ c * x ^ 5 := by
    have low : 1 + r ≤ (1 + K) * x ^ 2 := by nlinarith
    have left := mul_le_mul_of_nonneg_left low (Real.exp_pos 1).le
    have base := (div_le_iff₀ c0).mp floor
    calc
      _ ≤ Real.exp 1 * ((1 + K) * x ^ 2) := left
      _ = Real.exp 1 * (1 + K) * x ^ 2 := by ring
      _ ≤ x * c * x ^ 2 := mul_le_mul_of_nonneg_right base (sq_nonneg _)
      _ = c * x ^ 3 := by ring
      _ ≤ c * x ^ 5 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by norm_num)) c0.le
  have coeff := (div_le_div_iff₀ (pow_pos x0 5) (by linarith : 0 < 1 + r)).mpr pay
  have exp : Real.exp x ≤ Real.exp y * Real.exp 1 := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  refine (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) denom).trans ?_
  refine (div_le_div_of_nonneg_right exp (by positivity : 0 ≤ x ^ 5)).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (coeff.trans margin) (Real.exp_pos _).le

set_option maxHeartbeats 1500000 in
theorem absorptionThreshold (A : ControlledPacketTests F b R ι) (angular : A.InAngularRooms) :
    ∃ H, CommonFar A H ∧ ∀ i s j p, j ≤ p → ∀ z ∈ ((A.test i).geometry.room s j).domain,
      0 ≤ signedHeight s z → signedHeight s z ≤ ((A.test i).geometry.room s j).good z.re →
      H.Ready (A.test i).path z.re →
      let T := A.test i
      T.path.scale p z.re / Real.rpow (T.path.referenceLog p z.re) (T.geometry.sidePower + 3) ≤
        ((T.geometry.determination s j).scale p z).re := by
  rcases isEmpty_or_nonempty ι with none|some
  · exact ⟨⟨[]⟩, fun _ h => (List.not_mem_nil h).elim, fun i => isEmptyElim i⟩
  let i₀ : ι := Classical.choice some
  obtain ⟨params, _, rooms⟩ := angular
  obtain ⟨ε, ε0, low⟩ := exists_pos_le_on (Set.finite_univ (α := Fin m)) params.epsilon
    (fun j _ => ((A.test i₀).geometry.epsilon_positive j).trans_eq ((rooms i₀).1 j))
  let K := A.commonBound
  have K0 : 0 < K := A.commonBound_positive
  let c := min (1 / 2 : ℝ) (ε / (4 * K))
  have c0 : 0 < c := by unfold c; positivity
  obtain ⟨d, bound⟩ := eventually_atTop.mp (eventually_mul_one_add_pow_le_exp 1 A.polylogBound)
  obtain ⟨H, common, time⟩ := controlledFamily_lateFloors A
    (max (Real.exp d) (Real.exp 1 * (1 + K) / c)) (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨H, common, ?_⟩
  intro i s j p later z room up below ready T
  have start := T.geometry.commonStart_lt_of_mem_room room
  obtain ⟨error, high, _⟩ := time i z.re (T.geometry.path_start.trans_lt start) ready
  have accurate : T.geometry.error.value z.re < 1 :=
    ((A.geometry_error_bound i _ (T.cut_le_re_of_mem_room room)).trans error).trans_lt (by norm_num)
  let x := T.path.referenceLog p z.re
  have one : 1 ≤ x := (T.geometry.reference_positive s j p z.re room.1).le
  have x0 := zero_lt_one.trans_le one
  have logs : (1 + Real.log x) ^ T.geometry.polylogPower ≤ x := by
    have large : Real.exp d ≤ x := (le_max_left _ _).trans (high p).1
    have lim := bound _ ((Real.le_log_iff_exp_le x0).mpr large)
    rw [one_mul, Real.exp_log x0] at lim
    exact (pow_le_pow_right₀ (by linarith [Real.log_nonneg one] : 1 ≤ 1 + Real.log x) (A.polylog_bound i)).trans lim
  have speed : T.path.rate p z.re ≤ K * x ^ 2 := by
    refine (T.geometry.real_rate_bounds s j p z.re room.1).2.trans ?_
    rw [sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (A.geometry_bound i) x0.le) logs
      (pow_nonneg (by linarith [Real.log_nonneg one] : 0 ≤ 1 + Real.log x) _) (by positivity)
  have angle := cosine_ge_inverse_retained_speed_of_below T.geometry K0 ε0 (A.geometry_bound i)
    ((low j (mem_univ _)).trans_eq ((rooms i).1 j).symm) room later up below accurate
  have diff := (abs_le.mp ((T.geometry.angular_real s j p z later room).trans accurate.le)).1
  rw [BandDetermination.scale, Complex.exp_re]
  exact absorptionPrice c0 K0 (T.geometry.rates_positive s p z.re (by rwa [T.geometry.common_start]))
    one (by linarith [T.geometry.sidePower_lower]) ((le_max_right _ _).trans (high p).1) speed
    (by unfold x at *; linarith) angle

#print axioms absorptionThreshold

end Hilbert16.CleanRoom.Route
