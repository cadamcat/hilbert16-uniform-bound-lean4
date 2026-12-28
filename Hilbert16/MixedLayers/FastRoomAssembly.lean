import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastGraphBound
import Hilbert16.MixedLayers.FastInputNorm
import Hilbert16.MixedLayers.FastJointNorm
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastRoomConstants
import Hilbert16.MixedLayers.FastRoomGap
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.RoomConstants
import Hilbert16.MixedLayers.Pending.RoomQPos
import Hilbert16.MixedLayers.Pending.RoomWeights
import Hilbert16.MixedLayers.Pending.SnormCoeff
import Hilbert16.MixedLayers.RoomPos
import Hilbert16.OneRateLayers.Pending.LayerMajorantWeights
/-!
# The fast-damping room

The room is explicit in the room data. Its amplitude is a fixed fraction of
the profile radius times the room ratio; the graph, input and detuning
majorants are geometric in the fast degree, read off from the weighted-norm
bounds of the graph and input contractions with fast weight eight times the
amplitude.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

/-- A coefficient bound in `ℝ≥0∞` as a real geometric bound. -/
theorem norm_le_of_ennreal_bound {a : ℂ} {w ε : ℝ≥0} (hw : 0 < w) {k : ℕ}
    (hle : (‖a‖₊ : ℝ≥0∞) * (w : ℝ≥0∞) ^ k ≤ ε) : ‖a‖ ≤ ε * ((w : ℝ)⁻¹) ^ k := by
  have h1 : ‖a‖₊ * w ^ k ≤ ε := by exact_mod_cast hle
  have h2 : ‖a‖ * (w : ℝ) ^ k ≤ ε := by exact_mod_cast h1
  have hwk : 0 < (w : ℝ) ^ k := pow_pos (by exact_mod_cast hw) k
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hwk]
  exact h2

theorem norm_fastInputCoeff_succ_le {S : MixedSpec} (x : MixedChartParameter S)
    (μ : MixedFastIndex S) (m : ℕ) :
    ‖fastInputCoeff S x.1 x.2.2 μ (m + 1)‖ ≤
      ‖cf (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) μ‖ := by
  rw [cf_derivative_inputSer, norm_mul]
  have hm : (1 : ℝ) ≤ ‖((m : ℂ) + 1)‖ := by
    rw [show ((m : ℂ) + 1) = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos m
  nlinarith [norm_nonneg (fastInputCoeff S x.1 x.2.2 μ (m + 1))]

theorem tsum_geometric_majorant (n : ℕ) (c : ℝ) {A : ℝ} (hA : 0 < A) :
    Summable (fun μ : Fin n → ℕ => c * ((8 * A)⁻¹) ^ additiveFastDegree μ *
        (4 * A) ^ additiveFastDegree μ) ∧
      ∑' μ : Fin n → ℕ, c * ((8 * A)⁻¹) ^ additiveFastDegree μ * (4 * A) ^ additiveFastDegree μ =
        c * 2 ^ n := by
  have hfun : (fun μ : Fin n → ℕ => c * ((8 * A)⁻¹) ^ additiveFastDegree μ *
      (4 * A) ^ additiveFastDegree μ) = fun μ => c * (1 / 2 : ℝ) ^ additiveFastDegree μ := by
    funext μ
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp
    ring
  rw [hfun]
  have hs := OneRateLayers.summable_fastDegree_geometric n (r := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨hs.mul_left c, ?_⟩
  rw [tsum_mul_left, OneRateLayers.tsum_fastDegree_geometric n (by norm_num) (by norm_num)]
  norm_num

section Room

variable (S : MixedSpec)

theorem roomQ_le_half : roomQ (mixedRoomData S) ≤ 1 / 2 := by
  refine (min_le_left _ _).trans ?_
  rw [div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by norm_num)]
  have : (0 : ℝ≥0) ≤ (roomCount (mixedRoomData S) : ℝ≥0) := zero_le
  calc (2 : ℝ≥0) = 2 * (0 + 1) := by norm_num
    _ ≤ 2 * ((roomCount (mixedRoomData S) : ℝ≥0) + 1) := by gcongr

theorem roomAmplitude_eq :
    roomAmplitude (mixedRoomData S) = (roomQ (mixedRoomData S) : ℝ) * S.profileRadius / 16 := by
  have := roomQ_pos S
  have := S.profileRadius_positive
  exact roomPos_of_pos (by positivity)

theorem roomStateRadius_eq : roomStateRadius (mixedRoomData S) = S.stateRadius / 128 :=
  roomPos_of_pos (by have := S.stateRadius_positive; positivity)

theorem roomParameterRadius_eq :
    roomParameterRadius (mixedRoomData S) = S.parameterRadius / 64 :=
  roomPos_of_pos (by have := S.parameterRadius_positive; positivity)

/-- The fast weight of the room, eight times its amplitude. -/
def roomWeight : ℝ≥0 := roomQ (mixedRoomData S) * S.profileRadius.toNNReal / 2

theorem coe_roomWeight : (roomWeight S : ℝ) = 8 * roomAmplitude (mixedRoomData S) := by
  rw [roomAmplitude_eq, roomWeight, NNReal.coe_div, NNReal.coe_mul,
    Real.coe_toNNReal _ S.profileRadius_positive.le]
  push_cast
  ring

theorem roomWeight_pos : 0 < roomWeight S := by
  have := roomQ_pos S
  have : 0 < S.profileRadius.toNNReal := Real.toNNReal_pos.mpr S.profileRadius_positive
  unfold roomWeight
  positivity

theorem roomQ_eq_weight :
    (roomQ (mixedRoomData S) : ℝ) = 2 * (roomWeight S : ℝ) / S.profileRadius := by
  rw [coe_roomWeight, roomAmplitude_eq]
  have := S.profileRadius_positive
  field_simp
  ring

theorem roomQ_lt_one : roomQ (mixedRoomData S) < 1 :=
  (roomQ_le_half S).trans_lt (by norm_num)

theorem coe_roomStateWeight :
    (roomStateWeight (mixedRoomData S) : ℝ) = 8 * roomStateRadius (mixedRoomData S) := by
  rw [roomStateRadius_eq, roomStateWeight, NNReal.coe_div,
    show (mixedRoomData S).stateRadius = S.stateRadius from rfl,
    Real.coe_toNNReal _ S.stateRadius_positive.le]
  push_cast
  ring

theorem four_roomParameterRadius_le :
    4 * roomParameterRadius (mixedRoomData S) ≤ S.parameterRadius := by
  rw [roomParameterRadius_eq]
  have := S.parameterRadius_positive
  linarith

variable {S}

/-- The graph coefficients of the room. Source: `08-mixed.tex:817–823`. -/
theorem roomGraph_le (h : S.damped = true) {N : ℕ} {μ : MixedFastIndex S}
    {x : MixedChartParameter S}
    (hx : x ∈ fastBaseDomain S N (4 * roomParameterRadius (mixedRoomData S)))
    (hA : mixedChartLeftCharge S μ < N) :
    ‖fastGraph S μ x‖ ≤ (roomGraphTarget (mixedRoomData S) : ℝ) *
      ((8 * roomAmplitude (mixedRoomData S))⁻¹) ^ additiveFastDegree μ := by
  have hw := room_weights S
  have hsn := fastGraph_snorm_le S h (four_roomParameterRadius_le S) hx (roomQ_eq_weight S)
    (roomQ_lt_one S) (hw.2.1.trans (by norm_num)) (room_constants S le_rfl).1
  have hc := (coeff_le_snorm (leftSet S N) (roomWeight S) (graphSer S x) hA).trans hsn
  rw [← coe_roomWeight]
  refine norm_le_of_ennreal_bound (roomWeight_pos S) ?_
  rwa [cf_graphSer] at hc

/-- The input contraction bounds of the room. -/
theorem roomInput_jnorm (h : S.damped = true) {N : ℕ} {x : MixedChartParameter S}
    (hx : x ∈ fastBaseDomain S N (4 * roomParameterRadius (mixedRoomData S))) :
    jnorm (rightSet S N) (roomWeight S) (roomStateWeight (mixedRoomData S))
        (PowerSeries.derivative (inputSer S x)) ≤ roomDerivTarget (mixedRoomData S) ∧
      jnorm (rightSet S N) (roomWeight S) (roomStateWeight (mixedRoomData S))
        (inputRhsSer S x) ≤
        (roomGap (mixedRoomData S) : ℝ≥0∞) * (roomInputTarget (mixedRoomData S) : ℝ≥0∞) := by
  have hw := room_weights S
  have hc := room_constants S le_rfl
  obtain ⟨h1, h2⟩ := fastInput_jnorm_le h (four_roomParameterRadius_le S) hx
    (roomQ_eq_weight S) (roomQ_lt_one S) hw.1 hw.2.2.2.2 hc.2.1
  exact ⟨h1, h2.trans hc.2.2⟩

end Room

theorem real_of_ennreal_le {a : ℂ} {w r ε : ℝ≥0} {k m : ℕ}
    (hle : (‖a‖₊ : ℝ≥0∞) * (w : ℝ≥0∞) ^ k * (r : ℝ≥0∞) ^ m ≤ ε) :
    ‖a‖ * (w : ℝ) ^ k * (r : ℝ) ^ m ≤ ε := by
  have h1 : ‖a‖₊ * w ^ k * r ^ m ≤ ε := by exact_mod_cast hle
  exact_mod_cast h1

theorem coe_roomGap (S : MixedSpec) :
    (roomGap (mixedRoomData S) : ℝ) = imbalanceGap (mixedRoomData S) :=
  Real.coe_toNNReal _ (imbalanceGap_pos _).le

theorem roomGap_le_one (S : MixedSpec) : roomGap (mixedRoomData S) ≤ 1 := by
  rw [← NNReal.coe_le_coe, coe_roomGap, NNReal.coe_one]
  exact imbalanceGap_le_one _

/-- Row zero of the right side of the input equation in the room. -/
theorem roomRhs_zero_le {S : MixedSpec} (h : S.damped = true) {N : ℕ} {μ : MixedFastIndex S}
    {x : MixedChartParameter S}
    (hx : x ∈ fastBaseDomain S N (4 * roomParameterRadius (mixedRoomData S)))
    (hB : mixedChartRightCharge S μ < N) :
    ‖cf (PowerSeries.coeff 0 (inputRhsSer S x)) μ‖ ≤
      (roomGap (mixedRoomData S) : ℝ) * (roomInputTarget (mixedRoomData S) : ℝ) *
        ((8 * roomAmplitude (mixedRoomData S))⁻¹) ^ additiveFastDegree μ := by
  have hX := (roomInput_jnorm h hx).2
  have hj := snorm_coeff_le_jnorm (rightSet S N) (roomWeight S)
    (roomStateWeight (mixedRoomData S)) (inputRhsSer S x) 0
  rw [pow_zero, mul_one] at hj
  have hc := ((coeff_le_snorm (rightSet S N) (roomWeight S)
    (PowerSeries.coeff 0 (inputRhsSer S x)) hB).trans hj).trans hX
  rw [← ENNReal.coe_mul] at hc
  rw [← coe_roomWeight]
  have := norm_le_of_ennreal_bound (roomWeight_pos S) hc
  simpa using this

/-- The input coefficients of the room. Source: `08-mixed.tex:857–870`. -/
theorem roomInputCoeff_le {S : MixedSpec} (h : S.damped = true) {N : ℕ} {μ : MixedFastIndex S}
    {x : MixedChartParameter S}
    (hx : x ∈ fastBaseDomain S N (4 * roomParameterRadius (mixedRoomData S)))
    (hB : mixedChartRightCharge S μ < N) (m : ℕ) :
    ‖fastInputCoeff S x.1 x.2.2 μ m‖ * (8 * roomStateRadius (mixedRoomData S)) ^ m ≤
      (roomInputTarget (mixedRoomData S) : ℝ) *
        ((8 * roomAmplitude (mixedRoomData S))⁻¹) ^ additiveFastDegree μ := by
  have hγ := imbalanceGap_pos (mixedRoomData S)
  rcases m with _ | m
  · rw [pow_zero, mul_one]
    refine (fastInputCoeff_zero_le h hx hB).trans ?_
    refine (mul_le_mul_of_nonneg_left (roomRhs_zero_le h hx hB) (by positivity)).trans_eq ?_
    rw [coe_roomGap]
    field_simp
  · have hK := (roomInput_jnorm h hx).1
    set w := roomWeight S
    set r := roomStateWeight (mixedRoomData S)
    have hc : (‖cf (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) μ‖₊ : ℝ≥0∞) *
        (w : ℝ≥0∞) ^ additiveFastDegree μ * (r : ℝ≥0∞) ^ m ≤
          (roomDerivTarget (mixedRoomData S) : ℝ≥0∞) :=
      ((mul_le_mul_of_nonneg_right (coeff_le_snorm (rightSet S N) w _ hB) zero_le).trans
        (snorm_coeff_le_jnorm (rightSet S N) w r _ m)).trans hK
    have hreal := real_of_ennreal_le hc
    have hw := (room_weights S).2.2.2.1
    have hεH : (roomInputTarget (mixedRoomData S) : ℝ) =
        (r : ℝ) * (roomDerivTarget (mixedRoomData S) : ℝ) := by
      rw [← hw]; push_cast; ring
    rw [← coe_roomStateWeight, ← coe_roomWeight, hεH]
    have hw0 : (0 : ℝ) < w := by exact_mod_cast roomWeight_pos S
    have hr0 : (0 : ℝ) ≤ r := r.2
    have hwk : (0 : ℝ) < (w : ℝ) ^ additiveFastDegree μ := pow_pos hw0 _
    have hH := norm_fastInputCoeff_succ_le x μ m
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hwk, pow_succ]
    calc
      _ = ‖fastInputCoeff S x.1 x.2.2 μ (m + 1)‖ * (w : ℝ) ^ additiveFastDegree μ *
          (r : ℝ) ^ m * r := by ring
      _ ≤ ‖cf (PowerSeries.coeff m (PowerSeries.derivative (inputSer S x))) μ‖ *
          (w : ℝ) ^ additiveFastDegree μ * (r : ℝ) ^ m * r := by gcongr
      _ ≤ (roomDerivTarget (mixedRoomData S) : ℝ) * r := by gcongr
      _ = _ := by ring

/-- The balanced detuning of the room. Source: `08-mixed.tex:871–877`. -/
theorem roomBeta_le {S : MixedSpec} (h : S.damped = true) {N : ℕ} {μ : MixedFastIndex S}
    {x : MixedChartParameter S}
    (hx : x ∈ fastBaseDomain S N (4 * roomParameterRadius (mixedRoomData S)))
    (hA : mixedChartLeftCharge S μ < N) :
    ‖fastBeta S μ x‖ ≤ (roomInputTarget (mixedRoomData S) : ℝ) *
      ((8 * roomAmplitude (mixedRoomData S))⁻¹) ^ additiveFastDegree μ := by
  obtain ⟨hb, hsupp⟩ := fastBeta_le h hx (show μ ∈ leftSet S N from hA)
  have hA0 : 0 < roomAmplitude (mixedRoomData S) := roomPos_pos _
  by_cases hz : fastBeta S μ x = 0
  · rw [hz, norm_zero]
    positivity
  have hB := hsupp hz
  refine hb.trans ((roomRhs_zero_le h hx hB).trans ?_)
  have hg : (roomGap (mixedRoomData S) : ℝ) ≤ 1 := by exact_mod_cast roomGap_le_one S
  have : 0 ≤ (roomInputTarget (mixedRoomData S) : ℝ) *
      ((8 * roomAmplitude (mixedRoomData S))⁻¹) ^ additiveFastDegree μ := by positivity
  nlinarith

theorem coe_roomGraphTarget (S : MixedSpec) :
    (roomGraphTarget (mixedRoomData S) : ℝ) =
      S.stateRadius / (4096 * 2 ^ (S.left.count + S.right.count)) := by
  rw [roomGraphTarget, NNReal.coe_div, show (mixedRoomData S).stateRadius = S.stateRadius from rfl,
    Real.coe_toNNReal _ S.stateRadius_positive.le]
  push_cast
  rfl

theorem coe_roomInputTarget (S : MixedSpec) :
    (roomInputTarget (mixedRoomData S) : ℝ) = 1 / (64 * 2 ^ (S.left.count + S.right.count)) := by
  rw [roomInputTarget, NNReal.coe_div]
  push_cast
  rfl

/-- The fast-damping room, explicit in the room data. -/
def fastRoom (S : MixedSpec) (h : S.damped = true) : FastChartRoom S where
  amplitude := roomAmplitude (mixedRoomData S)
  amplitude_positive := roomPos_pos _
  amplitude_inside := by
    rw [roomAmplitude_eq]
    have hq : (roomQ (mixedRoomData S) : ℝ) ≤ 1 / 2 := by exact_mod_cast roomQ_le_half S
    have := S.profileRadius_positive
    nlinarith
  stateRadius := roomStateRadius (mixedRoomData S)
  state_positive := roomPos_pos _
  state_inside := by
    rw [roomStateRadius_eq]
    have := S.stateRadius_positive
    linarith
  parameterRadius := roomParameterRadius (mixedRoomData S)
  parameter_positive := roomPos_pos _
  parameter_inside := by
    rw [roomParameterRadius_eq]
    have := S.parameterRadius_positive
    linarith
  graphMajorant μ := (roomGraphTarget (mixedRoomData S) : ℝ) *
    ((8 * roomAmplitude (mixedRoomData S))⁻¹) ^ additiveFastDegree μ
  inputMajorant μ := (roomInputTarget (mixedRoomData S) : ℝ) *
    ((8 * roomAmplitude (mixedRoomData S))⁻¹) ^ additiveFastDegree μ
  betaMajorant μ := (roomInputTarget (mixedRoomData S) : ℝ) *
    ((8 * roomAmplitude (mixedRoomData S))⁻¹) ^ additiveFastDegree μ
  majorants_nonnegative μ := by
    have := roomPos_pos (roomQ (mixedRoomData S) * S.profileRadius / 16)
    exact ⟨by unfold roomAmplitude; positivity, by unfold roomAmplitude; positivity⟩
  beta_nonnegative μ := by
    have := roomPos_pos (roomQ (mixedRoomData S) * S.profileRadius / 16)
    unfold roomAmplitude; positivity
  graph_bound N μ x hx hA := roomGraph_le h hx hA
  input_coeff_bound N μ x m hx hB := roomInputCoeff_le h hx hB m
  beta_bound N μ x hx hA := roomBeta_le h hx hA
  graph_summable := (tsum_geometric_majorant _ _ (A := roomAmplitude (mixedRoomData S)) (roomPos_pos _)).1
  input_summable := (tsum_geometric_majorant _ _ (A := roomAmplitude (mixedRoomData S)) (roomPos_pos _)).1
  beta_summable := (tsum_geometric_majorant _ _ (A := roomAmplitude (mixedRoomData S)) (roomPos_pos _)).1
  graph_small := by
    rw [(tsum_geometric_majorant _ _ (A := roomAmplitude (mixedRoomData S)) (roomPos_pos _)).2, coe_roomGraphTarget, roomStateRadius_eq]
    have := S.stateRadius_positive
    have h2 : (0 : ℝ) < 2 ^ (S.left.count + S.right.count) := by positivity
    field_simp
    nlinarith
  input_small := by
    rw [(tsum_geometric_majorant _ _ (A := roomAmplitude (mixedRoomData S)) (roomPos_pos _)).2, coe_roomInputTarget]
    have h2 : (0 : ℝ) < 2 ^ (S.left.count + S.right.count) := by positivity
    field_simp
    norm_num
  beta_small := by
    rw [(tsum_geometric_majorant _ _ (A := roomAmplitude (mixedRoomData S)) (roomPos_pos _)).2, coe_roomInputTarget]
    have h2 : (0 : ℝ) < 2 ^ (S.left.count + S.right.count) := by positivity
    field_simp
    norm_num

end Hilbert16.MixedLayers
