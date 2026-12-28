import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.Systems
/-! # Widths of the coupled inward angular rooms -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- A larger common buffer order lets the polynomial side width fit
inside the quadratic collar scale. The threshold is chosen on the
family's logarithms and applies throughout each owning room.
Source: 02-flags.tex:581–630; 03-separation.tex:91–112,142–147. -/
theorem inwardSide_width_threshold (A : ControlledPacketTests F b R ι) {eps : ℝ} (positive : 0 < eps)
    (angles : ∀ i j, eps ≤ (A.test i).geometry.epsilon j) :
    ∃ power : ℕ, max A.bufferBound 6 ≤ power ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign j u, ((A.test i).geometry.room sign j).start < u → H.Ready (A.test i).path u →
        (A.test i).path.rate j u ≤ (A.test i).geometry.epsilon j * (1 + (A.test i).path.referenceLog j u) ^ power := by
  let power := max (max A.bufferBound 6) (A.polylogBound + 2)
  let H : RateThreshold m := ⟨List.ofFn (fun j => (.logarithm j, A.commonBound / eps))⟩
  refine ⟨power, le_max_left _ _, H, ?_, ?_⟩
  · intro e he
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp he
    obtain ⟨d, held, eq⟩ := A.logarithm_comparisons j
    exact ⟨d, held, eq.symm⟩
  · intro i sign j u past ready
    let T := A.test i
    let G := T.geometry
    let f := T.path.referenceLog j u
    have large : A.commonBound / eps ≤ f :=
      ready (.logarithm j, A.commonBound / eps) (List.mem_ofFn.mpr ⟨j, rfl⟩)
    have fLarge : 1 < f := G.reference_positive sign j j u past
    have logNonnegative : 0 ≤ Real.log f := Real.log_nonneg fLarge.le
    have logUpper : Real.log f ≤ f := (Real.log_le_sub_one_of_pos (zero_lt_one.trans fLarge)).trans (by linarith)
    have powerUpper : (1 + Real.log f) ^ G.polylogPower ≤ (1 + f) ^ A.polylogBound :=
      (pow_le_pow_left₀ (by linarith) (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) (A.polylog_bound i))
    have constantLe : A.commonBound ≤ G.epsilon j * (1 + f) := by
      calc
        _ ≤ f * eps := (div_le_iff₀ positive).mp large
        _ ≤ (1 + f) * G.epsilon j := mul_le_mul (by linarith) (angles i j) positive.le (by linarith)
        _ = _ := mul_comm _ _
    calc
      _ ≤ G.constant * f * (1 + Real.log f) ^ G.polylogPower := (G.real_rate_bounds sign j j u past).2
      _ ≤ A.commonBound * (1 + f) * (1 + f) ^ A.polylogBound :=
        mul_le_mul (mul_le_mul (A.geometry_bound i) (by linarith) (by linarith) A.commonBound_positive.le)
          powerUpper (pow_nonneg (by linarith) _) (mul_nonneg A.commonBound_positive.le (by linarith))
      _ ≤ (G.epsilon j * (1 + f)) * (1 + f) * (1 + f) ^ A.polylogBound :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right constantLe (by linarith)) (pow_nonneg (by linarith) _)
      _ = G.epsilon j * (1 + f) ^ (A.polylogBound + 2) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (le_max_right _ _)) (G.epsilon_positive j).le

/-- The two widths fit when the new rate and collar budgets are paid.
The prescribed side width is at most the new collar width and half
the old side width, leaving room above the inward side.
Source: 02-flags.tex:581–630. -/
theorem inwardSide_widths {P : FreePath F} (G : AngularGeometry P) (sign : Bool) (j : Fin m) (u : ℝ)
    (past : (G.room sign j).start < u) {constant : ℝ} (large : 2 * G.constant ≤ constant)
    {power : ℕ} (buffer : G.bufferPower ≤ power)
    (bound : P.rate j u ≤ G.epsilon j * (1 + P.referenceLog j u) ^ power) :
    let collar := G.epsilon j / (constant * (P.rate j u) ^ 2)
    let side := 1 / (constant * P.rate j u * (1 + P.referenceLog j u) ^ power)
    0 < collar ∧ 0 < side ∧ side ≤ collar ∧ collar ≤ (G.room sign j).collarWidth u ∧
      2 * side ≤ (G.room sign j).sideWidth u := by
  let speed := P.rate j u
  let log := 1 + P.referenceLog j u
  have speedPos : 0 < speed := G.rates_positive sign j u past
  have logOne : 1 ≤ log := by linarith [G.reference_positive sign j j u past]
  have logPos : 0 < log := zero_lt_one.trans_le logOne
  have cn := G.constant_positive
  have cpos : 0 < constant := by linarith
  have eps := G.epsilon_positive j
  have larger : G.constant ≤ constant := by linarith
  change 0 < G.epsilon j / (constant * speed ^ 2) ∧
    0 < 1 / (constant * speed * log ^ power) ∧ _
  refine ⟨by positivity, by positivity, ?_, ?_, ?_⟩
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left bound (show 0 ≤ constant * speed by positivity)
    change (1 : ℝ) * (constant * speed ^ 2) ≤ G.epsilon j * (constant * speed * log ^ power)
    linarith only [show constant * speed ^ 2 ≤ G.epsilon j * (constant * speed * log ^ power) by
      calc
        _ = (constant * speed) * speed := by ring
        _ ≤ (constant * speed) * (G.epsilon j * log ^ power) := h
        _ = _ := by ring]
  · exact (div_le_div_of_nonneg_left eps.le (by positivity)
      (mul_le_mul_of_nonneg_right larger (sq_nonneg speed))).trans (G.collar_width_lower sign j u past)
  · apply le_trans _ (G.side_width_lower sign j u past)
    have denom := mul_le_mul (mul_le_mul_of_nonneg_right large speedPos.le)
      (pow_le_pow_right₀ logOne buffer) (pow_nonneg logPos.le _) (by positivity)
    change 2 * (1 / (constant * speed * log ^ power)) ≤ 1 / (G.constant * speed * log ^ G.bufferPower)
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ = (2 * G.constant * speed) * log ^ G.bufferPower := by ring
      _ ≤ _ := denom
      _ = _ := (one_mul _).symm

#print axioms inwardSide_width_threshold
#print axioms inwardSide_widths

end Hilbert16.CleanRoom.JointGrowth
