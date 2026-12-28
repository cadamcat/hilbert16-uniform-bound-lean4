import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastRoomConstants
/-!
# The smallness conditions of the room constants
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

/- Proof sketch. Write `D = mixedRoomData S` (its fields reduce by `rfl`: `D.fieldBound = S.field.bound`, `roomBound D = S.field.bound.toNNReal`, `roomSigma D = (2 / S.stateRadius).toNNReal`, `roomCount D = S.left.count + S.right.count`). From `hq'` and `roomQ`: `(n + 1) q' ≤ 1/2` and `q' ≤ τ / (2 (n + 1) (B + 1))`, so `inv_one_sub_pow_sub_one_le` (Pending/OneSubInvPow.lean) gives `δ ≤ 2 n q'` and `2 B δ ≤ 4 n B q' ≤ 2 τ` hence `B δ ≤ τ` (all in `ℝ≥0`, coerced: `ENNReal.coe_mul`, `ENNReal.coe_le_coe`). Then `τ ≤ 16 εg`, `τ (σ + εK) ≤ 16 r εK` and `2 τ (σ + εK) ≤ γ εH` from the three `min` terms (`min_le_left`, `min_le_right`, `div_mul_cancel₀` with `σ + εK > 0` since `σ = 2 / R_s > 0`). -/

private theorem inv_one_sub_pow_sub_one_le' (n : ℕ) {q : ℝ≥0} (hq : ((n : ℝ≥0) + 1) * q ≤ 1 / 2) :
    ((1 - (q : ℝ≥0∞))⁻¹) ^ n - 1 ≤ 2 * (n : ℝ≥0∞) * q := by
  have hqR : ((n : ℝ) + 1) * (q : ℝ) ≤ 1 / 2 := by
    exact_mod_cast hq
  have hq0 : 0 ≤ (q : ℝ) := q.2
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnle : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hnq : (n : ℝ) * (q : ℝ) ≤ 1 / 2 := by
    calc
      (n : ℝ) * (q : ℝ) ≤ ((n : ℝ) + 1) * (q : ℝ) :=
        mul_le_mul_of_nonneg_right hnle hq0
      _ ≤ 1 / 2 := hqR
  have hqle : (q : ℝ) ≤ 1 / 2 := by
    calc
      (q : ℝ) = 1 * (q : ℝ) := by ring
      _ ≤ ((n : ℝ) + 1) * (q : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) hq0
      _ ≤ 1 / 2 := hqR
  have hqpos : 0 < 1 - (q : ℝ) := by linarith
  have hx0 : 0 ≤ (n : ℝ) * (q : ℝ) := mul_nonneg hn0 hq0
  have hxpos : 0 < 1 - (n : ℝ) * (q : ℝ) := by linarith
  have hbernoulli : 1 - (n : ℝ) * (q : ℝ) ≤ (1 - (q : ℝ)) ^ n := by
    have h := one_add_mul_le_pow (a := -(q : ℝ)) (by linarith) n
    simpa only [mul_neg, sub_eq_add_neg] using h
  have hprod : 1 ≤ (1 - (n : ℝ) * (q : ℝ)) * (1 + 2 * (n : ℝ) * (q : ℝ)) := by
    have hfactor : 0 ≤ 1 - 2 * ((n : ℝ) * (q : ℝ)) := by linarith
    have hnonneg := mul_nonneg hx0 hfactor
    nlinarith [hnonneg]
  have hinv : (1 - (n : ℝ) * (q : ℝ))⁻¹ ≤ 1 + 2 * (n : ℝ) * (q : ℝ) := by
    apply (inv_le_iff_one_le_mul₀' hxpos).2
    simpa [mul_assoc] using hprod
  have hboundR : ((1 - (q : ℝ))⁻¹) ^ n ≤ 1 + 2 * (n : ℝ) * (q : ℝ) := by
    calc
      ((1 - (q : ℝ))⁻¹) ^ n = ((1 - (q : ℝ)) ^ n)⁻¹ := by rw [← inv_pow]
      _ ≤ (1 - (n : ℝ) * (q : ℝ))⁻¹ :=
        (inv_le_inv₀ (pow_pos hqpos n) hxpos).2 hbernoulli
      _ ≤ 1 + 2 * (n : ℝ) * (q : ℝ) := hinv
  have hqleNN : q ≤ 1 := by
    exact_mod_cast (show (q : ℝ) ≤ 1 by linarith)
  have hboundNN : ((1 - q : ℝ≥0)⁻¹) ^ n ≤ 1 + 2 * (n : ℝ≥0) * q := by
    apply NNReal.coe_le_coe.1
    simpa [NNReal.coe_sub hqleNN] using hboundR
  have hsubpos : 0 < (1 - q : ℝ≥0) :=
    tsub_pos_iff_lt.mpr (by exact_mod_cast (show (q : ℝ) < 1 by linarith))
  have hsubne : (1 - q : ℝ≥0) ≠ 0 := hsubpos.ne'
  have hbase : (1 - (q : ℝ≥0∞)) = ((1 - q : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_one, ← ENNReal.coe_sub]
  have hboundENN : ((1 - (q : ℝ≥0∞))⁻¹) ^ n ≤ 1 + 2 * (n : ℝ≥0∞) * q := by
    calc
      ((1 - (q : ℝ≥0∞))⁻¹) ^ n = (((1 - q : ℝ≥0)⁻¹) ^ n : ℝ≥0∞) := by
        rw [hbase, ← ENNReal.coe_inv hsubne, ← ENNReal.coe_pow]
      _ ≤ (1 + 2 * (n : ℝ≥0) * q : ℝ≥0) := ENNReal.coe_le_coe.2 hboundNN
      _ = 1 + 2 * (n : ℝ≥0∞) * q := by simp
  apply tsub_le_iff_right.mpr
  simpa [add_comm] using hboundENN

private lemma room_delta_bound (n : ℕ) (B τ q : ℝ≥0)
    (h : q ≤ τ / (2 * ((n : ℝ≥0) + 1) * (B + 1))) :
    2 * B * (2 * (n : ℝ≥0) * q) ≤ 2 * τ := by
  have hqR : (q : ℝ) ≤ (τ : ℝ) / (2 * ((n : ℝ) + 1) * ((B : ℝ) + 1)) := by exact_mod_cast h
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hB : 0 ≤ (B : ℝ) := B.2
  have hq0 : 0 ≤ (q : ℝ) := q.2
  have hdenom_pos : 0 < 2 * ((n : ℝ) + 1) * ((B : ℝ) + 1) := by
    have : 0 < (n : ℝ) + 1 := by linarith
    have : 0 < (B : ℝ) + 1 := by linarith
    positivity
  have h_mul : (q : ℝ) * (2 * ((n : ℝ) + 1) * ((B : ℝ) + 1)) ≤ (τ : ℝ) :=
    (le_div_iff₀ hdenom_pos).mp hqR
  have h_geom : 4 * (n : ℝ) * (B : ℝ) * (q : ℝ) ≤ 4 * ((n : ℝ) + 1) * ((B : ℝ) + 1) * (q : ℝ) := by
    have h_id : 4 * ((n : ℝ) + 1) * ((B : ℝ) + 1) * (q : ℝ) =
        4 * (n : ℝ) * (B : ℝ) * (q : ℝ) + 4 * ((n : ℝ) + (B : ℝ) + 1) * (q : ℝ) := by ring
    have h_nonneg : 0 ≤ 4 * ((n : ℝ) + (B : ℝ) + 1) * (q : ℝ) := by positivity
    linarith
  have h_le : 2 * (B : ℝ) * (2 * (n : ℝ) * (q : ℝ)) ≤ 2 * (τ : ℝ) := by
    calc
      2 * (B : ℝ) * (2 * (n : ℝ) * (q : ℝ)) = 4 * (n : ℝ) * (B : ℝ) * (q : ℝ) := by ring
      _ ≤ 4 * ((n : ℝ) + 1) * ((B : ℝ) + 1) * (q : ℝ) := h_geom
      _ = 2 * ((q : ℝ) * (2 * ((n : ℝ) + 1) * ((B : ℝ) + 1))) := by ring
      _ ≤ 2 * (τ : ℝ) := by linarith
  exact_mod_cast h_le

private lemma room_q_bound (n : ℕ) (q : ℝ≥0)
    (h : q ≤ 1 / (2 * ((n : ℝ≥0) + 1))) :
    ((n : ℝ≥0) + 1) * q ≤ 1 / 2 := by
  have hqR : (q : ℝ) ≤ 1 / (2 * ((n : ℝ) + 1)) := by exact_mod_cast h
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpos : 0 < 2 * ((n : ℝ) + 1) := by linarith
  have h1 : ((n : ℝ) + 1) * (q : ℝ) ≤ ((n : ℝ) + 1) * (1 / (2 * ((n : ℝ) + 1))) :=
    mul_le_mul_of_nonneg_left hqR (by linarith)
  have h2 : ((n : ℝ) + 1) * (1 / (2 * ((n : ℝ) + 1))) = 1 / 2 := by
    have : ((n : ℝ) + 1) ≠ 0 := by linarith
    field_simp
  have h3 : ((n : ℝ) + 1) * (q : ℝ) ≤ 1 / 2 := by linarith
  exact_mod_cast h3

/-- For every fast weight ratio below the room ratio, the field bound times the first-order fast factor meets the three smallness conditions of the graph and input contractions. -/
theorem room_constants (S : MixedSpec) {q' : ℝ≥0} (hq' : q' ≤ roomQ (mixedRoomData S)) :
    2 * (S.field.bound.toNNReal : ℝ≥0∞) *
        (((1 - (q' : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1) ≤
      32 * (roomGraphTarget (mixedRoomData S) : ℝ≥0∞) ∧
    2 * (S.field.bound.toNNReal : ℝ≥0∞) *
        (((1 - (q' : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1) *
        (((2 / S.stateRadius).toNNReal : ℝ≥0∞) + (roomDerivTarget (mixedRoomData S) : ℝ≥0∞)) ≤
      32 * (roomStateWeight (mixedRoomData S) : ℝ≥0∞) *
        (roomDerivTarget (mixedRoomData S) : ℝ≥0∞) ∧
    2 * (S.field.bound.toNNReal : ℝ≥0∞) *
        (((1 - (q' : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1) *
        (((2 / S.stateRadius).toNNReal : ℝ≥0∞) + (roomDerivTarget (mixedRoomData S) : ℝ≥0∞)) ≤
      (roomGap (mixedRoomData S) : ℝ≥0∞) * (roomInputTarget (mixedRoomData S) : ℝ≥0∞) := by
  set D := mixedRoomData S
  set n := roomCount D
  set B := roomBound D
  set τ := roomTau D
  set σ := roomSigma D
  set εg := roomGraphTarget D
  set r := roomStateWeight D
  set εK := roomDerivTarget D
  set γ := roomGap D
  set εH := roomInputTarget D

  have hq1 : q' ≤ 1 / (2 * ((n : ℝ≥0) + 1)) := le_trans hq' (min_le_left _ _)
  have hq2 : q' ≤ τ / (2 * ((n : ℝ≥0) + 1) * (B + 1)) := le_trans hq' (min_le_right _ _)

  have hnq : ((n : ℝ≥0) + 1) * q' ≤ 1 / 2 := room_q_bound n q' hq1
  have h_delta : ((1 - (q' : ℝ≥0∞))⁻¹) ^ n - 1 ≤ 2 * (n : ℝ≥0∞) * q' := inv_one_sub_pow_sub_one_le' n hnq
  have h_delta_NN : 2 * B * (2 * (n : ℝ≥0) * q') ≤ 2 * τ := room_delta_bound n B τ q' hq2

  have h_delta_ENN : 2 * (B : ℝ≥0∞) * (2 * (n : ℝ≥0∞) * (q' : ℝ≥0∞)) ≤ 2 * (τ : ℝ≥0∞) := by
    have h := ENNReal.coe_le_coe.2 h_delta_NN
    simpa only [ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_natCast] using h

  have hΔ : 2 * (B : ℝ≥0∞) * (((1 - (q' : ℝ≥0∞))⁻¹) ^ n - 1) ≤ 2 * (τ : ℝ≥0∞) := by
    calc
      2 * (B : ℝ≥0∞) * (((1 - (q' : ℝ≥0∞))⁻¹) ^ n - 1) ≤
          2 * (B : ℝ≥0∞) * (2 * (n : ℝ≥0∞) * (q' : ℝ≥0∞)) := by gcongr
      _ ≤ 2 * (τ : ℝ≥0∞) := h_delta_ENN

  have hσ_pos : 0 < σ := Real.toNNReal_pos.mpr (div_pos two_pos S.stateRadius_positive)
  have hdenom : σ + εK ≠ 0 := by
    have : 0 < σ + εK := by positivity
    exact this.ne'
  have hdenom2 : 2 * (σ + εK) ≠ 0 := mul_ne_zero two_ne_zero hdenom

  have hτ1 : τ ≤ 16 * εg := le_trans (min_le_left _ _) (min_le_left _ _)
  have hτ2 : τ ≤ 16 * r * εK / (σ + εK) := le_trans (min_le_left _ _) (min_le_right _ _)
  have hτ3 : τ ≤ γ * εH / (2 * (σ + εK)) := min_le_right _ _

  have h_goal1 : 2 * (B : ℝ≥0∞) * (((1 - (q' : ℝ≥0∞))⁻¹) ^ n - 1) ≤ 32 * (εg : ℝ≥0∞) := by
    have h2τ : 2 * τ ≤ 32 * εg := by
      calc
        2 * τ ≤ 2 * (16 * εg) := by gcongr
        _ = 32 * εg := by ring
    have h2τ_ENN : 2 * (τ : ℝ≥0∞) ≤ 32 * (εg : ℝ≥0∞) := by
      have h := ENNReal.coe_le_coe.2 h2τ
      simpa only [ENNReal.coe_mul, ENNReal.coe_ofNat] using h
    exact le_trans hΔ h2τ_ENN

  have h_goal2 : 2 * (B : ℝ≥0∞) * (((1 - (q' : ℝ≥0∞))⁻¹) ^ n - 1) * (σ + εK : ℝ≥0∞) ≤
      32 * (r : ℝ≥0∞) * (εK : ℝ≥0∞) := by
    have hτ_mul2 : τ * (σ + εK) ≤ 16 * r * εK := by
      calc
        τ * (σ + εK) ≤ (16 * r * εK / (σ + εK)) * (σ + εK) := by gcongr
        _ = 16 * r * εK := div_mul_cancel₀ (16 * r * εK) hdenom
    have h2τ_mul2 : 2 * τ * (σ + εK) ≤ 32 * r * εK := by
      calc
        2 * τ * (σ + εK) = 2 * (τ * (σ + εK)) := by ring
        _ ≤ 2 * (16 * r * εK) := by gcongr
        _ = 32 * r * εK := by ring
    have h2τ_ENN2 : 2 * (τ : ℝ≥0∞) * (σ + εK : ℝ≥0∞) ≤ 32 * (r : ℝ≥0∞) * (εK : ℝ≥0∞) := by
      have h := ENNReal.coe_le_coe.2 h2τ_mul2
      simpa only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_ofNat] using h
    calc
      2 * (B : ℝ≥0∞) * (((1 - (q' : ℝ≥0∞))⁻¹) ^ n - 1) * (σ + εK : ℝ≥0∞) ≤
          2 * (τ : ℝ≥0∞) * (σ + εK : ℝ≥0∞) := by gcongr
      _ ≤ 32 * (r : ℝ≥0∞) * (εK : ℝ≥0∞) := h2τ_ENN2

  have h_goal3 : 2 * (B : ℝ≥0∞) * (((1 - (q' : ℝ≥0∞))⁻¹) ^ n - 1) * (σ + εK : ℝ≥0∞) ≤
      (γ : ℝ≥0∞) * (εH : ℝ≥0∞) := by
    have hτ_mul3 : τ * (2 * (σ + εK)) ≤ γ * εH := by
      calc
        τ * (2 * (σ + εK)) ≤ (γ * εH / (2 * (σ + εK))) * (2 * (σ + εK)) := by gcongr
        _ = γ * εH := div_mul_cancel₀ (γ * εH) hdenom2
    have h2τ_mul3 : 2 * τ * (σ + εK) ≤ γ * εH := by
      calc
        2 * τ * (σ + εK) = τ * (2 * (σ + εK)) := by ring
        _ ≤ γ * εH := hτ_mul3
    have h2τ_ENN3 : 2 * (τ : ℝ≥0∞) * (σ + εK : ℝ≥0∞) ≤ (γ : ℝ≥0∞) * (εH : ℝ≥0∞) := by
      have h := ENNReal.coe_le_coe.2 h2τ_mul3
      simpa only [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_ofNat] using h
    calc
      2 * (B : ℝ≥0∞) * (((1 - (q' : ℝ≥0∞))⁻¹) ^ n - 1) * (σ + εK : ℝ≥0∞) ≤
          2 * (τ : ℝ≥0∞) * (σ + εK : ℝ≥0∞) := by gcongr
      _ ≤ (γ : ℝ≥0∞) * (εH : ℝ≥0∞) := h2τ_ENN3

  exact ⟨h_goal1, h_goal2, h_goal3⟩

end Hilbert16.MixedLayers
